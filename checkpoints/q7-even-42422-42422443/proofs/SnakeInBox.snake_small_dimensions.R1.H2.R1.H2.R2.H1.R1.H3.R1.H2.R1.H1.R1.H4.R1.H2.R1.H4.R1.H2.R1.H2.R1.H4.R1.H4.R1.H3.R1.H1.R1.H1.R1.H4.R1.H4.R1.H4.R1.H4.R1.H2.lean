import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1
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
private def s35028 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3359067) (lf 90119) (lf 90119)) (node (lf 53328528793629) (lf 1080959577745129518) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362592303) (lf 720652914179440652) (lf 4362592303) (lf 4362592303)) (node (lf 15101305041) (lf 8117459208518689669180) (lf 15101305041) (lf 15101305041))) (node (node (lf 95118293082253) (lf 109964250185800) (lf 95118293082253) (lf 95118293082253)) (node (lf 10920724719606218145800) (lf 6346391615862070296604) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 5436416071) (lf 1112492473865175088) (lf 5436416071) (lf 5436416071)) (lf 1007733)) (node (node (lf 14295670941) (lf 878307491996762156) (lf 14295670941) (lf 14295670941)) (node (lf 106114751783085) (lf 8855446048566051340318) (lf 106114751783085) (lf 106114751783085)) (node (lf 8265082710607389065360) (lf 6936696422425988169736) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 16980549853)) (node (node (lf 51129237069837) (lf 1144031966183538774) (lf 51129237069837) (lf 51129237069837)) (node (lf 12416622761) (lf 900815591039369262) (lf 12416622761) (lf 12416622761)) (node (lf 53332555816989) (lf 7674566188674247294990) (lf 53332555816989) (lf 53332555816989)) (lf 3309861))) (node (node (node (lf 9463472261) (lf 3539297) (lf 9463472261) (lf 9463472261)) (node (lf 106113677910169) (lf 1135012668878323776) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114325167) (lf 999897532962947084) (lf 17114325167) (lf 17114325167)) (lf 6913024071)) (node (node (lf 113810124972175) (lf 125357413040152) (lf 113810124972175) (lf 113810124972175)) (node (lf 102266259734690) (lf 9371702679952213475356) (lf 102266259734690) (lf 102266259734690)) (node (lf 647179) (lf 990895284127760444) (lf 647179) (lf 647179)) (lf 1859763)) (node (node (lf 14429642899) (lf 1135014320159031342) (lf 14429642899) (lf 14429642899)) (node (lf 8855301943827497320592) (lf 810740299956912168) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16443482325) (lf 8191246156226359771144) (lf 16443482325) (lf 16443482325)) (lf 17114603713)) (node (node (lf 121508719730843) (lf 756688309945958424) (lf 121508719730843) (lf 121508719730843)) (node (lf 16845856923) (lf 1080989267377651770) (lf 16845856923) (lf 16845856923)) (node (lf 8265136760400524181660) (lf 8191291195521168441358) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3359031))) (node (node (node (lf 11208351879) (lf 3391859) (lf 11208351879) (lf 11208351879)) (node (lf 8265006124671490523280) (lf 138553767100540) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12953575613) (lf 1112510063769780238) (lf 12953575613) (lf 12953575613)) (lf 131956832239784)) (node (node (lf 114909770817679) (lf 1080949679992307723) (lf 114909770817679) (lf 114909770817679)) (node (lf 12685025453) (lf 8855247889082935050268) (lf 12685025453) (lf 12685025453)) (node (lf 120960239378572) (lf 999913472794427443) (lf 120960239378572) (lf 120960239378572)) (lf 1135041811574325428)) (node (node (lf 88520954929289) (lf 107214866939962) (lf 88520954929289) (lf 88520954929289)) (node (lf 1098981675520925874) (lf 1008898683561574440) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14430150809) (lf 7674539165976971395084) (lf 14430150809) (lf 14430150809)) (lf 3227913)) (node (node (lf 34636831121423) (lf 125354795728924) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723839311901) (lf 114361222750288) (lf 68723839311901) (lf 68723839311901)) (node (lf 105784551419033653416149022) (lf 8191201130125690634266) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3547567))) (node (node (node (lf 110511187435657) (lf 3359103) (lf 110511187435657) (lf 110511187435657)) (node (lf 6912598055) (lf 7084324427007554584600) (lf 6912598055) (lf 6912598055)) (node (lf 1859779) (lf 1112485875721568288) (lf 1859779) (lf 1859779)) (lf 8523751471)) (node (node (lf 7674638256168252850312) (lf 1144021518340046878) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 855780697969049742) (lf 1134992876326813724) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 13893165199) (lf 5682236760618164142088) (lf 13893165199) (lf 13893165199)) (lf 8523833435)) (node (node (lf 85232590831888008332066826) (lf 125357748936776) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 2023615) (lf 9297996777246626889772) (lf 2023615) (lf 2023615)) (node (lf 6241869851) (lf 8117414146134136815628) (lf 6241869851) (lf 6241869851)) (lf 3490073)) (node (node (lf 87421577519247) (lf 1144001176435408926) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100906021021) (lf 936823494652878856) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332555735073) (lf 8117459193125526880288) (lf 53332555735073) (lf 53332555735073)) (lf 3260747)))) (node (node (node (node (lf 286739) (lf 3293533) (lf 286739) (lf 286739)) (node (lf 35736342732825) (lf 125356406341684) (lf 35736342732825) (lf 35736342732825)) (node (lf 8523341883) (lf 846775145632071692) (lf 8523341883) (lf 8523341883)) (node (lf 123709890896033) (lf 8191345264005464424508) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 918820095555379332) (lf 15302418576) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 101716705222793) (lf 8855148809891132719132) (lf 101716705222793) (lf 101716705222793)) (node (lf 1477224663142154248) (lf 936847140595564592) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 111830139851395718072385586)) (node (node (lf 954862087250788484) (lf 125357413204012) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 132503030849705) (lf 6862963506918730334248) (lf 132503030849705) (lf 132503030849705)) (node (lf 8855446076609772716176) (lf 8191075019440519381000) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 1139548161054572732)) (node (node (lf 51131384602653) (lf 123158389522528) (lf 51131384602653) (lf 51131384602653)) (node (lf 12416524441) (lf 8264979113515059462196) (lf 12416524441) (lf 12416524441)) (node (lf 68725987057749) (lf 7305703364793423233038) (lf 68725987057749) (lf 68725987057749)) (lf 3457321))) (node (node (node (lf 1006706695) (lf 3195245) (lf 1006706695) (lf 1006706695)) (node (lf 123705863938201) (lf 1135017066924834888) (lf 123705863938201) (lf 123705863938201)) (node (lf 35738356260913) (lf 806232303759261710) (lf 35738356260913) (lf 35738356260913)) (lf 127008828350631)) (node (node (lf 927828394321764486) (lf 878294296783290396) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 128655344124066) (lf 7379472334386467536924) (lf 128655344124066) (lf 128655344124066)) (node (lf 1794253) (lf 999902479355985980) (lf 1794253) (lf 1794253)) (lf 8389599349)) (node (node (lf 7895918115861830975622) (lf 954870335466537012) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 483379) (lf 8264979106917989695528) (lf 483379) (lf 483379)) (node (lf 1761367) (lf 5682236762817187397644) (lf 1761367) (lf 1761367)) (lf 16175079617)) (node (node (lf 103914654638221) (lf 83572548370456) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738222026797) (lf 8486403099391829803072) (lf 35738222026797) (lf 35738222026797)) (node (lf 9298167940976408625308) (lf 7305631313796454940698) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3391803))) (node (node (node (lf 7305658333200028598407) (lf 3424633) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1368227) (lf 7084252369413516525592) (lf 1368227) (lf 1368227)) (node (lf 106115557171377) (lf 806232304564568090) (lf 106115557171377) (lf 106115557171377)) (lf 131956697792680)) (node (node (lf 114908697043081) (lf 878297595452440606) (lf 114908697043081) (lf 114908697043081)) (node (lf 103365905588364) (lf 8855301932278463594524) (lf 103365905588364) (lf 103365905588364)) (node (lf 663631) (lf 999920069864292403) (lf 663631) (lf 663631)) (lf 974951)) (node (node (lf 12416458905) (lf 954870336271843392) (lf 12416458905) (lf 12416458905)) (node (lf 516119) (lf 9372080988917983051816) (lf 516119) (lf 516119)) (node (lf 15101239449) (lf 6936696424625011425292) (lf 15101239449) (lf 15101239449)) (lf 3244301)) (node (node (lf 86440483642843358226989070) (lf 1144000076923781148) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 68723570745373) (lf 806222407751811080) (lf 68723570745373) (lf 68723570745373)) (node (lf 140202833862815) (lf 8191291202118238208026) (lf 140202833862815) (lf 140202833862815)) (lf 3260741))) (node (node (node (lf 7379454313395251101828) (lf 3506559) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15503532199) (lf 8855220865286147522584) (lf 15503532199) (lf 15503532199)) (node (lf 1630279) (lf 936847139521822752) (lf 1630279) (lf 1630279)) (lf 1648379043114500142)) (node (node (lf 1237139) (lf 864783491727163403) (lf 1237139) (lf 1237139)) (node (lf 35737416622121) (lf 8264898036627138740254) (lf 35737416622121) (lf 35737416622121)) (node (lf 62128917192777) (lf 7305550239107557474312) (lf 62128917192777) (lf 62128917192777)) (lf 16980598971)) (node (node (lf 102815008792731) (lf 109964249989192) (lf 102815008792731) (lf 102815008792731)) (node (lf 9076653869361316282518) (lf 9298059827641410191404) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14832853203) (lf 8191246158425383026700) (lf 14832853203) (lf 14832853203)) (lf 3244315)) (node (node (lf 122608365592731) (lf 1080956279210246184) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115557073053) (lf 990866690986631176) (lf 106115557073053) (lf 106115557073053)) (node (lf 1585320401457250336) (lf 8191345248612301635616) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3211601)))) (node (node (node (node (lf 1597573) (lf 3277151) (lf 1597573) (lf 1597573)) (node (lf 10625612834976808796184) (lf 1008908580776837178) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12953575611) (lf 936825693676134412) (lf 12953575611) (lf 12953575611)) (node (lf 1843361) (lf 8191345275000580702288) (lf 1843361) (lf 1843361))) (node (node (lf 1171471) (lf 138551552508028) (lf 1171471) (lf 1171471)) (node (lf 828759099802173576) (lf 6641584557038233780252) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1646791) (lf 1112510066051481648) (lf 1646791) (lf 1646791)) (lf 2007251)) (node (node (lf 2080579607) (lf 878300895061114926) (lf 2080579607) (lf 2080579607)) (node (lf 97318390276241) (lf 8855211866882985787432) (lf 97318390276241) (lf 97318390276241)) (node (lf 8043744303020015894674) (lf 8117360100739585015816) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 17114816703)) (node (node (lf 88521223397517) (lf 131956697751664) (lf 88521223397517) (lf 88521223397517)) (node (lf 94905178124558541550665754) (lf 9298059832039456702516) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839366271999406669852) (lf 7305757407988951777294) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3260721))) (node (node (node (lf 1543626759) (lf 3342701) (lf 1543626759) (lf 1543626759)) (node (lf 106113677861009) (lf 1008923973939626070) (lf 106113677861009) (lf 106113677861009)) (node (lf 35737953509409) (lf 846775145766289422) (lf 35737953509409) (lf 35737953509409)) (lf 15504023721)) (node (node (lf 79724190736521) (lf 878304192388087836) (lf 79724190736521) (lf 79724190736521)) (node (lf 401453) (lf 9297933718055750565916) (lf 401453) (lf 401453)) (node (lf 1925327) (lf 1112503470458011718) (lf 1925327) (lf 1925327)) (lf 8389566517)) (node (node (lf 1261025489527685128) (lf 107214464286772) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1466531) (lf 7379562412976084877352) (lf 1466531) (lf 1466531)) (node (lf 14430134471) (lf 7305550241306580729868) (lf 14430134471) (lf 14430134471)) (lf 139654084690112)) (node (node (lf 14832345229) (lf 783712106733486108) (lf 14832345229) (lf 14832345229)) (node (lf 33539064504349) (lf 9298239987019668127816) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825498701911) (lf 6936768489915630878746) (lf 69825498701911) (lf 69825498701911)) (lf 3309885))) (node (node (node (lf 1188989885655097350) (lf 3539321) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 160531650773026) (lf 7084261376612771282968) (lf 160531650773026) (lf 160531650773026)) (node (lf 12953559217) (lf 891811142845382682) (lf 12953559217) (lf 12953559217)) (lf 24428642416)) (node (node (lf 97317584773257) (lf 954870333990141982) (lf 97317584773257) (lf 97317584773257)) (node (lf 4228243471) (lf 9298113862040845713436) (lf 4228243471) (lf 4228243471)) (node (lf 5302181903) (lf 5682227753418909384712) (lf 5302181903) (lf 5302181903)) (lf 2023639)) (node (node (lf 1515673) (lf 125357413367872) (lf 1515673) (lf 1515673)) (node (lf 1515687) (lf 8264925065921484406828) (lf 1515687) (lf 1515687)) (node (lf 1008923978503880856) (lf 8191075021639542636556) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 3162383)) (node (node (lf 88521357615247) (lf 810734804009386014) (lf 88521357615247) (lf 88521357615247)) (node (lf 95509714830349899516968988) (lf 806232303356608520) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9371954918371161194654) (lf 7674638256163890004000) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3211591))) (node (node (node (lf 106507) (lf 107212853870620) (lf 106507) (lf 106507)) (node (lf 15503581351) (lf 7379562404179991855128) (lf 15503581351) (lf 15503581351)) (node (lf 12027736550504854511622) (lf 990890335050367008) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 925777)) (node (node (lf 14161240211) (lf 125357413171240) (lf 14161240211) (lf 14161240211)) (node (lf 62125695672361) (lf 1026915283644022814) (lf 62125695672361) (lf 62125695672361)) (node (lf 1513271053890756686) (lf 5903651732698609958920) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 8389615709)) (node (node (lf 981886983952629915) (lf 1080980471888609364) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8120639541) (lf 1135032461966671916) (lf 8120639541) (lf 8120639541)) (node (lf 16846151899) (lf 5903651735997144842254) (lf 16846151899) (lf 16846151899)) (lf 3440927)) (node (node (lf 8191075032088930599054) (lf 1008900884195442732) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139100905906333) (lf 999897532694511624) (lf 139100905906333) (lf 139100905906333)) (node (lf 15101321437) (lf 8191201142220318539824) (lf 15101321437) (lf 15101321437)) (lf 3375445)))) (node (node (node (node (lf 1335443) (lf 3375457) (lf 1335443) (lf 1335443)) (node (lf 88521357631633) (lf 1008911879311720512) (lf 88521357631633) (lf 88521357631633)) (node (lf 12819325103) (lf 990868890009886732) (lf 12819325103) (lf 12819325103)) (lf 15369789603)) (node (node (lf 9961593105864873598986) (lf 878296495538143256) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 15772000419) (lf 1026913084486516764) (lf 15772000419) (lf 15772000419)) (node (lf 14027399305) (lf 936852081955274803) (lf 14027399305) (lf 14027399305)) (lf 2056419)) (node (node (lf 5838725143) (lf 954870335063883822) (lf 5838725143) (lf 5838725143)) (node (lf 106114751733905) (lf 8855220874082240544808) (lf 106114751733905) (lf 106114751733905)) (node (lf 1531287651155091538) (lf 8117414143935113560072) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 17114833121)) (node (node (lf 12684861595) (lf 126456924405862) (lf 12684861595) (lf 12684861595)) (node (lf 12685107355) (lf 8265006138411358617658) (lf 12685107355) (lf 12685107355)) (node (lf 139103322218653) (lf 7674737325460087685134) (lf 139103322218653) (lf 139103322218653)) (lf 3391797))) (node (node (node (lf 10134560903) (lf 3309935) (lf 10134560903) (lf 10134560903)) (node (lf 8264866511433774596240) (lf 123154966970464) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 11806208975238511067168) (lf 936847138313863182) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 16175112361)) (node (node (lf 88520417992841) (lf 1008892084880637963) (lf 88520417992841) (lf 88520417992841)) (node (lf 4094009357) (lf 8264925057125391384604) (lf 4094009357) (lf 4094009357)) (node (lf 1053962173398220994) (lf 999907980940656710) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 16980549813)) (node (node (lf 1261038684137005064) (lf 900827140340645946) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 11363716799950966136882) (lf 9371810772940340330536) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 122609976631495) (lf 5903651734897633214476) (lf 122609976631495) (lf 122609976631495)) (lf 3547567)) (node (node (lf 1302559) (lf 900805697045331996) (lf 1302559) (lf 1302559)) (node (lf 35738221977645) (lf 1080987063925211232) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825364451415) (lf 8191147086930162090010) (lf 69825364451415) (lf 69825364451415)) (lf 3408193))) (node (node (node (lf 92919001325703) (lf 3391869) (lf 92919001325703) (lf 92919001325703)) (node (lf 1368103) (lf 711652312061558808) (lf 1368103) (lf 1368103)) (node (lf 12953460897) (lf 1112503467505221658) (lf 12953460897) (lf 12953460897)) (lf 200119438671916)) (node (node (lf 6493974569610265067656) (lf 1035935127282958366) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 97318524477583) (lf 9371954881531346681884) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448519) (lf 7305541231908302716936) (lf 14027448519) (lf 14027448519)) (lf 2056315)) (node (node (lf 12416393353) (lf 1144021520621748288) (lf 12416393353) (lf 12416393353)) (node (lf 1466535) (lf 8264952087519248678956) (lf 1466535) (lf 1466535)) (node (lf 123159531028632) (lf 8117360102938608271372) (lf 123159531028632) (lf 123159531028632)) (lf 3293455)) (node (node (lf 122606352326807) (lf 1008893187614048286) (lf 122606352326807) (lf 122606352326807)) (node (lf 103916399665325) (lf 1112492471180820488) (lf 103916399665325) (lf 103916399665325)) (node (lf 1843297) (lf 7674692299359418548256) (lf 1843297) (lf 1843297)) (lf 3457353))) (node (node (node (lf 147336437276682) (lf 107214061830190) (lf 147336437276682) (lf 147336437276682)) (node (lf 2751782921) (lf 8855446045267516456984) (lf 2751782921) (lf 2751782921)) (node (lf 8486430125394151096454) (lf 1112511164489383968) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1974481)) (node (node (lf 12147990681) (lf 1135014319756378152) (lf 12147990681) (lf 12147990681)) (node (lf 11216124835161333678124) (lf 7379562407478526738462) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 123709085524113) (lf 7674539163777948139528) (lf 123709085524113) (lf 123709085524113)) (lf 8389369917)) (node (node (lf 18143888236557) (lf 1008923977362178134) (lf 18143888236557) (lf 18143888236557)) (node (lf 3825541145) (lf 8855247898978539700270) (lf 3825541145) (lf 3825541145)) (node (lf 9224371956933029675162) (lf 8117261024846317568014) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326241)) (node (node (lf 8191210140077751713934) (lf 1135001673762045996) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9298023808194401632412) (lf 806229005090111500) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15101321377) (lf 8117504237917893689392) (lf 15101321377) (lf 15101321377)) (lf 3359063))))) (node (node (node (node (node (lf 155655) (lf 3178845) (lf 155655) (lf 155655)) (node (lf 35736342749209) (lf 837768496401563700) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362592287) (lf 1112477078286237708) (lf 4362592287) (lf 4362592287)) (node (lf 1843421) (lf 8191246184813662093372) (lf 1843421) (lf 1843421))) (node (node (lf 112710479126669) (lf 116561319952468) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318121824393) (lf 7084261378811794538524) (lf 97318121824393) (lf 97318121824393)) (node (lf 4899528713) (lf 891811144321777712) (lf 4899528713) (lf 4899528713)) (lf 958547)) (node (node (lf 810733705035399300) (lf 900827139401121836) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 97318524526737) (lf 1008893186003435550) (lf 97318524526737) (lf 97318524526737)) (node (lf 8855378520966094717072) (lf 7305631303900850290696) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 16980549821)) (node (node (lf 51131384569883) (lf 125359359549536) (lf 51131384569883) (lf 51131384569883)) (node (lf 12416622745) (lf 8855446057362144362542) (lf 12416622745) (lf 12416622745)) (node (lf 68725718605909) (lf 8117288046444081840142) (lf 68725718605909) (lf 68725718605909)) (lf 3326245))) (node (node (node (lf 1122437) (lf 3342691) (lf 1122437) (lf 1122437)) (node (lf 106113677910161) (lf 954873081829687368) (lf 106113677910161) (lf 106113677910161)) (node (lf 17114325151) (lf 1112511163147206668) (lf 17114325151) (lf 17114325151)) (lf 13208400238163494748198)) (node (node (lf 113811198713999) (lf 1080971123154092056) (lf 113811198713999) (lf 113811198713999)) (node (lf 128654538801314) (lf 6420241642551826022428) (lf 128654538801314) (lf 128654538801314)) (node (lf 181425459019786) (lf 1112510066856788028) (lf 181425459019786) (lf 181425459019786)) (lf 1728691)) (node (node (lf 10671546503) (lf 878304193998700596) (lf 10671546503) (lf 10671546503)) (node (lf 8855301943827497287824) (lf 9297969753449839362088) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1810645) (lf 8117504215927661133832) (lf 1810645) (lf 1810645)) (lf 16980517089)) (node (node (lf 10805813389) (lf 810731505474502680) (lf 10805813389) (lf 10805813389)) (node (lf 9224227824150620029082) (lf 1135032462906196026) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9298167940976811344028) (lf 8191345238716696985614) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3424567))) (node (node (node (lf 13355835527) (lf 3252619) (lf 13355835527) (lf 13355835527)) (node (lf 1335331) (lf 5829873772398985314328) (lf 1335331) (lf 1335331)) (node (lf 106115691323553) (lf 999897533097164814) (lf 106115691323553) (lf 106115691323553)) (lf 1080990369708572840)) (node (node (lf 114910844559503) (lf 107212853674012) (lf 114910844559503) (lf 114910844559503)) (node (lf 11879686285) (lf 8264979100320919928860) (lf 11879686285) (lf 11879686285)) (node (lf 1695823) (lf 999913478498795600) (lf 1695823) (lf 1695823)) (lf 2023543)) (node (node (lf 10805780631) (lf 1135014320964337722) (lf 10805780631) (lf 10805780631)) (node (lf 516153) (lf 9298167911833444024360) (lf 516153) (lf 516153)) (node (lf 15101255833) (lf 8117261023746805940236) (lf 15101255833) (lf 15101255833)) (lf 3326217)) (node (node (lf 52229017165839) (lf 1080949682140479516) (lf 52229017165839) (lf 52229017165839)) (node (lf 33538661785629) (lf 630578718045208584) (lf 33538661785629) (lf 33538661785629)) (node (lf 105785658228184424664121374) (lf 7674737332057157451802) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3178821))) (node (node (node (lf 110512261177481) (lf 3383707) (lf 110512261177481) (lf 110512261177481)) (node (lf 11342766243) (lf 8855211858086892765208) (lf 11342766243) (lf 11342766243)) (node (lf 21743960136) (lf 846775146974248992) (lf 21743960136) (lf 21743960136)) (lf 7583948847)) (node (node (lf 7674638256168252833928) (lf 878297596123529256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1450033) (lf 9372080982320913285148) (lf 1450033) (lf 1450033)) (node (lf 14966972559) (lf 5903597689503081414664) (lf 14966972559) (lf 14966972559)) (lf 8523833403)) (node (node (lf 85232590957989897477251082) (lf 1035937878545055816) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1368215) (lf 8265006130714777223212) (lf 1368215) (lf 1368215)) (node (lf 6376087579) (lf 8191201122429109239820) (lf 6376087579) (lf 6376087579)) (lf 3522841)) (node (node (lf 122606218076311) (lf 783718703803252776) (lf 122606218076311) (lf 122606218076311)) (node (lf 106115557138605) (lf 936847137911209992) (lf 106115557138605) (lf 106115557138605)) (node (lf 1585320401457348688) (lf 8191246169420499304480) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3293515)))) (node (node (node (node (lf 1106053) (lf 3342685) (lf 1106053) (lf 1106053)) (node (lf 53328528777241) (lf 1080962876280012852) (lf 53328528777241) (lf 53328528777241)) (node (lf 4228243487) (lf 891789696731340812) (lf 4228243487) (lf 4228243487)) (node (lf 15101304993) (lf 8117504250012521594950) (lf 15101304993) (lf 15101304993))) (node (node (lf 918828891648401540) (lf 126456924602470) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12416589993) (lf 9297870667660967264284) (lf 12416589993) (lf 12416589993)) (node (lf 14027399367) (lf 936845487502917680) (lf 14027399367) (lf 14027399367)) (lf 2023669)) (node (node (lf 954862087519223940) (lf 1080971124496269356) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 106114751783057) (lf 7084324435803647606824) (lf 106114751783057) (lf 106114751783057)) (node (lf 5839167571) (lf 6936768480020026228744) (lf 5839167571) (lf 5839167571)) (lf 2089087)) (node (node (lf 51131384569869) (lf 1135030264486920288) (lf 51131384569869) (lf 51131384569869)) (node (lf 864792845361676440) (lf 8265006135112823734324) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 53332555767837) (lf 7674638246268285353998) (lf 53332555767837) (lf 53332555767837)) (lf 3178801))) (node (node (node (lf 1543577607) (lf 3244397) (lf 1543577607) (lf 1543577607)) (node (lf 106113677893777) (lf 1008922874427998292) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738356162593) (lf 1112477078420455438) (lf 35738356162593) (lf 35738356162593)) (lf 1108012517094375590)) (node (node (lf 927837190414786694) (lf 878296495806578716) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1417261) (lf 8264916049926136627228) (lf 1417261) (lf 1417261)) (node (lf 1925325) (lf 936857579513495603) (lf 1925325) (lf 1925325)) (lf 8121131093)) (node (node (lf 1253401) (lf 1008913530995081268) (lf 1253401) (lf 1253401)) (node (lf 417827) (lf 837761897721184296) (lf 417827) (lf 417827)) (node (lf 12618104422856248672278) (lf 5903597691702104670220) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 139654890127584)) (node (node (lf 121506840682637) (lf 711654512695427100) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738222026781) (lf 8855337980866691924032) (lf 35738222026781) (lf 35738222026781)) (node (lf 1826911) (lf 7674566195271317061658) (lf 1826911) (lf 1826911)) (lf 3440955))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 1859747) (lf 8264843990133075312664) (lf 1859747) (lf 1859747)) (node (lf 106115557171361) (lf 1112477079225761818) (lf 106115557171361) (lf 106115557171361)) (lf 1925347)) (node (node (lf 97317584773261) (lf 878300893987373086) (lf 97317584773261) (lf 97317584773261)) (node (lf 1433647) (lf 8855337961075482624028) (lf 1433647) (lf 1433647)) (node (lf 5436465167) (lf 999920075568562268) (lf 5436465167) (lf 5436465167)) (lf 974935)) (node (node (lf 1319065) (lf 963877535526600768) (lf 1319065) (lf 1319065)) (node (lf 93696104730989123072213014) (lf 6641611587432091074604) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14295834777) (lf 7305631306099873546252) (lf 14295834777) (lf 14295834777)) (lf 3260685)) (node (node (lf 86441664369572614550798350) (lf 756691608480841758) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 95509714830349899919687724) (lf 1112467182413004808) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 140202699579551) (lf 8191345245313766752282) (lf 140202699579551) (lf 140202699579551)) (lf 3293509))) (node (node (node (lf 7379454317793297612932) (lf 107214463729675) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11745419427) (lf 783709906099617816) (lf 11745419427) (lf 11745419427)) (node (lf 56630687899719) (lf 936836691409895456) (lf 56630687899719) (lf 56630687899719)) (lf 1648386740366983214)) (node (node (lf 1269907) (lf 878307491728326696) (lf 1269907) (lf 1269907)) (node (lf 62125695688745) (lf 1026913084620734494) (lf 62125695688745) (lf 62125695688745)) (node (lf 12396716473473078771784) (lf 7674485120582419595272) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 17114816699)) (node (node (lf 120409073901723) (lf 1135017070347386952) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515577) (lf 1026943871886295084) (lf 1515577) (lf 1515577)) (node (lf 16846135515) (lf 8117504218126684389388) (lf 16846135515) (lf 16846135515)) (lf 3326235)) (node (node (lf 122606218043535) (lf 837764098355052588) (lf 122606218043535) (lf 122606218043535)) (node (lf 139101174472877) (lf 990890333439754248) (lf 139101174472877) (lf 139101174472877)) (node (lf 1585320401323032608) (lf 7305757426680649449520) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3244369)))) (node (node (node (node (lf 1204359) (lf 3293535) (lf 1204359) (lf 1204359)) (node (lf 10625756950164884652056) (lf 125356808994874) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12953575599) (lf 936847138179645452) (lf 12953575599) (lf 12953575599)) (lf 15101206689)) (node (node (lf 25840603750407) (lf 139651064135806) (lf 25840603750407) (lf 25840603750407)) (node (lf 11745468579) (lf 6862945485923151052828) (lf 11745468579) (lf 11745468579)) (node (lf 13490512009) (lf 999897535378866224) (lf 13490512009) (lf 13490512009)) (lf 2007219)) (node (node (lf 5838675991) (lf 878304193596047406) (lf 5838675991) (lf 5838675991)) (node (lf 132503030833321) (lf 774711502937882664) (lf 132503030833321) (lf 132503030833321)) (node (lf 1744981) (lf 8191147077034557440008) (lf 1744981) (lf 1744981)) (lf 17114587327)) (node (node (lf 103914654638235) (lf 15302418552) (lf 103914654638235) (lf 103914654638235)) (node (lf 11585104751532957909018) (lf 8855446060660679245876) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12839492374438441861148) (lf 7674692289463813898254) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3309873))) (node (node (node (lf 2617368583) (lf 3162479) (lf 2617368583) (lf 2617368583)) (node (lf 123708011454617) (lf 1144031962760986710) (lf 123708011454617) (lf 123708011454617)) (node (lf 11806208975238779568176) (lf 891811142040076302) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16175128777)) (node (node (lf 88520417992845) (lf 878307490923020316) (lf 88520417992845) (lf 88520417992845)) (node (lf 33538393350157) (lf 6641611578635998052380) (lf 33538393350157) (lf 33538393350157)) (node (lf 1794243) (lf 990900775847247923) (lf 1794243) (lf 1794243)) (lf 7852433461)) (node (node (lf 1261038684137005078) (lf 1135014320561684532) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1466515) (lf 8265006128515753967656) (lf 1466515) (lf 1466515)) (node (lf 14967038151) (lf 7674485122781442850828) (lf 14967038151) (lf 14967038151)) (lf 138554573062336)) (node (node (lf 14832607389) (lf 810733704497758236) (lf 14832607389) (lf 14832607389)) (node (lf 68723570860085) (lf 1026943874570649684) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690001951) (lf 7305703371390492999706) (lf 53332690001951) (lf 53332690001951)) (lf 3326269))) (node (node (node (lf 1188989886728839174) (lf 3187075) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 160532187643938) (lf 7379409281792660979736) (lf 160532187643938) (lf 160532187643938)) (node (lf 12953559201) (lf 936833390257528858) (lf 12953559201) (lf 12953559201)) (lf 24428544044)) (node (node (lf 114909770817673) (lf 963877533244899358) (lf 114909770817673) (lf 114909770817673)) (node (lf 11879702695) (lf 9298122869240100470812) (lf 11879702695) (lf 11879702695)) (node (lf 778319) (lf 5903588682303826657288) (lf 778319) (lf 778319)) (lf 206716307161204)) (node (node (lf 101715631349897) (lf 1035935129564659776) (lf 101715631349897) (lf 101715631349897)) (node (lf 1515671) (lf 8855220876281263800364) (lf 1515671) (lf 1515671)) (node (lf 123159665344664) (lf 6936768482219049484300) (lf 123159665344664) (lf 123159665344664)) (lf 3211535)) (node (node (lf 105014166282395) (lf 837756401773658142) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557187765) (lf 806241099449761800) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371954918371161129118) (lf 8117360113933724549152) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3227975))) (node (node (node (lf 122891) (lf 107212988088350) (lf 122891) (lf 122891)) (node (lf 15503515783) (lf 8265006119719660945432) (lf 15503515783) (lf 15503515783)) (node (lf 127008023060679) (lf 1112510064977739808) (lf 127008023060679) (lf 127008023060679)) (lf 925745)) (node (node (lf 10537345171) (lf 1080971124227833896) (lf 10537345171) (lf 10537345171)) (node (lf 62126769446957) (lf 8855211861385427648542) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912724066449) (lf 6493947543058389352456) (lf 114912724066449) (lf 114912724066449)) (lf 8389615677)) (node (node (lf 981886983818403986) (lf 116561319755860) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4362543145) (lf 1080958476622889004) (lf 4362543145) (lf 4362543145)) (node (lf 14967070875) (lf 6493947546356924235790) (lf 14967070875) (lf 14967070875)) (lf 3178785)) (node (node (lf 8191210140627843104918) (lf 125355869470764) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7084401006900703232156) (lf 1112511162878771208) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 123710025212065) (lf 7674737344151785357360) (lf 123710025212065) (lf 123710025212065)) (lf 3391829)))) (node (node (node (node (lf 1597587) (lf 3440993) (lf 1597587) (lf 1597587)) (node (lf 106113677910173) (lf 125357211648064) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819325087) (lf 990890333708189708) (lf 12819325087) (lf 12819325087)) (lf 15504007331)) (node (node (lf 81605370723245044522893318) (lf 878300893584719896) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 15772115117) (lf 8855193845887406506012) (lf 15772115117) (lf 15772115117)) (node (lf 14027399305) (lf 936852088599216188) (lf 14027399305) (lf 14027399305)) (lf 2056403)) (node (node (lf 10671562903) (lf 1008913530592428078) (lf 10671562903) (lf 10671562903)) (node (lf 132503030800529) (lf 6862999535715749363752) (lf 132503030800529) (lf 132503030800529)) (node (lf 14832804051) (lf 8191201120230085984264) (lf 14832804051) (lf 14832804051)) (lf 17114833089)) (node (node (lf 14832345243) (lf 131954482544752) (lf 14832345243) (lf 14832345243)) (node (lf 16845873339) (lf 1026926280639512634) (lf 16845873339) (lf 16845873339)) (node (lf 121510330736797) (lf 8117459183229922230286) (lf 121510330736797) (lf 121510330736797)) (lf 3424565))) (node (node (node (lf 11208302727) (lf 3342703) (lf 11208302727) (lf 11208302727)) (node (lf 8265006124671624773784) (lf 1135030261064368224) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 11806208974138999439392) (lf 936826795805245454) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 15369576617)) (node (node (lf 97316511015049) (lf 1008913529384468508) (lf 97316511015049) (lf 97316511015049)) (node (lf 499757) (lf 8855220867485170778140) (lf 499757) (lf 499757)) (node (lf 14832771277) (lf 1112511167039520838) (lf 14832771277) (lf 14832771277)) (lf 16443547861)) (node (node (lf 10805780631) (lf 963877535123947578) (lf 10805780631) (lf 10805780631)) (node (lf 12685090997) (lf 8265042157312772997160) (lf 12685090997) (lf 12685090997)) (node (lf 9076798001593970114710) (lf 6493947545257412608012) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3383707)) (node (node (lf 18144022454287) (lf 954848892573876252) (lf 18144022454287) (lf 18144022454287)) (node (lf 35738221977629) (lf 9298240000213807661152) (lf 35738221977629) (lf 35738221977629)) (node (lf 52232909938719) (lf 7305757414586021543962) (lf 52232909938719) (lf 52232909938719)) (lf 3440961))) (node (node (node (lf 110512261111943) (lf 3416479) (lf 110512261111943) (lf 110512261111943)) (node (lf 3154452519) (lf 6346436649659320827928) (lf 3154452519) (lf 3154452519)) (node (lf 7121298999747529801888) (lf 990890334647713818) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 8523751527)) (node (node (lf 7674566190327676371080) (lf 1080971123556745246) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 105015240155279) (lf 1135032460892930076) (lf 105015240155279) (lf 105015240155279)) (node (lf 14966989007) (lf 7674476113383164837896) (lf 14966989007) (lf 14966989007)) (lf 8523849851)) (node (node (lf 1269787) (lf 954873085252239432) (lf 1269787) (lf 1269787)) (node (lf 1466519) (lf 8855247897879028072492) (lf 1466519) (lf 1466519)) (node (lf 1794139) (lf 8191147079233580695564) (lf 1794139) (lf 1794139)) (lf 3326223)) (node (node (lf 105014166282383) (lf 125354929946654) (lf 105014166282383) (lf 105014166282383)) (node (lf 103916399665309) (lf 891787497708085256) (lf 103916399665309) (lf 103916399665309)) (node (lf 53332690051153) (lf 8117414157129253093408) (lf 53332690051153) (lf 53332690051153)) (lf 3162443))) (node (node (node (lf 147337511018506) (lf 107214464483380) (lf 147337511018506) (lf 147337511018506)) (node (lf 26940786663433) (lf 1008889887468552216) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486466154191170060422) (lf 846773490995847216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1974449)) (node (node (lf 14295474329) (lf 1144021519011135528) (lf 14295474329) (lf 14295474329)) (node (lf 11216124835161333678120) (lf 8265006123018195828766) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 132505178546321) (lf 8117261021547782684680) (lf 132505178546321) (lf 132505178546321)) (lf 14020088513050675216444)) (node (node (lf 33537319477275) (lf 125358688460886) (lf 33537319477275) (lf 33537319477275)) (node (lf 8120639529) (lf 7379562416274619760686) (lf 8120639529) (lf 8120639529)) (node (lf 1810525) (lf 6493974567954688507918) (lf 1810525) (lf 1810525)) (lf 3195173)) (node (node (lf 1318945) (lf 1144008873016803372) (lf 1318945) (lf 1318945)) (node (lf 9298023808193998979228) (lf 1112473779751305228) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101321425) (lf 8191291214212866113584) (lf 15101321425) (lf 15101321425)) (lf 3424599))))) (node (node (node (node (node (lf 286727) (lf 3195229) (lf 286727) (lf 286727)) (node (lf 53328528793625) (lf 864790094165835828) (lf 53328528793625) (lf 53328528793625)) (node (lf 8523358271) (lf 806241099718197260) (lf 8523358271) (lf 8523358271)) (node (lf 15101304993) (lf 8117504244514963456060) (lf 15101304993) (lf 15101304993))) (node (node (lf 112711552868493) (lf 117660831580246) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879653543) (lf 8264852999531353325596) (lf 11879653543) (lf 11879653543)) (node (lf 44535120453641) (lf 1112497971423395888) (lf 44535120453641) (lf 44535120453641)) (lf 1007715)) (node (node (lf 954848893111255172) (lf 954870334929666092) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 106114751783081) (lf 6420241649148895789096) (lf 106114751783081) (lf 106114751783081)) (node (lf 8855446076609906966672) (lf 7674566185375712411656) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 16980353213)) (node (node (lf 33537319477261) (lf 1080987063388209163) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953526441) (lf 1008901982096457774) (lf 12953526441) (lf 12953526441)) (node (lf 51133398294557) (lf 8191075022739054264334) (lf 51133398294557) (lf 51133398294557)) (lf 3375401))) (node (node (node (lf 1155205) (lf 3359079) (lf 1155205) (lf 1155205)) (node (lf 88521223381137) (lf 125357748518984) (lf 88521223381137) (lf 88521223381137)) (node (lf 9371810785588751483038) (lf 806229005224329230) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 15504007367)) (node (node (lf 96217938911367) (lf 107212585238552) (lf 96217938911367) (lf 96217938911367)) (node (lf 128655344124076) (lf 6641602571436743295004) (lf 128655344124076) (lf 128655344124076)) (node (lf 1695949) (lf 999902477677985843) (lf 1695949) (lf 1695949)) (lf 9224480056518695862450)) (node (node (lf 14429708439) (lf 878307492533633076) (lf 14429708439) (lf 14429708439)) (node (lf 1466419) (lf 9371756729744811786280) (lf 1466419) (lf 1466419)) (node (lf 2007253) (lf 8191291192222633558024) (lf 2007253) (lf 2007253)) (lf 16980517057)) (node (node (lf 12684894365) (lf 864774701003046936) (lf 12684894365) (lf 12684894365)) (node (lf 1548349) (lf 8265042170506912530496) (lf 1548349) (lf 1548349)) (node (lf 9298167940976811278492) (lf 6493974574551758274586) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3522871))) (node (node (node (lf 13355901063) (lf 3375481) (lf 13355901063) (lf 13355901063)) (node (lf 319523) (lf 6198808653873847435288) (lf 319523) (lf 319523)) (node (lf 12953575601) (lf 999877190588547086) (lf 12953575601) (lf 12953575601)) (lf 126459139653800)) (node (node (lf 88520417976457) (lf 1135014318951071772) (lf 88520417976457) (lf 88520417976457)) (node (lf 12684992653) (lf 8265006121918684200988) (lf 12684992653) (lf 12684992653)) (node (lf 5436465223) (lf 999913474472263760) (lf 5436465223) (lf 5436465223)) (lf 991351)) (node (node (lf 10268893321) (lf 1144021520219095098) (lf 10268893321) (lf 10268893321)) (node (lf 466967) (lf 1134999473396580392) (lf 466967) (lf 466967)) (node (lf 14430052505) (lf 8191048000041778364428) (lf 14430052505) (lf 14430052505)) (lf 3178765)) (node (node (lf 17044242358287) (lf 85771571626012) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570810925) (lf 806221308240166920) (lf 68723570810925) (lf 68723570810925)) (node (lf 105785658223678075989245982) (lf 8191246166121964421146) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3195205))) (node (node (node (lf 6198790635083801870468) (lf 3408255) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11745435815) (lf 6641611576436974796824) (lf 11745435815) (lf 11745435815)) (node (lf 2654280) (lf 891800691847618592) (lf 2654280) (lf 2654280)) (lf 8523669551)) (node (node (lf 1204243) (lf 810740295393411083) (lf 1204243) (lf 1204243)) (node (lf 35737416622125) (lf 6862945487022662680606) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712209) (lf 6493893499862860808200) (lf 1712209) (lf 1712209)) (lf 17114833147)) (node (node (lf 85232590957988797898440714) (lf 1080973869248479243) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 2023591) (lf 8855301941074556616748) (lf 2023591) (lf 2023591)) (node (lf 104576584825608357357961242) (lf 7674737324360576057356) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3162395)) (node (node (lf 105014032031887) (lf 864783497096069160) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557138589) (lf 936823497270362120) (lf 106115557138589) (lf 106115557138589)) (node (lf 1585320401457348640) (lf 8117504229121800667168) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3342667)))) (node (node (node (node (lf 1204357) (lf 3162463) (lf 1204357) (lf 1204357)) (node (lf 53330676293661) (lf 1135006071808557108) (lf 53330676293661) (lf 53330676293661)) (node (lf 8523341871) (lf 891811141905858572) (lf 8523341871) (lf 8523341871)) (node (lf 1843409) (lf 8191291226307494019142) (lf 1843409) (lf 1843409))) (node (node (lf 918828892453732493) (lf 131954482741360) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879653513) (lf 6346436651858344083484) (lf 11879653513) (lf 11879653513)) (node (lf 14027399367) (lf 1112503468981616688) (lf 14027399367) (lf 14027399367)) (lf 2056437)) (node (node (lf 954862087519273092) (lf 107213927415852) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 132503030849681) (lf 8264916056523206393896) (lf 132503030849681) (lf 132503030849681)) (node (lf 6107603027) (lf 7305703361494888349704) (lf 6107603027) (lf 6107603027)) (lf 14093884496544902398014)) (node (node (lf 10478164998020239958042) (lf 1144037463741677664) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1531963) (lf 1026926280236859444) (lf 1531963) (lf 1531963)) (node (lf 68725987057693) (lf 8117360104038119899150) (lf 68725987057693) (lf 68725987057693)) (lf 3211569))) (node (node (node (lf 2617319431) (lf 3260781) (lf 2617319431) (lf 2617319431)) (node (lf 123705863938193) (lf 125358553825364) (lf 123705863938193) (lf 123705863938193)) (node (lf 35738222010417) (lf 806241099852414990) (lf 35738222010417) (lf 35738222010417)) (lf 16175128805)) (node (node (lf 927837191354318991) (lf 878297595318222876) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4094042157) (lf 1026915283509805084) (lf 4094042157) (lf 4094042157)) (node (lf 1695939) (lf 936857586157355078) (lf 1695939) (lf 1695939)) (lf 8121131061)) (node (node (lf 18143619768329) (lf 125357413269556) (lf 18143619768329) (lf 18143619768329)) (node (lf 1482931) (lf 9297996775047603634216) (lf 1482931) (lf 1482931)) (node (lf 12618104419007622332438) (lf 6493893502061884063756) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 139654890127552)) (node (node (lf 121508719763613) (lf 756690508969213980) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311931) (lf 8855446071655795523656) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825498701915) (lf 8117288053041151606810) (lf 69825498701915) (lf 69825498701915)) (lf 3522875))) (node (node (node (lf 40134926082057) (lf 3473785) (lf 40134926082057) (lf 40134926082057)) (node (lf 3557138473) (lf 6198817661073102192664) (lf 3557138473) (lf 3557138473)) (node (lf 12953559225) (lf 806241100657721370) (lf 12953559225) (lf 12953559225)) (lf 2056427)) (node (node (lf 114909770817677) (lf 878304192522305566) (lf 114909770817677) (lf 114909770817677)) (node (lf 3288719375) (lf 9298059818845317169180) (lf 3288719375) (lf 3288719375)) (node (lf 6375989319) (lf 1112511168515915868) (lf 6375989319) (lf 6375989319)) (lf 2089207)) (node (node (lf 12416393353) (lf 1008911876090232843) (lf 12416393353) (lf 12416393353)) (node (lf 1515699) (lf 7084333445201925619756) (lf 1515699) (lf 1515699)) (node (lf 15101141145) (lf 7674566187574735667212) (lf 15101141145) (lf 15101141145)) (lf 3293453)) (node (node (lf 86441664369572614550765582) (lf 774706006990356510) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 95509714830349899919622172) (lf 693629112828510216) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9371954918371161194702) (lf 6936768493214165762080) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3342661))) (node (node (node (lf 7379454317793767399558) (lf 109964249595915) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 15503515811) (lf 8264952076524132401176) (lf 15503515811) (lf 15503515811)) (node (lf 12027664488512367419398) (lf 1112503467907874848) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 1648386739695894574)) (node (node (lf 1728659) (lf 900827139132686376) (lf 1728659) (lf 1728659)) (node (lf 62126769446959) (lf 9297915704756752678942) (lf 62126769446959) (lf 62126769446959)) (node (lf 1513262256791076936) (lf 8117206978352254140424) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 9372081034554964132026)) (node (node (lf 837756402579759250) (lf 1144024269602144328) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4362543157) (lf 8855446056262632734764) (lf 4362543157) (lf 4362543157)) (node (lf 14832853147) (lf 8191291194421656813580) (lf 14832853147) (lf 14832853147)) (lf 3490077)) (node (node (lf 122608365592719) (lf 864785696119324716) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100905971885) (lf 990866692798906376) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101321437) (lf 7674692308155511570480) (lf 15101321437) (lf 15101321437)) (lf 3293521)))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 10625756967207516225564) (lf 1080966174814896186) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953575583) (lf 936825696293617676) (lf 12953575583) (lf 12953575583)) (lf 194620404031522)) (node (node (lf 9961593097067773902854) (lf 878287699444989976) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12550791341) (lf 7084306414808068325404) (lf 12550791341) (lf 12550791341)) (node (lf 13490512009) (lf 891816092325429308) (lf 13490512009) (lf 13490512009)) (lf 2056439)) (node (node (lf 2080563219) (lf 878307492130979886) (lf 2080563219) (lf 2080563219)) (node (lf 106114751766673) (lf 7379481348182792060968) (lf 106114751766673) (lf 106114751766673)) (node (lf 6241820755) (lf 7305757404690416893960) (lf 6241820755) (lf 6241820755)) (lf 1148555360443547838)) (node (node (lf 121506840682651) (lf 138553767518332) (lf 121506840682651) (lf 121506840682651)) (node (lf 12819341499) (lf 1080989266974998580) (lf 12819341499) (lf 12819341499)) (node (lf 12839492372788973043740) (lf 8117414147233648443406) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3326257))) (node (node (node (lf 4764852231) (lf 3211631) (lf 4764852231) (lf 4764852231)) (node (lf 123708011454609) (lf 125359359131744) (lf 123708011454609) (lf 123708011454609)) (node (lf 11806208975238779568160) (lf 891790799531458574) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 16175128745)) (node (node (lf 97316511015053) (lf 900827138327379996) (lf 97316511015053) (lf 97316511015053)) (node (lf 4094042157) (lf 7084333436405832597532) (lf 4094042157) (lf 4094042157)) (node (lf 1925315) (lf 990900781685899334) (lf 1925315) (lf 1925315)) (lf 16980549861)) (node (node (lf 1261038683667218440) (lf 1144021519816441908) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1482805) (lf 864783495485456424) (lf 1482805) (lf 1482805)) (node (lf 14967038103) (lf 8117206980551277395980) (lf 14967038103) (lf 14967038103)) (lf 3252619)) (node (node (lf 121508719730829) (lf 837755302262030364) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570860077) (lf 1135032464651026516) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825498701903) (lf 7674638252865355120666) (lf 69825498701903) (lf 69825498701903)) (lf 3350935))) (node (node (node (lf 84122371432583) (lf 3219847) (lf 84122371432583) (lf 84122371432583)) (node (lf 160532187676706) (lf 8264852997332330070040) (lf 160532187676706) (lf 160532187676706)) (node (lf 12953526449) (lf 936847139119169562) (lf 12953526449) (lf 12953526449)) (lf 200119438671916)) (node (node (lf 114910844559497) (lf 1008913529518686238) (lf 114910844559497) (lf 114910844559497)) (node (lf 12819243183) (lf 1026943870812553244) (lf 12819243183) (lf 12819243183)) (node (lf 6375989263) (lf 6493884492663606050824) (lf 6375989263) (lf 6375989263)) (lf 1693419988264583224)) (node (node (lf 10805780617) (lf 107215269593152) (lf 10805780617) (lf 10805780617)) (node (lf 2023609) (lf 783720901215895596) (lf 2023609) (lf 2023609)) (node (lf 117661972889752) (lf 7305703363693911605260) (lf 117661972889752) (lf 117661972889752)) (lf 3244303)) (node (node (lf 122606352326811) (lf 864777999537930270) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115557187757) (lf 1112485874110955528) (lf 106115557187757) (lf 106115557187757)) (node (lf 9371954918370892693662) (lf 8191147090228696973344) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3375433))) (node (node (node (lf 221195) (lf 107213659177000) (lf 221195) (lf 221195)) (node (lf 8486285992611741450374) (lf 8265042148516679974936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466157489772093634) (lf 999887084515123232) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 7583965233)) (node (node (lf 12147957907) (lf 92367030124555) (lf 12147957907) (lf 12147957907)) (node (lf 62126769446953) (lf 8264952079822667284510) (lf 62126769446953) (lf 62126769446953)) (node (lf 123709085556881) (lf 6936669400828223897608) (lf 123709085556881) (lf 123709085556881)) (lf 8389566557)) (node (node (lf 981886983952621714) (lf 1135023667417153620) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4362543129) (lf 7379508373079091216430) (lf 4362543129) (lf 4362543129)) (node (lf 14698569883) (lf 7305604285601620901902) (lf 14698569883) (lf 14698569883)) (lf 3211553)) (node (node (lf 8191210140627843104910) (lf 1080958478233501740) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9298023808194401697964) (lf 806222408020246540) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15101321425) (lf 8117459201921619902512) (lf 15101321425) (lf 15101321425)) (lf 3473749)))) (node (node (node (node (lf 1597603) (lf 3490145) (lf 1597603) (lf 1597603)) (node (lf 123705863954589) (lf 1080969473349779520) (lf 123705863954589) (lf 123705863954589)) (node (lf 17114325179) (lf 1112510063635562508) (lf 17114325179) (lf 17114325179)) (lf 16376439010)) (node (node (lf 96216999387271) (lf 900827138058944536) (lf 96216999387271) (lf 96216999387271)) (node (lf 12550791331) (lf 756690507358601244) (lf 12550791331) (lf 12550791331)) (node (lf 1646729) (lf 936852084572684348) (lf 1646729) (lf 1646729)) (lf 2056371)) (node (node (lf 14429659287) (lf 125357413220398) (lf 14429659287) (lf 14429659287)) (node (lf 132504104607889) (lf 7084360464600666636328) (lf 132504104607889) (lf 132504104607889)) (node (lf 1745107) (lf 7674737322161552801800) (lf 1745107) (lf 1745107)) (lf 17114734817)) (node (node (lf 103914386186381) (lf 1135039060579942512) (lf 103914386186381) (lf 103914386186381)) (node (lf 138001394393243) (lf 8855337977568157040698) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103053717661) (lf 8191246159524894654478) (lf 139103053717661) (lf 139103053717661)) (lf 3506485))) (node (node (node (lf 13355786375) (lf 3482023) (lf 13355786375) (lf 13355786375)) (node (lf 8265006124671624773776) (lf 1144037460319125600) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115691421873) (lf 1112503466699915278) (lf 106115691421873) (lf 106115691421873)) (lf 16174882985)) (node (node (lf 114908697059465) (lf 125354794778635) (lf 114908697059465) (lf 114908697059465)) (node (lf 368653) (lf 783712105122873372) (lf 368653) (lf 368653)) (node (lf 14027432077) (lf 990906279244038224) (lf 14027432077) (lf 14027432077)) (lf 16443547829)) (node (node (lf 10268893321) (lf 1008913531397734458) (lf 10268893321) (lf 10268893321)) (node (lf 16443187381) (lf 8855337967672552390696) (lf 16443187381) (lf 16443187381)) (node (lf 15101255893) (lf 6936669403027247153164) (lf 15101255893) (lf 15101255893)) (lf 3178761)) (node (node (lf 52229017165851) (lf 963856091828633628) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723839311925) (lf 1135039062794535024) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825364451359) (lf 7674692296060883664922) (lf 69825364451359) (lf 69825364451359)) (lf 3506497))) (node (node (node (lf 92918464454789) (lf 3441021) (lf 92918464454789) (lf 92918464454789)) (node (lf 6912548903) (lf 8264898033328603856920) (lf 6912548903) (lf 6912548903)) (node (lf 1630403) (lf 999897533902471194) (lf 1630403) (lf 1630403)) (lf 7584145487)) (node (node (lf 7674638247921714299016) (lf 107212987891742) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11745419407) (lf 1144039660147687452) (lf 11745419407) (lf 11745419407)) (node (lf 14027448463) (lf 8117197971152999383048) (lf 14027448463) (lf 14027448463)) (lf 8389615707)) (node (node (lf 32437673631771) (lf 963880284506996808) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564839) (lf 9297969755648862617644) (lf 1564839) (lf 1564839)) (node (lf 6376104027) (lf 7305757406889440149516) (lf 6376104027) (lf 6376104027)) (lf 3375385)) (node (node (lf 122606352326799) (lf 1080950781652107294) (lf 122606352326799) (lf 122606352326799)) (node (lf 103916399599773) (lf 891811141637423112) (lf 103916399599773) (lf 103916399599773)) (node (lf 53332690051105) (lf 8191201133424225517600) (lf 53332690051105) (lf 53332690051105)) (lf 3195211))) (node (node (node (lf 1206988891270258698) (lf 107214867136570) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 3288670217) (lf 1080947481506611224) (lf 3288670217) (lf 3288670217)) (node (lf 8486466157489704943750) (lf 846775148047990832) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16174948529)) (node (node (lf 12147957893) (lf 878300894926897196) (lf 12147957893) (lf 12147957893)) (node (lf 11216124835161333661736) (lf 8265042151815214858270) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 132506252353681) (lf 8191047997842755108872) (lf 132506252353681) (lf 132506252353681)) (lf 16980599005)) (node (node (lf 51129505521691) (lf 117660831383638) (lf 51129505521691) (lf 51129505521691)) (node (lf 8120639513) (lf 8265042160611307880494) (lf 8120639513) (lf 8120639513)) (node (lf 53332555817045) (lf 6936696425724523053070) (lf 53332555817045) (lf 53332555817045)) (lf 3227941)) (node (node (lf 18144022470681) (lf 810743600102408238) (lf 18144022470681) (lf 18144022470681)) (node (lf 1564735) (lf 720652909616037900) (lf 1564735) (lf 1564735)) (node (lf 123710025113761) (lf 8191345257408394657840) (lf 123710025113761) (lf 123710025113761)) (lf 3490135))))) (node (node (node (node (node (lf 286731) (lf 3277149) (lf 286731) (lf 286731)) (node (lf 53330676293663) (lf 1008905282241953844) (lf 53330676293663) (lf 53330676293663)) (node (lf 4228341791) (lf 1112485874379390988) (lf 4228341791) (lf 4228341791)) (node (lf 15101305041) (lf 8191291220809935880252) (lf 15101305041) (lf 15101305041))) (node (node (lf 774704907479523460) (lf 123158389719136) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11342766217) (lf 1026907586928295964) (lf 11342766217) (lf 11342766217)) (node (lf 5436416009) (lf 936845484885434416) (lf 5436416009) (lf 5436416009)) (lf 1007699)) (node (node (lf 954862087519273106) (lf 1008913530458210348) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 97318524493969) (lf 6641602578033813061672) (lf 97318524493969) (lf 97318524493969)) (node (lf 8855446076609906933904) (lf 8117288043145546956808) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 139104664395965)) (node (node (lf 51129505521677) (lf 1080987068958376032) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953526425) (lf 1080959576134516782) (lf 12953526425) (lf 12953526425)) (node (lf 68725718605853) (lf 6936768483318561112078) (lf 68725718605853) (lf 68725718605853)) (lf 3424553))) (node (node (node (lf 1105927) (lf 3178861) (lf 1105927) (lf 1105927)) (node (lf 106113677893785) (lf 1080973871396290632) (lf 106113677893785) (lf 106113677893785)) (node (lf 1581121) (lf 1112473779885522958) (lf 1581121) (lf 1581121)) (lf 15503777959)) (node (node (lf 783713206245908614) (lf 1135014318682636312) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 128655344107682) (lf 6862963500321660567580) (lf 128655344107682) (lf 128655344107682)) (node (lf 1679555) (lf 999902483382517820) (lf 1679555) (lf 1679555)) (lf 2007157)) (node (node (lf 14429642887) (lf 900827139937992756) (lf 14429642887) (lf 14429642887)) (node (lf 434227) (lf 7084387486198430908456) (lf 434227) (lf 434227)) (node (lf 16443482325) (lf 8191345235418162102280) (lf 16443482325) (lf 16443482325)) (lf 16980385985)) (node (node (lf 14832378013) (lf 1080947483117223960) (lf 14832378013) (lf 14832378013)) (node (lf 35738222026805) (lf 1026930679088742464) (lf 35738222026805) (lf 35738222026805)) (node (lf 9298154428528259072156) (lf 6936696432321592819738) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3359035))) (node (node (node (lf 13356032135) (lf 3408249) (lf 13356032135) (lf 13356032135)) (node (lf 811043) (lf 6346382606463792283672) (lf 811043) (lf 811043)) (node (lf 12953575585) (lf 720660606197432346) (lf 12953575585) (lf 12953575585)) (lf 131956832010408)) (node (node (lf 97316510998665) (lf 878296495940796446) (lf 97316510998665) (lf 97316510998665)) (node (lf 103915728511117) (lf 1026926278626246684) (lf 103915728511117) (lf 103915728511117)) (node (lf 6376005711) (lf 1112511167710609488) (lf 6376005711) (lf 6376005711)) (lf 1040503)) (node (node (lf 10805780617) (lf 900827140743299136) (lf 10805780617) (lf 10805780617)) (node (lf 516135) (lf 1144006672785539112) (lf 516135) (lf 516135)) (node (lf 15101239497) (lf 6493974566855176880140) (lf 15101239497) (lf 15101239497)) (lf 3195149)) (node (node (lf 52228882915343) (lf 1134992877669023772) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723570810909) (lf 1112466082901360648) (lf 68723570810909) (lf 68723570810909)) (node (lf 123710025162911) (lf 8117504225823265783834) (lf 123710025162911) (lf 123710025162911)) (lf 3227973))) (node (node (node (lf 7379382255801213173892) (lf 3441023) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11342766215) (lf 7379481339386699038744) (lf 11342766215) (lf 11342766215)) (node (lf 2654292) (lf 891811143248035872) (lf 2654292) (lf 2654292)) (lf 1648386740367179854)) (node (node (lf 1812127763) (lf 878300894658461736) (lf 1812127763) (lf 1812127763)) (node (lf 62125695688749) (lf 7379454321087469649950) (lf 62125695688749) (lf 62125695688749)) (node (lf 53331750412361) (lf 6936615357632695353352) (lf 53331750412361) (lf 53331750412361)) (lf 16980599019)) (node (node (lf 87421711769747) (lf 1080973874818842696) (lf 87421711769747) (lf 87421711769747)) (node (lf 2023575) (lf 8855337969871575646252) (lf 2023575) (lf 2023575)) (node (lf 14967087323) (lf 8117459182130410602508) (lf 14967087323) (lf 14967087323)) (lf 3195163)) (node (node (lf 122606218076303) (lf 1008898685172187176) (lf 122606218076303) (lf 122606218076303)) (node (lf 139101174472885) (lf 1112503466297262088) (lf 139101174472885) (lf 139101174472885)) (node (lf 12986944728738600452128) (lf 8191291205416773091360) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3178833)))) (node (node (node (node (lf 1335429) (lf 3211615) (lf 1335429) (lf 1335429)) (node (lf 53330676293657) (lf 864793392700719162) (lf 53330676293657) (lf 53330676293657)) (node (lf 8523341855) (lf 1112497969007476748) (lf 8523341855) (lf 8523341855)) (node (lf 15101206689) (lf 8191345269503022563398) (lf 15101206689) (lf 15101206689))) (node (node (lf 918828892453707908) (lf 13087408248) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12416524425) (lf 6420223628153316507676) (lf 12416524425) (lf 12416524425)) (node (lf 114912455614601) (lf 990890336124108848) (lf 114912455614601) (lf 114912455614601)) (lf 2007267)) (node (node (lf 1237015) (lf 1135014320024813612) (lf 1237015) (lf 1237015)) (node (lf 106114751766697) (lf 1026915284315111464) (lf 106114751766697) (lf 106114751766697)) (node (lf 14430150867) (lf 7674638242969750470664) (lf 14430150867) (lf 14430150867)) (lf 17114816735)) (node (node (lf 10805813403) (lf 126459139612774) (lf 10805813403) (lf 10805813403)) (node (lf 11585104751533025091634) (lf 8855337974269622157364) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 68725718556701) (lf 8191147080333092323342) (lf 68725718556701) (lf 68725718556701)) (lf 3244337))) (node (node (node (lf 4764803079) (lf 3309933) (lf 4764803079) (lf 4764803079)) (node (lf 123708011454621) (lf 1135023663994601556) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738221944865) (lf 792711607729127438) (lf 35738221944865) (lf 35738221944865)) (lf 15504023753)) (node (node (lf 927837191354310790) (lf 878300893853155356) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 3288702989) (lf 8855211860285916020764) (lf 3288702989) (lf 3288702989)) (node (lf 1794255) (lf 936857582130823238) (lf 1794255) (lf 1794255)) (lf 8389566549)) (node (node (lf 31338296188937) (lf 1080971125033140276) (lf 31338296188937) (lf 31338296188937)) (node (lf 1532083) (lf 9371783751342576058408) (lf 1532083) (lf 1532083)) (node (lf 14967038163) (lf 6936615359831718608908) (lf 14967038163) (lf 14967038163)) (lf 139654889996480)) (node (node (lf 12684861581) (lf 774704907478728732) (lf 12684861581) (lf 12684861581)) (node (lf 33539064504365) (lf 1080973869785677896) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690034719) (lf 8191075029336124031002) (lf 53332690034719) (lf 53332690034719)) (lf 3277117))) (node (node (node (lf 1188972293469052934) (lf 3506553) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1315079681447624738) (lf 6641539518842936737816) (lf 1315079681447624738) (lf 1315079681447624738)) (node (lf 106115557105825) (lf 846775146571595802) (lf 106115557105825) (lf 106115557105825)) (lf 8389533741)) (node (node (lf 114910844559501) (lf 900827138461597726) (lf 114910844559501) (lf 114910844559501)) (node (lf 3154436111) (lf 1026937273742688284) (lf 3154436111) (lf 3154436111)) (node (lf 647239) (lf 5239505895649074839560) (lf 647239) (lf 647239)) (lf 2023655)) (node (node (lf 1253513) (lf 1008913531800387648) (lf 1253513) (lf 1253513)) (node (lf 1564857) (lf 7379481350381815316524) (lf 1564857) (lf 1564857)) (node (lf 123159665344712) (lf 8117288045344570212364) (lf 123159665344712) (lf 123159665344712)) (lf 3326221)) (node (node (lf 88521357615255) (lf 783713206245113886) (lf 88521357615255) (lf 88521357615255)) (node (lf 95509714816837451367415836) (lf 806229004821676040) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 8265145767599913156766) (lf 7305703374689027883040) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3162439))) (node (node (node (lf 7379454317793767399556) (lf 107212585435160) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11745419399) (lf 8855247886883911794712) (lf 11745419399) (lf 11745419399)) (node (lf 12027736546106405347334) (lf 990879885126164512) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 1974385)) (node (node (lf 10403111059) (lf 954870334661230632) (lf 10403111059) (lf 10403111059)) (node (lf 35737416605737) (lf 8264916051025648255006) (lf 35737416605737) (lf 35737416605737)) (node (lf 1513271052884099144) (lf 8190993954647226564616) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 2072701)) (node (node (lf 981871590655615122) (lf 1008922877850550356) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3825639449) (lf 1008900882584829996) (lf 3825639449) (lf 3825639449)) (node (lf 14967070931) (lf 8191345237617185357836) (lf 14967070931) (lf 14967070931)) (lf 3359007)) (node (node (lf 7010483411371519295630) (lf 963864887921655852) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139100905971869) (lf 999873890375589896) (lf 139100905971869) (lf 139100905971869)) (node (lf 123710025212113) (lf 8117414165925346115632) (lf 123710025212113) (lf 123710025212113)) (lf 3342673)))) (node (node (node (node (lf 1597575) (lf 3342687) (lf 1597575) (lf 1597575)) (node (lf 10625756967207516209176) (lf 1135009370343440442) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 17114341567) (lf 1112503466565697548) (lf 17114341567) (lf 17114341567)) (lf 15504023779)) (node (node (lf 9961593105863866925062) (lf 878288798956634136) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12550774947) (lf 8264898035527627112476) (lf 12550774947) (lf 12550774947)) (node (lf 1712329) (lf 1112497972228702268) (lf 1712329) (lf 1712329)) (lf 2023651)) (node (node (lf 2080563207) (lf 900827139535339566) (lf 2080563207) (lf 2080563207)) (node (lf 132503030833297) (lf 8264925063722461151272) (lf 132503030833297) (lf 132503030833297)) (node (lf 7852499029) (lf 7674692286165279014920) (lf 7852499029) (lf 7852499029)) (lf 17114833137)) (node (node (lf 10537361549) (lf 139653279146110) (lf 10537361549) (lf 10537361549)) (node (lf 105016045559963) (lf 1135032462503542836) (lf 105016045559963) (lf 105016045559963)) (node (lf 12839492374438441811996) (lf 8191201123528620867598) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3375413))) (node (node (node (lf 9597689991) (lf 3285391) (lf 9597689991) (lf 9597689991)) (node (lf 7084274890716363292816) (lf 1080987065535823968) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 11806208975238779502624) (lf 1112497969141694478) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 16175112393)) (node (node (lf 114908697059469) (lf 954870333855924252) (lf 114908697059469) (lf 114908697059469)) (node (lf 3288702989) (lf 7379481341585722294300) (lf 3288702989) (lf 3288702989)) (node (lf 1925339) (lf 1112510067527876678) (lf 1925339) (lf 1925339)) (lf 16980549845)) (node (node (lf 10330428900450345598984) (lf 878307492936286266) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4094107701) (lf 9298023796645367906344) (lf 4094107701) (lf 4094107701)) (node (lf 14430036119) (lf 8190993956846249820172) (lf 14430036119) (lf 14430036119)) (lf 3514795)) (node (node (lf 8117414157133615939724) (lf 864776900026302492) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570860061) (lf 1135032465456332896) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825498701855) (lf 8117360110635189665818) (lf 69825498701855) (lf 69825498701855)) (lf 3375425))) (node (node (node (lf 92918464454791) (lf 3375485) (lf 92918464454791) (lf 92918464454791)) (node (lf 160532187676712) (lf 8855148807692109463576) (lf 160532187676712) (lf 160532187676712)) (node (lf 12953526433) (lf 936833392875012122) (lf 12953526433) (lf 12953526433)) (lf 24428642348)) (node (node (lf 114910844690577) (lf 125357413089310) (lf 114910844690577) (lf 114910844690577)) (node (lf 11879702671) (lf 8855446047466539712540) (lf 11879702671) (lf 11879702671)) (node (lf 647183) (lf 6936606350433440595976) (lf 647183) (lf 647183)) (lf 206716307161144)) (node (node (lf 12416458905) (lf 1135014321366990912) (lf 12416458905) (lf 12416458905)) (node (lf 1564851) (lf 6862999537914772619308) (lf 1564851) (lf 1564851)) (node (lf 123159665246360) (lf 7674638245168773726220) (lf 123159665246360) (lf 123159665246360)) (lf 3260687)) (node (node (lf 88521357582479) (lf 963857191340261406) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115557187741) (lf 846775145363636232) (lf 106115557187741) (lf 106115557187741)) (node (lf 9371950412022486253726) (lf 7305757417884556427296) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3408201))) (node (node (node (lf 1155085) (lf 107213927612460) (lf 1155085) (lf 1155085)) (node (lf 1384489) (lf 8855337958876459368472) (lf 1384489) (lf 1384489)) (node (lf 7896134315035445444742) (lf 999897534305124384) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7583965233)) (node (node (lf 10537345157) (lf 107213658980392) (lf 10537345157) (lf 10537345157)) (node (lf 11216124826914795126824) (lf 1026919681690599454) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 132505178579089) (lf 7305604282303086018568) (lf 132505178579089) (lf 132505178579089)) (lf 8389566525)) (node (node (lf 1286173) (lf 1144030866671910996) (lf 1286173) (lf 1286173)) (node (lf 8120705081) (lf 8264952088618760306734) (lf 8120705081) (lf 8120705081)) (node (lf 16846119067) (lf 7674539167076483022862) (lf 16846119067) (lf 16846119067)) (lf 3277089)) (node (node (lf 8191210140627843072142) (lf 94567664648236) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9298023808194401697948) (lf 1112467182681440268) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1843423) (lf 8191246178216592326704) (lf 1843423) (lf 1843423)) (lf 3490133)))) (node (node (node (node (lf 873787397950718084) (lf 3514795) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88521357598865) (lf 105562780926016) (lf 88521357598865) (lf 88521357598865)) (node (lf 12819226783) (lf 999876089398845452) (lf 12819226783) (lf 12819226783)) (lf 1892455)) (node (node (lf 96217938927759) (lf 1008913529116033048) (lf 96217938927759) (lf 96217938927759)) (node (lf 15772115119) (lf 9297915703657241051164) (lf 15772115119) (lf 15772115119)) (node (lf 745551) (lf 1112503469786923068) (lf 745551) (lf 745551)) (lf 1859795)) (node (node (lf 10671546515) (lf 107214061633582) (lf 10671546515) (lf 10671546515)) (node (lf 8855301943827497320616) (lf 8264952085320225423400) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14832804051) (lf 8117459179931387346952) (lf 14832804051) (lf 14832804051)) (lf 17114734785)) (node (node (lf 121506572230797) (lf 138551552344184) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325083) (lf 9298059835337991585850) (lf 12819325083) (lf 12819325083)) (node (lf 9298167940976811344076) (lf 8117504219226196017166) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3522869))) (node (node (node (lf 10134610055) (lf 3359091) (lf 10134610055) (lf 10134610055)) (node (lf 8265006124671624741008) (lf 131956697333872) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115691421857) (lf 990890333842407438) (lf 106115691421857) (lf 106115691421857)) (lf 131956832239816)) (node (node (lf 97317584773263) (lf 125357413072924) (lf 97317584773263) (lf 97317584773263)) (node (lf 4094009357) (lf 8264952078723155656732) (lf 4094009357) (lf 4094009357)) (node (lf 14832738445) (lf 1112510068198965328) (lf 14832738445) (lf 14832738445)) (lf 16443416757)) (node (node (lf 1253527) (lf 125357413318714) (lf 1253527) (lf 1253527)) (node (lf 16443220149) (lf 8855446054063609479208) (lf 16443220149) (lf 16443220149)) (node (lf 14430150857) (lf 7305604284502109274124) (lf 14430150857) (lf 14430150857)) (lf 3211529)) (node (node (lf 18144022421519) (lf 1008892088102420508) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723839311917) (lf 98415821119502) (lf 68723839311917) (lf 68723839311917)) (node (lf 69825364418591) (lf 8117414153830718210074) (lf 69825364418591) (lf 69825364418591)) (lf 3522881))) (node (node (node (lf 92919001391241) (lf 3539325) (lf 92919001391241) (lf 92919001391241)) (node (lf 3154436131) (lf 6420241640352802766872) (lf 3154436131) (lf 3154436131)) (node (lf 1728707) (lf 806241101060374560) (lf 1728707) (lf 1728707)) (lf 7584145455)) (node (node (lf 7674638256168252850316) (lf 1135014319085289502) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819226767) (lf 1080949680529866780) (lf 12819226767) (lf 12819226767)) (node (lf 14966972615) (lf 8190984947447971807240) (lf 14966972615) (lf 14966972615)) (lf 8389615675)) (node (node (lf 50029859676187) (lf 1008916280780783688) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564823) (lf 8264979109117012951084) (lf 1564823) (lf 1564823)) (node (lf 6241869907) (lf 7674692288364302270476) (lf 6241869907) (lf 6241869907)) (lf 3424537)) (node (node (lf 122608365609119) (lf 1134993977180651550) (lf 122608365609119) (lf 122608365609119)) (node (lf 139100906021037) (lf 1112497968739041288) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332689952801) (lf 7674737335355692335136) (lf 53332689952801) (lf 53332689952801)) (lf 3244363))) (node (node (node (lf 1206988891270258698) (lf 107215269789760) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 3825541129) (lf 6198817663272125448220) (lf 3825541129) (lf 3825541129)) (node (lf 1646665) (lf 846773494955343920) (lf 1646665) (lf 1646665)) (lf 16174948529)) (node (node (lf 14295670937) (lf 878304193461829676) (lf 14295670937) (lf 14295670937)) (node (lf 97318524526761) (lf 8855337962174994251806) (lf 97318524526761) (lf 97318524526761)) (node (lf 8855446076609906966728) (lf 6493974564656153624584) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 16980598973)) (node (node (lf 33537051025421) (lf 1135024766928781398) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953526453) (lf 8855337970971087274030) (lf 12953526453) (lf 12953526453)) (node (lf 68725987057755) (lf 7305631307199385174030) (lf 68725987057755) (lf 68725987057755)) (lf 3260709)) (node (node (lf 35736342749213) (lf 864786795630952494) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362592315) (lf 806232303625043980) (lf 4362592315) (lf 4362592315)) (node (lf 15101321377) (lf 7674737350748855124028) (lf 15101321377) (lf 15101321377)) (lf 3539287))))))
set_option maxRecDepth 524288 in
private def p35028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20a47aa88551b861dd410a85d90bba382c25f819f0ada3cd27accf19085e132479e8f029e9721544148f1c9e7b0ad479e4f1989923c64781cf451e063cee2698e029e070ad478181771e9210bc79d81850312359c32a80eb0ada20a4416817310aa20dc1c6878d0f5e0f2c17e833503ea008c13e8cd89e933bdc6a54f0589423c146b24f1d89a63c727a2c4c91e8a3d240bb8f4b1eae37fa7a5cf4902ee3d142648f4b03ce3d4c7abc0b7097a39aa7a9cddf02f6370a7a8cdc31e4a382a7a4cf511e8a13246ff84bd016e130c7a44f519e8a132426182b51e9606e40f38f53085e3d5c6e18655016e12f441488550eea3d4410a4f5789920ad432a8f55885e130c250849f104e20a4416885310aa20dc3b287750f1a1ebc403816104220be417e83d101ca04ac165833504fa3d54055800b006e39940848d1f0a2616527aac0b1016e34727a9c4c91e8a3c66261849f1bbe3c6405b84bd105a20dc4038e651bc2164c7a8c5d91dc13d2e7a282b51e9610bc2648f3d9e9a3cf27a7c57302e93cf62618f291a3a02dc32a80ad1e7a20a27a6c655105221543c6827d05f93d2e7a284c90986377c05b84bd1e9319e42fd85049e8b3d140bb8f471bae35740bc81871b7638040f38f249e8f3d1c0f38f3b1b5205fc6a54f4782ee3d1c6a58f211e753d1e0bb8185031605fc6f08f251b513d162508f031aba0adc7824f0389920ad4781842f1e8a359432a882910aa1e3417c82fd059609f47a18cd89e8b0ad42508f049e8700dc05e85089e07128478c8f031a951d3e3da874e9e83159c25f8f3f836217c479a4777906e1dda79ec85505961e3417c4f3b830a05ec69f4f3985920a9279bc85510093cd629185a09e67068c11e4f3181663c6c797c00b01513cb605680af006e038a795c8290ca93ca601b80b101513c9e0c485929e4b03ac73d4f23806e02e40544f2181d63c7e2b9816e9e3b3c5c7014f1b897e02cc0d580889e33375c78bc2b50ca93c5625484a51e271b4436685cc9e2312ac16e824905453c3e25384a5092639a2786c39902e11dc608283e50211073629181b30b4504560b18165022a1dc40e64f0b8dfe1c0c3524f0982ae155a77bcef700f53c1e37c82bf03163c1632a8f039c5e01f2780c6551dff17544044efd888e115c1b44efb894e3be61998331003d3bde71786549deb09f41274ef382961562778c6ef0ca93bbe22a87329ddb20543c94eeb83ba173a774cee7050e0da2773c28f029a01aa772c1d703b60da22eac815105d17462ea84af0ba13b8e3a888530e793b8633c85049dbf052c1204edd86a60d3c0fc4edb8be616923f2c7e509453b663e287e89d471d3c3da87ee8e83210c3a048619d46218276bc7531dab21544144ed39d1a0ce2768c4871a210e46194815d07213b3e19483909d9b0d4c1a781ee9d97017c06c4ec98f6e3b1e43188609d8b158c0e381609d873ae403d4ec18ea61f1642a87c49d7f38c43a24ebd80f23aee2318eb98e9e1ed43e647bf8f7e1f0442f4eb7829e019a3cdc84b0f351e9e43187a69d6b06046784e959d2a0ce2759c49709fd3ac60aa80669d5f14cc2e74ead82aa08ea755c51b0d493aa60a581029d4f053c0844e6381fe16823fcc6c50d5603dc36a8ea30ff11dc61a58e630ee11e7e12d8ea08e731ce43cf4339864e0ce23f9c85b0fe53a966a584811a993a8e43188449d430dec74cc6c51d313a5e74b82808f1320f43c44e9f8f76212642588489d3b04dc74dc737109d3a6614086d51d2f1e2441e884c9d2b1e644234e93884607ba0fac523021507c60f8835f03e93a4642a87749d1f1ce43df483f8c0216823afc84b0ebd1d763ae81328e771cec41f86889d1b1ee43ccc85b0f311e8639d87a106951e1e4258786904b218c4124e3982660d2c71c875c9d171274744c15500d51d862408bdc8e6f1cdc3b04e87865e1b3437586a486830cb41a04e85829e01aa741c6df071f0ca41c74e8190c61fe273fccdb0902336273ec6050296069c1204e7b8ada05ba73cca95163a0ec45934e778d6e1c2273ac401087239ce1a58e390f6d39c60ea8e6f81d605ba736c1a31cd70094044445588aa11141b44e698a6611da733c82b0f8f210c3e34e65897e00940d880889cc7212c3d1447988ba11e2730c4b70b99397e17b874710aa1e322e3c0a9015601a40338125083e08761c48e2682cf12f426c845d008602dc23b801f0a02022428480a9023e059c20f85c7043a07ca72ec07b1cb71d2439ac7350f8e119272cc74b1caf20dc4034e55828e040a729c46504aa1f2c3c0c8150f0139461cb81d302d9393e16680969c9b13742814e2b9c5601ea725c6f90cad01ee038807a9c8b033c7224e4984fa391e241802f00a5025e03980969c8b0b0c7164e4385ae02aa720c015001e38fe14680689c7b160c32b47cf90a61f3a71dc6730ca538e643187a09c6f00d404b4e358e8a38ce4298750828305041b44e3190a61d92717c82f102a1d32716c4bd011538ae12887490efb210c3be450989ba02aa283c507094a1422714c5890d5e1bea40ec81f103903de285852a81e703cc07b801e9c4f1b3c13483689c4b107437583a29c47100c10384389c431b3470fc2710c5538761b883771719386e29d811d0ab138661888e1781020b2270ac28b050a0da2709c36d074e10ca5c3c2f305ca2e1a369c6c50da5) (ReplayFast.packedGroup 6 0x3f0e6f68fb91f86357a7e3c4a5095e16827e2c2d906d120e640a88389dd7138c2b385f31dd53f0e6f68fbf1a2e3f062418e5c9f6f032c25f8fb69f7f034424e806e9cbb0af472e4fbd8dd20a9a7ddc0730e7e1d4c0288095025606e411c4fb580723ed27dcc0cb097e06ac7dbc2c301193ebe0628fae9f6b00ec1b44fb3893a345a7d8c4651cce194a7d7c4bf03563eb601080889f57144c7d447438f6a1d0a7d4c52902561542242c48509dd01be0aa828d00db01b4005806e9f4f1be42c94fa5892e155a7d1c4270e613e862678dfe9f3f1ad43844f9d8702040a7cdc1e106d13e6637c8e108ad315a43524f1d899e3c727cbc77304293e5624e80669f273bfc32b4f91851e0da27c7c369051e053403247a586961f043d24f8d825615623b3c8550ecd3d561c2845a8c97192c7aa4f8b86d2010416e80ae9d23085c402ce91100908762ac8649043a18fa7c4c6490c8e185c3154f7b8ce601f26dfc57303ce3dea69ecdbf1a9234f40be8d609b7f3e240bc81871b7d3e266ed81811b4d3e1e39f8f8590aa1d1a7c1c60709fd328e6508ca306d13e062fa84fe9eff144c2ac4e25865e38927bec2230e61201e40388370f913dee0b78f79802602a27bbc6f90ca93dd60608f718c263d1a7b7c2df06d13dae01b802300c9325e20a8c9703ed0e8e197841b07453d967b2818502f606246a14f659eca062c0c18d389ecb353c0bf8dac9ebb02dc7324f3b83ce39ba770c6ef079932be19783a2992f0d4c22d4841866a04223cac42f05f11e4e32686a480fb133c03e468983463d92250c7b50f290f2e420868884f700940cb80eb021504567b586a480fb0f2c08a879300fa3d743778f3b0182184c64a8c97098607740548041007e19e413d407d8f2604546578e0100fa35747ae860d1dc101f615b8dd7030e128403e4caf822a0f2c37787931e7612ec2f785670b4a06c46ae82b71aba17bc25d8567098632bc7b84f219e6e1fa2417c1e71e4120a641488550fd11e4e08a84c91bfd04561e58f6f022a135c4174115822a183408a87931dc312f42618ee09ee7125c2ac479387963dbc3c986f909a6383a7a3c4970a0d1e4e08a867907963dbc37c8cb7196a045437784c30f26077406080a9008200fc13d479387963dbc3c982b509423d1c03e4f71894216942cf81770a263aec03f4f6f822a180408a84bb09863ace33c8eb29edb212440d4ee1816e3b823fdc84b0ff53dae230864b09713d9e3268f669ed300dc05e80a89ecf192c3524caf88fe32ae33c84fe822b0f2c3778115099232ac6578f1c9ea300dc05880aa9db7159c76d4f49806e008405880688ef31ed43bc4caf8ace12fc2f881b10b4904561e58115099232ae37c8e0a905f1be46cd47938df2359a3b2c42f042904561e5882f022a1bbc30581a70a4616a208ac1151e3909ee77e8732822b20bc15a83cb0992359413d8f49195a17cc78a85ab098602440ee8f23015202b468e8041007e0b2c03d8efd0e9a1d1411e881510a605dc3c98765022909ee03d874d0e8a205442987930eca3d242f985ab0952130c04881dd0172174c68e827b05f20f0408a427b995a12ac25482cb015e004c00a82a91c4a06540b74115995e32ac0fd857b0942127c17c82f7085a0eb4214827b022a370c0ca8f509ecb052c11c4f6386fe116a7b0c5230b3d20be26b8f1d056a12844178f471afe06146984f1d89923c72417c4c91aca01f603e87af8e9a2054417865287971ebc1e58f5d89ae36421e5c2b507953cf625d86090a010f2e1e58f3d1eba3d7e25e80cd1cd93d763d784c91e913d6609581049eaf15cc0b84f5584960aa27a5c68f0d321c2279ec7af09ae3cf27a2c49b0a0d3cf677b8d3087970ad47a58f45031205ec21781771e7a1ebc26b83ca9ea7118435243cb9aea0f2c6cd4f4b856a3cf43d784c91ea63d1421784d70986127c6cc8f4b097a19544168837100e126c73285011b3617642c94f539e7a1ebc2648f45085e3d2406484d71e953d3604081029e973d346744f2b90aa3caa7a4c4d71b313d163d784d71afd3cf63d782b51e8a3d240c28f3c9e8b0ad43d784a10caa20bc40a874d00fa3cf626b8d309e33064478c80889e6b2cb41d38b229e670e1c22d4f05866a095a781cefd047d1ebe78287af1e0602cc2648f351bfd3c163d78f03016613242618f051e663cd625e8e6c9e6702cc79981d11b86060c7328e0a9e6705dc0598f310152382c009800b030602246e18f19895205ba782c7af1e0602cc2648f0503ba3c6478ec4d31c193c162648f030f5e02cc7828f19897a184c2618ee09e0b130c79882b50166127c79e8e0b0caa109c4168837100e164c2ec8f329e073c0c6ae82b71ded3c0e3d784c9056a3c0c0bb8f05056a130c0ee8f2b10aa1e3478c80c10bfa02b411e82cb084e0be278ccef71ac93c0e78182b51e0b134c77b8d689e071ebc26482b51e0a030426181dd0bfa3cac056885505961e3417c8427029608fa3d7cf451e763c0c7a284c9056a3c640bb8f1d085e3d5c0c481771ea6382c1e5c655004a03ac2b6882d02e620dc1c687af07960cd40fa4f1d89a6378a78cc4c91e060ad47a28f19085e3d640dc8f351e3a3d2c7aa4f5b801a05ca7aac4bd016e1e3417c82cb0a12002c04484d3032e371278ecf0309923d1478c8f5903720ad47aa8f1c9e6b10bc15a8e0d0caa)) (q (ReplayFast.packedGroup 6 0x405c8128d170042021c1558fed0f9640ac3c08005004e00d41288dff04ee1254034502b8f8206e4814c7c3204f38cc04a502580e640867e7827ea03315842ae8dbd03aa381a739c7c1037203446af8e051f5e06ac68b80291cca032c10f80951bda1d4c158827d0ef61f1412b8467066a144c739501584ee0bda806c6bb0c393fb623384650a2611fc0a381051fd7004c0334fd9866a09ea798c03d003d3cbe29984749ce7009408649b19fb211923e0c7c10ce637b422c89b11b2603446af80b31ce51f064d88d9301a2357c05988591bfe1f040bb901905563ec42418d1700423ca473ac4a5011122f624184628f8326c46c980d11abe02cc42c8dff1e5e405c3e088c11f6222f423f84830c72345c0aa806c8f8339d470289b11b2603446af80b31e5e405c7f585610aba36f43e08e069e5f03446af89b11b2602cc1559017011a021c2528f2e9ceb03446af89b11b263ebc8068f311a2e0ac433984e11bfe120c7d849b1936203446af86731bda032c22c8e73a02e184411e49b1a02a01cc0688d5f1cea37b48108e73136205dc7f687532012345c010808909521d442b08feb8f463faa811cfb500c939ce0688d5f018a345c80487531daa194a4d8d017204239d46f6901501a2357c0fd8e731b7a26c468b802101d63c624d8c2cd00e640243a989b1135e1f7414a855b02e139ce6f682cd00e6326464e85610fba1d4c3c68e72a04339d480fc2b11bd9406e16180869ceb40540688d5f0196406c03990170ca639d4413501d8346021a80cc1772031406e0688d5f0556405c80cc025010d405e06881a31abd40560688d5f1c0a3ebc68b900d2012404e3a990119daa403e1588e3aa01b03446af81ab1bda032c3058feea01300a472740d181a24024805c4d309ae381c0ee8d92a0133f9c068867309ae37b44298d92a00f1d147ed50058c22155a801c18f1cdd034615e807b01a20af4800c74d0baa195a068cfe70ce60344702874f1bda116433780710fca1bbc2ae8e070bfe1cca7ffc52908e13ff625782d701593fee2ae87e49ff3138402182cb015d3fde2b081629feb090c1284ff3831e39a27f8c00f054539ce04c809705ee0be4019803108060dcc73984349fdf116411e4fed9daa1f742c386549fd7209c3294fe9907219a27f3cfdb1fcb1d342ea8fe3857a194a7f0c24904e93f362b087a29f43381c787c55d0f4539d63d1855b0ac21d467378dbc81a31d4473a80d08ea31d4478786731bd93c3e06888531dd3135c6c94e759dd2364c0ee8e749dd3135c0684e7589a6381a0afce15064503463028fdb02be1d440d3866f1936327c3398ded08b203446c980bf03b6075c70a82d7064503463a28e330372326c64f8e7501a20a3412083230236054c20f82d306d139d668b827f805202520afc15f1fb5071615b807a829304ec0a4836882bf18143a88673034e37b43a28e330e921d043a7857b00e207ec64c8c9d08b208f411d80bf01a204ac6c98d170052025404b804f059e09fc7e6840b038e071473a87a51042179c562815f0fc93b9e01480968f5f12c415147518ea201ec3a887ae8f7f1efc37d4ec59c0e158c3f24ebd89c2010c0574eb3859a0262734c0eb0209386e7c2807a9c270b3471b4dbf838e2054431c0030129216e166866a8513124423c428385060a241b4485989c2010c054485580521d1471980969097137c4254853898602fc05480431f41212e2b38eae8ea30adc6f687510986133c26984d71bfe381c6c981dd00860b5c057484380463ba22e3c0370b8d20f60388ebc90671b4470d4485898a1212411c60d1d65207e0118ee6902b01d476246cb89be39a2311c6c90c450e4e19483928a571b2c29540f78d9603da36bc6c50dad1b5636286d48a5b1b2c296470d8d8e1c320b2c07502c9058e03a816282c301d40b0409980e6026204dc073013502560398094901b0ffc709407980e201e203fc07100fd1f062718dbe8f6b00f478747ad8f821eb23b1c7c10ec50d2e425834a8f671ed43d947838f6a1e0a3b5c7b50ed51d6e3da875a8ef721543bd47fd903e1ff23fbc81f0fed1db640f876c8fb320f43ec43cb90b60f2a400c85b10b11ea642d87a88acb218c2b2476f90c61dba3d8c8150f611f4e42187d28f47214c3d147e390a620ca3f0c8531019185641186148acb20042b244a38fc2128a3efc7df09451f6e3f184a28f471f6c251434b8f460d2a71bc4d100e638da23ec45d08f911d622e84748e2b1b3438a451188be144270fc6cf1c3d18ae367862a88f7117423d447788ba11da29dc6d10a753da626e8f688ea337b43a88fb91abd3f0e28985a08ea33f0c6ff8ded0ea23f7e05f8837808613847214811906e20423a8cfc31bfe37b40378750852f006414b81729f97124c03347519bda3f0c6ff8d931f9605dc0388d1700521d440758e7b037202547eec7530e8f21543a38fdb857a01ea7ecc7c50e7d3f5e31286a49fab19ec39847519b263f0c6ff87511b7915a62b585688ea3345c01480710c0a052c29182bd1cba01ec23f87450aa2214c29987511c0e071c04a4fd3838e158c7e8c0951f9f1d4c3eec8550fba128a7e5c1a700de01c468b802900f21d144298751012a06e47e58fcd9e4a36f27e5c0711a2e00a403c874510a61d4404a81b9038e3f2a037c0d1092601ba7e5ce070ace17cc7e4c4df1d5d) (q (ReplayFast.packedGroup 6 0x93c8304ec59abe429c03c87451c621d343c08d5f1bda0abc19e802304be364c01b80d11bb2053c291849d103e093c85a81090012090c1a08f9b003e1ae470384a7096639062f6859e849f097c6c9833d006e127440f8023029e01ac0688dd91936327c07280e91f363dbc8588e0703da3cb2053c25f1b26138c70384ad067a008c6af803701a2376464d8c9f1d8a381472080eb003e090c12480a71bda0abc03c874d0e961e0472b814f02a6144c1274e419abe097c6c98ec51c0a12c419e8023006e03440db814f093a019c40f8e410146418403f8ebf20ed3b1619e80231d8a42e66de80eb216f066c83e50b58046053c291824f893a01ac0848277066a093a762cd5f057a3b143a7807e814f00dc05d82d7014e07840f2828306d242ce0a68f6aa14f097c6c9833d006e429a852c25f1b260cf401b8c9b193e07840f290a5216204ac03550b1850e3e4284ac1592129390619e825f1b26357c15582af1bda0b5c05d8e41054542be26987a29f8b02a47e280aa9edf0b747b750ad83d607b41b44fc5883e3f12762c25f1b26357c03884c309c63b12855c5f71555054e2ee8152a15306e42eb50a78176390a64ec19b0f4b03ac0b9433d9abe345c0688dd904be364c841833d030e01e43a287e10f4a120c6ff845d09c2010c36584771c0e14a42ee855d214e06e464e50a784be364c02184e101a2216405782d701c542960688dd90372079c10985dd1c0d428e07280090216428619a82549e0b04ac0268f04993b134c2e0433da106345c12f8d931abe03446ec8c9b193e381464e8dff09c2010c23b84790a6e14c4850817702f236f42b6852301d639bc0f286250c4e0da40a88107067a416435250a19a2e420c64e8dff04be364c02184e108ee14dc23c8e051abe01e43a686270baa326c64f82bd0ca6195c33786730dde37b43018eeea1231c2c39850458c0615627cdc1bd0ac6058264ec4830f493266301859e944718ac320483d807e01041b447ff83ca3e6a3d2ce5d1abd14b629984df0ae6288a12fcd5f01a237648228e05030e01e46af80d11bb24114702818704be37fc248845d193232743a2874b1c661f843bb8e57107a00f43658e0709aa070c2ee855d211e17042e18099042608542c88033006210341ba850b0f4a1ffc296483d8e8a20f471980d11bb2097c6ff8d170052423c70384df0ae614cc26b80950372288e2fb85ce907b38c47198d5f01a237648228e05030e36f42b081bb02c2000c84847c1829a3ed23c2c24906d1097e3e0803509a2357c0688dd9208a38140c3908b00f236f43a287491c661f1c71b8095211e06e40df81c11c0e15cc41e80eb02ea097c1b5c51308cd097e0a7802301d6012c6af90451c0a03446ec818700f21d343c080911936326464e8c9f02120cd415e825504ae097c13b806b00da0e7c06f8fb505c60dac3d08785050120f60688dd91abe41147028035030e01e43a28e33211e134404a81c1037e38dc3a487410f9e1f040488c99193a345c06d84831446144c41e509f82a204fc1b44a2388da11bc028909f14451f066af80d11bb24114702818708fe00d426880d11bb2326464e883d00f21d143a4849d1c661f3c3a08d170f820254847846d08de01440df81c1213f03dc130812f213b1e943ff507b83720252822cd5f20f637fc82280291a2e03446ec909d02ee05e48468dbca13b357c841907b1bfe03446ec845d208a009c3658e07038613540148d1700f21d147198099059a37b484dc28d1d0b008c7425099833639a284bc0eb20f9425609e8368a08b41147ed5093808e0da2822c0d11bb21d14719908f1c0e137c82285ed0a66173c0dc909189ae0252847c4d503860252846c0eb004641f6291814f020914462978510a0f7357c7ee907b006a134483e508b806a13440dd817921130254843ce3500f141ee6af803509a203446ec817720f5421628f8510a10741fc6af507b80f21d14719907b0129420601480509cb7396c03c507f88fe397283ec0d11bb2411404a81b903761d4283dc1bb033636f283cc62708f541de00c80e501d60aa46de838d0ac206040b2507589be41ce70382cd20d941c68318e36a0df0b4c151506d89aa071c04c506b82061afc08250698dd20e8a833c1dd09c63c8a832c523020d418e70d8752a0c3040c08286bf0681417e0dc8e7aa0bb144c782cf05020d416e3ee880ea0b315dc1d08172a0af385432350558e8a414e7199008a08b159c2b68e071b7a043626a9044820f04340068106a0a3055c120504f8aea1a92826c1810ac2412e03c90498f461d12823c1d120053ff60e88ffd20053e1e1578e491f0e01ea822c1c70129410e28985290aa1410640a8dbca07f1844399503d8e661cc481dc6e50e2940e620e86eb0e2940de054803f06d140d612582a6a013135c80450338ac205920a9c55d0b2105060a98140a0631d3c03c502f8a6e04a2774c48308c9214e20c8cae8f83345c42a807881a303446af87c110a602cc774500b88fe3cba429c7c110a6135c3e04e73804a042a429cd9320161f0442988591ef637b23e0ce731b261f040ee8e0703a236f42b180750fbe1f1c233902d88ca144c815c47f204b052c80cc6110ab13fb60598e649ce71f040dc80d11abe3fb40628d1704fe1d4c0398e7320321f7280bc11f0246007a7f6c7c11ce640640dc80d11abe) (ReplayFast.packedGroup 6 0xbfc08d8f6a810b020c7c784e10086117405180a7004a03446ec8f05095212fc79d8e05010a11fc23b86cb1c0e17743a890d300ea22e46de853d0a8639a23a8c0a301a237640dc81bd0ea12aa60a88104810b029c7c78f0501460214053802501063e3c2708fcb203d021624889b9010a2aa2782c0830146029c0128089011e02d41558ded21ba09f471d882b0e821df43e3825108ce00142898f05009d437e7f487daa1bb029c04180a3004a022405a8ded011e0aac13e90db88ca43663e587cd0f021d0c128800500a53e3e6ff8f8f21af3cfc6f64f3b814e12fc70284a90146020c2b0855d1b7a3cec7034f8f8146020c0538025016a406a051c0d11bb2029c04180a309c206c470281971b7a15840218f8f1c0e06f42ee807521a7124423b852909a6434682d85c09f2b053c7ca47b58dd232ba051c083014e00943da8d17006e02c4051847f1d6d028e05380a3058637b4155909788ca1f2c820c5d51c75028e0538083036238147c78e071bfe13340cb8dbd0ac201d401280a31f9637b4724c2b121051ed605381b11c0a3e3c7038dff099a065c6de856100ea1ed405182c31bda1e8c39e8e488147129405380250116029c0d88e051f1e381c26681971b7a03446ec81bd0ac201d404184b101460a941c687e50ed6058a7c7d0412182029c0d88e05193e326c04190412192138c79481eb1f4237b40cb8dbd0ac201d47bd8f8f0556420e0918e3a9f1f327c64d80832082029c86484e31e5207ac7a880b1006e009404584a71f1e00dc135826501e63daa820c083217241027e5c0b505863f2a820cd170106138c3da4f5983d602a23dacdff0906029c7ac82c30f6a37b27acc083014e00947ac8ded016a3f2e16b808b015612ac7cbc01505453d666ff8f3f89061ed64d88e488ae315c484141238baa1f6a041c0a7004a03446ec8d931e7e12fc702812301061d4c3b38f371eb21ed470381530a26053c08280e501d641023dacf5901061d4c3e281230f6a36f4075814f014e00941b581048f6b020c3a981231b26029c79f84bf1c0a01cc2b087b49eb3020c3a981231b26029c79f84bf1c0a01cc0cb8dbd0ac23d6470384d50fb93d6603987b58f6a37fc26887dc8107029c79f84a9004a03440418dbd032e03ac737817308363d648394815806a425a041c1231b263f440538f3f097e38140688dd902b6020c7ac8e0703e21774847906d1f96000c0638085102a37b45408e3105ca3e5a84bc4d10129020e6c980a71e7e048c0418f591f9703446ec8e07014e00948478027006a37fc0a78fca9eb3425c79f81231b263f4404a84d11eb1425e79f81231b2600d47acc7b51bfd048e0538f3f095212946c9802501a2345c01490970ea61d543e2874121a236f40cb80eb1cde05cc20d8f5908fe120c6ff90d303ee048c86ac53708ed434e25480eb014e065c0b98e6f0836078c8694f5988c63d6402850d39936327c29990b70922011c1b481510bee155a868d0970ea6364c0538f3f097e38142b0807309ae1f7284bcd931a2e3f4483ec4d704fd3f460688dd9037641f46de4f3f9b26357c79f8fd11c093d662898f589fa33f446de84d7212e1d4c0538025032e023c3e28ed5055601cc3ee90cf8cae160c2335097a0fa029c01281970112031c7598deca0fb029c0cb80d11bb206e40e18e6f0ae6381a79fcd5f014e00946c98fd11b7a065c07580d10ada39ec0b9841b1e7e41ce0fb8353023641827e8c0731fa2381c26a85631f9e41ca83ac7a7071d41ce0688dd903763f4470390731c0a17742b184d5014e00948478027000600d47cd8dff0ece203c24990970b8237b4294907508ed41ce7e88e07014e00940d890730ea61d9c40a80e520f941ce0538e65018e37b48398fd1a18237fc26880351e7e38142b080d11bb206ec0398fd0a04312740364d5f814e00940688d5f1b2601cc68b80d11bb200a48108e0709aa423c3a985630fb94086053802501a240846afcdbd032e357a810cd931a2e03446ec81bb1e7e38142b0807309ae408279fcf3f014d43362b087dc9e7f159c79f50cb9e52107c7a850c989c607b479450c78b8214a423b50c5852e007a861c4b1054d171e24984e1007a11e42e38476a18300f422e84930d95093e010824e9c9f135c72750bf897e067c04450bd86e21b5285dc19f0ada12e430186e78b4a168435b86e70d4942e602190b788ba124436550b58a26118a859c1b904fd429e20d8172a14b14cc2a74d5f8112357c0475097814e031c04582c3014d420e32684b8a0ef19a4762c8390eb1357e16180e0867b06ec13f425f8586023a127c0c70586022a053c0d11bb2357c19e8023014e05dc0bc81871b7a425c70240a7867a008c12f8d93014e13846af80371936327c7628e0500f21d2c3bb908308ee093c40f90a5015e14dc7b7424f84be364c19e8037014e13846af8ec5214e420c6de881f01a206dc03c87451c62008c0a7824e9d8b0cf401190b904be364c05384e11d89029e6af833d01a23764053817702f2061c6de908d1c093e8601b80bb1f8a0a0c85940a7814e0cf40118dff1abe097c6c9803700e2326c64f80790e8a1d2c3bb907701d642d4702814f093a429440f80af1ede04a429a84cf1f4142d6075833d004642da83bcd5f01a2429c03c87451c620cf4011825f1b2600dc6de8ec5036e053c24e881f049f)))) (q (q (ReplayFast.packedGroup 6 0x15628d2c60d0a0140c625e848f01921402405c5932062202a852c0d70a0d3afe2fa90a486df02cc0ee8858868b3afc03c413986de04ca07bc11901ed04c609c83450261468e25e8faca0f3011c83c5093808a424a859c19f216546866df8744a33f159c26f85cca33b05fc6df4fa18052132c7d08050a33712648ccc14f0ab1429624590a4a32f20cc2a75195805e120c028402d805a1e828c9c67d09fd142e2858518a3230c2c15150a98e1642a28c7c17900f1463602184e108ed13f627e8648a317121c276518989b614028c3c4c90cea13ba29cc53909dd4616294918389a244928c0c4cb09d945fe0e3827ea2fb13740544b61897e06ac0464b5d8d561b525abc4bf036a023a553c0291ce2014a0fac32d066607d2552c32d154e2d5c5ae83b715492d5e55383b307622ac2553c32f065a2d845ab83c7154d45be197832d22dd45ee3808732a2f326c48bbc48700a145d616280829ce70cb41998e72a2e706b48b8c7050b4545be0d684530e0a0fda6dfce311c6613546df516d86de044487c5075a0ea21128b5c6d10aa545a6014803519b10486090801ea2cf148c2d151658576354a8b1c5690e0214842d151618a4215a240ccec71031457e26584eea17b1ab485e515d8f4e215a8adc49d0aad45667618462a2af13142775155899636228a9c035005234328a8c02900a5453e25b84a9011e453600782a6a29705fc03f5149808a11e25dec02f21d5034617c807d1dda03425d0c2f91ed638da5cacbbd17420ecc5ca51479f6a01aa239c53b08e615628a2c45d21821b2c02180d8a28713243d151418cee13c2813c029204e1d1289fc2b70ce6195289ec1b90b9d44ee02186caa2730694229823aa26f218c0b05135830215840b051338042031403351318aba131c3ee45a9806a11ba2d1c5a3095216a2897c179056e01fa0b5c4b702d60aa2896c4bd0a0544ae25582a8a253019c03482652129449e26e8500a24b00d42364807900e16523d9c7b31015448e30884530481448626990e0a23f3a8c278511d8902326a0a6c14d22370cec0815119895612a41cc817300320a9a88bc02f08d9445676c8462a227060403c429b8016004c2b6819f097205cc14d808e9ceb008473a8f50a22303ac887c39902e520860268ea08ec71d8c410510d803e3be41358368826f04441028136a217087c04f81f6a2130b2c01380aea20f12fc0d585a0a20b1b8c7674caf882232ba881c6af0b1e1bea880c04309c202aa87fc6af06ea43f61de8338a1f700f423b854300cd43e635581331d361b5287bc405086943d62018434a1e705a41d150f186ee1b54877ce9f086943b63088552a1d7132c2778dbd012d43a6067808ca1cf002c23c4fd380e63f4a872c5db09d5438e2118714a1c316842d4855b0dde43763d188270ca9429e8538e6ea1af00bc39f87e900a213b41058e5aa1a70654859c56d0b41427625b85a0a0531b5474f8432a03f00940d8808ea01715cc7fac1971cdd3f467d98ea319353ece0c380789f4322e42764f8f8ada05ca738d0270e79381e0c78e709c0b138c0ee80a89bb3409c3f34dbd8eb61fba6c9c7a30fcd345e3f38e3304fd327e0dd80949937178427647838f0620c245cc7430fdd14e63e987ea853b138c2e740d18fda13ba053cea300f5021684e852a8107327c64d80d11bb2029c0418177010a345c01088b908ba00f46c984a5095212fc702817d1b7a39bc0759059003e05cc124824b053a0e7c7a88e0708ee04941b481f7029a14e46f6d06b0d49364e0428d17014e0084041817701a23764044808f018e02c41558ded1b26135c33982cd1c76209c4188e33094202640ff82f89ed738cc3c54e07810a3eca6ffc4d50386026245cc0a7010a345c010808302ee03446ec8dff1c0e364c7e8814f117212fc702817d1b7a03ac082851308ce1f0c79dce33102922e60428d171bfe381c45c814f1b263f4423f84d1006a029c010808302ee023c15580950ea61dec3e284671e53144c82e810504ee3c16009806a9cd315cc0fb4e07814e021468b8021010605dc0688dd9006e02c40448087094e12a425f8e0502fa36f407590c49173364c01a84d11fa240a42324085810605dc05380d11bb2326c64f88b9094a129c25484bf1c0a05f46de802501d639bc0b9841b010a11fc2418dff20b2381c0f08043003e11dc124824b0a620da4352815120d5381e041817701a2376405388b9097e38140be8dbd01d6416404284831bfe11fc2548e6f02e6106c01284a51936327c7038047008a0da40fb81512016041483586250a3a1a92703d0b708ee14dc0fb4085810603446ec80a7117212fc702817d1b7a03ac01284a7094a381c23287cb0f0202146c98fcb008637b400f82b104fa3fd2042c0a7117211943e18e33010605dc0688dd9097e3814254817d1b7a02147374e07810605dc0688dd9014e22e425f8e05095205f46de8e6f037200942528dff0ea2364c7e590d69173020c0bb80a701a2376445c80251cd6023c05a82ab1bda09f46afc6731c7620ac41887410efa128412882fd000a082402748b98096357a3a8c4d1090609fc7608464814312bc0508e6e81471af41a0408589ae42ca041c0a71936327c01280830146021468b8037016239ac04384a505563ca47a890cb0ea237b445c80670ce611fc7d848b9810a053c68b47519f42) (ReplayFast.packedGroup 6 0x4b462b6802ca59f15dc82752cd806e4b2e05c8eb090a70a9c42982a2a593079c79251b38bbe46ca963c4c909e14b1600c816ca5871fa48e052c1a23e01e295fc4e303ba02b281bcee5206d4af6368812506d14aee3678640a5731f8c3f352b782363f1276cc4651db249fa95acfb31d4647d2797c48b1e5d1a061d786809fa713547e94fcd80ea3f3214dc4bf05354476262911ca2f3121c8bc50f986fa43e242dc67310b53c1e0388f069c7f126c71f43cf857e0f3a892c4d12249486e2ff921aa2970afc8a5414d80460532885c41f22153c660598f18a457101491e51c9819647222d4c4d10b5146e6204922aa2e703248dc51058c1645ca874c4bd21d115be20491048a2315bc288501f897e407a920c3e724814ace0cc9256a56313bc957ced908c942360cd908ca53300f494c52ad8ada06542d252ab88260b82954c6730cd139462ae85c0908719842e141cf807a124c742814f004603ac0c7906b0206207c1a08e51108614dc0e78128908700f440f88431c4e1b4423d52a781d63944227818f005a0e6416084b724ae0a9c1f982a5039e0054007833b22194a96307814b01ae08e27cac0231f2938fe06a8e3ea237054488d41d3831e074c92b841104751b2e22e86caa547008c0a38ff28887074c221823ca54311dc011845d01d615b473d8173003e049420d826d103e0da294fc567253b17cc2d0529b82ee423294cc4931d090cae195832704a93f0e2318fc300f14a5e0d385a29e4b066c7924ef586560c9c77a43cf86520c9c0c586f9079d45de0179176a41312ec90444eb9db213aa728c1931ca14a56160839505aa0a82949c395054944a605e9128a36312ec8d84eb180463ac2948c023017a00dc7ca528fa12a01aa946d1f51d464862865c03701723ac273ac0370042022473a84a521954a2e00e82a2a513120423251a38192468a943c16f095e02a2942c4d321bd480e24b92029f7700a47dd528381ea007a940c81b0bc949fe26385db09d949f62899158a4f714cc7755267898e499a93cc029211d49de2ae8592a39b030c41b4f5388be3d4a0b3c4bd016e022c24591cd0526059a93ac4bf03620094075856d04f604142d392738d720e0c1a05271832e20ba937c04f000a0942936c4c90ce213ba935c55d099a1e8a703c5731c0d431e26a90c69a2f132c68b8c9aa4d312fc85952678bbe13b2932c67d1f0544962419124902f070c26a85dd0aba205a797c5f51e5e18b427f526381d605d2930c67d01b1497e2658c9aa4bb135404a525b89b6141292cc60f0a0d47b633e8506a15f157485751eb89b647b28e9c0c9093647aa894c0371ed244a48e951bb8bb6450c40191baa4af03ac0b652558a6a173a6d3cda7038e37727b2c6df0df534f67b28d3ca4a716cc07b525186f61b52927c37d16b948a62049228a49b1054925c12503f149260898132a48f1e9c74150298d5a40a2026c04d05011a063db87a70f761e6c19c8681071d491635486d4a4871ac419c524186fe48fe35c8340a47b1b6c386523b8996409e8138078a47320742f452378daa48d637d92339002211a8f3c4d723cd48c66de906ca45f3f6c75cceb908cd43c635490f0a45b1c142d2522b8dc61c32914c6e30b6e1c32913c03100660d2a912c741009d488e3e387dea443221c00f4f1983a2064478c8089002612940545129883e44a28e8c0c923a1487e2918550a43b008c75b521b8e26077c2e94817902e17027b5c0991ed60be290cc18700fd485e17b837305f11e561628b56855b0ab43ca5215833e023a909c021006e02c47ca406580ce18f4032510f8ada443a908c72f0e0247c2907c21f241b148c2ac4f0d8ada0684786520b81823cf2904c601224d481e1b48f6f072a0a82888c39902d900b60cc9110805700ac01652058086007a901c0c1224d48060cb8e6aa3ff402416691fca0a7414c3f3517f89aa45fa8fecf6b05ed47ee06691f9858a02328fbc1b5097e0094162808ea3eb178427851f387120a428f8c6fd0d4947be270804310b211dc0dc85290b8147b62fe8500a3d712f487d51e989be3cba8f3c66b012d4796299919ea3c700f403451e189560a9a790cf210b25477e25a801e8f5f0b0c3d7513b88ba44ea0dfc031037e02528eec14f00d939c673880508cd71d6441c866aa3b7133c23751d989ae025a247c4d9091e475e01e8478902f205c3ad8094a35f13648d751d5854200640b951d3806e14228e8c0211c59473e0ba80190541473602185089cbf0b3472f807ea397069412051c983520b1c0434fad897e067c7d640ef81de073c0b751c7858a06a404351c583121d928e1c199105d396672c807ea383176c8d9c4c709e1435e26290d68383070413f5189899219c42784ff187320a927d4c4d1236511b63a487410e8a1f3c01784cf00a23ea42364fcb899213ba433c8670e191ebe05a82d71f96022c005800f0f5e02aa7e5c2d7094a12ac7f88fcaa1f717d48c450318932008406484d921f640c28dfc56102fa05828dec1890bba46ee2ae8fa6a37300841628e2ca36f121c23151b59ea2432e8659128a18f15743f08e330bba423c0e18027218d46ce3e78e33006a449404a852922793e0e25d8f82a363136430091af89161402237c02f08dd46b62f785009f8705dc7e151ab8976208a11fc0a9047e00fc0208efca353183428351a78c1a)) (q (ReplayFast.packedGroup 6 0x4ca60418f7b262f0ad486ec6f90eff19cc86e477ba63611fc3bf877b0906201698b8d248ef7377c7068dc3037a119c1588513004a4ca470585dd02fa1dec0d788048ef706f43bd8775042604ac0828555265703a4076853aa653009415881bd203e06c4162808302f610bc3bd87750eca08442ec8f8c8ef71d9c3bd90a31f3549be3c0874124dd1dfe98d877f090634142338513004a03ac0cb827b020a0e0c9858d231eb6020c051923f03124c9e37c8ada8eff377c68e8e0d04fa119c15885132616382c13d833504ae1dfc72b9325a37a4c8e7ad8082a637343c2418df2a60b4c1430186fd0e023aac93452f78a4649d2796ccdb09063592261d21308fe056485d84c325ee3cb46a084670a2601d46ab84cf1c9215846b585ed23313cb697b84e32176355c6a681e70ae63cb4165802d010619cc988d00f055b4c4415652f788fe056485d84c31ada133497b8d571a8201d46b693038ac6392297bd0bb1aae119c3398d57056235b46a692f7010642347808d6aa5ef144c011814f1e9303ac0cc81049ceb06843019170898737cc6b280b11e9239d48da82770986138c70682b1201e4be4413800704a64bdc98150bb82b2121c24090bb263639fc9738d0d0cee49c467b84c9263e4c867a08d1ea63f01d42b091f5263b450c3f3531ba176138c240815908fe46d46aa8467201e144c2ea87ed231217648cc5319896a0aa285dc481090e056485d8e7f25ce3434690867723661f9c98c921119ed4c6633b91b30fd23b5479b84670562144c32c86ef1eb634548de8d1f097e067c2b685a6a177484c85d5315806e3e5297cd00f0f060942931c2530fcd42ee24081591d4a42ec6b4521180ea09e285dcd550cee46cc3f48ed52143403c6aa4159808605649089263216e4282383c5230e0d4286270847f008611e431284770a5211748508dd11bf6134c29884670a263e4c6da8075037a158c25190d1102237e42e084bf0bb206c497c85a09f273d6c04182bb217637e48de86f91f254286270847f008611e48508d251bce19cc13e82b1201e20ac41887410efa128412882fd000a10bc027808304124c52987c075261d4c4e0de85630b814286270847f008611e4312847708ba14c426990a1262e4c64989827d0562403c413882b04a61df46e38251000e42ba98cc4d3229e36aa989d3130556407a989c4bf0ce609f4233900f0a2620c425082fd085e4c4c041531789a633e48a7d00f04a6209a850d0bb21423d6c04182b5229e379413e900f104e20ac85791c58efa001c128514f856a19cc217827d201e446698882fc9e0346f437c8f009eb70b141cc819d2232453c7ad808ea143134c69184670562403c2ae8513105617543ed877d000e428413d4805810646f440291c4a62b0b140d78a8d0c622ab2989c1b50c061c1a988ced50f194c3e2b190dea61b03ac0cb8104a17712fc85d50d18aba17748685305897e067c8b0c60322c1498e270847f008611e430f80e31aae440433982cb216e35b4808c4d30cd2404441a521182b2010c85b847f09c246d46ab8673008611e4313861f1ada134c80788270fc619a41658f2d04a6350440f87fe84a701d412950b38ae6498a0acc4e108fe010c23c861f08ee14a42438159242242cc67f8671099242dc68984670a264c142ef84c91d7a06e48d987e70fc217042b1855d19e63444985c60324d142ce243847f008642dc02184e108f2132433b861f08d242cc68484670562403c28985d50fda47d427892e10bb212fc9348cfd00ea06c487050b3899219dc9858467201e144c41385d50fc61fb433384f1238217642d68d07228612fc03a90b319e14c2e33b9309a36640443f45307883607ca95cc2b10ca5484602180e319aa334c8808673099242dc16592b919bd0566270847f008611e430f84770a5246d40ac8d470ce213248608d5b08ce4844982c2cb257148462898d470bbe132433884e11e5a06e48d987e90fce3b543f086530ca2170415d86ef0b06158c6a98d591a76180c9824159808642dc33b84e1236a010c23c86270c4a187c23b84c902b23544233900f0a6e14c428988270baa1f8c3f686690cce47d427882cb0e1635bc2ec8f2d08e6425420a921082b3132433b84e1236a010c23c86270c3e11dc233900f0a26209c2ea87e30fda19a433382cb1e5a04948d984f10bb216b429884732286056403a87ff1a714c160d085a2a607370c0cf8e0aa603105422d51b5806e02c401091b4a5ff20a48d952fd832e495a97dc1890bba46f44028764a57319a495c91b28e0f45842d087070ad14be68b087010ad145862d291610b4532762b68c9ca5ef3c747878e0ca5eb06140c58de4a5e7498c0db52f1830239649784f59807e3d62978c5610302164a7e2c0411f894bbe36786d1008611f275dcebb00fd4bb62b0855d19f94bae26284c71a414ba605384eea5cf121c2408d02a5cb17242e5855283d700fc0f5853501d204fc09452e38d9e11f2970cd272276347a96fc18702a51d7e267911686974abc9334279898e094e2b187a282c7164c09ac5610aba3722073c3a5037a3e6c0b1821504260024073838d0dbe0ffc1c7842706ea0fd43d583350ebe0d2c09a827904a5058e2b181bd02c54b76199832f02e54b6e24084eea5b312048ab52d78c2208ea963c675258d4b560ca81d11ef239ea969c5f50ba5) (q (ReplayFast.packedGroup 6 0x94c872c7c308c93c8e78c90a10166471c8ba86711e4636e46f893310df2209c32a82ab20393c8e8728f22a2eb3c6c6fe8f230ce243961558fb0a1bb14a40dc8e50a147002c00680b303a2064494342378152004c081837f046d3c0e3088f029ea3346c67e8d27056a3d42791c0b3011612948e38f1903ba17e470280151e453d4603a856121b93c8e04584a90956174c15386eb10a5321e2c48462980f1b4436685d08a7315841cdc0751c910b7e19d838a82b302841cd847f090e12040ac84c705be301c6028cd50a7235522b4d0b1028201b216fc487090211fc0ac8c8705be15a466e86771dd747042cdc7e91daa4ae22b4c04325950b7e270804308f2187c23b8537098619dc77582df22024b54165930f19a10b7e5e284e1008611e431386250c0a11dc2988537098611747918ebd05be05242ac85210d4a15a432684b91dfa166c11d4f238c0a483a775c0b902aa3c8c96a806d03b642c48a78bf8990f11fc9668e7e82b311fc643804309c211e43658cdf01720554791862700da0a3c0ac4c879cfe419c6b4453981720554036885922020a3c0eb439ba14202847a885391ab21324338839b1ab613bc3f393311847381c69d4539984619c429c4c23898a131c6aa927b1ab514e66438d55008614e46ad860509de1fa43f687e70f8a20e41298289236e34ec30f85130cd20b2c61145399dd614a42998d550a72445a1cdd2af07353d4633880a1214233548338d5b098e4ac2772d22308c9322e0d381048b271be40c18592990f13bc3f487c5236e144c3f587410fce1f3c88b91770a5204ac8764c2383a206547e380ae8a4f14a42a9428989c20a2228fc4ef07f74cc43f3439b898e43920ebc1d71edd0e561fd829507ed07ae382873282b3308c6108ee481cf48fc08340a182b23d449899345268e374423287cb0baa02846fc80e702cb0aec72540e78106039c08acf5b1b69039e04184650f92395c3bb87c31c621f2c3c08c87191615840be81151bf617748ba85930dde039a08ac1af004a158423287c31c62323464480ed03d60b1404784ab022a3dbc0a8833b020600640728165054d045601281af058a023c255839b072902866468c89097e3d046fd90a31b6a15b40cf8f5b1cca49d407580a10a3e149c82c8114a14711943e18e310f961e04012901f03620aac8ba817b1f36148c8515351a37a42bc401534f88ca4d367338656a69306f49a4534b83723c92748c5dd237a0624748534982f608429a3c785268d0e6e15182a50a4a092c1cd86a482cb0e340b25207899e1e8a86cc4cf0fb91e1623282b104fa43621cad207058a0a941518151072a1e129a3c4650f9617548078d0e8f231ddc3c85345a62605643d9d0ab1aad03b628e80ec87a31ecc1e85343905e36ca9a0c6030aa54cfe07581f281db03b42885207835e39cc01282c5035e023c08381051e220cec00c80e9240d4cf67b782a2a66301d499f53258bb63422720c6ef1c811e960cb87a4a62705648dac4650f8e1fac9364f5182b23d448da90ab1919432616293349f5b19dc9984f5182b246d49a08d571ba202c423287c30f92395c7a88dfb09a6094c6da8fad264a37e27a8c021191200dc27190c91ea20b7499e928ea0b701d42b1905b26254d060ac90aba156119299fc561228519663e585d50cb146ee2ae91baa67b02c427190c91eb242c299dc54d0a96167a99cc333065a042299bc5e11bf946d690991b4a66b06bc04352ff804604f40748104a36b46d40ac92ff1aaa131423287c70fd64cce33892daa663131495792daa65f1f14232532d833205ca994c11b06d14c8601b92eea5ff19dc0ac8ff8a51f127494752ef893a3a12973c13d01d204a28dac03708ba46d405880211df2171a938c7ff1e4946d60ac8465218249c2850c6771ff30ac47d84f938b961cba5efc1b91ff11d960bd876488f71084209872e82b3056423d84c3151b2a345f3848319612a36243848117bd130e27092ee88f7056423f803708f62a3460b447b8da21b3c23f803708f6120460780b11f2905660ac87cb0baa130c7c9900f19113e4e8da84c302b21f2c2ea8f93201e4c6a7bbc2b51eed3de627181e71ef205d27c9d0a1098605643e187cb0baa138423f804308f2189423b845d201e374485b85311bf6134c1298f931b6946d690990a18986355c8558158898705643e387eb090e130c8508e7f090e120468692e70cee46cc69084c923ea4c82850c4c3090e05643e387eb0f961754021900f19fe42dc33891b31a25130e90984c3090205643e585d52141130e270847f006e130c8da8159216e49c63e387eb2156351c6ad90bb8ce246ca855c7cb1d6f1754807415982b2130c6098eb717c6120c656845d0086009477c4eb788fe00dc546c0b100423ada261c4870902130c5e98bd117ba19dc02190b726122fc2261c6a10d2600dc2618c0d016200843bdcef90c33187444444c3806e117477c8021180a2ffc33b90c10562308497f8e3a82b3056485d84c31e5a4c6c3bd86190906377c7a08e0b24e2370c03a8561265205f498d847f04fa119c1588513004a06bc2fb855902a20b140478a8d1e220a4230cc77b26363414233927119f201d47a08d230ac205f430c8f7b1c91186669181eb004a144c158847f035e0b14556808f1e2242ac55886b50c3a186490385f702a21562855c5892155) (ReplayFast.packedGroup 6 0xb049d053af892e4c4a9d6c48d09b2140a9d5c497275317d4283436f865a0dba9d3c67d092e140a9d2c48d09fd4b8624b92e0a74712347c15045a08a382a9cbc2d70cf64e5a9d0c02d096e3fc29cfc67b0c814e7616b8ebca7373b1c38653998cf619229cbc451063d4e5626587e90fce1fac7c28e330e8201e413f81fd21010c8633d845106414e4e2fb8fc8a72312443388a26a71f02fc16b92bea71b0d74315538b83aa3f229c4c6490c2e1af41c5538785820c7a9c2c61d0c894e0e00a800f00cd3b7e3078ede9ce300a473852a7805a12cc953538186760da298ed31d24d94dfe0a4855681cf052c0d3852301ce459a9bec5671f514dee2fe8506a6f3124451353778cb211929bac7e91daa4d929b9c6cd0e614dc626592e89eaf07540c983991ead4db69b68240a6df424c365536d823608f29b4c67f26d14dae3a7807a8f9701c43e587c30f9a17543d1874f0cae161c03f536981ae49629b3c6ef26cb19c432a53638ce2194a9b0d35f0e654bc637c92f0a59f4b3c0ba5115a22a13ba8f1c49523c54d7e30b86b50c914d5e2c187a29de7397423f84590c220af49ab882b0f8e119c2898ef2a6bb09dc9adc9b100a54d662e590e28c2f192432386170c394d5e33d873326ab1bbc32b5353837208ea9a3c67b0c26035c7a35345895a129c28253438a4a1562755c5211d554cfe0218476a637167c2d2851302ee3aea989c67923511b1e36386c90ccd4c3e2b681a10b494b8633c8648a5971bbc2c48733084e085a93bc023225145c622091018e261cc27b0c4bb0c023d82655c4bb0c0e32aa65bc4c3196d1e4e154864b0f2541167928dc2a023177493b4aef8336168a0b0c1b322e1028605082bd220241140b09011014201c403d90b91bf6134c02182890c3e1d343a28839215e1da43d18df91b6a156c30281d1032a3af40b882cb0cda16b42de8aeea203028415e81612022374482284e1008611746468c89014201dc038807b1cba1d1423f847708f21b2c29b85311bf64b2c07188592202189c20f8369215e05442398df8a597008c74282771c5600241218345003e03ac6da504581420af40b090111be60284038807b0e9a1d143a485d5240e1f1c72e84670cae11fc98d85130b06053c8228df8a5431844398529b88a6064c11d4aef852a2bba239c5230c0611ca943c0e9267d459e3029166a50b052c30281a70b4608ec92081069917052c2918c8a9e331ffc75e434582f20d1478c527d8a76155293dc5f70a6a456a7bdc56d02e93c660bc8f9a82c302840b0847f090e12048088f191a1a010c27084790d96187c68984c9057a19c4038807b0e9a1d147c2883922861fa433385ad09e13c660b0847f006e4b2c050816108fe404493d8f191fb63e143f4874d10721d1426384e1006e11e430f80710ce23dea78cc4e108fe00dc23b85310a6e11e486084c31baa19c4264927d1f0a1fa427891f50bb23c646fe527d992611e47d980791bfa05dc0bc92a11b7149ee01b901102c211fc05084c9259619c424080711b9e49ec8d987e90fce3e14898825300f237d494d8db2a4f712046e786711bee3f9403c817702f24d0a8bac6b50c39455e287853a90331c3440c85e4a1971d342ea82b71c75428e2648668a0233fa40504f7b9ef613c27f4c1c51d6f3adc3a64f7ba28616b43334f519fca071278dc14f24193c660a7852308e51ece10f8558814f029c8ab464d8c9a0a8a39ac14904750dbe1bf836883b749f42ac41619cba02820acc567039902860508f190f6602cc39a847f02b249ec0b0931b191232346da804309c20dbc23c8859220237ec13881db09a6094c0a487c3100b119c289901882c3028439a847f1e3249ec3d980b302b2058467c84830ce6370c02184e106de11e48808f1b1b91058605087351e320564012847f24f63fb440284830166471c04182b51ea2010c270836f08f22164880861f03720b2c3398f7b1c2215840c18f7704fa209c97c8e31001205827bdc0750ac64a127a8c0751c163dec796c5611c91201603a87b30166348c2b08f2d238e002c70288049e5b020c15a86f90efe3dec269836f1a493c6639a81590142355c78c8d4103a219cc23f92cd1e5a010c85c82891d7a35b478dc61f0596404278cd00f104e1da46b6906721723cb23d9d0a31e311da626982528e6b1cd405087b3016618443444735814205640e88735215636d239ac7b3004a02840ee87b302b23c6c7a887351bf6134c8ba47358ac206e403a81dd016639b40d184a7010e471c04181830df23fa40528293003e03940b087350ed13fa604382ab22023c743bf4f51a15637e2791c1a30205204e0a58f028f6705643d94527832612dc0b8439b8a26149a0acc0a102b23c8c23f848709020e6c0598f51001600848518e051a1a33cc6898289220201d4263856310253d460598f1921963c6c6798d0d1a2201d402184e106de440423c92ed0992204e165861f0ce2437a1cdc0250902121c23f80b31e32432c78d84c90cee4a1c1cd804309c22164880847708f206e416585290c3e471c7a892e125da176c2e08fe910254b869878cfa8737347c67b92ed07354a1e33b8f1b21963c6405985ab06de4b8467b91c7266234544138f76a4f700848654f2381423c8c0ac52758ce23ec2791c0251e45483e28991b69e47428478c8f1b1e46131c76c8db722eb))))) (q (q (q (ReplayFast.packedGroup 6 0x14a429b853120b611cc6684e51998a058a000c0012285331624391b49983121c9364663808642dc16c86630e8f1d1c3f44663808613842618671017646248d9926d0bb22fc423f82890cf64cfc313940b0a6e115216cc4871cb9058e33181cd02c6359466080832386370c0bc82d8998335940c282d9817634746b280790e961ddc3a487c70e8232c4a00847f06d617dc33d84e30a9e156409582d90372172c7d182108cc707340b18e0d1aca01c46608083198a198c7054cc58a460af403d87450ed239d46e14cc19c1a061415f839d00f2382c3a687450f621da46e19045193a079433d8603270e109c81e4be580e2198a37ac7451f650e760389350851703ac1ce932c82c7058c145438b83124fea145cc130086138426190b7051212446b68627267e134c294853719823504a0286f502a20a2c6b58be50716020a5f2c5dd09a646f440187e117ca3942660cc1300ea06f42b1905b0fba176440785c50cf6115484846f589c2124499f85310a6e010c1448627216e304c2618473a4e2054423946639f660b7e857874482c742e47f3816305be4fc47f2807885bf0b7c03c807b030a0aac9d0808285bf3f9c03887452712010c27084c305121244313933f0a6e50140a8867b2691058e7f3804309c2130c3378491267e11e429b8163030e06149f88cbd0106189ca078455280a150c14582de82c7010c270849108f2187c99f85370cde3f9c03884c300f21d143a5874f1cae4e24313940d08aa502c2ec92f101064c546608cc51b9238442b081630b221f9437a86f10c9e145433182470796211c16b82c10da62d5298ac769215e371a978c2bf262a1da49788e10a81b1384248933f0a6e130c02180711fce01e43a2938908f2189ca0281510cde4d229c4ccc3215e32f29a4c04309c211e4313933f0a6e130ca02845505164e227f3cfe71fb6180c29184911f1a19bc02184e1267e11e429b94130986189c9a48cc328194d263a587770a46130c0b0940b0106109c22a934918a9504e291819b0b46130c64e832f1e4a0794270933f0a6e38549af4bdfa312010c27084790c3e4cfc294867109921fb43f388390fc2428c5ef85c0a8231af43524be583724e7216cc67b05b11bce70a8f8885b30b6401380410de6013a16cc0af17ca0b647c4540f8986503622a940ba07a1cc416d84231d7950261269362a80f0b048ea40f18a6203c2a02c7ff06d20b6c057540388aa40f2a00ce5d1ac942169b285d50fda12120e6c7af039a120484241cd839a46d4a004ee5899e3b92a00c0bb1cba336a9fcc4811cb942160e690849dc3109c77041cd8f5e4fe40e64c9ba55e326a9fcc483236907362418e5d03994e5e0129334839b305c0e6508581762f9c0e640f181e242129c3c38d20720f349a0c6ef0e550a762b981e705391446078851083d719ec0f54fe189024aba5f2c0af060e02a25f0cf0b0e651cee33d87328de709dc7c446218a521d7a0e6d3b303991856075932c839b4fe43d780bb039a120c01786211cba11946b587cd0e86014c13b861505560aec9cb80828c2b3ec49a7866f0df2020c22882d7270d07365f28cdb17c201c415e807b0e9a1d143a485d5240e1f1c32b855b08ce1bbc2c18d230c2a180c0e680828c43120c23287c30f9e1d7c29484cf08de397429186210576020c9688d410ed235b42f681608c43148c30f8e5d18263ec49a7866f0dde180c9a08733027e0b5c22a8041050a3f8230ac2bd00e2061403f874d0e8a1d243a785d5240e1f1c32b84670de61bdc28685190fe21cec3108247848e18529ffc61f04ee191a9fcc0bb1a0a120c72e93f89fe30b047f853fd892e48229fdc6f90b2d4fe63d78d4ca3ab15b40d091d4a7ef209c9b151ef88fe47ba9d0c2d727414fd60bc807100f209e43a25277893249da414c82926c54cd61639334a7e71c2c2e64f5989c63d625fdcbfb17f20da29f8c179030e371a224c44922394fbe08d81f2a7cb425413b806ca61f1c1498753858d9e1a2c34b9384a23f447c03d53d9a7ca360c0c28d949d6b3ad40c3817919f54df67348172a37f035c9ec4fc389764df42f787450f863f0a431c1bb10c646fa41fc523107d3d1630080d51e894fb63f493eb8f8a3ba28eac39923a94fa633e93a2a79300a43e187cd0f8e38cc3a187eb27913ef67de8852a74b13649d2537d89b617bc9be4e39892240621bcc37900523b9c04a825b1c714f660d293d8a7cf4f0c01d8f88a53b159c0d3929ca7cb061c0c58d7c986f06f46bb45a7986630dc3524313896e169a184c31306120a8a9f1ce330f9e16a2757c5f509b23aba71cc111081638e29f0c24905514d4e265918126a602529efc019001e040a9eec4970a4618047e38f82a7b7063c08153d9889e3b7a6f6c24b023637b29ebc1bb237d4f5624a8476a7a715cc01653d1804e4bba9e7c4cb272a462c10093cd841639c29e5c53321d94f2684084cb2302025409593538bb24d4a75aceb51a0d1f0603487c100d94c566e391bd1b91477624e91dca33312748cc40bb81764c529e3c1991cdd4f161469298a7871b3c32353c1893243ea9dfc0d509360a348ee41eb88a207aa9ded25f08933a8c7d9438b867611241c552b7a56e02a29ddc18b1a01443e0d0910ea773108c2e645a99c6e197c2d453a389b24e8a9dbc185030e34629dac4971f054ece06193aea763) (ReplayFast.packedGroup 6 0xaac198832f05420b2c843809884271a0472e86810ef605e403f87bf099606ec3a28e33012a009c3a5877706ae0d6c0ad81ef004611fc198833313be283418b831100d604ac10984e911b6007a506c8731df1277e4638ef88f7f1dec0dd868102f21d142658e33012a009c40a8dbf24762f7485b8bf08ef71a049fc86810ef61efc16c8bce8f7f1dec34084cb00e60d5c1ad8ac302ee277c3a28f851c661fa43df8bdd141a009c50b90b703ed285e197833302ea156c3d14a0d865e0ccc50647bf805248ec84781b913a232843df477b8d021dec80349df82ee01e24e8c32f06663dea3bdce3309960cbc199877b012a423c0dc815917311dee34080271cba11fc84d46818d421a4c4e889df16d2330450b80c700421a04013877a8d0300843408e3309960cbc1998095211e06e45108b9998a23d3c65c4a21899638cc04a81b914423f845cc4a21865e0ccc0ba84a9049d285e6608e3316d227442658a1717d600a4510827e942f27444ef8b6918b6065c4e88a1713bd316e5618c5b142f2f3c2438a1699832da44ef89d10fce33045618ca118b53306650819718b532862f09188973f065c5614b9980421a0462d911d18a12da60fa89df93a20cbc5fc8acd193a306c2f089df1c662e424efc4cb102a09fc5cf49d189962e644e88c1b16d217845c849d186ae0d6c0ad81ef13a1274e010868093a306ec265869d0d260cc4197832d06663304063802110e6274c4e8801f004e02543a98c63266a1c244ef8ca098c7132c6314cc18376132c0128cc117d617840be856116d21dcc40182130b2204ac2899338998306ec265827f1c661f9c6604c6380e643324efc3b313bd2e665cc81f5804a07d25efc2c3203d2e661ab835b02b607bc0dd84cb17320cf440a8b9f978a05646064b999c662e2c5c8c7e723112e2e71987e70bb2177c61085671f923034240926c96d338cc7188862959b06e4197833317ea2fe40e181750ae63082561c35706b60cbc199816d1cd24b7255fc32f193a121c3a38bce94533cec3a24a21a11e06e43df4a178bc2309492f8fa1004a1fa409587c5241e4ce2506d08f012a26d64da8bf08f7f0cbc1998c5b1e9e332a024ca2102a6287c012804918e207d60d881f48093283401287bf17a2121c197832d00920b1c0d7845107e501262bd869d0d260d641ad832f065a318c38486f9142e3be40248491173e2e441d783b116d202045664a17865e0cb4499894307620ebc4628081121d283601287bf17a2121c34e869306b20d6c732933518e2318c38486f9112228a477c849100911efe34e832f065a031c01087470f7e4cd46388e7718c61be450b8a0d075e0b0c4fc43f588a20fd2510c15317fe28845ff8e5d09024f146334a1f82a6287c55f87af17fd2afe05d8a2185b22f423b0c4870ec1287e5108a1f02a528863d78152943f13940b1468186620ccc22e8f308697067c55f41538d02324c62f815302b22f4c243834a82b31174198833300463cc20a9cc8309021a046498c5f065a0ccc0ac8bd300461d1c647927f0f7e053c3f4851302063cdc0bb81528e8f148c3df415982b21d1c62f84e5143e02846164a1f89960cbc7e88d17180a06e40dd92fd189928662b98f7894230db4507c3a71da620324dac1b91e9d06860d08abe8f7f008c0a793388e8f180c64746818bee0562239c03d2439056662f8357069a11cc3a3868108b61efc2f085df02b2323a4d9c6b11ec91efe1ab834d08b6301462f89b307d21efa4d9c9bf030e05e46478abf18991efe15e89f08d03317c3a38c0508e60cbc19689b318fa26d43df8c8f0bc2061c5088a07137e0ffc1b68a0f14760fc44f886811019283e1968a0706da0cbc508880d140b1ac476947bf98be11cc4d989b518fa0cbc196857b140a28445038a0f0dbe1ac43df880c941f1c1451d4a0598fa177c0accc930e0a05624dacc7d065e0cb45078a0514321784647870514421b7c35886fb10ba212485e8a1e9367317c3a38c0508e60cbc1968185136626d45078a05075e0ecc03f8a038e9a17549b249b598be11cc3a38c05136a1784647832f065a066c626914b057e1d342ea8ac314060ef49b24ac38e8e3014626914b0e9a175415f83ad26c926d6197832d14220e9c50349b3865e0cb44da89b3074e26da3a3c4731cca11cc62f86a10d26323c2f0861d146911ce27284730e8e2b0c5c4c0a101c12b0e1968333004206bc0a781028e8f1d1c6478c5f09ca0cc419980df180a038c01b844919061174011801e8e8f11cc3a381b50a4639ca55fc56d25b91d1e27286638142037a239cc5f08e6178464785df192613940508f4101bd11ce63e8357069a116c272832f065a198c5c58b99129e0ec41d78ac508e62d8a331c331065e0cb41998663171224f41dd83b915862d7c04080df01c6008c01b801e8cc70cb41d383ab07522d6455f892b08e7020406f80e3006e008c77c4163839a02ec0b184730cc62f7c3a34fe5857a3e8e7ed8e759c5e4d8a5efc671099202ec16c8bdf256a347a5efc0bb259217b42918cf702f201e43a685d502c2345415f93628cc711cc0b181cd0cc62f7a728c4a900592f7e05d8747998a3362331c67101760b646908747236511ce02190b702c6198c05d8e5119be11cc66e84910aba177c5ef44738176337c2ef84c919be2f1402184e109860a242488627267e)) (q (ReplayFast.packedGroup 6 0x4692989c67d01aa4eaa8c9c5f523254bc630691aea43f180490f522589b6208a797c4d91e5d38ae13e81c51c561d240029224a5ab13542cd528183724e4a42cc1d1017e21628f6c7451c66393a883d0b90b35428e2b39106a0a343042cd504d8ae606e40b7501b892648727e6c5210c2d376626580291bb2462a759c0cb0346009480d4e099e82166a701c0c3262537c624691ec9bbb13546cbc0730f45358e7f590609a37115c8284ca98ce2428a652c48b22752a9e26b8fcd0de928fe0f4839f2165166e51f859b057a358a51fcaa71c06346c51f93c51be12a9e55380830ce22a9c041859b1ac6029e24080a6947f346c2cd8d63154e020c6528ca913fa0adc6ee8d968b37346c2cd8d97154e27f22cdcaa701063294654859b055628fc6f88ddd859a19d403984c9201e3924413882b1062175471987e30f8e12843f68e4f1d66216c23382f9242e4624202857d040e489c9404a3f8586166e68d8021154e020c338901f1c12166c04584a5236a120423f8e0323c600f482684790c6a28fa2cdcaa7010619c42648d1b018a031c6ee8df10b3647d2829c7e920a61f9a964c49d0c8d4af613e8052a56b02d405048b989de22e484052718dde116433d903ea4bb121c93a4d1b9a362a9c6628082a40b3b5c70945038192126c2814aa7a40a2a9c26e84d91b2e380c92dd0131c2548164118aa7097a3fa46b15041838a3706820874c954f2a9c7048df11b82377490280cf0186358c6cb80711f661d343a287490baa1f1c26b90cf8f460af4867521989b2208a902c67f1e7a358c901ce5d08fe46a279ec0251c8937067798f5f1ac52a9e6e08d97154e377425d8609240537065538ddd1ebe358c0d386090a463f1c6e08df120aa346c06984991e79415682a81c49b832a9c7798ddc954f481473280c9019e346c6f8827d240a399405b8d970192346c8fc8dc10376486413f87550e8200a4553847f009e18042918f8ca433481473280b709ae365a902cd63240a365c8fc8dc1037605e403c908b0e8a380c71992191a36008c01e8e3f1be248ee26b8eb2a43347e46e08d63240a365c0bc80790e8a38cc907c1bb20f948169fe80c31be247e46e081791d6f3adc03c51fd89ba46aa8fcc6010976148c2bb51c389b2123465551ad89ba030496a51598a76155a7b9c513194f052c3078f7285cf132c7038ca7028e4a8c28991f9039e470c01a91ad09024b6c3e191591c6638dc9a982e708b237c28fcd2a30a26381c65387e90f8a46b40e78e02a387380c7038dd6a35b1204231518181a6126c33c92589fd700347f5516787ae0a9a8afc55d09aa01cc72450eb883e0b8284dc41f25793ae675c807ea12347f404b503786f2420211bc0a9015a002c1378149046e40da2bbc56d03361682145c5770515421e73e81a718a249048b3506588fe155282dc2cd05f1415e05080dca0a71d9c7198862a09b00f423c863100d14116038904c9fcf1d4c3e887e90b52457a7f0c1b523f13ede0d78e6a9f4319cc7bb4f7b89b646b27bcc1e70ba53dae33b91f51e771fa476a8f769e6338bc90c476d837620520c6c339031a1db43ce4f23840643d2754c0ab083e02a2739c6e3071d39a60bf82b300fd3956265923b272a4f348c04d17883a415a660c4bd24b532860cf8fb6992b180c91649e9805249724f2c9e913ca0bb44f14c5b8086138423c4c51834e052c8324b9980462e625f8c02503462e325cdc32f066607440c7816c97330cb4199814727b52e3619683331d512e2e0118e5496d30cb419980251e452b362439053230d2b1e198833308ba481255fc53b200929260aa849d2031285e7df804893fb02ec050402b80561eda4e7c32f065a0b1c4e74153865e0ccc0a949cf889e0fca0d0c32f066607440a9c19302d9012602482e309ca02840a980490342273c1668bf4939f012415b8e75038a01220d0c04905c6084c155815309ca037c1ac8357065a19dc50b81a114920bdc17089fd038a38bca0441a1939e13240d049cfa312012450b87e91f0a07120d0c04905c6084c1558677142e2b1c0a984e501be178461f81a105f21e347768f850fda44bc55f84ee83430b8c1ac835706b610bc1038c31034207bc17089ce958f132c563807b01321d347c28eed0fd20be410384f0958f1d4c3ac8e331f0a3bb43f3807f05f208342784a17809219dc17182130556054c1ab835b17fe2fd42658ac51ed602642178e3318121f9c8fa84f11836285c5c54ac597ea06ec5664a498f1a3e140a9807b17fd285e0d081ee8f7f1c5439546a39c42191a0a9c6a10d26012435189d3142e187417184e501420d5c1a68213058a116c3df832f065a32542178b8d1736054c50d4a21890200d433b8a20942f012435189d318ce1efe24090a08d471efc162804905c61a8c10947bf80921efc50f8a1694430b348754a1f890e428250bc2e306ae0d3422d86a10d262f445eb842f0c3a286a506c4e51711277e1dd8b1a8f7f012417184e501c21a8e02482e30d03139405045a7833a2b0a109c35906ae0cc419782e1054107f6109820503fa2b12109ca73040229220a9c3b101022b1a024c153143e012410986810f7e2fd406386a10d461a4c34e93c50b4e127430e848114491efe10986a10d461a4c34e8681278a4fe42d3477b851a4bba340c213198a2f22109c4cb0d021dec0dd81790426) (q (ReplayFast.packedGroup 6 0x361c71c8def0192020c039913085cf059c1738deb06f2020c06980bd1f1a37321bcc16705ce37ac0388e391bde0de46c384cb2182166c2ae90491c7237bc1bc84e500ee037c1738deb02ce444c0e78db086f30b9c6f580711c7237bc0b380b91b9a3ecc3a290c11c8e3c3c2cd42e782ce38e46f782e71b0e02e405e8dcd0892020a173ce391bde059c01a82e70106034c6e68fb3030e1d14719908f0b364e1c2fa81670a26466a173c48105ce3e147f342e79c7237bc240809100ee139406f844902ce444c03c8db102ee0b9c95184ed2169059e2d48d5302ce020c685837900f23e143f480dd1c7237bc86b84871bd649fc88343798b52059c06e80e31aa638e46f78c8118fa05dc0c08db103a203ac0a5861121ae08ec6f5845700863af48178f6e82cf342c2d48d531c7237bc0b38dcd018231ec6d88379243d059e2d48d531a1638e46f781fb068a036423f84831bd645148c6859b0a52059a2d4cd0b0b52020c06680b71b9a431c05b8d87005201cc0668dcd097a38e46f784d1244a166c2ae8fcf211d16a671c8def1a16132427290d71bd6121c050867124da361c07088b90fd201cc01485a9025644c428993cb0b3538e67d18d531e82180c7d18d531c7203140588d87241a020c6e6859b0bbe008426484bf0ce2462479187e90fce000476a82530ab636c40cf92150b4a0aac9b34e39a41a020c2648fa31aa6342c86b84871bd64b546e680b31b0e18148db90a324d2166c6d881c71ce204ac71c51b7a5aa37343028d0b1f46354c0598d87005201cc0d5920d21ae37ac04184870992144c8db87c30f8e4f2471987eb044602548c5884b0b3616bc3d152d5a41a3e8c6a981fb24c74ad4070520d9f46354c06680c9016e3734685846d0906431e7c68dea9f473e8c863807720ad431e68580770976431c06c90d389ba208a863c0c118fd3e8e7d180d3017a373482fcd871f1a37ac81bd08b206d41469fc8dea9f47020c03b93351f4540de8468db09fa314cc7e88fc89f871814248814b2419391e26284c720a237aa63fcd531b0e31fc2418deb218e417c2cd4c7f9b0e31fc2cd90e51c6645fc4f4934b1b6131fe6c38fc3218e37aa63dcd8718fe31ec88981810e8a1d246df8e330e82166c8638deb0906134481b8e4686f3183c86987451c66361c2548379090637ac863859b13d206e480150d38e921f1c3a28d8721a637bc9318378a4cf12bc41143798e921d043a28e3303f631fc63d908122a20de470392d4a4c7361c03984831bd6431c857859aa1a7434c28984630906470c6f5505f9aa644f46d880eb031e417c3a2921fa66a01ea82fc0731c6642bc4f4905f1bdd44f60148fd2a18f3e349e68dcc9fa3077c9bf4f8d9b0e122c26c91c31bde486425e8d531f661d148638f8d0b35059e0b38be51aa5059e40b81671b0d205e01488169f1b136489d85f50a661b2c6c3802709ae396c3a28fb31aa63d7625e88229cb701cc71987a3012a156c89e4e559c6a423a3afd063211d11b61a28d532356166c2368deb092e1d7c7ae8d868ebf133493c81c30eaa39c43e9812b0ebe14a490f446d868a354c8d5859b08da361c26a81c31ce204ac30085230aef122c2ac446d816e46c21a2c46d1bd60d1404185771bde02846c38e55037206ec931457788da37ac7e893bd098e441c6c3446d8096435c72d8def0976125c30085230aee36c4236918e868b0d146f78e5b830e396a1a2c48b00ee07ec25d86012362148c8a285770b3636c48c783450e92000c3a08f8d00a146ae26d91aaa4c73c946d84fc38ace3f0a86bd0d71a16120c4d8802f0906014c0288083098a07ec63f8c7b08ca1f0c719837924cd435e0418d0b1b9a435c6f793ed2239435e6858dcd0106120c9318d5321ae3e1403c93cf24cf02846c35263810613142418f4125ee166c6d8926324cd50062b69400a6ff41e49bf4c63899606ec04a8c630ea5503e0e1923aa33f444c998874489db132c3e187c71c661f3c3f58815230616cc276518784c6007a2d4c487236e1f0c3e687c70e861fac029927f0b3613b42ec84ef0f9e38cc8c38073012e025417581b90b5237ac3d1855b1f91461e8c38d869d2717b42b385330d963f248cf80451d2539d673a807ea81b1c4c20f85d2a13b12ac84e540b837a276aa04ced50cad330633f8cc0a80b1a3434c861ca8031174a004da79b4e35f2a00c4d90971283e1bb86ad141d33062fd8cc0a7f70d741a78290a7e3125c87d53db8996414c92f451f8996147a9e6c533029617e42488556a53b148c94e45c78162171a37ad0c70de9059e0128166a74305e49d04b91a2862e429d0cdbf0e8a463a9cac7a726294e2e2fc8573271520a64149188a713136c27f51eb897a47aa9c3c2bd1d714686889818123414d4e1c0923ea137099484d443b884240ea21bc43b068610da9a8c23508b50e861d08792a6931ab499fce9521794ce674f90bca66b0ac415e8d52a65b499c6de908e9e47423c6de91b29a37184468d4503897a140a4d9c3b313652b1e1ba8f228b8f2b1c2e351a7892e469a942c5232509073e5cc81ce8537005c14d485b89ae216a851c5f321454ad605b92b4939f06a44e750a781d6429a98ac4091ce53dee25d8f7a81e315d407852e780724b9a144c043051149161bd9244a217046c8854c69809231a2373c4b70dcd469626e84bd016e) (ReplayFast.packedGroup 6 0x215c2d8847295c3087457083e3056227ca570c0fd043a0f9c2a6847f159e0f8c1f291b508fe28bc6fc8e5d1ab22b6625e808e9173132c45c4a2f976628ba137cad9049209bc15042678522099c56c4add8c2a0a2c8274ad98492477c15349f793f227ac4fb86a91ec92b46568864884e309c43224ad588264432138c27105492b4e0108b56959f180c5674ad19c4e18fa567c21d07ca0f9c07f85a280ab037c02a80ae86cb0d947e2481380822ae22d4c5a910252ae61ae8365221a02aa545c48725d12a1e1188eca945f2b6c567858915a90b9e25382e69033223443c82eb10e9101e36d85b7081e20621c8c4070721072e2d581ca843b32041c1821d06ba28ba51ec5b7081e48f24ecc3b71ec9275e3698f6d0bc926e645f801e916b22d400f486180c208c427d80e28c3726ec35589c488e73b1c8dc423390c21b4a10ec0f9043a03fc11987250e52168a119c21d0c3608cc4dc8a3b0c0611ca4dcc21d01fe0e0c2ec89d8843b0e0c91f821c88e72b6455c866115ad08760a7838319020a441968d0b06c23bf411984150c3628ec640821d13ae2ed423985d10a8a14cc3258a3c88e703fc07c872b25c211cc56e8ad50b6e2a1a239c66f0b3611cc9938d271c22028424380e1137111ce095847f0a8a124478e84730df2349c70880a11172368a239cae115162a7c569847315a12ed63948bb693af0e0c05143798bba176c6e843138da60a6643091b88467342c20a821d02ee495c4eb8c8104661c9c0bb861b043a03fc1898bb5096a12ac14c808f0016003c1bc429981fe275c64082330e4e05dc5da84ab096a0e0c10e861b0626342c0518e6b1aa60a641bc4d538e52153402a93fb0c912ed610e861b054a0874640861b13ae1ca45da4bb78a9a19225dac38301460aac19a82a90486394c23f86491457053c148431382ee34f41898f3893af05dc6858415043a03fc1c1814b24ae275c69e89d9a47e168a4ebc21d1a161054640814b0c3628ec9398a2b13ae3af40a789d897672ecc2c5858d17692ece5d9858f176d27660bb92570706038473589d9014628d450989db14820edc1008da693af053c4eb4c7b80be19124ebca2b02ee03fc93985a31a1610540a58a3b19020e0c6a989d9014203842d483410d2214ec4eb8c7b1bfa42847084d5382ee2e247354a2ba4e628ec33c872a8b5305dc51585a8946733ec66e817f1a31278602c818b030634ea4ecc4a50952174a4ebc9d9146627842d889d6946716cc2db8a329a1732041c18a2e8c3732041c18413145d088630d84910c5507ce110841503e511b6110846c99030e0c1a0868b065a115422280a3043a38549cf827104da4c641394a3d8c561912189c4ab062528c62df80f693b328f451885bf13b131fe366872a8ff304642df87f898f7349c2418e0e88db10542364a3b8d9a105c1b7427188261b3c138836e88db07bc0b6d37d02d909ce1368272843b10441c183410d160dbc124846d043a28be0a5845a88db0e0c196845d21260de2169c58f0b1a25ba10ec41107060d04345836f2482028c07f821d05a509ce139837885a71a44169854d050a4e62169c2850cf611b4320421d88220e0c1a0868b06de092416980f901ea03f492080a301fe0cb42fb82850cf61904970821d04e611fc1bc84b505460aac18a82c30b4628bc2d492210b1a21c2517ce5d24ea35aa515c58f0b1a28aa421c04122f9204e2d489bf0b1226ea2d4c9c7145e162c51d447382320dec3fc446d8a7640e42a786330e550de607e928285cf099c8c34167a2ba4c52036c265013e43aa02cc05906f201b42cd81671bde020c2ed8d0b090e131c957918a82cf059c2398d5282cf0164685816705b2020a0b3c07700b2342c1738dcd18fe059c9fe406d80da0b9c6e6846d01063d7c6a98e071b6201646858c7b18fe37ba236c05905ce373427290d7279a37aa036c2e71b9a059c70292bf04de3d640ee8c8118fa204a02cc2e71b9a01648c0808280b301b46a980592182414202cc05905ce37340b3805b82aa408202cc49d02ce01641738eb11b99016601e803900b2016c236853b0a1e0b9c80c8dcc88db0b9c8028dcc88934cc49fb406d85ce3734010816702aa068c24e806d1fd63e746b1434582aa00f4249913285cf0b9c6f783451bd61124041848108da354c2d48d87006a4cb470445a988920282236c3451bd6112486b846d02ce16a46c38037243916a622483451bd6435c17390371bdd112623682e71bde059c90484491a1616a482f8d528b530b9c6f7847382ce3992224c3451bd6120c224446d88fe11b424c84491a1511b61a28deb093a435a1a2c3451a16124c236434582ce0b9c6f791b10106121c1a28e651aa511b60b3847288930b9c2368dee85cf0b9c041837982ce4eba173c2e70d02361a173c4cb02ce0de46f58449090244746a993db05ce36c4253920086f3132c2f0816708ba0b9c8c5925f1a1611fc23942e782ce1fa43f38f850ece38cc7d988631aa636c4012819701d6480404384a91fea06e404a80272189059e0b383791bd5059e0b382e71aa6032404180b11b0e03146e68e391bde120488e803527b61f9c9968db11c66166c0cb80eb209a20521bcc16705ce354c0588d87018a373406480831c7237bc860859b06f213b60e1855d099617843a987e9101e026442191f486f3059c1738d530162)))) (q (q (ReplayFast.packedGroup 6 0x45bc2298c8f04de0fdc1f986ef26ca209c71982c5191201246028279030231340d08b9902a6381c6168bd3037227a46494279865e0cb454e8a911526283c54a426f8686016210ec1670d3a1a4c1d28279043a323c38486f904dd087664481a70091059e33781670092087420383a508e6068c164426f84de0ec459b4473865e0cb45848b07074e0ecc1d88b0a880f012420381a5059a0284618440782ee0d641ab834301420b846188b051cbe278c0408c0886870694024421d843a09e6197832d08e639e41d8827907660edc5484279865e0cb458d83c715250876197832d043a09e45938b1b15261c7c3928729165e2cac5968b290db61ab485e858d246909e610e84070b6a09e4371834308124d2459a871f168d09e633786ef0e4a1c5c32a88e916722cd4413856f217a09e414c46e3843a101c2da86e31d062cda371c71f262a3a0c5a445b58f561eb4424885f217a2cd43928b35153a2d1439489b30b1a2d02203c32d163a2a4438f87250e522c945908b23163e1b8c20486a90b1a0e3c8ae86fa843b01240fd832f065a087458d83ff16420ddc189c4350f76212436b421d809207ec337836d043a0ffc21a87bb0f6e21243d38ec7217a0c4c37787170caa23d45a388270ade09e48dc43139d062d1210ec427009207ec1ac8357069a0d6c197832d16122a4c10e8b2d07ee101c1898ca2880f109c197804903f60874305832f065a0fdc34e83570e5e1c5476d84bf05910c4e19780490b1a1844594421d86da1c5c3ff41678cde0cbc1968167084e087418981fb080e11cc041916f07ee32f438b8655104e16d41b686f70fff2cbc595933921ed1bde1b683ff086a1eec3db88491d8e42f447a8b47215e46e22dac32f065a239458d8b21164a42bc1bb90f71d9246e2239c32f065a11cc1d589de88e70cbc1968a91074e2a4a203c69d0d260694041826f034e1c22189c21d02ce19bc634842f0862020c1898407036632f2203c177085e020c32a8827105a38cc72b9011198617dc2038b4307e22c32203c2072476028461c43138106109c197832d07ee1c143918717197a0c4c10685dd153a2a445498aa1053242f2189cb1f26922d0210ec16706260874197847318d2184459483ff080d11ce197832d043a10ac21884070c0632f437884730f560e3c58d9349165511ce196879b10921b5c9218b20880f0cbc1968b29163e2d0436f907521790c4e0b38427065e0cb4377821d01060fdc0bb866f0d3a0d5c2ec872f0e2a06bc0d281990366304c6348c55197a01c472f912f0afe30e43a290b9240e32b20b3c31308e6020c1968407065e0cb438f87290b6a2c1c58d8b1f16422c941f486df0d52059c54845b5865e1ac41f38b1316562d045a383e90dbe2a740b3c58d02ce1bea2d4c58d0df511ce19684730e4a2c8c1f38b4488e70cb4203cb1d166a0f9e1b8934886270f9c197832d07622c745938b3711d22cd439187170d5a2ccc59c83130b5a16d43bf43b1874a0d5c1a6832f065a1c7c392872908b62d245968b23168a2d0c1d890bd153e211410d8ec724522bb21f3c3a506ae0d34197832d0df21bdc1f3871f0e52116c0fd847307660f1c5978b291526086c2038ae488e72c7c59089ef0da50f9e197832d163a0ecc593426f865e0cb479a821d865e0cb41d683bd163507ce20581110f4103f624388b881eb08740f986bd01fa03d413786970c3909ce10e845104e50dbe33e8f4684e708741f183e501fa021c07a80ff159e09cc0f983d307ce0e942d4847304df1af41f183d304de0dbc209864b0c3911ce36886cd19223074157847286f337541bc8dd289fb118430e446d9d86119a21ec6ed1ea50e0e2b9861485cf49141bd8e9684e71ca410e844108a20e0c139836f145615349e14273843a0f8c1e9885684e31aac369426781c22b6406c41f381fe08741f183e507a60e0c43080fd01ea099c0f9808f095609cc173827084e708741f183e501fa07cc04784a704ce218418c938504e50b9e02f82e7052107ce13381f310c203f410e80f507ca0f9c1c189f1145e13f4118814f0c920c740714267843a0f940f983e7138228b42c78a4083e7218407e821d01ea099c56783e307ca0f4c1c1832d087a021c0a58d4f1476021c60e81f324ae185423687ff095e12cc40941f3810e30746a189fb03e611b485690fb09b601042538ab893f727ec51a85f5281635ba51dcd6b029e33742438a24887b053c21e49eb817a27f221ec21d01ea03f41338acf07c60e0c21e92b513e233742288d59056209f4587443d8462087407a80fd04ce2b3c1f183d3087a30744f580d8887b08c410e80fd07c60f941e9808f095612f4070830b054909ce430821d087a0c6418e836f04e6190a4fdc9db040227024fbd2331ec927c6118805f06322a1c14880e309ba0b9c411426793e2218410e83e307a60e0c07e80f513ee017c18c826693ef0f8c1e9826f270a11041b749f1843a0f8c15e89f293df3db42f5485781fa215a4f5c43d13d5218610e83e507ce15344f785a910c203f44f785450a9a087407a83e307ca021c21e8acf07a60f9c1d2826f14760dbc23982bd183927be43080fd043a0f8c07a83d3087a0c6418e92bb13d709bc1b748618a9a08741f183d315c203f442b8a3b043a08c403083e70e56218427d926290af03d4137447393de27ac4f889f713f6) (ReplayFast.packedGroup 6 0x1a4c1ac8357069a0d6c196833309b20fd45e28bff2746306c20385130b6a463423b8bf5158a002c039810b09ae187413f84730ea606642b787dc8b6b054c9d18c1b0a5214cc6108817239a2fd2203c0b502a64e8c60d833d17fe093c5e28159080e16d429485330a7a30846f8881701862fd22dad18d17ea2b1426b827f1d82119a203c0b502a64e8c60d833d17fe093c5e28159275e18340618ebf0a9e2fd46108529102d0fd605a847f067a054c1ab835b065e0ccc1fa8ca50a661ffc2fa84a91d5e07bc0b68fa501f63afa1fac0b502a64e8c3508693080e1f343e3874f0c3a0cf40ce80b5049e05642da8beb18e20fd466545b580e216d42ae84d30fbd16d67d98c76880f02d40a993a3067a06740ac869d0d260d5c1ad840718ee332c0c385b5057a27cc55680c303ee310c57881bb18ba0664384859b0df22dc22dac6a10b4f1a4c30e44078d421a4c30e80b502a64e8c19e819d049e056420383f517d6177415e860d16d5101e0388c710aba0af423384d30fca1e8c3a7882700fe163c32b43f587ea0af44f9807b01861d1461f8e3324f10fd626c847f030e15742ee86f510161bbc37c83f5080e30c406189f287eb0cbc19683f488e7302434e8693065e0cb460d87090df22dc45cb83af17450cf60ac80b501ae054c7b8419d8d421a4c30e8159033a0c4419e43f3978a2ffc6068bf5158a1d4219ed2e101690c9626b87e4833b02d41278153033a480c19241f583ea3972192cbc5181a120c24b8a2483eb11fc2da419d816a054c9d684bb0956056434e869306620cbc196819d0e120aa41808a131412286c52086b1142106761608158816b0564192833d01060b04192833d01060fcc0ce80b50d421a4c30e847313e502d61278159016a036a0cec325067a020c1f98c6902b21a84349835706620d6c197832d058e18740ce8c5503ea1ebc1508c3903de06ec4ed8af7060e093457541f582b20b1c63481f5035e32f40be8aac833b0cbc19985a7033a4ad40b984a901190fce0ac89cf10ad0cf619e8bf1067a05643d7832505761a84349861d18d20cf40ac835706b630e45cf81ef18aa06ec1618af0867b093c1928be302b2215c6098c69057e01ec3a28e3307e630e426b827f067a06e43a38c54864b05640248ef3049e0c946628bc4864b19c4024824f02b21a8434e869301960b0c4e7861d16c21c246628153065e0cb45ca8bd6849f0564198832f064a0b0c12743258d421a4c0ac861d10ce02ec025815306b20c9445c80711cba3bcc23f8049178230e42398fdb09ae0a34236874d0e8a1d3c32185d50f46187c31586570a1a091c23486af0dba0f2c3eb84889173219c6098a1702b1219e349815902a6126c146861690c312649d4485782b23bcc6094855838626aa409c513234d1ffe26d8f808f6f15742ed880a8f5b3f6c3d5ce3513d11d8637c93648e8f00a4197833313a205d465e85731f66395466146f782f206ec4d546e38a8e1cca370c0c31c9916d60a991a88adf15845fd41598dc205642b787e90ea6320c26783590d4218ac37081530d260d5c198832f066618742da8c2d05c200d440a86e30372317c15484b702ea31347e98c930dee4ccc64446f78936034c9bd45b582a627f424d863e8adf15bc6168c830f8a4a2464484dd1f0a16d4155807b0dee30122b7ced51f0a1b842da82ab02a60d641ab8331065e0cb404882e1055212c403d8c05058a31f42b786f7191219c49b28a0b0766285237bc6e102a6140a2b7c0c9018a15ba371c4d1065e0ccc84780950eda31340dc8f4f19251b863708c8917a616d4155925c8dc3054c24b8359069a0a4434986168b6b16d41978331054e12ac86982128b6b028410941538cf6054c15582130b0319e4050456f80923222239c2bd1825093e8f0824e880f0af415d8c08816b02d405f83f382c631a21d8c85500f5054e33d815284f306a48fd41538cf2054a0d0c2cd09ae42420a9c0a1034232240a982770cde30e416684d721220bdc01480350f1a2f8c6568f8513a601ec60941a182a619bc1ac834d0c7a0a4402492cd17e20c940d08c0517ea09be000900e8343012413c83428003132441387e30d8e20c42508e33059a216c727809905f2485c20280010b7a489c370886682cf13243638e33059a216c727809905f2485c36d8405000216f4913886682a7059c0a981a104fa2f8c3a38cbd264230e426b8073065e38ec41388310f461d3c2ad856118aa2e643d28c691f66304a0d0c0490cde054c0b381a1043b0cb462841a180920d641ab834d06b6068410e826f034a063c6518c09233e313a137c21d034201241378343865a0ccc5c5426f80920cb4199834304de1bbc9b288310baa1d3c3f683b123823f2c0a58103001607143b090b718410ec60e28c1a868709f45eb426f865e0cb422983f6843b2fc402441a18092068410e8c1b04de09e60bb8e7484df1a7434983a50e120b24552421d96d2051c13e8bea83431a7434983a50e1201247bb88271e0e068402481a3031e4cc45fc41678cde322402481670ca6209c10e81a7031e323c9988c4c843b3224024832d18a20e94024869d0d261c240d0caa517e20b220b3cc89009201648b78453191e0694644832f065a0fdc1f986ef26ca209c41885d50e9e1fb41628c0500e201fc8c485812285054e197832d02ce3224024821d00b2)) (q (ReplayFast.packedGroup 6 0x2e2a1c3c017095a0e1c95b4b8b862a0a8a351c46108ba1a8a595cb2b11e12dc60e381f496d712cc25681d924a92d862438d1e845f2d84117823510e12d8600e8011002e006c45d822b244110f625a84b306c2104421e4b5786ea28d40f9825b111618d443a4b4992c618d44764b47858a38925a2c30d05452d0e1f8801d160d2d06230824d1266265459cc6bd0c3925c646d88a3133625c48b6892e966f125c3ff4b35896a4a2a597c4a700222cba599c0110036040c2a4810a87a70f4c1534b2f811e08ac0454b2d88c2117470f4b2b921209344964b298022005c7454b2788220aa2592c6cd0dca3d4a591c58911752c86486899f077e255258fc1c321112c761588908963715849034b138cea4ba23afc0350ebd2c36134862a9613222c32d8892960f0f841534af78d7a21ea578c925076624da1dac3b507520eb448743b592020ed44ab43af95e224041d7892495e30ea41d388fc957312d455c4aed95da23fc1e2894295db0ebc1d9890e942f178450b4aeba0a647d2572c87f11220ef443d4ae18cea4b6a567c155093a44ca562c95712660e9c4a14763807a4f52098c76302612ae600e82a6880f0e2420345a98d521b6c2d44aa5869e0d4404f82e08437105410d845a95433a7c23e4a9f88260c2c5494a9d86fa4d22549c2311e652a46213866f05ea2792000c67300024d92543c6e90e110d2635490f10daa0d2474e4a418ae6138c7bc4a3b9da610da51ac11108061e823fbc3050fed28be17a8432907b491c42243ed87da48fa3fdc6bf0ab11b261bb86d68d070ddc74a456f8b3a39da20dc16908360d6a2b4c3ed26a5089e1138f328a570e14187845a88fb1004219427386fe0f8c22d426184ba0a0208cc1190b6615a41bb87bb10921fec29586830da9080616280dc8393424c23e415d8dbe09ca08bc83d015d024e0498117039102c60ae8201016107ce364826103e509ce2c6856e827704ec1394a2d9d9a4c02515cbab17620eb45ce4a25858e474250dc2b900f513b6039913109d9285e265905309e120fe25d883e9427402416684d720ed283e36885568a0312bc2548500941748c48e049f1a2763a4a053c0a719f219e40bb80a719f2282c5078cfb031633d422986131eea125c0a59005047627c4398440784ca101a507c6091de633cc0e285230e9a4a5c2ea89da814f029c505c1f51d6a061467a81618a46180c0b0423988a640fa053c0a70471280e265911e814f029c67d8a0b038a3e143f48a030b1a4b1a501ca030389282e15b8238814f05dc05382399de633ca053c4e500ee0b8c33b82b70142029c82b8ce119ee132c9b889ef08fe17640a58e7d279a148c11c924d0aa11cee305873a9413182c91649fb894a12bc64a49f18b96108c92549ef838a3a8c8a049e38da2153a4efc6d10d9e11d24edc6ef227d274e8f681c493a30abc71549cf8c0a159c7e849c186a60d3c0fb418d8b1606324dbc589136526d608d84231c4d23a620884130551239647489b51b0223948558d7a91cb00444728e451a5526d68da88e988ba35fc25384ad11d123964728e5c935b0f9c4aa48f5894e12b441148e98902208c6c048e588ba35fc00880170902120c6c08e3f19c522e69fd8f548e8f09f43a34869882a07da433c40121e10a6e74990b709be0a6a42fc28d23b9215e2ae8ddc902f066c2b68f25214e07da405c2b100b11ff6158827d0e710e4636f83908fef0e1413282908fcb06bc04747cd87320a9c1258adc83eb07d46d282b101611e7606c93ae8e8f00a48a88ee31c9d1ce633991fe816302c467887470e7234e424384831b5636a425e921881631e746d587391a7207d46d28c470f9a02c46b887d78f6a403a3e6c1f51b4a1e746d586770e7234e401087470902403c0508da9106235c48f184a1059a40523dac67700011e7639c8d3900421d1c23f81f51b4a312c6249031225236a492d8d708e8f07d484b8da48e7307d47f48da48dc31be49bb41f58e72125c0fa93bf19e107d63a38da90cfa120c72e84651a721f0c06784bd03ea141c37084db1ae236bc039926b0c0236b23a3c67d09b212340fa8d39057a01c47c18dad08da01ec28987451d7e42bc6d747399b561ce46628cf08e731bd469c828d27f24a646d446f5851a031c8ee4643935a270c17a89b6826704cc74d90bc8b6b16341e3833c8adf0df435492368ad30ddc23cc1ff21e911ce10490f080ab0154071446f86ee08348778b5c880f107c99443f58b7e103c518923d0ffa21a21f9c169024f027c0f84121824e048209cc111040a04e21adc3e10f690cf635783390f3a1ce43fb885f0a321a1c37d4141828200ec01c85688283019c034828702810cc6241846e83eb033c896419d891611e205ac0b502b206740678153092e46a20cec0b5049e056419e81f51cba2f145ff819d091a11943e18e33066216d48c6433197ea2b1483e419d867a07d472e824f07e602d426e815901864e9c0ce8331065e47820fac33d033a02d4127815902a60cc4197847f07ea101c0fa8bdd06b64784370435b97a20d5c1ad832f06662f248458035179e05b40bb80790e8a38cc84789b5102907d623f848318ce11cc06181f488e7054c198832f08e632d486193b488e730cc0a98331065e3ecc3a28e3324f232e48f087fe880f2f142418c0c87eb11fc19e819d016a093c0ac81530d42) (q (ReplayFast.packedGroup 6 0x41ac10d818d17f20904285813b096612b4592888710e2224c1e481f31e2631e21e4c46108be3c2c1e486a48a17054c9a28c68831b063410d801d0022005c00d887f10e24884106850b02a64d145c68c688a17007400d8011002e4884285821b10fe21c4106813b0966118422f84ad1e162c94789889303e6052c63c450b8e0604ea0c6c21b027612cc00e8011002e006c285815b25ba416443f88712442083431d887b06da0eec40c86a70d6e06344414819803a006c0088017244204ec259846108be12b459286a511263c4c0f9859a8c77007400d8011002e488409d84b308c2117c25680ff0d72220c59286a50b16224c78981f31999142e0a5850a8c5f252c2d889588a1734f443843c98966006c37486fd02e634f217fc89310f607cc43e829905fd0ede35b8b24870f120c69242ffa17a223a10dc13b0e4a1c6c44688930cc221e4446846108ba142a0f9c3b70c7504f61bd825d1d3104ee09e8875027607cc448838710f2086c43f82ef10ee0a5441e421b911e2244354813d10ea0dec36a88451d8e07cc17f801d0022005c00d871f0e52224c9108a3d10e60edc8dc887d052a21dc31783c9074a0f14438821b06fe21ea317c6db0d520dec36a88471002093471485a910f6220c0808870870f0074008801700360ba443f871f0e52224c910888f081a0dec35486d5108a3b1c51e923d076e21ca178c48317e104ee448813d10ea07cc00e8011002e006c447837b0dae211442388511d8e200474782f124420e1c38f8893147a21cc09d887d23720ede2d585b11862221209dc89103e61c7c44982ff027601642d48c0482770bfc1d2813b11122f3ca0290f282771054008801b06fe0d0422d821b0d7e04ec0824387803a006c0088017244204f443a888f06f6224417f887f0e5e388c4398bd110fa0edc57283bf070e21da1dbc059086e11f4106887910e20a541ed8877049a21ea1c3c4a700221bac1ec90f301120b22178c1f30e521c7443f8893080a10cc5728b39111107ce09e81f310ea2244446887f06e61cb4399888f0bee1b5c4288e8f145e2bda0f9c1f305e20f8c624889085e30bc40f9837f065a04f417f846108ba116c1ae843d0d7a288a178c2f1166a0bfc16484a71cd90bc60f9837f05fe104c22d81f3027a118422e86110e5638840518640844f26e41db893e83e7223c43d83e703e604f443a888d05e221dc40c887b11220ecc14a887c83e704f417f888910ea2244447887b181209340f9886f070e0e945e78ae50766089c208887c870f223c1f3887a83e704f443a8891248a21141c3887706f621ec41088810c5e0f9c445887b064e22441d28bcf076621f4a0290f3052a21cc0f988789897501438a4bf18902343a5e7c89110f60f1c4384ac5979e23e24c8caf115891a8e4ca892d077a254231dc5b710e5186648583c5125d04f6230813d0d26186209ec9910d461fdc20984610022005c444861d0c761a2c033813d216126464c88891107b2fc441e49918d4626444488295189322343278876937300740088017003626e259cc4611671311e230845f065a5042621c901077a23f2578cbd315e120f641e887e98671b343964b0996122232351c99110f222343518b0d88c211745864c3188be1174092853a985b0df436a4c0d86fa0dd44aa4c098d621aa44984c0587ae21c25fdc26525552fe600e8011002e006c43f9221041e21ba5f5c45d090236421c7c6df07fe0eb41c7483d911e21f41bb86d507fe0eb441e49918c722222187c37708721eec42486d50d522652184c45f08ba049429d85f71f250c0648489910c9e265217fc30105c611844488309111a0a1444786a90da621447478beb17f2193c30e88770d7a0c3c17f887b10fe21e41b683bd08f92fe6230845d0c5618fa5f5c3010c76222257bd03910f90c2625a801d06110e1e230845d04b6097443c8e1f11150c06448846108ba19ec4468301070e224c33088790a17387c584438790ea19ec446888f248a214474788470f32118422f845d0e4221fc1918a2f1c4221f432386411d0e15342a386bd10de220c87f887a8603224433d888f0d521cac1c3886f0a162204180862f11110c0633d87330e560c0443c888d0d47197c44543018cf621d4230845d0602388443b8641049a2bdc30e450b911e21d4171847f10421a8c12d8878870f224433d872b0d9a1ccc22c8451003a006c0088017244221d4446888f248a211c3f986a905c6129c25693a7016a0e1c28588810d4613a443c825b248a0b8c427881d0d523a845f58bf88a17152c2a28883110a16242854bf988ba020c37c8d9f1bca382c2f181c30ea12fc623086a70d5218744c94beb8cf612cc2538c9926763f325eec9691272249c1d983e69303046c43445b38b6626025ebc6a924a21b6c20785bf273621125e9c3bd075a248a508c941142224c2517c37307fe0eb45174bd187fe0eb42194bcf91ce0ef44754a099a9e1be46a4443d882e10f24dac3891369102e0d68a088127102c0494bc18d660ce21f9c21907e52ede1be924896d717e45b54391897e3f8209dc2310275067626c819c84db0edc1c8422184da0882425c5ed10952ed6012930c80db0c1c0364bb3819a47aa5d1c6cd1a2d28161d98a04973f19c498f46e789561b9a5ccd3c31f11058e0fd816286970d2c9824b9785624be25cac4b5003a) (ReplayFast.packedGroup 6 0x43c03684ad094e1c7c27f80f5122e11742308e21031a0994323418d81424aaa07ac96b00da25a4354871f082e022407a8a93113a30b442287a7031a116c1c2811d823a191a0c6c0890966007400880170036088c11588cf116a05bc1368e2512710476230845d06a218aa07ac96b00da25a438f8967082e114c07a889d031a193c48140f581ea25ac03689690e3e259c256810f094e13fc4af84b308ba04ac2a0811d12b6167c476858905d6096c6fa8df905ce00bc8bc40f592d601b44b4871f12ce12b408784a709fe0224230845d01ea258c71089170aae08c408e88ed05d6096c173804b171208ce5ca808881eb01b4087871f095a129c27f80f5023a155a0c6c3a504e62a74493411d81120c6402f8231171103d630f806d0e3e191a036c96b021e257c04484b30022005c256896d00da23b407a85cd12ba16c408e896312d21cac354831d0da621147638665064e48f48dc8917119e0ff449c822322162a941f9809f08b601ac1ea8266823b03d44b6895f12ba16c44b586db12d20dec59686d7122e2114206939a81eb25ac4b686db12be03d44b1896906f62cb436b8917108a1034763870d147a16ac61888ce81eb25ac4b6895f011200740088017003625a439586a9063a1b4c42288471d8e20043328a3d122e233c23d822318622a9422d85ab074a46e42d4893907ae22d2036c96b12da043c4af8277070a06344b38153169225a4354806d01ea21147638665147a245c84d88ce81eb42f46168927113a047407a406d92d21aa44ae823301121994193891700da233a0c6c10f0cde1caa087c10f031a25a4196896d07520ddc1be8371128e227449387270a9203d44b5895b023a046c4ae83f5119d0ea64b3896d01120ea44a38319046a1c9c1c2896b0cc2245c209845b0c9e240c13983d517b90ea64b4896712da109c39686d7108a21443d38e8f08120e941d49353124d0ea61d4893912da0ee44818295122e2c34332896287530e9c1d489270ad2240a204c40508660bb4179891712060a547398938865b043c0c689690e3225ac39089470d520ddc36a88470f320bfc59c90fd124d0bfe586863e831b25a40878649021e259c476818d128e1c9c390896b12da491436d88471002198448b860d05fd0c9e20785bf24790bfe2098089061625ac11a810f12ce0074008801700360bfc32786631206020430b88b50d76440c4ad42ff811208d40088017074a2a4c0358b88831b23b41bd810f12ce118422f82f5016a0bfc4b586b50e3225b420286d710a23a3c21993c30d4a1bf40c683a50d6a0e9c543893885ff109c1bd896708c2117c377924518661cb442388510f323a3c51789390dd63a1c62386bb124e256c1de8bc0821f043c476896906f61ca4391871d128e25ac4b684050d521b544288e8f12c20c9c17f410f92d209dc5a4808908be117439487230e3a17dc4a3896b12da0ddc35486d5108a3b1c9158665122e01b446785bf12ba150c29e853b113a256c087820321f10c9e3378ff885ff10cc1de818d9672249a09dcd0309023412044c18d0c3e022409d87190e462c2210dc32d0d721a920c6c18d02760224391888c831b222c044813b0e32118422e88930cc2387c43c4089843621fc044813b064e1674441846108be1c0437e818d10f60db417f83a710fa0cbc20d8e870d4a21cc44986d1110a1fe444742ff8276022437e87010e0a0bfa193c089027612cc25388710b421adc38286fd031a21ec1dd82ff9032054c05a93450a1507ce1dc88fe831b04ec04486fd0e02118422f832d0d4a0634291916a831b12cc25380f91cc5022609d8011094e0634045808907e2086c259801d08be005c256801b08ba21fc9108409111e1c5c36281f310f60bfc19390bd0dd2106c14a88450ade21cc2e988791d02220c9298b57110a21bc2a2883283e70634204813b094e0044044808b0e2e224c10d887f07e2223c00e801b002e488435c80f902021c2443788830db207cc9274409803a006c00880172442086c09d9345081221ec19686b9164a1cc2204c21b10fe223431d813b0022129c045808907e210241d386a78cee020a0c6c18d003a006c00880172442086c171813b0c7621ec19686b9164a3f5231dc21b10fe223c1bb813b217a21447478e23101a21cc43e841b10e208341dd84368c5f2a1c153450b810619dc446440990fa223414a82ed10f10e4e07d90bd0daa1aac49442ff803a004400b801b05fe48820c6c4090726063409d84b5003a06940c78fbc881304ec0c683f1059107ce20288451d8e07cc3864393911e063409d863b08121c0c1c982c9120d102625a8b4287930fc45834393831a06dc0ad83c90c76142c09d8b25081212cc543870925e61b6431787a910fa0ffc1c9462f86ee21944238b5d0c5e2514202870d0b5616c4618893a8c5f1ee443283ff086a0e9c31781f3237118be49a810112ed102609d8b25043612cc4ac86a7036e056c543870925e624dc36c840907261ea443291b90b5630c431747038e060af46a34703856e0ad46a446a7843604ec230845f07e23c2c4808c61056e300a31dc18d04362fe407d80f9110e21fc09d8377040e220c43d8b5d10e61aac423841b0f3221f41d3833887930f2409d86b910f50f26447813b0e061ad4353821b217a0dc4423879905920ce448483b912a10636008801b031a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x117c140426d823603fc60480fb06ee1b5408781530d9a118422f826d05031aeca0286a484db03ec08d80ff18121a0c496423388ce399c95c410f823603fc60480fb0e2e118422f8233021e1b044c189931c3a3a1c2c486d713ee24fa087c04d01f6046c07f82330112043c42e879b1092098487f90bd114a089417180890c7219e447b82ef121a020433142618d9224c2087c0fb023603fc0268233181218e4087892b11ce162417782e91eca23f448882951245043e1f3898911ee162417782e91366043c4864233981225cc4948377267d03fe08d80fb04ba03fc080898304c225cc1bb86a90daa211442887a71d1e0e3c49f86eb046509864c986ab06ee1b54422884710a21e9c4008e8f071e38a449f86d904670f6c87988d7027b081c87a40ff84ba264c07d871704ba046c1bb86a90daa214474780ff0ff6054c366846108be3a1c35286d9027903fe1bb80ff117e11e4119425d8d9a5014623413d827a24f444f88bb07fe11ca09ec6a906ee1b5c42388010df61634458889507fe083c878411b81f61c5c02686cd133e262c1bb86d7108a21443d38e8f027a0974130894307fe10d410388df08460f9c4998c470db21c3c08d42618e2e1b343758c4707ce24ca12ec71705c61b3404483a504ba250c3758c4712660ee41dd890f1c2e231212ec3a704b32ce4499413d8e2e265208dc3ff1d9e10d40ad81fb040e083c46f93ef114d03ee0a980fb12ae09844a840fb92aa01344a8894f0d521bbc366846108be1b4c423880102361bac7438c470d7624944a483710b6a22cc1718089056224041ee8e16809b054c03684b3094e118422f845d009a253c4aa80fb0c5a254c13089570d521b4c423880102363a1c35d89490b3e162431c867b11d637d4241813c8237255c59c8925126e11844db900d129103ee4a8804d809a260c4c4871713161aa41bb86cd0daa211c42887991d1e2f4449e86eb188e24ac1de9242809b01b438b804d03f61b34044846108ba081c107825911ba22942118309023625f407d862d133211ac33d86790142198c6f981ef069617846fa40fb84b2013410788a5041a230c07d825c84b301341078207041a054c38b81fb0d9a0224230845f06ee1b5c42688510f123a3c1368313064e108c1bd870f0d4a1afc35d867b0cf2028433180e1009602242ab909500be096414088a901022caa1bdc4230cf619e405081f7065b046c2ab432786ee1c5c25984ad11be173c5e8903911990c4e1848541112d09b603683770dae2144747884f103a211c4008845104a0134103871708be117412e862d04da1af42a783091066237c46888d9119616ac2c483bd0bc610cc7148481068e1a14311426d82a61b34230845f08ba1a94387919684bb1c5c026820704670c9c46b404d82a601344c48377130608cc4b786ab0daa2144747825c84c31ad4592425d886e10e438b840107fe262c48d893d077e0a54483423393120ddc230845f076e1aec4c58e870d5224f436a8e9f17a1013638b804d06ee30341b6899f114a24c408c89410dbe0eb421b87b9100238a407f897282331b343758c471325013638b804d086e388c21c83a508020ffc08c89211192244c1e086eb21e622b208cc06d0e2e013421b843908020ffc08c86d7109e20741fe8e2302a61b34044830d046640e446683092216155a119c45d0b5617a424084871b9e34345b590b116510466590810f923e0a544a0404d80da1eec42486d713261c5c3dd88490dae267c3de881d0f0e11743168999009a043c130863911ed043e24384830cf2377a026c0890c7223dc12e804d0502229424382250bd61634461406d821e01b41198119128e257c4b483770e2e25ac13683130dae2144747832d06f6233c87a83bd01fe249a1bdc10f12be01b44a38233023225a438b896b04da0c4c1bb845d0dae0cb4427881d108e2004354866f10da022425984a7003a004400b801b043e03ec2d288b50b1a0f0437d85eb0bca378436e84c71b264b62196c01d0022005c00d820d01f622d2189c96912d6251c1bb895f12b616245ae884f103a0c4c10388cf064f0c242a7431392be117c22e85e50b56465a136c559128e1c5c4b5846108be09b41de83ad124e24e435f8e8684db257c4b489470e2e25ac354889d185a2144747820f06ee118422f843507fe24e474386bb12c104660a9894712be25b420289690e5e0ddc1368119113a083c189411992be25b404484b308c20074008845f002e12b400d832712b603ec2a088b50b9a257410685b10232166c4678f0b043e31e2193c377080a0074008801700362d74237884510a222d474790f7040e233c20d9395127109b64b6896906ee054c259845f095a1174136832712b62d744228e81065a03e449383a71272106c2e988cf106628c44ae432d874a12cc253801d0022005c00d88b50b420eec1d5892712721ae45434327803a004400b801b01f603fc45a83bb124d09b6230801d0022117c00b801b0ab21adc50786a50dd224e41d383ab124e040445a423380da043c398823300da043c399423384662c9435a8960846701b44a3896708c2117434980b505da245c710861d0c7d01b6036871b00da1c941194267811e198a119c96d12ce08cc230845d0cb6387c4b1423392da259c330891681eb03d4044418d86162e2a036c08900da03d6185823280db) (ReplayFast.packedGroup 6 0x47602a8679009a04744c989950d5201544cb867b0da6028404480e1108a1e9c09b801725dd04de31a8287131e199448e82e1255610644a8838f127d047602a8723024e19ec08e4127809a117c22e9197011212cc25687b30ba504764c9806d00aa1c944a883770e46260c377804d132e12cc22f84ad08ba15642a788330b56174c08e820d117e03e420d8393053224fa08ec1b9080a0ddc22e812705620472093c4391b9e1ef42409238823b19bc32a88271c6648ec2c088e480ab0bfc324404d80aa013417f8055009a192207fc99512a2264c45088bf06ee0f04104834881ef118422f821a80ab0154049c6b509f9015602680890966118422f8093066a015439080f7074a04dc08e899b12aa267c4b9836d0d763a1c4a083f7045a152445285f7140a2b1c07f861511ba049c48f411d81ee0e9408e413781ee0e9404980550e4226b4026809301ee1acc1d2836d026e4cfc4cd41378126015407b8137074a04e41f3836d0d660e940b488a51da6022407f8433123e100c46e85c9221505a61b686b3066a022487f8799067a28ec50887b90b1e080c07f88c311ba247c2e483f28273024c02a872101ee04dc04482e305da0bd409c891f11ee09940d088a502d23a3487f41a180be47ca0b4c513074a229456388dd0612155209cc3a507cd04de1d283e7133d03fe176847c81ef0134036809300aa1c84230845f01fe04dc4ce899f12ae0dc41f390bd074e0eec4228851128623147408e8f0dd63a1c14a90f30d76248446f897505da100421c8203114e04e407b854312fd04e62d59038826f1c8419a813712aa0ef4306845d05560224008801b010612042438d15027225cc23685491e9a357209cc0110036144c75341378d620cd40448017095a0f9c1de83c715e222cc375829521e608b404080af122a183406f80db05c60c44025879f158903fe026809300aa1c8407f8137023a266c327890c826f0cd41e28c42823b0f9c049411b9c420a8a08cc307054503fe044899d133e255c487837705e60ee4126902900b223e4200830712410156049804d00da129c25684ff0e6601544ce899f131613a43568371217a211c42787990e6e04644c58417011212d400e808301fe243c57683c30dd632bc46281690546237c54f8139114d03fe19a80890022006c18a8a930206022418a8a930022005c12d4055809a1ccc20b84ad094e13fc04980890022005c02a898906e242f4423879901fe046c18a8a9324860f1c45d822f0395046e4c3864f120d03fe85e88470f320dc4358811880ab024c358804d00aa266c1b886d7108e1e6408c804d00aa266c036809306e21b5c42787370e660cd422e80ff0902121c08d890b0c32093468a88f305620a3402c411b80da121c026841701120c5454988a3026e236c111845b0a56047202ac04d0e66105c25684a709fe024c03680890022005c274811b0342020c1e383b3078a230c4a0890d045602043758295062a14ac07190f300aa01aa0d0c4e90e6612cc253845d08a2114c0d083e90b4a230c2c68e0b1bca120c1058d23029e22920d0c089094e00443f286628237024c358806d217a211c3cc837109d2213c39b80ff02330e9419c40ff809a1ccc20b84ad094e13fc04980890022005c04183c707660f1407f83151526046412d88b08233118422f8e870d76156207fc089096a007457688ab0dd643cc15188c7153e04e444c4093809a01b425384ad04b203fc20b872109fe024c4978c09125624c427486d3108e213c400881d0232046c0448011002e0c54549889b034222bc12dc22b03970204295806b01c506862c6820b0bd504660d083e907aa22bc491858d13b1024e256804d094e03fc39084ff01120044049837f014503fe07f8b39124903fe59c8931167203fa087c35107022e6207fc259023201343998089002e12b449781a101fe0f0457888af0dd6107414a90f3045a020448880af1c320bb4473825b05ce012c06d85fb189503fe49783770d521b5442287a7011203fc188805905da244414a810e834324bc08dc64f11f9046612c8b39124a0134497893118120ddc36a884710021fcc42287a708c2117c08c86df12463a1c35d89290d0e1bc428c4119874a118432788fd0c3a1aec4949103115e0f74087c38f124503fe498892f08c21174473864705ea388448880fb8d520ddc55086d48127114422983e307ca099a026c71f0e3a03ec08d80ff077a0eb4026893102322502026c11b01f603fc1de83ad0782043c1df804d085e10a421683a50cde09745e988fd04c21bac20e8e2521e60a54422815b119624443b782e9012606840e5871484bb1aa412e86d5108a3a0408086a908be11744c1893f0dd643cc46b826d0b12275c92985ab106625ea136c089120a0a5448c82e91c3223ba087c6cd115e22c43758c47117d03fe08d806d01f6013407f8c09021e09b41bb8281267e24aa140c0fb00da013408d80ff021e09b41bb8c090cde1b5c4228847109e2094400881d050221ac457820d0b1a43c443385eb0df60d1c24084e70d0a1b7431190de850301b407d804d023603fc087826d06ee1b5c423879918120ce2136c4b3094e1c5c2d2866f08ba26244618931041a16341b6826d08f210d446e84010612247c4be8b2d133211ac1ca8e0084db0db43dd879b178208ca087c6cd021e09b44c9815308c2)) (q (ReplayFast.packedGroup 6 0x47607a8168812701540318089096a007408e8731031a024c026808902d312745c4411d812603fc09c411b869a02d4171845a8127006c02680930a8a004429f81048127013404984a70022023c155805500c611fc377811d0236072c26381690cde4dd4277411b823a01542598063095a173422e804d011211fc08d821f02d219bc2a985131e3a445208dc11d0966046c0448093018a032c05984a70022023c00d816f03e508062628485222a1fac289874121da04ac8bb41f380aa12cc03184ad0b9a117402682ab08fe1bbc0f982011a4e33f497592ed00ea1dfa100c0550966018c25685cd05561bbc22e82011c1e19dc842420180aa12cc03184ad0b9a013423f845d0402367433b851f1b890806026847f1f5907ce6dc8dfd1b1e19c428f41699efa022208ec0550966018c25685cd0236022404980cb0166031422e811d1bf637cc6fc8d8b1a1e072c266802f0aba01cc0dc8095026f43643a9411d8126129c008808f058a02240318055096612b42e6811d0396087c08d8093002202cc00d90ed0d6e2a1c3d28edd20c104760448093018a013423f87851a49046e008801b1915034622e80d11a2637dc5de8d8e81ef03dc04440938126013408cc089093a03de33d905681270154031809308b21cc202ac01b00aa047402640558232046c044822d010204dc1aa805501ed04de08c83ed0237046c026801b023b153400885470209046e08c86b90b320fbc25a801d0c5d0466026854d0022006c2a3810882070c5c5a24093809a046c04440638e2e040c36686e501ee013404484a70022024c031811d02320b8c050905701c24fec04781fb0322089410c8b2f06b615bc4b881370d4d046608e801102061b3437280f7009a024c0448063094e0464050805920ae03849fd808f03222cbc1ad81368233022425a801d023104de1d7893703e6248a08ec04d0126022403181030d9a118422f811d05c602d4785411d8112129c00880a120ae03840d4808e8237127482b40938206024c38b84b508c2007422e811b0c81040e04484b5003a005c256811d0206020407f905706060aa4712841b015e063c06d4103823a1b3437280f702061adc09b412788be11742a9823b024a4b9429d41038e321b3437280f7009a12cc253801100361c242d0854b02050476366804d08c2117c78580b505c602841718089093a080207fc49d009901ae1b181f880bf017c24084871a41017e1c38e0c80ab022425a801d0dd2198c18182a8809b017c02a867b0126129c25688230112013407f811d171201ac00b8e84823b0224008801b0c221cbc118822b020503fe59c805480d7017c31c805480bf01340448011002e049c10d805f0c8e03fc396872b046a05a4035811c81ff4d7c02fc259051e022402f821b024e0154026845f08ba03fc395822f049a17dc35d835f24f9096602a821b024e0134044846127f645d4126c72d0e560e149a8422f81121cb4395935106ae10f210dc22f009a0154126821b11f6191c479808904b20c2c33088e284b3118422e8e1f063d09360448461063245d4396422f8436013404484b5003a09dc9af91910e59086e02a846122ea049c0268089096a0074396872b046a086c474852a84370224093804d0e5a1cac18a821b08ba2e6210dc35106ba4d420b4c46108ba4e347994127809a03fc396872b024e05a41f48089046a11442208273166505a6396845101122cd45fd89eb0fed049e02a84612786169c02680ff0e5a1144220872b011208d402a84b50966118422f812707d209cc1ea86ed0d4a1aec09bc0110036042a093c04d01fe1cb402a84610022006c59c861d0d762ae41eb810a823b02243068b8881ff024c02a406d859a41c202ac06d0cf20152036c11d009a01b404484b5094e118400e801108be006c22e80ff0d6e086c09381690e62054c33d813720ae2a3435286e90296068c081808f0ad2191459682a882d305a407f421b81fe08bc367863f0e46086c044422f845e047407f86b7011212d4230801d0022117c00b801b0d4a1ba4785881f1d0a053c8308e19054d08be0a9805484371b3c63d8a0e82d31c8c02a41398cf604da093c0ff0e4a015207fc127009a04740368089096612b407f872b0e5e19bc18e80a102d204dc09c854100be17344c08997132625ec4ca88f117ae235a0e5c1cb131a16cc47041cb839623542d888d2839716dc2df8978827301b4026812701fe1cbc395866f01120c740508169043601b402680ff0e5e0224395831d024e19bc0508169096a00745fd8b27027105a604484b3094e12b400d845d0446114c11585d302de166c02c80830b4a12045f58e011b760b345054139809a03fc39780890e560c741c284a70022006c331845b035e023c139810281ff05a408e8549009a0474093872d0cf6184409b804b01fe1cb433d86110112198c0808139132e264c4a8892d1c3a101481441398112020458e4127809a0474044812703961cb409c821b063604dc02586a3020203fa10dc011002e01ac9cc8136827304e42a4811c839704e40b4c72900a904e602681270e560224397831d026e0e9425a801d02722a7c5938a92827312cc39580890e5e0c74008845f002e12b422e806b070a116c1af84150ba6456209bcb890111049e02686110e5e022411582310036115c1d2801120c1047608e8611024d) (q (ReplayFast.packedGroup 6 0x40140ef9156863b15742ed8f2123810c6e3d78ce6862f114c9504313829208fa187d2f706174a7494283099dba039a181c55b20050c0624e87c085ff429c1b442f1893a0152173c51b0a423d9a169c2c515a5018625f806085330aec37c9408852f0b041cc91ce85031be48fa8f2b0fd109ee29a92e684eb3d6c2cd4273888a4402136cf5b00c61d8402c426799c23d6c67342618df23c9a12ec00d1e09096e1758b4c84b317dc4df424d83120f448084235831205f467a4231976a49cc13d41f380ea433200dc1f300363f946a5422f8df21eda008c011202d04860088120845b004456a422b80223be2113c0110ae1089600884b881e70044079401f8022007a10fc18103e907ce9fc801b09ca3a948da418d851a12749f38e8482df0064074933c803705bc732801b02de217c0c641cb87f649b20b7c16f018e0636662821b1a0505be0b7821e82e745848b186fd1d5616820b7c01b02e6139407080210f2a05bc6eb867502e635fc63282b504dd05be0b984c5031a120415a9274803707cc0b78dd30ce2373c96c801b0fcd05be0f981cb02de3d6c03984c91e5a07d209bc073026e384a0b7c4c902e635fc570816f0fcd072e0b981ca83e707cc10fcdcf043712048da4219856209ba0f9c67502e6072c10c821b18ca07cc6eb421b82e6288410cc675099235fc6be8f3b15c10806010819701d6053c40f906083fb053c5da41cb8992072c6f041f39eee0ad43da418d831a35f20e5cd83031b384c6de8ae082e71ebc340416f9b06006e998801a82d34cc40fa415d9712399209cd3e30f8504ce0c58fa68253063c92b4127838e13540c09088823b07f4103820303fe292a08dc1b1203e15b408941198142363a089c01101d600940b790a703ee0a5c80b410185e237cc2438d0c81ff19cc50940fd9b7a503a07dc381014503de1ae871481eb0c6445c40d186ea28d43ae40938732064c96282a88113122c8c6407d85520f64151406b87d6116a031c2bb101501860da8c9480ab180c78d404d8bee3c6a00ec21f2009006e7ad81f4802f061c58f4011809a004402a80170e66007403180550022022400d831106010076008806300aa005c230845d009a1ccc39686410a9a38844a8899513262284478891d08020ba407d830f074a0f041d6820300c224fc00e88d680c3018c4dc401d8dd643ca008c04d0cf6004400dc61102d1004602a80170112013427d845d003a3c74008867b014211fc337872f0e1640e40b4849d01ee006c27787ed0fd620e43a0806b00aa12cc253859f011211740958225023a01846cd919519d9018607e885b1a21006e00b80550e5e12cc253859f009a11fc030811d024e006c6cf4061811202040d480930105006e02a84b3094e167c044801b0256089408e81731c22348c6e381c71ce1007602a8017009a01842fb872f0e1e19ec04484fb096a00740b4849d01ee02040c881a910a50186008867b009a05a402a804d002e02242ff872f00c2087c09c4061896612b42e785450475004602a80170cf6022402684fb014211fc0a9866f0966129c00884ad08ba144c2a581690a8e14fc24e872f01ee1b3403585cf0e1e075410c8f53011e1afc1628b4700c20164041807d222901ae04484b50966007400d9039054e0aa4040842105c208ec0b9806a80c7018c31b804c80c7018c02a80170dc60132031cb3900c5024e00b8055076a24dc4a183bf11fd018e02a804d002e1ccc2a6801100360422030c01700aa264200bc06100c6024c026808909f6152c31e847f0e3e0c740a9866f01fe109c02a84b3094e00740088017095a006c31980a101ea1694080808f055614fc24e81690b9a088c223845708a6072c094859b02260da413a82cb01a23e62089c093009a018429f80ff0e3e022418e81690446072c25984ad0b9a127427d847f0cde11745f98cc7040232ea080c0930112013427d811881eb0224049831d009a08ac0b44093811212d400e804d01ea08ac049919102d103d603080f50d7613f207ac06101fe01342a5805500c61cac04484b30036228407a822308a605bc71289b91306264c49f822702b903d6044805506020c540b4804c8127022418a83e91c2d018e02a899f00aa013403186371329018e026806100aa152c453837d0dae0154030804d0a96229c29f897f01fe262c427873700c624cc08088c504162eda031c055009a018429f897f0a96229c08980ff0e56105c366898b0112018c462822b012603d41f4852502363d4c4ca870f189503d602a88f91682243a049c08900aa03fc4c58061009a152c453853f12fe044c03188c504560c640b4406386fa082c099406181ea018420b818d0112004400d80630125063607a8061082e022425a801d0022006c1188a93031a07cc1e9810a83e7022411880f5096a018420b8a93031a00748b3418d8022006c13983e9021505a604484a7095a208c0b441398aa64b94618411d823a25d4462858b131504761698b23116d018603080ff8112013427c82350239024e008801b0212024c7b14061809a015404480ff031a018411881390e55063604480110036018c044805501fe1cac18e816881ff015404484fb0e55024e008801b0ee1018e115810480ab23d402a8063031a1cc404984b5003a0f240498089096a007407f80f7027202040c88fbc831b024c044822b009a) (ReplayFast.packedGroup 6 0x1d6c202923a887310e46c091bd09f7202427cc5d51f411186223940e8873157403984d5262d0ece050821900be118470581211b3e00d41d987570eee1d4c3e28de509aa01cc23384650a2611fc27c80831eb610e43ee44f98386053c5da85591b8e17643b244618142086402f84f91b32048420781c308c213ec04144fd8ea6026227dc40f05620b147ad8dc303e213ea27cc05f0142086427c84fd0a16020c222c6731b023d6c22281f11aee05f40d78a888a1736042ee855d056a1be41308189085e4bec40481b9080a1ec41e6838d25f913f62ae813689f705f40d78a80882f1ccc20b872a89f30864090c0c5004218440aa849d1492456c9c1850f024112e62ed855d096b01cc5c84219896a19dc05084b909f2306410c8d3489f312d4273c6771dd6017a266c663078512e67f284b4890b176c24244b580be02847f48d3322be35aa09ac55d026911e623c8d96896749e4256c55d088d11763a685d508ba44fa1ebc4d507ad129e398903d084608ea242c611146d11f633b85db0bbe31bc10c8d8288f70ebc0f889dc88f3216c2de923a87df176c1f74473a31a437475e446f8e6610ec398413383163964099446b96a60ba45b2446183864bea22fc7fd1b3d0be6269827d05f1117637786f9207e114c041415786a6055c55f42f99c76420c8e2882a826b01c409a81c484731c44398413589a6412202fc1350472017c10d8df705f20d146628d1285f308e417c813484df121c9c84239826a08e402f826f1f5e3fb422e90a1090e2fbc1e2445d9f5e287c677426f826a02847f28c1f078a34da11cc0a10472017c09a826f08ba368c5668d2688bb086c22e84910cee117c30884870992259498e8bad0afa445222fcbef078a33ba0a1c491028614dc802445d9a422b346ce426f843600840628acf02aa0d1424e803b007232e465d814084db3ddc3c18256847304d402f80a104723fa460f83c4847319dc6d18d37056e3c1c77b82390b3504660508d3680bf04d402f826f0232057417881198232363c6ea83791bfa19c48c48a170fd236e476a826c84df09bc050805f05e210060708e6484df04d4050826f18ea36141e2c677043109be09a80a104dd0ede1668ca884df19dc15883930bc233241378da2875700842e34393856220a202fc13500be0be67f28d5a82cf19c496041198122046202fc135009219dc17c80a101be017c1c98491144e0eac15b848700f62fbc677874d0e8a0004776883902cd0e4e33b8317064f180c1648393078a27ea02fc0a104360edc6b4832705e2017a1e2c70507d21cca17cc13501420be21d5c48719bd0be633b82b105f23f9460f87d6872712444ef876323ae14c431386251e161ccc220844d08010c5e15889f485f3368c6c28d3709924a3209acdfb01423684039813505f2182c22e84bf03563ebc692867309ae40243a98ed50fba156c20585a50b361bbc78b41f983f21cd217cc13508ba05741788135814236846fd8e1108ba0e4c09a8d25005219cc166900923ce1d4c3858ed51f420c5c04141359c2200840628da109ae37ec166867300e628048e3859b056a3e8498b89f5106204d414a84a10322285417c83ab13850e4e708845d014236846fd84d70726349480487531daa07cc7d093231b910e4e0508dfb1c2211746d084d700e60e4c724803d092a04d4100cf5b04010e4e6d08e0d09a2379c158849d029e117c2cd86f9085e06242308dc9026a0e4c0dd8753078a085479b85d91efe1652230c021032e03ac830906b051e185a22fcde71b420b147ad81af1b9207c40be81bb150111766fd8fe91ad9115e91d84478eb60c92222cf5b080910f606f8a36887304d42b18dc6886f062c18e44338f5601ea1f9c49107e60ff220ac9e508662a4420a4433943a0ba4500442d89863c6214dc49105350e8634d83a086f715ac1bd4145828a49ea1b2c35906c90ede26283b6860b0c145fd41678ce6059a197c32f174510a624889ce853744ec14d43a18d2a0e8220dc4c9173d106622c873a864b01cc192436586c60d9220ac2eb13fd104e5b08e0a881f006c6ef440d888e115c0aa9146877b37cc6c483bd1b9d0df66aa837d1be90486090853a881300f42498e88880b0ebc61b8d80880300f41f9849307f90ffe4ef83fc86f30de42ef933687fb424c86a836887f72d7c5ac83a716c50fde1fb8ac915360ba455d43f787ee0bb41758a9487ef2a3c17a8ab487eb149408343f38da24b8a1f7c5df1a0d0fb6014932c87d717dc39543e58bc24c92068c20301a10f760a5912287b700b468043d988b24b5a1ebc029002d0f4e2438ed887a311fc93f43c9a3de49fa1e3c14f07710f163ba87730ece38cc89b43c3807a406a1c3c023070d0f06013921c877b132c6fa8aeb1b650ee675c82550a2621021dbc4c70996367213dc1d904f50ed672e8cce872720541d7821b0726379a1d9cde5211e38421d7c1c316e10eb60e88128875342c49474395a2263ecc0fa4393806a086c847876d1b910e3e01687cd051615cc2928691067e15e4075819902150e1e075801e86ff0604053437d831601621bdc6fd19310dde2b0859286eb158c98e43718aba176c5c8418d8cf606321aec67b13b90d6e89892c28697109c39942398dde08e21a4c47f068f052c2919018867b06e494243398e0a08e2193c2b7162505060a090191e06)))) (q (q (ReplayFast.packedGroup 6 0x4540908059024e12e420d8f5b1ae5049e2ed855d096a35ea090c6f9097235ec0c48671063904566e880a11b1613542ae80f70106362c192875b0ed6218c08a40f78aba46f46ee880281df03dc02f800d002e048407791b508fe121c1a38d108243017c006801701ee03bc2ed855d01423b6424384b519c9043615d927481ef048400b40ef824203bc08681a9014202d407b410d8142362c687810100524394719810d022903be02c86110142362c0908d0f191a02d40778127097e06ac0b9868f06920aec86d82770922185a093c12700b237e437c82bb269d049e23f90250a2637e42ae80a11b16119c6ee87c281df343c0398df30202439471987cf102a44942dd9206802f003402f81270286005c6a380ef19aa028424383ed1a5903be10d84cd1aa9005e0a1805f024e03bc006801706d50dd60e18dd886d7038c1ba816106fa1244338836b1da2289a1becdd307a633fa1bac21b06ea05846fa4375803619c41b540178286049c02f80ef001a028400b436b830e177c26392c0802f037c1e1821b01be006c6c4821b098e12740b08df50782005a0a1c611028603bc22990570679050e077800d028602d419c84448287017c00680ef024e050c10d8d5482870ce405a8445043601c41b88df4824f03bc006805f024e05846e88d571bf215740508fb31b1637743a24127801a03bc02f8143024d0cf60a591ca824f355c68780a120ae362c0148127067237e2093c1271b6a064e0c983dc82870034077805f1aae0ce40a142d9894a12bc20541438142362c6fc81431be602d42224143806a049c6da861102aa4a6c0dc8fdd102904ce3388a3681df003402c805f026603bc33181430ce20b2415d89f48287028433180591aae362c6e882bd03f206146da82c9033626ba077c133001a017c19e80a1016a086c0778d2d1aaa01cc0a1905719aa121c16c83751a750b6624384c70c160654997837c81df131c0508059016a0af403d874501de0dac0ca82d9242235ca16cc1f905b233ca1b5d057057a01ec7c2821b0c1602847e1836a86fb121c7dd436b9a1a04047dd8d8881df086c02c80ef028636240fc8db281df06542b680ef0286182c0aa8a4922b6146c29d433d801a04cc22f822f9aae0af403d87490f8e0daa099c0a1001a017c117833d06f201640998d471a5a35640c48073237504ce02c82bd026636343388a02867b01646fc8d57073a3742117c00d016a017c19e837d088a08ba099c2bd0aba176c099437d80be003419e90570ce20df42428d5886fb131c02c82bd15161054688422f843601641be8d55045e37d220ac6f9086d0cf605080591bf2355c6c5855d064f062c15e830f80fe1d3c19243098ac6071c22b41f9a33a1d148a540fd8bbe03f20a1c4950c1605545248143141e148430b828721623bf420b859d094d039e67181bd19c10036006844701ce19dc05081f900be0c245c4821b061e180c2488a37144e177c2438ce2861f287c674404986c2283c5499372801b07e4024805f01ce19dc223830901422e24006847a861307e402480a1067212fc1874219875e0252024c05f01ce0c240248fe903f2028433186770c0610f42ef801b0432334a024c0e701420c24331867703f2017c19e80491a56177c301843c8093012433b84c7056e0c9c4f7433d81ce0284184866300be07e419e86770c0610f42ef840597fa0f1219ec0490cee0adc501832793ea177c193801a862f19dc18b430981ce19dc05081f90612415c19c831785920c5a184d08d06720b2433b82b1067a0c24579419f85e20572006c0a117120032073c1f900be039c2238b89033e39940508b89082a07c4202867313b910566758d33056e01ec3a487c70e9a1e0413e846713a204ac0cd905c833f039c22381f900be2e24732847c801b12fc85f819f001a02347c78e7b138210541b182910722325c21c447d81420ac423e840509ce142c9d08fd30052336a285cd41086633e2273cd050866353223ec2b101422e2423e81c309ce3c3420a811f221d10560fb886927f61052273c083059210bc4f68c97139911f61588d051a9a4d2c2194415883e105221cc2950829055e73790a725fe07da07dc65908cd039e22381f901ce0ce40508ceb187a30e430587851e7e11fc6cc845f097e06ac07d817281cf07e419c8083056a11f422380e702ae124407f93ff0e7103ee34780fa82af1e1419c84830871039e0fc833908fa06ac25f860b088e2f9c5f181730d3e1a3c073849101f7189430b863f01f63142073c0e708fe42aa073c33902ae039a23ec05f03f2111c82b860b1fd2336c014867305f20b348f385ad146d117e82b9086888f0bc40fc436b86d6292207ec0fd258d111624981550c22283c524814325320a1c8588efd082e08e425381a51ced0ece8e087e70aba131c6cb4219890e4de20fcc0a103f20ecc10c8a1f17d20f146764219814207e402f821902420ac423e88288767139c0fcc1f90766028422f8d2285f3111c80441f980be157405083b303f233ac15882f881ef3d6c07b41f9a2be017a07bc4530c2212440a1903f25424dcc37f935f01ee4fec0fc44399a3a1e1401281a308fe052c81290050a3a4cac0ab906082430d1409043b38432017c1d984390142367c1a28de5201e3b5ca0744398766028410c805f068a10e404184450872020c2ae83251eb6) (ReplayFast.packedGroup 6 0x38c0598cf31eb6038c10a84e502ba331407180b319e6085425f8bd5016a086c68684090c0a49a495685130dde005c03180fa816713941858b89198a139405a91b5042a038c0808bd508fe02cc0da84bf0c0a1c1c31282d90f290c2e0718215072202ce10a80e31cca283407182151cca038c059815b042a12fc1854215998a344427280a119ca01cc10a83711a2508566628ce50996086c686821508fe1b2c0138671082a33fc63191f519e60cfc3f34215998a3394265821b1a1a072c679938b193633fa071ccc509ca335410a8cff014233940718d13002e177c15e8a0281c7331427280a119ca132c0718d1104363434187847f0d9647a41e9884b004e187c38581b9012a19c41e8430f998a139410d8d0d09be028467284cb01c634442f68533216e009c9368e5b0fcd038e6628cd5042a33fc7d98f850fd21d143f084e50436343407183491a2613b41878ce48693331466a821519fe3ecc26487450436343426f90b9216e17dc299834519c908566628cd5198a085468883491cb9085666284e50142339410d8d0d099608549c5904519e5085666284e50142085220accc504364f34686438f871e0e648a6440d89ca058a110c5f30ace137c789842880230884008440b8a66175a16cc2d921cd1026214829a835b06b494f41158ce2462441487e90fde3b543bc81150ca110061ba8cce87eb19c43ac8e3310721f9c333866923121c2c16585d91cc20a8a1f6c025019640721eec2bb10510f4e2f691e487a33b1433343c98cf617c477743c18e26109208fcf0d221e0b5408f81f6877f0ebc4f442158af6344c00b85db04290e760c4818303e9005e272866f002d0df60b181f486eb058c669436b8636340450b8cf4868b009c72d40e7875e039a1a1c02720f50cfe719907b0a590c861608320863b176c26387451f0a1f843f483d108e50c5e05f8ffc861f131c2ed855d07910b8629985f70a9d08ee33d823a85673e5c85b427b837209ea156c4b108ed0a3e065939684f719ec13d423b892242dc299823a84f717dc6038273092209be85b8533008e098e84f85568477011c2fc900504e605220b3c5e1030e059a117c6711e0d08b68078ed72475089e3398fa1059a0ab20e7c6f902ab4d342334147900e119a0a0c21b1be9021e10d8d6680cb137c113401980ca006202dc4c522a9006600c815300b608bc0e78147045a086c0438d55093a05543028a0f035a00640a9901908a61c1416c8140845f073c11680190cde021c6968d5900e6086c1318d5483b71f2c23341cf845a355c043c14702aa0af40434147847608bc1168019028e073c69684cb0cde4ac20e7c22d00b20afc0ed4147847608bc11680190cde051c6968d590996073a11dc2f1045e08b424080190cde08ec6968d551ab201cc131d0c106b6356a11dc15508fe0af403d87490f8e2012117c22d045d076e0aa8605093a076a0e7c21b09de35543f381cf218234ec4f08dbf1ab5051e02c82bd26e21b846c641418ec6475c28786350c4e1cbc86085211d5a102481c8423001e0b843c940c588ca3ea43e1406580ca006205cc3c51a61016e5678039018a016c143849d02aa0d140108611141e0502032c0370172008c0a38064845b006452485130cde08ca043c1a5010d085615e8fdb14063e146c692c31b1d080626584c71a6d07662658d30833f131424084eb2511021e03d87490f8e1d343c080231cba119c23f8f28803300640438016826345ec8f84019833e005c00c8131043643041788df4833f006400b81310436381c83390c11aaa36246d984cb20890126225843f06d1006600c8017028e17fc0d284530476077c0ec93730686050c858849d0c2d00660988317002e04c410d801921823fa41788d668033005c076827b059215ec2ff8e070046419c109849d14920124292819f1ece185c73b8fbd150e015c858828f0472006411682a4810f17fc0628147034609042298086826304c40628021238e04c400b808782aa17fc06280210d122da47368e0704f6068c0ef84ab1e2a090468d80871dfa408c132826305522d1c834872a833f127481f8417216210320b9c70b23cd04c6098817305e237e20b9c6731492055e28982328263005c098817702ae355c15e90671b16381c6da8561061d055e09881a5002e4304833808302e6020c098817702ad04c609880170bf243048338f5708a63ab40dc819f1be6362c6da84cf040220520cfc0170bf2114c75681b91eae4304833819f1a6635946a084d1247608060f98752833f005c7ab90c120ce0adc1008181033d08066e1806d1aed067e22e807e826304c400b90671b16135c6ab8e07208a36d2098c083002e4304833813102e734cc6b292051f4104c6041818b0566005c2fc81550b5607ec02582c90261055e159807f09f21d32098caab148e04c42f44143867e0fd2099c4170f7d049e514807e8243066c0ab4115877e0852077cf5b00b1017e2b18b90802f017c006801701de045409381210286177c050817301c2067c3018132833f177c6c683751a2105ce050805f001a005c07781150242049c0a18055092600f42ef8d8d00e62e442b182011b6d050e6e980a100aa03841378cfe824f04846fc80a108020156249805482430284090801b0bbe086c6fa8d89038637641788d0c8243067c6fc41158142017c006801701de)) (q (ReplayFast.packedGroup 6 0xb8c27280a100020184662810d046e4b1c5c887ed0fce20e4719885b247616f46938d09044e4bb47ad823a8167139402f82e300022e240868e650429000602f8675000202cc071810c816702cc02f8061198a0f141168bcd038e2fba000c0b300be331407d800117d20f12000c05f00c219d4662810d07662fbc000827481f7017c0598061198a03ec693830919f503ee02f80b300e6018466284c925da3922059c4e500be0b8c0508061198a33bc33a810d099202cc676914f19c2038e302815724d102ce33a835b238201d43f482671daa3e82030c05f02ce0434272805f05c602cc07180a10436331403040e380be02cc10d8cc5021a085408a80e308fe03ec5ed8d1f00023d6c68a41158166085402f821b198a038c23f80fb0036045468f421580be0b8c27280a1198a0434264821519c633b40ad8f6b04cd02ce02f8675021a02cc0ab90a28167017c059816784363314071847f01f62f6c1e240fb8d9647a4013861f1c9e3b141db40e3a142017a059c4e500be0b8c0508cc5016633849c5821b19d102ce272805f05c602846628ced099214e2030c29b19d1017e03080e30166059c02f406181c6043402f856700c1017e071810d1eb6017a04ac013004e41ec78f405f8616038c08680b3058e03ec662821500e646d423f80951a0e33ec11a823700be349a11ac21b1a3e132411a4095998a03ec8da847f061608540398671043613241ad827b083617848fa8cf719fa2e443f687e70d96137c8f485330ab620e471980270c3e0254854866684f719c466291b501f60c2c10a807306b611fc05a80b30992006c0fa8d090d9607cc013875304f6025210accc519c60854676430b8616043211bc3ef07ca349a08ac41b19ed0436662811509ca04341718236822b3fa4086c21b198a043408a42378142333c5e183c480030ad437c8000825307440949047031e0e7c257823686171ebc059428f82f2029a11dcd010b3603f4673413b84ca045a086c0e3016604340b3813a82d30b2c8ea41678e0a114433d8603082e40f209dc10d01f602cc6628fe519ba337c1f2855d027612d4667413b89ca0dd2086c0e3016604342f681ea821b03ec07180b3198a02d48da810d08fe44ec3658027027613940b38cd30802318c6684167872a1d140b48167042904ee36580470016004c26f89df070606641cb911b07f903ee07180b3051e03ec0598cc504363bcc66c40fb81c602cc14780e3016603ec382841881f702cc7ef8cc504763bcc9e6830a81cf3c249b740e38166039c5ef8cc501c6086c08a40e3998a038c7f28cd681c7331407180fb02763f9466f867123660a063f48ed505b104ee7f28cd281f703ec07380b509be066c0758a3f20b20f4c2f680f10a66148c36685a30e021a942a98151213e18a40e440fb8166039c5ef821b198a03ec08acfe519b103ee27280e3022a036c0598cc501f60c6c140830f027633d218dccd119a6337c03a85630bbe2e42187c1f105020c3c03c8f850fd20c6c85d8cfc86374fd467781bb0ce20d7207dc0e301ce03ec8da411581c602cc662811501221394200840d050301c468081f51a1213242b18259a092452a09dd3f50b35045607180b32172103400d40fb88fe27c2073c0e30166331407380fb022a1ebc6768d19045e402c0dc86710992086c68f82d90276209a08ac0fb01ce038c05987af022a08be01280eb032e097c2548ff5214e41ca08accc50166038c073811501f50576719852d06861b2a08ac15d0bc2402c0dc822f03120452117c4c904360c6c68a91890fce04ee719813b0129045680581b90bc204520aec7af19c6132c039801b058619c41ad8d0909be46d423f852d0d9614cc8f481b902b903ee66280fb021b3f9466e40fb81ce038c0598cc501f604346808cd719ce059e2658166821b1324086867105760a020e5c6cb0a660d12086c22f19a503ee20682d719a6340400d818b273a079c08640e7998a038c05980fb01ce33ec69380750ac60fbc5c840e781ce1ebc97683e5039612d410ac41b19c1072e25a8ce281cf085427281b70396036c0f889ab01ce342467e81bb19dd072e16b82150396103468341cb881a0436669801b1a120c7403c40fb998a038c059810d0396120423f82c30f5e13942fb80fb1a0e33ec67684c9082608d60dd84df0a661b2c8f4815d802a009c30f83f5012903ee24084c90ce20dac37c80fb03ea338467b815d23e9072e3d781ca842b085468c8d0702f633ea10ac39d046a34020e5c21b0bee072c68f8ced099249b40aec4df0a6605743f341cb8436132493681cb0fce33dc67084df0a66057672d813b804e42da086c0e30166331427281b71a7a043409d80db02ba19ec4e1413b81663314240847f09ca0df489d813b0836104a0aec4e904b1043672e815d19b9038e07180b3198a3ee410a8cc50166038c08684e51de63f0c73f433f9de6337a091c12326c50c3e0bf80a685b30aec32940e381663acc07140fb8ce24cc4413865081c702cc662823b042a038c07d82d91de60c2e66784b919bd0b6666280b301f6216416c8cdf19b2176c338819e81f73bcc10d80fa842b3bcc66b40e3998a02cc05a823b042a0b646688cdf00ea038c8dd42d99de602ca11dcef319b9085610d8ef3178e08ec66c415d9cba072c66840fba7163362071ca330302060c66b40b3998a) (q (ReplayFast.packedGroup 6 0x103a28ec6731f4210bc88c41f989aa07e4813827480df01bc21c450f830a409a285d181003113e6145826c843f061c10f44f185c602d2277d22f04fa4172276c60d275e03640a78fa48973204c2ca4081961e020454c410b804a4322051c10b155212e40518ada89d7070c3a88d6689d31ad47a5861c829b053c0cc8143029908be048828b045d139e178839083c7078c92a44e58256204a266c0910f3910268c08d4687fb0ff420440cd897a183c06691ae899707ac063834484f312f413c447b8032067a20fc019061d092e7e98d08844b15b4112416d823a290c2658a82829b03ac0cc814d15860e640b692570d2e092c325841f08f5132e095820f04110f9625d83e4846339dc11844c9857a0ad466b44c78dee131a1b3c1af004a0d9a263c0a710aa33f2262c9dd13960bd44ea44b982162aa491f420994aa2bec1048a84896b024414544a7837206ec9e3837c894b4b4404144959fd20b62244cd1101920d6a243c673059a4c42242ced51c7512062ae846088fb105c1c8447b9f6a0e1a093c185024d0d9e1628ad886c31d4c727416d81d606641cc8ac315ba0d9c1b0816c88f31f8c07d447781c239940f543f59c260fd491d43fd83760ff2030c4db00c1117e33c93a8854f0b6416682b707610a2e1608399005a066425b8ac3054e003c145411f823e501a145c2c101d600b49d8828b03320e6425b857505aa05b492b82a706ce37b222ecd21211633f2224cf5b0105111e0f98753193d11163e18462887f06a416390e8867319e419c443d88ce0aec9a6400d8cde003221ccef30721044e2b0843681f7135c07d4111832e044a068c11101a1086626a821882532e6c09441cf8576073a006c2e300190e8634e83a0871f0924837436586a20d92199d2d1071d05be199816e886f135c6cb43d1826e156c1e842979fe212dc14b441589ae01cc20a44259fd233fa0edc2bd03b5106e7f48d1088333fa41ad44179fd2067a20ad22308cd104e7f48d0c881b06e479283ae88130ebc18d44058c124292200c2bf00fd0ff60e1828087eb06ec13643ef96fe2c5417a8b7a87cb181c98743dd838606ec6a243d3837206ec792837c846719cc11943d18ce60b3401a8e1323ce1d5438587d3230a1732000c00125e90f260008c56878b000462943bd800231621dbc001197d020e00080828767000460943ab800230421cfc00118290e760008cc2872f000461d4393800231aa1c8c00119b50e0e0008d4c86fb00046a043798002331a1bac00118d90dc60008c3c86d700042f3435d800212221adc0011bf10d260008c8c868b00046b543438002384218ec0011ad90c6e0008de6861f0004692430b800237ea16cc0011ba10a6e0008de4853300046bb42818002372213dc0011b8d09d60008cf884db00046e14267800236d211dc0011a3908de0008d64846b0004705421b800237ca100c001196107ae0008d2283b30004682419f8002343a0b4c0011aad059e0008c16828300046c0413180023682091c0011b3d04660008c38821b00046cc40fd800233aa077c0011a6502e60008d8a810f130c60740638a6a078c973405f83764222000cfe50001016e22a867b0be204c41e4401b8c0607aa00bc1f50ac6115a000c05b010e139400080b90032005c077816700c6006c4fe805f0725006e000801b0756360c15882330892144c0fe81f480c7059c077805b017213940008019010e0de407e89fd1b1a106c4148d731eb6018a07ec4e50002006400d83ab1af503be02d80b9002e021c07781190246043407e810d23661f9c42b92111eb636da086c0730282132c08641418002139400c835b1ba5048e08c800105a6021a08cc0ef00b602e400b81670232132c2ef84f10fd23b5407e82d900b1046626580730246043608681192311048e27280010032374c031855d02450466039822d0b5e3922077c05b0172005c0778141099601cc08c84f117221fa476a87c508ce403c32885831bf9046627280010032178408c4141810e050416980008283016c05c80170b3603bc0b384cb09ca000400c8281231247d408cc37919920f12077c4e5000200646ea8c75078902e604386f50001021e02d800109ca27f40438019002e02e46958d2d2612046205cc05b010e139400089fd0172005c100807306b603bc8d985df038603f43f487e71ab23b54719921105b2026469d882902820162077c4e5000200642028d468173307c1e28d5a810f021c05c800109ca27f407785df00020a34338819f253234c20a0c2ab02d103be05c808700020a3433893d11e4502e602d800104364f146b44087846a00049e2801a80b7059c04380b900b603bc27280010032430400d85e1072503be27280012182016c10d80a11b360004860821b19660f1202dc0012182139405086710436139400080190036050402d83bd23ea1fa414c80ee8173000404390c10171021e00086f5046a086c00080bb02ce0a34860801b010e076469885e1046e35748c487e720a638cc69f92ef0332025211bc0012182006c2f083dc846b3efc00041d9898a076210ac2b122c902e6272821b1aaa302c05080b882cf0bc400041579f7e006208acd3f1eae35a2086c7ed0fce20e407dce3308f1038e2b090de81670ac413640618ae6089202fc5e10bbe368a000c4e5021a017c171800117123994059807300be) (ReplayFast.packedGroup 6 0x15cc1718187031602d40fc8fc11bad000603180770122036c26b8001072a1d147198ee705960c841ca87451c661d3c10f8077010606dc2938f068003018c03b809101b600a426b803127a6020c0008f070df20afc20090270cde0ec43a6874903720b2c16787b10e8242cc1e7838d079a109c1918277009e080c1c980d083f3122c365804709b6277c29985f503f1086624b85f509b614cc75793b904dd07e675785cd0846098a031c063278a063403141a5829a020a0c9c2bf1e62146a0c7c60d0e61018e0318175829e469c289922e82c337d48228db280c7142c03b8663092a0f0c15e8fe9049e0d2410d908b0ebe099c1858f9523ba018c51f803b1f2100ce24c86011e3500c60c7809100ee06940c78161006600c426b817523f23f040c993e91b89064e8fc80730a820efc813875302ee1f742ad883e82eb05d4019867f0c1a063c018802909ae064c0fc8451207a1cc411c903921c63f6c3a28e33256608620fcc0291fb601cc3a2874f1c66423c7fd8dda832700cc0c784f102ea19fc30680310052135c15f807b0e9a1d142ea8e3304fe08640dc80eb26aa04cc3958c7f0d1a1a6481c92ce82eb07e407584d70062064c2cd82bf00f61d14719827f03721d343d880330cfe183403987a30ab639bc0ba8177071a40e43988ee10e5507e60c9859b057e01ec3a685d502c2146c6e54193806619fc306803102c211440c98fc1058237149d2846f207a12ac9494193896a063e0199347031e00cc0fc816103260a9c6db4193806605840fc818f032600c415e8fdb08661d140dc83031bb9074e33c92a083273bcc6dc91f91bf9063e11181f9032605846dc818f01d64164019860f0296074c38a8255006207e40b08db901d641642bd803309ae016415e86f91e0e062c1d88661234e39dc5714223806607e401893470aba052c11180591fb61be40c5874b1cae12e2111c14b0c1e088a12ac53f0059088e26b80731ff61d6c13f81b9227107de0cc93c7214e27040fb836307fd07e682a803082c300c40b081f90b36088c8048e351cd1088e0fc82550062135c0b0859b02fe00cc81381bb1baa01e43a28e33208a088c153c497068d07e60fc803084ab00c489e8033268e00c4019816104aa1d14719920f0e9a17542cd8fc11bc64fa428d8de884ab452c2cd4193a68e00ca0b0c255032600c426b81610e8a38cc907917f006646fc8228de884ab064c01881610e8a38cc3a782230ac20c920c9c4d7006205843a28e3304fe06e4907917f2012064c9428dd4832700cc300852303663f1c12a416182c2064a12ac0330497397423f92648327064c01891130066463c8df913d1bd1064e018802913a6064c018911300523f4c6fe4223a01245fc6fe41938326024403b81a581b24ebc0194193867200ce1118193006600c40d287ac8447064c01980310052088c13d83d703ea274c7798266844700c40c981f99fba45fa0c9c03309ae00c41408193010605fc15c807f0e8a38cc13f81a5208a0d0a0c9c0310066135c0c98343034a3f7413f41a583724a141fe4193806200cc14084d7222606043a290271c6606e41fe9009029606941ec830a806700c426b8033073a0de40c98083033200b41cc84b724ae0ccc0dc82ab20c609fa0c9c03303260d0c0c580790a921d320c9c03109ae15b479281b904fe1d4c0168f8503f100ce0188033032603ac20689e90ea63e1488781f99436020a0c9c0770122040e30281950ada03ac2918f25210e429c645909d044603740078103207900ce01981931de610620c9c0330062135c14d927903861d4c7c2850f010601ec04882af05160d6a019c55d00660c9c041403380620f5c26b8033054e01dc04880dd032500ce25a861108a20cf495393b1061a4dca018c031061e024412581d9006607e429e81eb0c06148c79288170336168c4e0813f020e1c041a0403380620c3c12581d900ee024406d8033033e0a2c13a81f1098e05e46df81b30e8a3ecc0f541f98062092c0ec8083030a0c3c0e181f8849700c4019819f00ee10e2019c2e3082e00c603b809100623fa4689833f1a1200cc6938fb3154e1d3467e85d50516146c2cd403380623fa4689824b27d23482018c24b0066148c30080311de6052c2bb84128063092c01880331a064fa421240338062135c039803308363fec3a78fda806701cc0488ef31a0e3fec8d0874f03ea01e414593ba8063135c04881fb03864e8429e845d083633ec5f48bed1cba0a2c9db8d1900f2422415f874d0e8a001401980310f0238cc1ae8dff0faa0b443d0833704a911769d081fb00ee02448fc8601097633dc8d792612749092e04885430a8e11a41258d0908ba47e46938fb305161d342cd85498baa146a125c0910a86151c01a84d700e6152412581f5051647e46808d07057e4dac7fd4549857a1d7a2a1c547084a00d426b807313a6344c84785431f9d151e03993471fb61d147198e131a26481c2a1c55d0ac6106c8fc8cf28a8306e420681a7254914fe254926689df0adc277453d9f66215c3a2453b95ce2cec1038b308a7319f459b451b857e392a288c51b0a2114ae03b84cc85ab0b54949452781061be426b857b00ee02440258ee701b6271c33089c9064a1c6437289bf1cee15f44dd43a18d1a0e8227dc12b234d024e1cc852701250e2e27d838a8a43058c1c1451f839a))))) (q (q (q (ReplayFast.packedGroup 6 0xb5484f81010a261054233855f0f861f14719805104fe4a041364101820a041c074938081c700c40518083272e031c0ec8029004a06bc163808f0956135c0398f5b03ea04042b08fd30ea61e8c18d80970f860b2c15981488147135c03980a30df210f42c280fa814700c42bd80a30df2038c26b81f50ac21be403980fb8f46209c0e540e3874a03ac0cb82c320b208c40df40a381461be41d280310af60b0c15d8ab109d22ab2051c0310af6028c16186f9074a0aec4fc84e913e5028e0cb8031018e028c0018274814700a40cb84d700e61be407b8003078a0f2414081cb104e3b54051826d240e157c02840a389be14cc2fb8e5a8063028c16684d70062038c80581b901321d4c76a8fa10891038e01880a31eb6020c7d080fb044e209c23c831a8063028c01880831f4203ec1138827022607d2018c025035e0b1404784a9038207540518561026e135c166812f03820be40f98457106a216c385803101c6107a018c1b907fa00c420741d58216028c14080e3171207d4860901307e907263ad8ffa8383028c2568173859a402491d906d04ea00641d740a389ae028c7ad826703e6000c3a982d908f6038c8bf830a8147020c05180910df205cc13381c101c207f4289843c83830094703814b06163fcc2ae8513082905ce0b9847b01c600a47e9830a8147135c03980a3032e068c133817385b2000e2b084d7088e0c94001876b27ad028e012810b01061be421e81cb0a26209c3d185610b0a099c07580a281f700647d088271c661f8c21b80fb2012384c91d885b0ab6107c11d81b90e1600c2008cecd0a6605cc0f78011039106fe15d8ab0831b19ec13941499dd2103a097c1bb03e613f2080c1f303e9025600081692012384c0a44085800202542b0837d02ce0ecc04282370a5a12440f485f704dd021600081010722018c04a855f07560e7c1c185ab09064cbc028c4830052135c39f87530fa201440df8e370382449409782cf0109040600080950ac20df40318101218206320d2c0eb0332446c17f410180020e0c0488169044e069204ac001012a05a409b82f902910256000807309ae1e8c40183250ed61d6c3a18063070604041be8573012a0e4413f81b9094e14b4041823704c208148ca409580020c943ad876b00e6135c080837d0f46209c3bd80950332059404141498722430411b41018002135c03188630705018e03984d700c615843d187c3205a1052031c00101c6018c703837c81c7038c75980630202381c133410181c6018c759850b033e01cc26b85610fbe1f1c0f987d10bf2052c9e6821b020244941cd8462811b023411e82410956077c1c7814883970aec32b417389be277c9b741158ab64fcc33640e3a79a018c171850b01c608ec01a80731c0e09d42b090d906c1038e3a384831c0e09b42b082f880c7018c2fc800101c64d1c26b8497022a4f346aa8483184601cc2b081f30fbe1f443e391830296410c23141158b564f3480487531daa135c000874709063e840f981151ab9038e9a380e2824f035c2fc8df081c700048c084d70bf201cc66a82cd092e19cc093938b23d2334430f80e2824f00048b48cd9026e000433982cd09b6156c2b08cd103aa05cc2e9409b89ae19ac04d406d80520b348f34063892e2eca02fc48b23d100c626f840a8003000402f80630062159c41f81771ec21bbc15e80630062136c03f874d0baa195433793b480bf01b4031805f033e02d4000803100ee024421c8e5d03b211fc0e5823b211609d41458f25010606e415f812680bf41fc0318031000201b405a81cb1f8200a4036800109ae024410d8ef3081e0864813805f03723c941364219881e06140bc84f90105072e2f6852313c6159c9e68fc913e207a4137416189b6092a036c4d7059a0adc1d882e300d9057603f8e2f227d00060b0815d000201b60318031056e274c0368027216e104a0b0c063006201dc000815d08fa106c26b8091208a33cc703879c82bb0004031803100ee024401489d302b205741ad81f91f8237d20aec02913a6000426b8063006241140ae82671c0e4f4c0e582d882bb135c000802913a60564031803100ee02440fc815d1c0e3f040b041f9892e17d426d93cd13be086406c850082bb018c000852a80cb08642548b368003018c018800100ca135c2d580731cba0af47ed922f0e9a1d142ea8e330f46195c28686dd0d5e14643f887f50aca1f64845920f06b90346142838f062a4d82032c063000200c403282e3016a4d1c33e8b3718e6341c25482191f823782032c00100c607ac01880ed076e0b8c05a8077098239747e0847f046a47a403286250d4a1494170400180c600c400080d102ba381c0ec93d30397064c041415d80c6034413a8aa71de60762068c4d700c600c426d85f501a205745538e5d1f6611fc3a687450baa38cc3e781cb19ee00d471b8e5b0a5211c432f8fe28397135c03181cb006105769a380d109ae41140fa40d180c600c42b984d7268e125c11181f900f203440ae87448447061c0c583da83f300d403180310bea136c26b807921121d140dc87cf1cb614a4238861f0ae617d426d85d30cfa125c0f1832f2165034603180311a064f4c0c98d1480033bcc00080d1072a1d342ea874509ae01cc3d182bd1c7a076a068c0630062135c03980d100f21d343a287490baa1f1c86740d1a7a6) (ReplayFast.packedGroup 6 0xb8c001850b002e070c206829a802f005c0af8017032e47dc07b4197800603ec13d40f781ee020a00bc2e30a16000c14d82d325ee005a0c8c1911ebe0ebc11641919ebe12f42d58003012247e490080990192156c2308d06831b01cc87085130ca6399c233415f81ee11220a2c003045a0b0c1ad40f7885e03da09bc5130dde10f2089cfaf1f72067a04dc2e30a161354039930304e901b6308819100060b8c0658ca108b202d49b68443076e1164089867b02bd009e00180011ab2306c60e8673004e359c26c848b0136142c3078cdd01fe01b430f870b033a45240238efd0221026e0018001004e359c6ac82cd09aa02446a7940f0eb220e4954861f091e1e72013c0030002356433982cd09aa00d40138d4f0386503c04d87590e16183433c81111dda20e4266842725520bec30f82772591009e00180011ab2142c3078cdd2012125c013412f9de21cba088c6790e6103ee2b1846081ef0ad4339905b08f21e2a07acfc7104503460d893dc804f1d543e98483224a14a43a987550f8a1d04840812b004d00c60d8867927b9009e85a8550800700c40138f3d0005026601281970222023a001c0990ffa000a028c6790c8d000e0188027097a489402880990006089c06880270b363d6c018802722e633f204cc0d10062009c25e809901ea48646fb40f5813203440288031004e12f49d78823019212bc6898751037206ec7fa8db881a301448af80d101ee0162068c03106ce009a04cc03109b63d740134097897a4892031c0cf1981014601380511ebe00c2028c063012e00c40288027097a1ff49128d0880c7025c0318031004e12f49128dd4812f15740288031004e12f43068679274a025c09b87fd1a05025e0188027097a19e430693a50aba018c028807319fe373c903806f8f863ba2031c0311e7a009a028c0270062012606493ae804f014402480270046053c0189181093202443068679275e469c50785130a4a018c26d8145166e12a430b828700ae08ac1d4871322e2174c39881e91459018e00082331ab5014602880268093009c01893bf0092070c26a8031004e4604039809100de4342024c55d09aa00c4013800100e64efc7248408804f135c04c8063004e00c49a38049005200042bd807301a235442ae8ffb0eb6025c13f82cb03720a5c50480fb1a910346068812f031a00c424b80270cfa141c031859b0df2135c9a38073031e4d7c07a935306221cc415d81cf01f640e42be83fa831f125c33e85070e6604cc18c868d0c2d06363068030825f018c04c8027006219f43068451207a11bc398823921c60a5a068c4b300910266031802700624d1c0248029000202646a88fd303e9026602480010966000c6a24063804e0b8c05a8031010a009c018867d092e17d43ff8f1505c602d405184db0952024c70a84ab27564d1c04881ef1d5e018a049c535065a4952042c67d092e17d43ff8f150146136c25481e31c2a12ac9d5806500c703445cc40498002009c17180b500622f1c26b8497268e19f4669808519be136c2fa87ff00c612a40018cd103c6028c0248e150c8e187c32b88270f9e01948b48cd91ffe396a042c001004e00c49a38cd30cfa135c039855d10ae17740e187dd1006203c8de85c319ae1c2c228818e80c700040138031268e334c33e8497178e0b8c05a84db0bea1ffc25484ab000633440f180a31c2a4d841558bc7071e1152024c6ef0df21ccc2288cd6804f00c404c848b09b20004048808519aa0b34339804919be018c2fa90b70a660364013850127e6479a024c001006213640a48bc502e6135c24589df00e6157424093170fb6334c66b88390092216c38581d2810b00c404c8149091613644ef8001012603fc0ac8173010a356c259812f1a8d0216042803082e70d4c1af804507e505260238627033904be30786791dfa40fc81e93fb26bd024e04c80310c3e067402380150916136423a8529229247a401489df0af6000403984d7025e05646ad855d1ff612cc251875b1a8e20448ec82cb0cca17140dc81c71a7619e477e8093074240fc7cf863e825f00c430f819d008e002c26c848b229247a44ef8001201219cc17c87530ab615842ae8ed5184235147bb81a50b35026601884970002026430f812f19b2335426b8673059a19a441d875b1c2504be04c861f025e134419893eb0fa104be00080ff1aa9026600080310122026466c8cd5275e036409b80630aba337a04cc0990f8600c40008091275e03640318ee91aaa35a42ae82f8813304bc00091691c660264241935d0c8d04be33c8030813300048048d54810b125c048806301b2117a037c52909d901469df8031806200040378237006a021418e8fd300a101be028815b000200c4042831d09ae01cc03781c9013101be0008031010a0c7402884d700e6000c1c181c922fe01ba04cc00102e605a2028c099000200c4042831d00a20e0c2598390813300040188085063a01441c181c306fa157426b8073064a42bc868875b100614a4a0791bd02d2020c8478099102a009c165823709260ab47f841138c2219ec22c846e80a300c40008085063a15740398415215e144c3e1902b08c900c60188eb300a1038e24e828d0f82028e2fb818c80a300c401280a3010606bc1639397011e031c25484ab01c63d6c17180b509ae000c13a83bd078a0f242598281071e)) (q (ReplayFast.packedGroup 6 0x3e6c819913505060c1c098838d03720f02036c0231e51018e00086f501de0154091806302f2061425282988013000437a80ef00120152031c0010dea03bc15e807f0e8a38c49c3851302461e042ea805500c604c4036829900133e6c072800900460f1a036c0010dea03bc9c3851300aa07ec2b6812080c7159c720865680bf000437a907f01dd01560008fbf0281011e2908e5d08fe44ec0b1851e808b1ebc0b1403b82c60c6a01cc00101fa02843d7843902c6076201ac2b702b9005e00b8027006a00046c6929106b500d6000802701764efc0914027800207ac00b8d1119da009c061836e802f005c1588673006a00e44fe8673006a00e47a182dd006e137405e8f4305963aa424d8673257220c43a784a1038a0bdc60d8c1d27c900e600086731ea234d201ac0012426048c61f8c4122e636540228015007600e401a86792062032424d8503143a12c45cc8047216100d60008123085e00d2023c411060a0aa2022c0010246468c0bb8d950192126c010806900ce09dc09580450a0e17641148d83085e0bf43c88216808b000433c8122806b46046c14017802e009e30681ea802f000400b8ced03d6006c7f48cdc8037137405b84bd0a09005e33c81ea802712f48694003818204a2000c003002e009c0008035002612f400d92251a4d004e0138003002600d43fe81ea806b009c0098017000601141a190c10ce60b3411a80351c26479c3a9870b1daa17dc0238ba1084e04ba023c2b10025011602480018026009c0018001008a005c6b790c124b6359a022c0270006005c0008d6f068a136c2fa801319ba03fc30f805f1ace120c1e84027804e011c00982e3008a404c04a4047a356011617880170002009c18e86010026337c80484970ea61d543e287410fa601146b48483232a44947d58462808b005c000802723860c72013cf41097e004c00b84d70ce6009c30080450b3606d4158818c808b004c15a80270036005c02280471a1203249d78026808f009c30080130ce6135c25f81ab031901162438012804f004c00d82e3002e107c18d8027090e166a013c01700360b4c187401b8ffa004e0228027002e006c009830b0c0212fc26b80730362407c0688523055619bc870404580360b0c009901f003500a625f81ab214604dc76d402780263d0400dc0010036004c0b480172356356a00dc0130002009c014823700360e0c1e982f100021d441c8401b8026006c0138001005208dc7df83910906020c15d9271269d00a600980170002009c18e80b50442009c0008013002e0c742998167016a124485b907923d227c402286250a22016a013c013002e0004013802927d235a2014c027002e000401493471aa100a60138013002e000433e8f4519be1d448fc83dc804f004c25d85388027000c00080131ab2009c6b380030002005c6b78345024e122c365800b0a6617d426d8c1d1836024433e938909523f242e68423010a0042013c0030002009c66e8345002e35bc2fa84db092e19f49c484a909060312013c00300020d1400b93131add004e00980170006009c79e8dfc804f025c009c013000602d41ad8003076e005c1a18001004e07ac265802101c5009e001801706860b0c013823509be14cc85b849108ea002c00a861f00520b2c15082a30c9a12ac25b808f21e64e4a014c003002e0d0c26b80731dce1d4c3ac87dd107217dc08a402781060aec241846502723ec2009c0030026009c01482791ba500a625e8017000610fc06793f11bd1009e00980b5002e000c1ad8343076e0a6c16385f9019606a4227808c8027000c000801300960084127802706b60edc26582c7011612ac16a828d0601009e00b800323a628946fe40139eb6005c00180131b9609ec0318db68027005c00180131a22349c03181ea802706ec90787530f8a119c23287510a2611fc1b380b5035e009400b800306b60d0c1db8145046a097c36584ab0026011c16a909f0209005e01387fd002d009e00b80291fa6015405a8027002e13542d58003000201cc04880990136350c6a792790ea63b543ee855b092e13ac26c81f7004e000c0008d6100da16ac306818f0dde072a04dc09900da009c00b800123f210349f487511a7d026601380170b56000c0008091068a0df4291840d13d2205c7928753027e04943e2906508c901560138017009616ac00180010122015404c834502060df204cd34700db009c00b8029000600040b48d5923f23f4c69d4027804e00c40138f3d1ebe12f400b802909aa16ac00180730122374c93c87531fa61f746db855b0131009e2d58003004e0d6c02a827b00da000c02a827b0b5608ba02ad13d002d009e00b80290a464c2c5ef8fd304cd005e00b809b004e000c02a81eb0dea0d6a02ac09b004e009400b85ab012206c47328113023603dc06382671fa600d402a821a81ef12fc12f819e8137009c00b84d500e612f479e809b036247e480f86010a46468c1558cf31fa643848a9866f2745026e0138f3d002e000c24493ae804f005c0018001004e026c6ac93bf19b9026e0138017000247e40198cd519a219fc9d191691fa5009e001800109ce0d1200bc2e30002005c04d802723f203dc1848cd081ef0b8c17880268137005c171800300020d141c8908d0a160df407d8382802f0b8c00180910322005c0f584770a46052c5da809a802f) (q (ReplayFast.packedGroup 6 0xd415b807f0e8a017404bcca51a05017637c8d010ce607642fd92070cf20172047c177105e087a035c1d908fe040c2fd85070186109202ec6ef0afe161c06b8ad680af137405b912c803b054c0358b3709e2125c02b8359069a00741488050803b01ac0a993ab092e12f425486a106b218ac8a28533003a3aba02bc06b0bea054c26d835910c2430424c84ff1732017402b8efa80d702d430683570d3a1c540a9806b09ba006c24b93b50a0e03040a98673011e2ffc6108c1b09a615742ee8091930a3922047c2b70ce6054c9a08ef680d7023c17183570c1a1a7438a8153069a0444099806b0425023e10e860d06ae1a7438a81530d26044409984530e1101b690d853301cd018e16f81c480bf29c45d2820515f1012605d8008805318340884025806200a402a802517be02e4024808323920b1c0d7808f09560394046816905160b541c78131213e05f42b081010a26119c0a387c30dde38c43b4845107f2033c1c685f7023a3fda024c03100520154024807317be02e437c82bb039605549a7882d0a2611fc2418e5701160b0c1f680e50312404417080ce805300a4018806301063e84415877d00be0394024807304fa0ac411981a302964172031c03100be0394024807304fa0ac40d48233201e20ac0a5877d20b900a6018805f01ca0124039827d017212fc0d586050052020c158867304662e5c2898007035a018a014c03100be039405c8605035612fc024807304fa0ac43398233172e00a4289800700c74484067405f85c6012401881fb01c2017c73280b880bf00c4024807305c607ec070827d056214740858082806300c402f80630ce60ac4048827d0a3a38ec0408827105620b441887e30e821df472b84a11dea095c12882fd000a0914218842b009e083c09684e500d90246024805f00c60ac43398031097a0d9c0868f01244a032a040c27d0562357a036c5970b22490c24f87970d8e1e82031cf3d00c6025c07140639e7a017c018836700b21be48de8eff0395017e02f803100923d7c0818f3d01fe19cc1b3823304fa03a42898fd90165017e7af805f1e7a03fa02fc49706ce19cc1718031097a012415890ab2572209c4168e571ebe040c02f809103ea03a413e848303061da41bb80c501a2176487d8f2f04de4fec040403180623cf425e801702ce42ac2419219023101260248008807b0ad428e4033806601b401e93bf01f900f6036803d0236125c241802f08ca4d6c3e182770f9e476c30f8050806700f408d84cf006603ec036918101fa00bc2418497257a1cfc39e87c50f9e445c294806d0c1e118c289814b0aa100ce0ce80fb007a046c15890ab201e19cc241882701fa018c0778769028a00cc0ae8f01029a048a019c03300d9018e07d803d023642ac24180fd0466144c03685f5233601b201ec06d0cf200f406a848d09b2018c07b860d029205cc8d4882301b212ac22a81110e664d7c18883071c2a107415240d580da123433c936924b2184c07d81a5046500f601e806d004638fc07d929901aa09dc1c38243172d03560a28075218203bc2b1806d0786035407d90c101de134c72441a58a2640948cd80d881af1ccc1f482b116d9034e25d84a901a6087c01681a481a706040c584a901a60af406b8139005a043206bc0d7031605dc03d874d0f0206fc0de8058837f01ec3a68781030205dc7288141037b052c27741bb8e9a17544ed8732836b130c1004019803200e20d9c0712095000600083b4834b00049ec419d800234aa0cbc0011af106460008c44831b0004617417980020e5a0b4c00106e1059e0008d8c82bf0004672415d800234d20a2c0011a5105060008d72827300046704137800235d2098c001053104be0008c24824f00046134123800234ba090c0011b29046e0008d30823300046cd4115800230d2089c00119d904360008ce6821300045e541038002338a07fc0011af503f60008cce81f7000469640f780022fda077c0011a6d03a60008d7c81cb00040a040e38002363a068c0011b09033e00081308197000467740c98002368a063c0011b1103160008d7e81730004091409b80022f2204cc001188102560008bbe81230004615408d80020462045c001021901ce00080fc80db0004077406380022fd202fc0011851015600080b880430cec7b7807c803327f4004c00100aa03bc00480b905620084091801900be38ec4138f5b053201d42b0920725320432010c0010032015416980ee8033000400c82f10245006604180190bb212740a785590a26073a00cc0010df2002405c8019028210bc15a805f00aa03bc010849d029e097403185130ab204242fb8335049a04c2031c001001200640a0838b0171017e0008009017209dc5cb8007056238ec413805f0c0617dc09190af0261017e0008009017208cc289919880ab00040048fe9017101360f88179037a06cc4d540098012000437a80ef0e9a3f6a004c78100aa053c00086f501de017c15e800902ee01b491740098002008c37a84c101de0af49c3807f0a261d1484c8e3105320024098805f0099015600087810baa1bd4077806300aa146c041405580021bd407782bd00aa061c9c3814f00fe1d1471880230a26017c1b881191e920a64228807302120ee419a833b0486095c13b9295228d01ce00080550dea03bc0c3837102320394074825d1fd6) (ReplayFast.packedGroup 6 0x94019800b0026005c361809502f206340c88fc11cba045423f8010802f004c00080250066002c00b867900660064071806d01b24eaa00cc2bd00e23974306847f0a0e3f6c236874d0e8a1d3c28b85150baa1e04329865706561bbc37885890b061e8c32e82470796211c1388733062a2dba00bc0b5019e05a402a80a31f8239742fb808b08fe09ba009c02501a1002e012803300e2018c00080250066134c0388ffb215e1d3c3e18fb308ca120c0098ef301ca031433d93af0c1a002a009c05501fe031c30793af0cf2002e9d280d300f1000e306818e8003000c000803900ba004c9d791a702960362001c03900ba004c0358003002e2f1c5e28cdd003205dc013800b001e018401a817d19a20e640169257096e07940f0816b00420b7484f810680c313740608edf0a1202a422581d6804f005c009806b19ba01740018bc7003205dc01c8027095212ac0168cd102fa00d4060814b1dbe041c082844b07c605ba013d0d300710066009801700d6337400180190026337c269800119aa19cc2ae80391c9201d466881990cf2230200bc06b002e009c75b82bd00fe1d140388019000242bc689402780d6005c00183a50072061c030837e800701ac0138039003200040098077178e337c66a8cd70aba134c2648673262e3c0403a80350006334203bc06b004e00e403882bd00ee01fc0c3837f03160186030803480ef0064000874d0e8a17548578d131f42166a035d1fd0071018606083ad02520e645ec405d8a2608cc28980190002004c6898cd509a601740ed801680bb00640008d1309a6004c66a851300ba00d4030828f270d0186000819f0976057c26e815917aa0b9c112405d8002057c00c8d13033e46b40308cf308fe094c22240519cee3d5439940198032004c028805d2356337202ec0130002014466a8bc5178e00cc00c84db00ee17d46528cd900d6017426784970cf2208c8d384a90956153c047852f213e010404d824901e6230204dc2330562392404d8b6d0b062eec56b80970591026e119857d1c9101ae009800100a219cc66a405d80a2004c289800104663352028c2bd0032125c036801909b6000400985fb0cf232ac22f84ff01b212a478a807b002e1d343a2874910721f3c3e3904102b242e40478d0d0126133c822806b03ce290414e80510e1614a430f805c812f3c2c1f083f12069023e26d81ed0e264b4a042c351070a2e62039c4ab088211341b48f6f1e220f549f0405180a2029c2338389102501762678471221219b2000c001276600e2000c0730cfa000402e8113080a00d40478013006602141f28745231e01aa000c01308fe000202ec0130066025c01a805d17ca032a04bc01301ad023e0098033021a01740658ef3006a061420087450e96395c8de8113010b017406580730ed247e4035405d802601b402e808f006602140898fb30e9a175404b81650219025e047806d00ba004c0198085022600642fd8e5d08fe136c8c984ab030e026c08482c105aa0e3c9c38513213e1562042c0190026023c0b080328023136c8c984a90bf619f403682730d963abc042800b0021023e047801901864eaa047c67d003101de009803300da0174009817702fa20bc66840138072004c018803880e70024039406d80da023c06e80b501b6460403b80c7019a07e203bc08f01b601dc7af803280ef01b406e808f01b646040af848300da0374047807701b6381c0a082bd03023dcc75d406d9c0e036c04780df00da460409c406d81b6023c03b80d5006607143a685d50cf22cdc2548497024e04bc2fe84db227e025c036813681bf023c06d8f5f006601dc0c08ca70a264e1a06ed34701b7023c06a80331de6023c06a803300aa036c0ab8f8700e5036e9e6808a81ab023c0124077811e01dc012803280ef01dc04780d51de6015206ad1ab01a901de06a91ab01aa07143a487c700ee036c8824077811e055c0e287490e8201dc17180dd0106381c098817f03f616ac2ff80d5034e26fc1b5881b1092148c06f861b185a271206fc157011e01cc0468221232a022a06dc51302ae023c039808d02d222f4214808a81ab023c06d80d502cd036e04780b301af3bcc01940d5811e02cc068cfe9006502ce01880b8812f1d243e3874500e2133c9ab88bc811f023c00e8096814f04ec1b44097811e07742ff8c0709c6030495f823f014e503421080970ba1029e06085ff03ba301c42184e30625025e2a28500811f4e3c050404981be012406d406b8032023c0358cd1234a04e2035c08f003204e40358e0319e5023e24b801880d70adc0538dc100f1018626e920a806b017404781d902060184683803519a612f4035860d224d01ae24b81d880c3076402e808f00d501760ec810300c2030c05b8cff19a60adc01a8d070ce63bdc377867900b901860308cd3006a341c0ec806ba7fa040a030c1d9097a3edc08187af19fe076403081f500ea34040358d070ac23e844139207012d01ae08187af19fe07643398f7b08fe3fe2030c4bd09ba079c50c8061053e02b202ec4bb0ace17bc0359388806b00d402e408f83b2040c0618cff016e334c15b80710ce6342426984dd00ba071477b8d070e8a1bbc3d1855b0976181c655806b88fe4c6a02ecd0900ba04d467f405d83b219fc08180c3240500d60ec803519fe19fc0358e5c806b040c0ec8071011e)))) (q (q (ReplayFast.packedGroup 6 0x1ccc39886e526b1005e1f78067002e2eaa033c2eb05da2cc2030ca6314c20bd452d4051806600dc02e80a68087010c20380008097012c030400180a20002021c043000101960a7800080c7126c00040238046000202ec05d000100de01b8000807300e40494035806a0ffa028c03700cd010e01b8068807f02349f0402f856200fa00cc039104612a404784970cf2030c036870f07d6044437f80850105003e050808700b600ec005803f00e2003c02c8019031601e40618745215e027a016c03319550066050808700b6002c2468018801f002c050808700b6123401d803f001e07d400c904509a6030c04f4019814200cc6558098801f028404380b5001612340608627073203ac0cc802d003212dc15480cd001e446a010c00b014202242988177010e016c01d80b9016a0164010817b030a12ec30086e728020252010c02100b2062c0c280988017021c050805b01aa00bc7e0807700ca3ecc3a687490e9617543e387771cae119c005819300b1002e28980a100b601940c38063006602d430688230cf2469c005812b02a204fc03592cb22e20da432b82ab015500be02880a10076010c0178483015a014c8ca812b01aa026c03780a9012a158403a9207008502a613b80a10332050c24b86790c2d0146050803b0086016c06a8ee900b200fc04d87c30f921f3c72b91bd008a02a40288094815b028401d8043090626c2054c0a10bea120c31080c4810f4ebc050400b830e4b7c80885130c1a002a00fc05b275d001605080af000a00dc011822b003e021c068401f804600dc050803300ba02fc05680a9097a3d7c7168293003e4f04943404f897a034a002c00104fa0ac406b8005009e121439f40d784fa2e5a06ac0a10976034e0198822815f274402bc001015e0282028c0751635004e00980508007015c001407380e6000a047c08f0005034693b80028037006c0014087810e000a067c4730005033621680028113022400140cb80260682064cf8b0005031e08b800280b3004c02c40c5853a000a061cca50005030662d8002817f3aa400140bda31a000a05dccb7000502860018013014102e62618002816f42e400140b39d7a000a057d291000502b67a1800281573c4400140a99ed2000a053c0ab0005029605780028147004c630409d813a000a020c0410005027e0098dd48137004c6ac40998026374a04ac0131a75023616e80028117029400140838026116a03fc013059101de0098df480d7004c6fb40658026373a031c01319090186009829080bb02f40014037806e000a02dc0c1000501560548002809b079c001404983c2000a023c09f000501160098d5a8087004c6aa403f8026351a01dc0b7000500e62718002806b1384001403389ba000a018c0430005009e3a6926f0e9100967b780028013004c00440218026356402c81891a8d0066001809f2221004e0098ef30031004e0018021004a004c18d90b90a3d004e009802503ea00643b49006804b000c02280218cfa009200cc0190cfa000c010801901863dc2010c0190042009600180c309ba4eac9d384ab0006030c26e801305ae390c0568015007e4c1c15440218cfa006600187af00061484036831d003208dc009837d0ac6000c05d80010906004c1be80751dc900660018019017e1482009c003004a180c0108013017e07440ca8fee8027009401887010dfa0b8c00980b5006a0e0c1ba80270066103a01ac01302c6000a019c00301e23f5c1444031804a180c2918aee804b000c00980310042011c0124027800602ec7e08000804b00940018013006200840b188370a3d0096001803303ca07840dc8013004200c4290809f0076009c2ae8003007619ec01282e3016a38540b184d30a3e0a242488627231a1154a018529063e17642e082ab1c36203a019c003002600c40108163273a147a018c3170005009e00181630535009600181cd036900863d78002802719f400180c3106e000c06184dd0042004c00180c3003a13741b284970de60d5434586970c3a2b42010c003007e07840544019906e000a009c0030186137416d81e5015900464d389a505ea2682004c2bd0429000e0018009004a05d4019400b89f64b2a001c00b0006004c00485230c0212ec24b8019002232ac1bd86791f8e04cc0bb86ef057a400403c401985e2000a009c0090a46180425d8033036203d2006c16d023a0824105820d14a1000e001800d002607140b3400d801a004e0598032801b000c86581668007000c0048f3d1fb600ca001c099001219f400e8f3d00664efc0008fc10232019406484d309b201c49a384970e9a1d142ea82530f46065c2ad81f702420afc32b86ef000500260048011004a00cc0098ef300aa07143a685d5001a4ae2009c0190172004c02a80270106008408f81308043009c041815b0041009e06784d3004a00cc01381310ac601c412c402781ca009401981850092033c26980190172205c7928c9d0336049481c81b3137a16e44e44021804a01240728033019e006405c804d02610066004800a802f0ba459e4011802e00040058011004a00cc05c856700da02340b485ed1cba3f0423f808b13e2137c29991e903c6144483c862500b5005e008802500663fa402a4011803a17d426d800b000200c401980110cfa14e49da8f151f82019408c4011806201b43ce400b8002) (ReplayFast.packedGroup 6 0x134c0958803215e01543f0804f0a4a006c06740098012012c00f8fe90059002600e80b90046012c004401d8ce6012c05c80070082008c019801d0bba01fc5b6401d8172008c05b80070b3609f401e4007810e007400f80690042003c0218fe9000d0086013800b006a016c018801d009201040348053245e3f6c289874b0eee008c01980b70042009402a4027804e00c400e82b1008201a4029802300fe09f411980810ce62e5c2898aaf048603cc02a4027803a0ac40348047245e3f6c13e80270a2604ac02a404b806e012c02b4069890611a43c2800a805b00b4050402f805e0282003c007014100ae01580a0802f005c050401980320282009c0d50025000e00180a0802b00540394065811e0282031c015012d00a601480a080c3005484f405d81120282008c011002a032202bd2f1014101568d380a080a7035405d400180023a42028cfa50141013e000894c809712f4050404981aa026a023c0d51acd010e06a8de0808319e4050403b892e028201bc03b014100d624580a08067183405040258002004409582110372029454f846e8047028400a8149091600dc220844d0069007602780a08037005401283850c2d005600e80a0802300cc0504001814219e430680010046109c021800b085e00440a887310e661b9400a82ed003601441c08041041e2e141f38b76808329ac1f38a6480370004021800b002a0bd4179860d084e004439987310dca0544011842f26e6006c020820d040e011c0248a4500aa0182024c38107ce0122023ca59008e26a2024ca4f008e268a020c01b02a20d3c011842f008229ec1c083e714d9006e1a78023085e083c10180410702006c0238b0307ce2bd200dca3907ce281a00ac01102a2008c30680150036083c10180568037008c53c89a7040e011c52b40158c1a109c00887330e621b940a880230002010c005842f00a2018c1c0820f14de0f9c53e4011884e00a4008804b00ba008c0008043001610bc306801b0dca0054211805300ca0bcc1768049170a2d441f3856916ed0126011820f00922d5452f83e701f22d2a032c053004610bc00d8063041e012403282e5170e29a41f380f916f101965b98a6307ce03e45ad404981aa00740fd83f11f3e06dc024849715a1018e011842f17722e0c1f382e5172615a45b640538046014c2b4806300ca08345c182e516d9019655d82e5155d018e01182f305da2a8c1068b5080a7008c217806305da014c1f38b85041a2af2029c0530045018e011806307ce2e4c1068ac080c7018c0114015884e0044025860d26e6007401980a5018e005420e912b01a5018e56f820d1771014e5bb820d1565012e00082650095004602e80010086002c213860d26e6007401187310dca01442108041041a081c107806300a6011c04580650021014e011820d040e018c00e8427098a014c04e806581e609ac84f4063884e190c0238a8905ea29fa02ac0d500c5014606a80230002010c005860d084e015410683f700a20194031c3f11f3e4b82028c2ef00a1014e011820f040e014a02ec60d0695014e52b82f514990106020805305ea015e51b80471601014e574804713cd010600e8023084e080c0ff8053213e010413580f3152e0bd456b405580aa0bd41768b1680ab2e0c1748b3e80a30b941798b188087183421380c30e621ccc23786e521c602ca011c023003f007c0504037817a14c4306801d0cf2016c5f04023806e028c0078023014100de050860d084e015c33c801b005a0adc0dd807a8047008c02e803700660154028801d00c6010a000c05d0001019e02e80a080cb019423582f504b501965888b0505da2c2a000c06300ca008c000405f81a6028202dc6250181014e5398a7905ea2972017c01f005b001c0178d4a800f00ac6a8800f0ce6123413e92b9172e209c00390af005a353a017cf3f001d00ae036802b001e030c79f8d4a80573fa40074017802e017c029401789e613dc015805d00be003c00b804709ea12ec254803b00b62eb45d58b3d15fe0dcc1778b67005e2ec4033813d0f7621249228bae80cf0a54515402f96ce2bfc0178295159605c40588b9c80bf017427b84f309ea00ac02f873109e6017400580bd09ea13dc03385cb084640ec399406780ba002c27a84f7095202cc3998fc90875017e00b804704fa14ea017c29507e24bca015c05b0076017427b84f300ce12ec27a8047005600bc03384f5008e13cc02f82650195017e034805f14a6081c53a40698256017c107820315f9014e02e802f8ce6003a015c2cb04ee2eb45d58aff0806081c007802b176200bc00782f70f1a3e143e2807b190e353a015c00f059609dc0348b6705ee0a542b4878d0f1e2e745c78f850e820ca41d3836d00f6014c21a8c01005501a6007802f856e00ba033c4f509e613dc255805d0076019c5d68bab16fe1ccc03482e5016a003c005820f018202cc53b89b50e6101a65b3856900fe0f7c1f8803f0552032c9ef406789e6019c5bd865f175218c45d3406789e613dc255805d0076019c03480c100160bcc5a780c100fe0e940358b7500fa043c124804a80d70f9c5c0406980ce13cc02e8b8104d213d45be84f70e661cc403482f3169e15a45ba806b156e0fc470c406b87762a740658a6680d302d4007800b041e02cc4da8a6680cf13d427984f700ba0bb400580bd0166)) (q (ReplayFast.packedGroup 2 0x10400180870056007c002805100aa4d0c30b8013002a00a439985cb00c60032002c4ab0002002c095815100c20014008803f0156120c02683a307aa005a000c009001e001c0008fb30e9a175405c80230a360162000c009010e00dc00780b9000e00d402e80b70a6e008c0198041008a01642ee8001237a) (q (ReplayFast.packedGroup 1 0x2401d8041000600140198069005e000400580071ad215742ee867309a60242004c0011fd2002a002c0ed00be12a4032803b006600e400c8f150956) (ReplayFast.packedGroup 0 0x8700ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35028 : (runProg 6 (evenMask 217) (s35028,get4 s35028 0) p35028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [24, 58] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h8 h18 h34 h38 h54 h55 h74 h82 h85 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u18 (R u1 Z45 1) 18) 34)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u98 := (R u34 Z1712 34)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u50 := (R u54 (R u34 (R u18 Z2560 18) 34) 54)
  have u52 := (R u116 Z2647 116)
  have u53 := (R u55 (R u54 (R u37 Z2703 37) 54) 55)
  have u118 := (R u54 Z2753 54)
  have u119 := (R u55 Z2806 55)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s35028 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3733,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z781,(R Z4822 u8 8),Z781,Z781⟩,⟨(R u27 Z1558 27),Z6043,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u108 Z2472 108),Z7699,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z287,(R Z4012 u8 8),Z287,Z287⟩,⟨(R Z1014 u52 52),Z5058,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u34 Z1819 34),Z6452,(R u34 Z1819 34),(R u34 Z1819 34)⟩,(R u57 Z2915 57)⟩,⟨⟨(R u74 Z504 74),Z4328,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1229,Z5294,Z1229,Z1229⟩,⟨Z2059,Z6782,Z2059,Z2059⟩,(R u128 Z3196 128)⟩,⟨⟨Z680,Z4648,Z680,Z680⟩,⟨(R u91 Z1422 91),(R Z5548 u124 124),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2333,Z7074,Z2333,Z2333⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3764,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z809,(R Z4857 u8 8),Z809,Z809⟩,⟨(R u91 Z1597 91),Z6082,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u55 Z2606 55)⟩,⟨⟨Z335,(R Z4100 u50 50),Z335,Z335⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5087,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1881 37),Z6510,(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u91 Z554 91),Z4416,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1251,(R Z5349 u124 124),Z1251,Z1251⟩,⟨(R u108 Z2155 108),Z6851,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u128 Z3300 128)⟩,⟨⟨Z707,(R Z4735 u8 8),Z707,Z707⟩,⟨(R u85 Z1493 85),(R Z5694 u50 50),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2377,Z7147,Z2377,Z2377⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3835,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z829,(R (R Z4892 u8 8) u50 50),Z829,Z829⟩,⟨(R u128 Z1636 128),Z6148,(R u128 Z1636 128),(R u128 Z1636 128)⟩,(R (R u116 Z2695 116) u124 124)⟩,⟨⟨Z388,Z4173,Z388,Z388⟩,⟨(R u85 Z1123 85),Z5123,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R (R Z1957 u98 98) u118 118),Z6609,(R (R Z1957 u98 98) u118 118),(R (R Z1957 u98 98) u118 118)⟩,(R Z2998 u124 124)⟩,⟨⟨Z596,(R Z4504 u124 124),Z596,Z596⟩,⟨(R Z1355 u82 82),(R Z5400 u124 124),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u108 Z2253 108),Z6924,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3353⟩,⟨⟨Z732,(R (R Z4762 u8 8) u50 50),Z732,Z732⟩,⟨Z1516,Z5923,Z1516,Z1516⟩,⟨Z2404,Z7348,Z2404,Z2404⟩,Z3620⟩⟩,⟨⟨⟨Z185,Z3880,Z185,Z185⟩,⟨(R u27 Z954 27),Z4955,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6304,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u55 Z2815 55)⟩,⟨⟨Z404,Z4252,Z404,Z404⟩,⟨(R Z1199 u119 119),(R Z5190 u124 124),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u101 Z1997 101),Z6732,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 Z3117 57)⟩,⟨⟨Z640,(R Z4568 u50 50),Z640,Z640⟩,⟨(R u91 Z1389 91),Z5452,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2285 37),Z6986,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3437⟩,⟨⟨Z761,(R Z4783 u8 8),Z761,Z761⟩,⟨Z1536,Z5997,Z1536,Z1536⟩,⟨Z2450,Z7455,Z2450,Z2450⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3747,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z789,(R (R Z4832 u8 8) u50 50),Z789,Z789⟩,⟨(R u27 Z1566 27),Z6058,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2476,Z7718,Z2476,Z2476⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4028 u8 8) u50 50),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1032,Z5069,Z1032,Z1032⟩,⟨(R (R Z1843 u44 44) u52 52),Z6462,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u74 Z509 74),(R Z4348 u50 50),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1234,Z5315,Z1234,Z1234⟩,⟨Z2063,Z6788,Z2063,Z2063⟩,(R Z3209 u118 118)⟩,⟨⟨Z687,(R Z4664 u124 124),Z687,Z687⟩,⟨(R u91 Z1428 91),Z5591,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2341,Z7109,Z2341,Z2341⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3811,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z816,(R Z4866 u8 8),Z816,Z816⟩,⟨Z1608,Z6110,Z1608,Z1608⟩,Z2636⟩,⟨⟨(R Z348 u69 69),Z4128,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5092,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1891 101),Z6515,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z2947 57)⟩,⟨⟨Z560,Z4436,Z560,Z560⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5356,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2170,Z6885,Z2170,Z2170⟩,(R u128 Z3310 128)⟩,⟨⟨Z711,(R (R Z4748 u8 8) u124 124),Z711,Z711⟩,⟨Z1502,Z5712,Z1502,Z1502⟩,⟨Z2381,Z7298,Z2381,Z2381⟩,Z3591⟩⟩,⟨⟨⟨Z139,Z3860,Z139,Z139⟩,⟨(R u85 (R u65 Z868 65) 85),Z4910,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1643,Z6234,Z1643,Z1643⟩,(R (R u116 Z2699 116) u124 124)⟩,⟨⟨Z392,Z4200,Z392,Z392⟩,⟨(R (R Z1147 u82 82) u118 118),Z5144,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R u55 (R u37 Z1961 37) 55),Z6653,(R u55 (R u37 Z1961 37) 55),(R u55 (R u37 Z1961 37) 55)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u74 Z603 74),Z4520,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u27 Z1372 27),Z5417,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2262 108),Z6935,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3375⟩,⟨⟨Z745,(R Z4767 u8 8),Z745,Z745⟩,⟨Z1520,Z5958,Z1520,Z1520⟩,⟨Z2418,Z7372,Z2418,Z2418⟩,Z3637⟩⟩,⟨⟨⟨Z190,Z3885,Z190,Z190⟩,⟨(R u91 Z971 91),Z4975,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1765,Z6318,Z1765,Z1765⟩,(R u55 (R Z2829 u53 53) 55)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4269,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1206,Z5201,Z1206,Z1206⟩,⟨Z2028,Z6739,Z2028,Z2028⟩,(R u121 Z3138 121)⟩,⟨⟨Z647,(R Z4580 u124 124),Z647,Z647⟩,⟨(R u91 Z1393 91),Z5471,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2307 101),Z7004,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3445⟩,⟨⟨Z766,(R Z4795 u8 8),Z766,Z766⟩,⟨Z1540,Z6005,Z1540,Z1540⟩,⟨(R (R Z2460 u44 44) u64 64),Z7474,(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3754,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z798 u8 8),(R Z4842 u8 8),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1580 91),Z6069,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u128 (R u108 Z2480 108) 128),Z7803,(R u128 (R u108 Z2480 108) 128),(R u128 (R u108 Z2480 108) 128)⟩⟩,⟨⟨Z300,(R Z4044 u8 8),Z300,Z300⟩,⟨(R Z1036 u82 82),Z5075,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6472,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u27 Z518 27),Z4372,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1239,Z5323,Z1239,Z1239⟩,⟨Z2112,Z6823,Z2112,Z2112⟩,(R u128 Z3241 128)⟩,⟨⟨Z699,(R Z4680 u50 50),Z699,Z699⟩,⟨Z1470,Z5615,Z1470,Z1470⟩,⟨(R Z2351 u38 38),Z7119,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3548⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3817,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z820,(R Z4876 u8 8),Z820,Z820⟩,⟨Z1623,Z6126,Z1623,Z1623⟩,(R u116 Z2677 116)⟩,⟨⟨Z380,Z4144,Z380,Z380⟩,⟨(R u54 (R u18 Z1108 18) 54),Z5100,(R u54 (R u18 Z1108 18) 54),(R u54 (R u18 Z1108 18) 54)⟩,⟨(R u101 Z1896 101),Z6572,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 Z2953 57)⟩,⟨⟨(R (R Z587 u10 10) u44 44),(R Z4460 u124 124),(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5363,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2198 108),Z6892,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨(R u74 Z715 74),(R Z4754 u8 8),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1506,Z5784,Z1506,Z1506⟩,⟨Z2388,Z7332,Z2388,Z2388⟩,Z3603⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),Z3864,(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,⟨(R (R u18 (R Z906 u2 2) 18) u50 50),Z4926,(R (R u18 (R Z906 u2 2) 18) u50 50),(R (R u18 (R Z906 u2 2) 18) u50 50)⟩,⟨(R u128 Z1647 128),Z6258,(R u128 Z1647 128),(R u128 Z1647 128)⟩,(R u54 (R (R (R Z2774 u38 38) u50 50) u53 53) 54)⟩,⟨⟨Z396,Z4220,Z396,Z396⟩,⟨(R u55 Z1168 55),Z5163,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u37 Z1971 37),Z6715,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R Z4532 u50 50),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u91 Z1380 91),Z5424,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2271 108),Z6941,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3382⟩,⟨⟨Z752,(R Z4771 u8 8),Z752,Z752⟩,⟨Z1526,Z5970,Z1526,Z1526⟩,⟨Z2431,Z7426,Z2431,Z2431⟩,Z3644⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z3980 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z980 91),Z5002,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1791 u33 33),Z6326,(R Z1791 u33 33),(R Z1791 u33 33)⟩,(R u55 (R u54 Z2862 54) 55)⟩,⟨⟨(R u65 Z450 65),(R Z4292 u50 50),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1214,(R Z5216 u50 50),Z1214,Z1214⟩,⟨(R (R Z2035 u8 8) u38 38),Z6764,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u54 Z3166 54)⟩,⟨⟨(R Z668 u69 69),Z4608,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1398 27),(R Z5497 u50 50),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2316 101),Z7053,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3463⟩,⟨⟨Z772,(R Z4806 u8 8),Z772,Z772⟩,⟨Z1546,Z6010,Z1546,Z1546⟩,⟨(R u128 Z2464 128),Z7638,(R u128 Z2464 128),(R u128 Z2464 128)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3758,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z805,(R Z4852 u8 8),Z805,Z805⟩,⟨(R u91 Z1590 91),Z6077,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u121 Z2523 121)⟩,⟨⟨(R Z324 u8 8),Z4064,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1075 85),(R Z5082 u50 50),(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨(R u108 Z1862 108),Z6501,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u27 Z531 27),Z4388,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1244,Z5336,Z1244,Z1244⟩,⟨(R (R Z2140 u10 10) u44 44),Z6833,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,(R u128 Z3293 128)⟩,⟨⟨(R u74 Z703 74),(R Z4700 u124 124),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u85 Z1481 85),Z5656,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2371,Z7137,Z2371,Z2371⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3824,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z825,(R (R Z4886 u8 8) u124 124),Z825,Z825⟩,⟨(R Z1631 u64 64),Z6138,(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R u116 Z2686 116)⟩,⟨⟨Z384,Z4161,Z384,Z384⟩,⟨(R u18 Z1112 18),Z5108,(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6582,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u121 Z2979 121)⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z4476,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R Z1330 u10 10),Z5372,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2207,Z6917,Z2207,Z2207⟩,Z3339⟩,⟨⟨Z724,(R Z4758 u8 8),Z724,Z724⟩,⟨Z1511,(R Z5847 u124 124),Z1511,Z1511⟩,⟨Z2394,Z7338,Z2394,Z2394⟩,Z3615⟩⟩,⟨⟨⟨Z175,Z3874,Z175,Z175⟩,⟨Z936,(R Z4934 u124 124),Z936,Z936⟩,⟨(R u128 Z1652 128),Z6264,(R u128 Z1652 128),(R u128 Z1652 128)⟩,(R u54 (R (R Z2779 u38 38) u50 50) 54)⟩,⟨⟨Z400,Z4236,Z400,Z400⟩,⟨Z1180,Z5177,Z1180,Z1180⟩,⟨(R u101 Z1985 101),Z6722,(R u101 Z1985 101),(R u101 Z1985 101)⟩,Z3105⟩,⟨⟨(R u108 Z611 108),Z4552,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1384 91),Z5436,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R u108 Z2275 108) u124 124),Z6976,(R (R u108 Z2275 108) u124 124),(R (R u108 Z2275 108) u124 124)⟩,Z3388⟩,⟨⟨Z757,(R Z4777 u8 8),Z757,Z757⟩,⟨Z1531,Z5988,Z1531,Z1531⟩,⟨Z2435,Z7436,Z2435,Z2435⟩,Z3656⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),(R Z3996 u8 8),(R (R (R Z269 u2 2) u8 8) u38 38),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨(R u18 Z992 18),Z5038,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨Z1814,Z6332,Z1814,Z1814⟩,(R u128 (R u116 Z2902 116) 128)⟩,⟨⟨(R u74 Z497 74),Z4308,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R Z1225 u8 8),Z5258,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2055,Z6771,Z2055,Z2055⟩,(R u54 Z3178 54)⟩,⟨⟨Z673,Z4624,Z673,Z673⟩,⟨(R u27 Z1402 27),Z5517,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2325,Z7062,Z2325,Z2325⟩,Z3475⟩,⟨⟨Z776,(R Z4811 u8 8),Z776,Z776⟩,⟨Z1550,Z6038,Z1550,Z1550⟩,⟨(R u108 Z2468 108),Z7661,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3742,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z783,(R Z4826 u8 8),Z783,Z783⟩,⟨(R u27 Z1559 27),Z6044,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u128 (R u108 Z2473 108) 128),Z7700,(R u128 (R u108 Z2473 108) 128),(R u128 (R u108 Z2473 108) 128)⟩⟩,⟨⟨Z288,(R Z4016 u8 8),Z288,Z288⟩,⟨Z1021,Z5062,Z1021,Z1021⟩,⟨(R u34 Z1822 34),Z6458,(R u34 Z1822 34),(R u34 Z1822 34)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u74 Z506 74),Z4332,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1230,(R Z5295 u124 124),Z1230,Z1230⟩,⟨Z2060,Z6784,Z2060,Z2060⟩,(R u128 Z3197 128)⟩,⟨⟨Z681,(R Z4652 u50 50),Z681,Z681⟩,⟨(R u91 Z1423 91),Z5568,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2335,Z7076,Z2335,Z2335⟩,Z3496⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3774,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z811,(R Z4859 u8 8),Z811,Z811⟩,⟨(R u91 Z1598 91),Z6084,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2618 u52 52)⟩,⟨⟨Z336,Z4108,Z336,Z336⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5088,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u53 53),Z6512,(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u53 53),(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u53 53)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u91 Z555 91),Z4424,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1252,Z5350,Z1252,Z1252⟩,⟨(R u108 (R u74 Z2156 74) 108),Z6857,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,(R u128 Z3304 128)⟩,⟨⟨(R u74 Z708 74),(R Z4738 u8 8),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1496,(R Z5696 u50 50),Z1496,Z1496⟩,⟨Z2378,Z7158,Z2378,Z2378⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z830,Z4904,Z830,Z830⟩,⟨Z1640,Z6150,Z1640,Z1640⟩,(R u116 Z2696 116)⟩,⟨⟨Z389,(R Z4180 u124 124),Z389,Z389⟩,⟨(R u85 Z1124 85),Z5131,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1958,Z6610,Z1958,Z1958⟩,Z2999⟩,⟨⟨(R u108 Z598 108),Z4508,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1363 27),Z5401,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2256 108),Z6926,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3359⟩,⟨⟨Z733,(R Z4764 u8 8),Z733,Z733⟩,⟨Z1517,Z5953,Z1517,Z1517⟩,⟨Z2406,Z7362,Z2406,Z2406⟩,Z3632⟩⟩,⟨⟨⟨Z186,Z3881,Z186,Z186⟩,⟨(R u91 Z964 91),Z4962,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u38 38),Z6306,(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u38 38)⟩,(R u55 Z2816 55)⟩,⟨⟨Z405,Z4260,Z405,Z405⟩,⟨Z1201,Z5192,Z1201,Z1201⟩,⟨(R u101 Z1999 101),Z6733,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z3118 57)⟩,⟨⟨Z642,Z4572,Z642,Z642⟩,⟨(R u91 Z1390 91),Z5457,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2291 37),Z6987,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3439⟩,⟨⟨Z763,(R Z4785 u8 8),Z763,Z763⟩,⟨Z1537,Z5998,Z1537,Z1537⟩,⟨(R (R Z2456 u44 44) u64 64),Z7456,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3749,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z790,(R Z4834 u8 8),Z790,Z790⟩,⟨(R u27 Z1570 27),Z6065,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u128 Z2477 128),Z7770,(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4032 u8 8),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u116 Z1033 116),Z5071,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u108 Z1849 108),Z6463,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u74 Z510 74),Z4356,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1235,Z5316,Z1235,Z1235⟩,⟨(R u57 Z2067 57),Z6818,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3211⟩,⟨⟨Z691,Z4668,Z691,Z691⟩,⟨(R Z1446 u124 124),Z5601,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨Z2342,Z7110,Z2342,Z2342⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3813,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z817,(R Z4869 u8 8),Z817,Z817⟩,⟨Z1614,Z6112,Z1614,Z1614⟩,(R Z2646 u119 119)⟩,⟨⟨(R Z349 u69 69),Z4132,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1095,Z5095,Z1095,Z1095⟩,⟨(R u101 Z1892 101),Z6569,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z2949 57)⟩,⟨⟨Z565,Z4444,Z565,Z565⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5360 u124 124),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2193 u44 44),Z6886,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨Z712,(R Z4751 u8 8),Z712,Z712⟩,⟨Z1503,Z5713,Z1503,Z1503⟩,⟨Z2382,Z7299,Z2382,Z2382⟩,Z3593⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,⟨(R u85 (R u65 Z875 65) 85),Z4914,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1644,Z6236,Z1644,Z1644⟩,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z393,Z4204,Z393,Z393⟩,⟨Z1148,Z5153,Z1148,Z1148⟩,⟨(R u37 Z1962 37),Z6654,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z4524,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u27 Z1377 27),Z5418,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2264 108),Z6937,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3376⟩,⟨⟨Z748,(R Z4768 u8 8),Z748,Z748⟩,⟨Z1522,Z5960,Z1522,Z1522⟩,⟨Z2427,Z7383,Z2427,Z2427⟩,Z3639⟩⟩,⟨⟨⟨Z191,Z3922,Z191,Z191⟩,⟨(R u91 Z973 91),(R Z4976 u124 124),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1773,Z6319,Z1773,Z1773⟩,(R u55 (R Z2830 u53 53) 55)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4272,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1208,(R Z5202 u50 50),Z1208,Z1208⟩,⟨(R Z2032 u38 38),Z6740,(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u121 Z3144 121)⟩,⟨⟨Z660,Z4584,Z660,Z660⟩,⟨Z1394,(R Z5488 u50 50),Z1394,Z1394⟩,⟨(R u101 Z2310 101),Z7010,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3449⟩,⟨⟨Z768,(R Z4801 u8 8),Z768,Z768⟩,⟨Z1541,Z6006,Z1541,Z1541⟩,⟨(R (R Z2461 u44 44) u64 64),Z7634,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3755,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z799 u8 8),(R (R Z4843 u8 8) u50 50),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1584 91),Z6070,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u128 Z2481 128)⟩,⟨⟨Z317,(R Z4048 u8 8),Z317,Z317⟩,⟨(R u85 Z1069 85),Z5076,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u108 Z1853 108),Z6474,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u27 Z522 27),Z4376,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1240,(R Z5324 u124 124),Z1240,Z1240⟩,⟨Z2117,Z6824,Z2117,Z2117⟩,(R u128 Z3247 128)⟩,⟨⟨Z700,(R (R Z4684 u50 50) u124 124),Z700,Z700⟩,⟨(R Z1473 u21 21),Z5634,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R Z2353 u38 38),Z7120,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3818,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z822,(R Z4882 u8 8),Z822,Z822⟩,⟨(R Z1628 u64 64),Z6134,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u116 Z2679 116)⟩,⟨⟨Z381,Z4148,Z381,Z381⟩,⟨Z1109,Z5102,Z1109,Z1109⟩,⟨(R u101 Z1898 101),Z6577,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2956 57)⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4464,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5366,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2201 108),Z6893,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨(R u74 Z716 74),(R Z4755 u8 8),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1507,(R Z5796 u50 50),Z1507,Z1507⟩,⟨Z2389,Z7334,Z2389,Z2389⟩,Z3604⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z3866,(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,⟨(R (R u18 (R Z907 u2 2) 18) u50 50),Z4927,(R (R u18 (R Z907 u2 2) 18) u50 50),(R (R u18 (R Z907 u2 2) 18) u50 50)⟩,⟨(R u128 Z1648 128),Z6261,(R u128 Z1648 128),(R u128 Z1648 128)⟩,(R u54 (R (R (R Z2776 u38 38) u50 50) u53 53) 54)⟩,⟨⟨Z397,Z4224,Z397,Z397⟩,⟨(R u85 Z1175 85),Z5170,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u55 (R u37 Z1972 37) 55),Z6716,(R u55 (R u37 Z1972 37) 55),(R u55 (R u37 Z1972 37) 55)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨Z608,Z4536,Z608,Z608⟩,⟨(R u91 Z1381 91),Z5427,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R u108 Z2272 108) u124 124),Z6971,(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,Z3384⟩,⟨⟨Z753,(R Z4772 u8 8),Z753,Z753⟩,⟨Z1527,Z5982,Z1527,Z1527⟩,⟨Z2432,Z7428,Z2432,Z2432⟩,Z3645⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z3984 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z982 91),Z5005,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1799,Z6328,Z1799,Z1799⟩,(R u55 (R u54 Z2863 54) 55)⟩,⟨⟨(R u74 Z486 74),Z4300,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1216,Z5218,Z1216,Z1216⟩,⟨Z2050,Z6767,Z2050,Z2050⟩,(R u54 Z3167 54)⟩,⟨⟨(R Z669 u69 69),(R Z4612 u124 124),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1399 27),(R Z5503 u124 124),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2317 101),Z7056,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3469⟩,⟨⟨Z773,(R (R Z4807 u8 8) u50 50),Z773,Z773⟩,⟨Z1547,Z6012,Z1547,Z1547⟩,⟨Z2465,Z7652,Z2465,Z2465⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3760,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z806,(R (R Z4853 u8 8) u50 50),Z806,Z806⟩,⟨(R u91 Z1591 91),Z6078,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u121 Z2529 121)⟩,⟨⟨Z326,Z4072,Z326,Z326⟩,⟨(R u85 Z1077 85),Z5084,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u116 Z1863 116),Z6502,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u91 Z544 91),Z4396,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1246,Z5340,Z1246,Z1246⟩,⟨(R u108 Z2144 108),Z6834,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u128 Z3294 128)⟩,⟨⟨(R u74 Z704 74),(R Z4712 u124 124),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u85 Z1482 85),(R Z5657 u50 50),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2373,Z7139,Z2373,Z2373⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3825,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z826,(R Z4887 u8 8),Z826,Z826⟩,⟨(R Z1632 u64 64),Z6139,(R Z1632 u64 64),(R Z1632 u64 64)⟩,(R u116 Z2689 116)⟩,⟨⟨Z385,Z4164,Z385,Z385⟩,⟨(R u54 (R u18 Z1113 18) 54),Z5111,(R u54 (R u18 Z1113 18) 54),(R u54 (R u18 Z1113 18) 54)⟩,⟨(R u101 Z1933 101),Z6584,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u74 Z592 74),Z4484,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u74 Z1345 74),Z5375,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2222,Z6920,Z2222,Z2222⟩,Z3341⟩,⟨⟨Z726,(R Z4759 u8 8),Z726,Z726⟩,⟨Z1512,Z5848,Z1512,Z1512⟩,⟨Z2395,Z7344,Z2395,Z2395⟩,Z3616⟩⟩,⟨⟨⟨Z177,Z3875,Z177,Z177⟩,⟨(R u27 Z941 27),Z4937,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1653,Z6270,Z1653,Z1653⟩,(R u55 Z2811 55)⟩,⟨⟨Z401,Z4240,Z401,Z401⟩,⟨Z1182,(R Z5181 u50 50),Z1182,Z1182⟩,⟨(R u101 Z1986 101),Z6723,(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u57 Z3106 57)⟩,⟨⟨Z618,Z4556,Z618,Z618⟩,⟨(R u91 Z1385 91),Z5439,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2276,Z6977,Z2276,Z2276⟩,Z3390⟩,⟨⟨Z758,(R (R Z4778 u8 8) u50 50),Z758,Z758⟩,⟨Z1532,Z5993,Z1532,Z1532⟩,⟨Z2437,Z7438,Z2437,Z2437⟩,Z3661⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),(R Z4000 u8 8),(R (R (R Z270 u2 2) u8 8) u38 38),(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨Z995,(R Z5039 u124 124),Z995,Z995⟩,⟨Z1815,Z6449,Z1815,Z1815⟩,(R u128 (R u116 Z2903 116) 128)⟩,⟨⟨(R u74 Z498 74),Z4312,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R Z1226 u8 8),Z5261,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2056,Z6773,Z2056,Z2056⟩,(R Z3181 u64 64)⟩,⟨⟨Z674,(R Z4628 u50 50),Z674,Z674⟩,⟨(R u27 Z1403 27),Z5532,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2329,Z7070,Z2329,Z2329⟩,Z3489⟩,⟨⟨Z777,(R Z4812 u8 8),Z777,Z777⟩,⟨Z1552,Z6040,Z1552,Z1552⟩,⟨(R u128 Z2469 128),Z7662,(R u128 Z2469 128),(R u128 Z2469 128)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3743,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z784,(R Z4827 u8 8),Z784,Z784⟩,⟨(R u27 Z1560 27),Z6054,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u108 Z2474 108),Z7706,(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨Z289,(R Z4020 u8 8),Z289,Z289⟩,⟨(R u116 Z1022 116),Z5066,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1825,Z6460,Z1825,Z1825⟩,(R u57 Z2923 57)⟩,⟨⟨(R u74 Z507 74),Z4336,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1232,Z5313,Z1232,Z1232⟩,⟨Z2061,Z6785,Z2061,Z2061⟩,(R u128 Z3200 128)⟩,⟨⟨Z685,Z4657,Z685,Z685⟩,⟨(R u91 Z1425 91),(R Z5569 u124 124),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2336,Z7077,Z2336,Z2336⟩,Z3508⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3784,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z814,(R (R Z4862 u8 8) u50 50),Z814,Z814⟩,⟨Z1603,Z6106,Z1603,Z1603⟩,(R u116 Z2623 116)⟩,⟨⟨Z343,(R Z4112 u124 124),Z343,Z343⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5089,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1889 101),Z6513,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u91 Z557 91),Z4428,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1254,Z5351,Z1254,Z1254⟩,⟨(R u108 (R u74 Z2159 74) 108),Z6858,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,(R u128 Z3305 128)⟩,⟨⟨(R u74 Z709 74),(R Z4740 u8 8),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1500,Z5710,Z1500,Z1500⟩,⟨Z2379,Z7295,Z2379,Z2379⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3858,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u18 (R u1 Z833 1) 18),Z4905,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u128 Z1641 128),Z6151,(R u128 Z1641 128),(R u128 Z1641 128)⟩,(R (R u116 Z2697 116) u124 124)⟩,⟨⟨Z390,Z4184,Z390,Z390⟩,⟨(R u85 Z1129 85),Z5141,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u37 Z1959 37),Z6611,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u108 Z600 108),Z4512,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1365 27),(R Z5415 u124 124),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2258 108),Z6927,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3372⟩,⟨⟨Z735,(R (R Z4765 u8 8) u124 124),Z735,Z735⟩,⟨Z1518,Z5954,Z1518,Z1518⟩,⟨Z2408,Z7365,Z2408,Z2408⟩,Z3633⟩⟩,⟨⟨⟨Z188,Z3882,Z188,Z188⟩,⟨(R u91 Z967 91),Z4966,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u38 38) u50 50),Z6313,(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u38 38) u50 50),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u38 38) u50 50)⟩,(R u55 Z2824 55)⟩,⟨⟨Z406,Z4261,Z406,Z406⟩,⟨Z1203,Z5196,Z1203,Z1203⟩,⟨Z2011,Z6736,Z2011,Z2011⟩,(R u121 Z3132 121)⟩,⟨⟨Z643,Z4573,Z643,Z643⟩,⟨(R u91 Z1391 91),Z5460,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2299,Z7001,Z2299,Z2299⟩,Z3441⟩,⟨⟨Z764,(R Z4788 u8 8),Z764,Z764⟩,⟨Z1538,Z5999,Z1538,Z1538⟩,⟨(R (R Z2458 u44 44) u64 64),Z7462,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3750,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z793,(R Z4836 u8 8),Z793,Z793⟩,⟨(R u27 Z1571 27),Z6066,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u128 (R u108 Z2478 108) 128),Z7771,(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩⟩,⟨⟨(R Z297 u69 69),(R Z4036 u8 8),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u116 Z1034 116),Z5073,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u116 Z1850 116),Z6464,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u74 Z511 74),(R Z4360 u124 124),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1237,Z5320,Z1237,Z1237⟩,⟨(R u57 Z2070 57),Z6820,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z694 u10 10),Z4672,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1447,(R Z5602 u50 50),Z1447,Z1447⟩,⟨Z2345,Z7112,Z2345,Z2345⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3814,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z818,(R (R Z4870 u8 8) u50 50),Z818,Z818⟩,⟨Z1617,Z6122,Z1617,Z1617⟩,(R u116 Z2674 116)⟩,⟨⟨(R Z350 u69 69),Z4136,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u18 Z1106 18),(R Z5096 u50 50),(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R u101 Z1894 101),Z6570,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z2950 57)⟩,⟨⟨Z570,(R Z4448 u50 50),Z570,Z570⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5361,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2194 u44 44),Z6889,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨Z713,(R Z4752 u8 8),Z713,Z713⟩,⟨Z1504,Z5770,Z1504,Z1504⟩,⟨Z2385,Z7301,Z2385,Z2385⟩,Z3596⟩⟩,⟨⟨⟨Z161,Z3862,Z161,Z161⟩,⟨(R u18 Z894 18),Z4921,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R u128 Z1645 128),Z6246,(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z394,Z4208,Z394,Z394⟩,⟨(R u55 Z1158 55),Z5155,(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨(R u37 Z1969 37),Z6656,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u74 Z605 74),Z4525,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1378 91),Z5420,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2267 108),Z6938,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3378⟩,⟨⟨Z749,(R Z4769 u8 8),Z749,Z749⟩,⟨Z1524,Z5965,Z1524,Z1524⟩,⟨Z2429,Z7423,Z2429,Z2429⟩,Z3641⟩⟩,⟨⟨⟨Z192,Z3934,Z192,Z192⟩,⟨(R u91 Z977 91),Z4984,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1787 u33 33),Z6320,(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R u55 (R Z2832 u53 53) 55)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4276,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1210,Z5206,Z1210,Z1210⟩,⟨(R (R Z2033 u8 8) u38 38),Z6742,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,Z3155⟩,⟨⟨(R Z665 u69 69),Z4588,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1395 27),Z5490,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2311 101),Z7011,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3456⟩,⟨⟨Z770,(R Z4802 u8 8),Z770,Z770⟩,⟨Z1544,Z6007,Z1544,Z1544⟩,⟨(R u108 Z2462 108),Z7635,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z801 u8 8),(R Z4845 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1585 91),Z6071,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R (R (R Z2511 u33 33) u50 50) u53 53)⟩,⟨⟨(R Z322 u8 8),Z4052,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1070 85),Z5077,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u116 Z1854 116),Z6498,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u27 Z524 27),Z4380,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1241,Z5330,Z1241,Z1241⟩,⟨(R u34 Z2122 34),Z6830,(R u34 Z2122 34),(R u34 Z2122 34)⟩,(R Z3263 u119 119)⟩,⟨⟨Z701,(R Z4688 u50 50),Z701,Z701⟩,⟨(R u85 Z1475 85),(R Z5639 u50 50),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z2354 u38 38),Z7122,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3820,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z823,(R (R Z4883 u8 8) u50 50),Z823,Z823⟩,⟨(R Z1629 u64 64),Z6135,(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u116 Z2680 116)⟩,⟨⟨Z382,Z4152,Z382,Z382⟩,⟨(R u54 Z1110 54),Z5104,(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨(R u101 Z1899 101),Z6578,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2977 121)⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4468,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨Z1307,(R Z5370 u124 124),Z1307,Z1307⟩,⟨(R u108 Z2203 108),Z6895,(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3322⟩,⟨⟨Z717,(R Z4756 u8 8),Z717,Z717⟩,⟨Z1509,(R Z5805 u50 50),Z1509,Z1509⟩,⟨Z2390,Z7335,Z2390,Z2390⟩,Z3613⟩⟩,⟨⟨⟨Z172,Z3868,Z172,Z172⟩,⟨(R (R u18 (R Z908 u2 2) 18) u50 50),Z4930,(R (R u18 (R Z908 u2 2) 18) u50 50),(R (R u18 (R Z908 u2 2) 18) u50 50)⟩,⟨(R u128 Z1650 128),Z6262,(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R u54 (R (R Z2777 u38 38) u53 53) 54)⟩,⟨⟨Z398,Z4228,Z398,Z398⟩,⟨(R u85 Z1176 85),(R Z5172 u50 50),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1973 37),Z6719,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u108 Z609 108),(R Z4544 u124 124),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1382 91),(R Z5428 u124 124),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R u108 Z2273 108) u124 124),Z6973,(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,Z3385⟩,⟨⟨Z754,(R Z4773 u8 8),Z754,Z754⟩,⟨Z1528,Z5984,Z1528,Z1528⟩,⟨Z2433,Z7429,Z2433,Z2433⟩,Z3652⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z3988 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z985,Z5014,Z985,Z985⟩,⟨Z1812,Z6329,Z1812,Z1812⟩,(R u55 Z2869 55)⟩,⟨⟨(R u74 Z488 74),(R Z4301 u124 124),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1219,Z5240,Z1219,Z1219⟩,⟨Z2052,Z6768,Z2052,Z2052⟩,(R u54 Z3175 54)⟩,⟨⟨(R Z670 u69 69),Z4616,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1400 27),Z5511,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2320 101),Z7059,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3470⟩,⟨⟨Z774,(R Z4809 u8 8),Z774,Z774⟩,⟨Z1548,Z6030,Z1548,Z1548⟩,⟨(R u108 Z2466 108),Z7654,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3762,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z807,(R Z4855 u8 8),Z807,Z807⟩,⟨(R u91 Z1592 91),Z6080,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R (R (R Z2592 u82 82) u98 98) u118 118)⟩,⟨⟨Z332,Z4084,Z332,Z332⟩,⟨(R u85 Z1079 85),(R Z5085 u124 124),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6503,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u91 Z548 91),(R Z4400 u50 50),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1247,Z5341,Z1247,Z1247⟩,⟨(R u108 (R u74 Z2147 74) 108),Z6848,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,(R u128 Z3298 128)⟩,⟨⟨Z705,Z4716,Z705,Z705⟩,⟨Z1483,Z5668,Z1483,Z1483⟩,⟨Z2374,Z7140,Z2374,Z2374⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z827,(R Z4888 u8 8),Z827,Z827⟩,⟨Z1634,Z6140,Z1634,Z1634⟩,(R u116 Z2692 116)⟩,⟨⟨Z386,(R Z4165 u50 50),Z386,Z386⟩,⟨(R u54 (R u18 Z1114 18) 54),(R Z5112 u124 124),(R u54 (R u18 Z1114 18) 54),(R u54 (R u18 Z1114 18) 54)⟩,⟨(R u101 Z1935 101),Z6606,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u74 Z593 74),Z4488,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u74 Z1349 74),Z5378,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u108 Z2250 108),Z6921,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3351⟩,⟨⟨Z728,(R Z4760 u8 8),Z728,Z728⟩,⟨Z1513,(R Z5858 u50 50),Z1513,Z1513⟩,⟨Z2398,Z7345,Z2398,Z2398⟩,Z3618⟩⟩,⟨⟨⟨Z179,Z3876,Z179,Z179⟩,⟨(R u27 Z945 27),Z4945,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6274,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u55 Z2812 55)⟩,⟨⟨Z402,(R Z4244 u124 124),Z402,Z402⟩,⟨(R u85 Z1186 85),(R Z5182 u50 50),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1988 101),Z6725,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u57 Z3111 57)⟩,⟨⟨Z621,Z4560,Z621,Z621⟩,⟨(R u91 Z1387 91),Z5441,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2278 37),Z6983,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3432⟩,⟨⟨Z759,(R Z4780 u8 8),Z759,Z759⟩,⟨Z1534,Z5994,Z1534,Z1534⟩,⟨Z2439,Z7439,Z2439,Z2439⟩,Z3663⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R Z4004 u8 8),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u18 Z1001 18),(R Z5051 u124 124),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨Z1817,Z6450,Z1817,Z1817⟩,(R u116 Z2904 116)⟩,⟨⟨(R u74 Z499 74),Z4320,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R Z1227 u8 8),Z5270,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2057,Z6774,Z2057,Z2057⟩,(R u128 Z3187 128)⟩,⟨⟨Z675,(R Z4640 u124 124),Z675,Z675⟩,⟨(R u27 Z1404 27),Z5544,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2330,Z7071,Z2330,Z2330⟩,Z3491⟩,⟨⟨Z778,(R Z4813 u8 8),Z778,Z778⟩,⟨Z1553,Z6041,Z1553,Z1553⟩,⟨Z2470,Z7673,Z2470,Z2470⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3746,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z787,(R Z4831 u8 8),Z787,Z787⟩,⟨(R u27 Z1565 27),Z6056,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u128 Z2475 128),Z7707,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4024 u8 8),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u116 Z1025 116),(R Z5067 u50 50),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u34 Z1831 34),Z6461,(R u34 Z1831 34),(R u34 Z1831 34)⟩,(R u57 Z2924 57)⟩,⟨⟨(R u74 Z508 74),Z4344,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1233,Z5314,Z1233,Z1233⟩,⟨Z2062,Z6787,Z2062,Z2062⟩,Z3203⟩,⟨⟨Z686,Z4660,Z686,Z686⟩,⟨(R u91 Z1426 91),(R Z5581 u124 124),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2339,Z7107,Z2339,Z2339⟩,Z3510⟩⟩,⟨⟨⟨Z88,Z3810,Z88,Z88⟩,⟨Z815,(R Z4864 u8 8),Z815,Z815⟩,⟨Z1606,Z6108,Z1606,Z1606⟩,(R u116 Z2630 116)⟩,⟨⟨(R Z347 u69 69),Z4116,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5090,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1890 101),Z6514,(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2946⟩,⟨⟨(R u91 Z558 91),Z4432,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5352,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u74 Z2162 74),Z6869,(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u128 Z3306 128)⟩,⟨⟨(R u74 Z710 74),(R Z4747 u8 8),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1501,(R Z5711 u50 50),Z1501,Z1501⟩,⟨Z2380,Z7296,Z2380,Z2380⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3859,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u18 (R u1 Z840 1) 18),Z4906,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u128 Z1642 128),Z6233,(R u128 Z1642 128),(R u128 Z1642 128)⟩,(R (R u116 Z2698 116) u124 124)⟩,⟨⟨Z391,Z4196,Z391,Z391⟩,⟨Z1135,(R Z5142 u50 50),Z1135,Z1135⟩,⟨(R u37 Z1960 37),Z6612,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u74 Z602 74),Z4516,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u27 Z1371 27),(R Z5416 u124 124),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2260 108),Z6934,(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3373⟩,⟨⟨Z739,(R Z4766 u8 8),Z739,Z739⟩,⟨Z1519,Z5956,Z1519,Z1519⟩,⟨Z2415,Z7371,Z2415,Z2415⟩,Z3635⟩⟩,⟨⟨⟨Z189,Z3883,Z189,Z189⟩,⟨(R u91 Z970 91),Z4969,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38) u50 50),Z6314,(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38) u50 50),(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38) u50 50)⟩,(R u55 (R Z2827 u53 53) 55)⟩,⟨⟨(R u1 Z417 1),Z4264,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1205,Z5198,Z1205,Z1205⟩,⟨Z2016,Z6737,Z2016,Z2016⟩,(R u121 Z3136 121)⟩,⟨⟨Z645,Z4576,Z645,Z645⟩,⟨(R u91 Z1392 91),Z5469,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2304 101),Z7003,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3443⟩,⟨⟨Z765,(R Z4792 u8 8),Z765,Z765⟩,⟨Z1539,Z6000,Z1539,Z1539⟩,⟨(R Z2459 u64 64),Z7463,(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3752,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z796,(R Z4838 u8 8),Z796,Z796⟩,⟨(R u27 Z1572 27),Z6068,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u108 Z2479 108),Z7782,(R u108 Z2479 108),(R u108 Z2479 108)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4040 u8 8) u124 124),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u116 Z1035 116),Z5074,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1851,Z6470,Z1851,Z1851⟩,(R u121 Z2932 121)⟩,⟨⟨Z512,Z4364,Z512,Z512⟩,⟨Z1238,(R Z5321 u50 50),Z1238,Z1238⟩,⟨(R u121 Z2093 121),Z6821,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u128 Z3240 128)⟩,⟨⟨(R u74 Z698 74),(R Z4676 u50 50),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R Z1469 u21 21),Z5613,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2348,Z7113,Z2348,Z2348⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3816,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z819,(R Z4874 u8 8),Z819,Z819⟩,⟨Z1620,Z6123,Z1620,Z1620⟩,(R u116 Z2676 116)⟩,⟨⟨(R Z352 u69 69),Z4140,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u18 Z1107 18),Z5098,(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R u101 Z1895 101),Z6571,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z2952 57)⟩,⟨⟨Z582,Z4456,Z582,Z582⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5362,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2197 108),Z6890,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨(R u74 Z714 74),(R Z4753 u8 8),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1505,(R Z5783 u124 124),Z1505,Z1505⟩,⟨Z2386,Z7302,Z2386,Z2386⟩,Z3602⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3863,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨(R u18 (R Z904 u2 2) 18),Z4924,(R u18 (R Z904 u2 2) 18),(R u18 (R Z904 u2 2) 18)⟩,⟨Z1646,Z6250,Z1646,Z1646⟩,(R u54 Z2768 54)⟩,⟨⟨Z395,Z4216,Z395,Z395⟩,⟨(R u55 Z1167 55),(R Z5159 u50 50),(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u55 (R u37 Z1970 37) 55),Z6713,(R u55 (R u37 Z1970 37) 55),(R u55 (R u37 Z1970 37) 55)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z4528,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u91 Z1379 91),Z5421,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R u108 Z2270 108) u124 124),Z6940,(R (R u108 Z2270 108) u124 124),(R (R u108 Z2270 108) u124 124)⟩,Z3380⟩,⟨⟨Z751,(R Z4770 u8 8),Z751,Z751⟩,⟨Z1525,Z5966,Z1525,Z1525⟩,⟨Z2430,Z7425,Z2430,Z2430⟩,Z3642⟩⟩,⟨⟨⟨Z193,(R Z3976 u8 8),Z193,Z193⟩,⟨(R u91 Z979 91),Z4987,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1788 u33 33),Z6325,(R Z1788 u33 33),(R Z1788 u33 33)⟩,Z2859⟩,⟨⟨(R u65 Z443 65),Z4280,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1212,Z5215,Z1212,Z1212⟩,⟨(R (R Z2034 u8 8) u38 38),Z6743,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,Z3158⟩,⟨⟨(R Z666 u69 69),Z4596,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1397 27),(R Z5491 u124 124),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2313 101),Z7022,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3460⟩,⟨⟨Z771,(R Z4805 u8 8),Z771,Z771⟩,⟨Z1545,Z6009,Z1545,Z1545⟩,⟨Z2463,Z7637,Z2463,Z2463⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3757,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z803 u8 8),(R Z4847 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1586 91),Z6072,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u121 Z2516 121)⟩,⟨⟨(R Z323 u8 8),Z4056,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1073 85),Z5081,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6500,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u27 Z529 27),Z4384,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨Z1243,Z5333,Z1243,Z1243⟩,⟨(R u34 Z2134 34),Z6831,(R u34 Z2134 34),(R u34 Z2134 34)⟩,(R u128 Z3292 128)⟩,⟨⟨(R u74 Z702 74),(R Z4692 u50 50),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1476,(R Z5641 u50 50),Z1476,Z1476⟩,⟨(R Z2355 u38 38),Z7123,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3823,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z824,(R Z4885 u8 8),Z824,Z824⟩,⟨(R Z1630 u64 64),Z6136,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u116 Z2685 116)⟩,⟨⟨Z383,Z4156,Z383,Z383⟩,⟨(R u54 Z1111 54),Z5105,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R u101 Z1901 101),Z6580,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z590 u44 44),Z4472,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u18 Z1318 18),Z5371,(R u18 Z1318 18),(R u18 Z1318 18)⟩,⟨(R u108 Z2205 108),Z6896,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3337⟩,⟨⟨Z721,(R Z4757 u8 8),Z721,Z721⟩,⟨Z1510,(R Z5841 u50 50),Z1510,Z1510⟩,⟨Z2392,Z7337,Z2392,Z2392⟩,Z3614⟩⟩,⟨⟨⟨Z173,Z3873,Z173,Z173⟩,⟨(R (R u18 (R Z909 u2 2) 18) u50 50),Z4933,(R (R u18 (R Z909 u2 2) 18) u50 50),(R (R u18 (R Z909 u2 2) 18) u50 50)⟩,⟨(R u128 Z1651 128),Z6263,(R u128 Z1651 128),(R u128 Z1651 128)⟩,(R u54 (R (R (R Z2778 u38 38) u50 50) u53 53) 54)⟩,⟨⟨Z399,(R Z4232 u50 50),Z399,Z399⟩,⟨(R u85 Z1177 85),Z5174,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u55 (R u37 Z1974 37) 55),Z6720,(R u55 (R u37 Z1974 37) 55),(R u55 (R u37 Z1974 37) 55)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨(R u108 Z610 108),Z4548,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1383 91),Z5431,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R u108 Z2274 108) u124 124),Z6974,(R (R u108 Z2274 108) u124 124),(R (R u108 Z2274 108) u124 124)⟩,Z3386⟩,⟨⟨Z755,(R Z4776 u8 8),Z755,Z755⟩,⟨Z1529,Z5986,Z1529,Z1529⟩,⟨Z2434,Z7435,Z2434,Z2434⟩,Z3653⟩⟩,⟨⟨⟨Z247,(R Z3992 u8 8),Z247,Z247⟩,⟨Z989,Z5017,Z989,Z989⟩,⟨Z1813,Z6330,Z1813,Z1813⟩,(R u54 Z2875 54)⟩,⟨⟨(R u74 Z496 74),(R Z4304 u124 124),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R Z1224 u8 8),(R Z5241 u50 50),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2053,Z6770,Z2053,Z2053⟩,(R u54 Z3176 54)⟩,⟨⟨Z671,Z4620,Z671,Z671⟩,⟨(R u27 Z1401 27),Z5514,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2322 101),Z7060,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3472⟩,⟨⟨Z775,(R (R Z4810 u8 8) u124 124),Z775,Z775⟩,⟨Z1549,Z6032,Z1549,Z1549⟩,⟨(R u128 (R u108 Z2467 108) 128),Z7655,(R u128 (R u108 Z2467 108) 128),(R u128 (R u108 Z2467 108) 128)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3763,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z808,(R (R Z4856 u8 8) u124 124),Z808,Z808⟩,⟨(R u91 Z1596 91),Z6081,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2594⟩,⟨⟨Z334,Z4096,Z334,Z334⟩,⟨(R u85 Z1083 85),Z5086,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u37 Z1879 37),Z6504,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u91 Z550 91),(R Z4412 u124 124),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1249,Z5345,Z1249,Z1249⟩,⟨(R u74 Z2150 74),Z6850,(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u128 Z3299 128)⟩,⟨⟨Z706,(R Z4724 u124 124),Z706,Z706⟩,⟨(R u85 Z1487 85),Z5670,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2376,Z7146,Z2376,Z2376⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3833,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z828,(R (R Z4890 u8 8) u50 50),Z828,Z828⟩,⟨Z1635,Z6146,Z1635,Z1635⟩,(R (R u116 Z2694 116) u124 124)⟩,⟨⟨Z387,(R Z4168 u50 50),Z387,Z387⟩,⟨(R u54 Z1115 54),Z5120,(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R u101 Z1940 101),Z6608,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R Z4492 u50 50),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u74 Z1352 74),Z5399,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u108 Z2251 108),Z6923,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3352⟩,⟨⟨Z729,(R Z4761 u8 8),Z729,Z729⟩,⟨Z1515,Z5883,Z1515,Z1515⟩,⟨Z2401,Z7347,Z2401,Z2401⟩,Z3619⟩⟩,⟨⟨⟨Z184,Z3879,Z184,Z184⟩,⟨(R u27 Z947 27),Z4952,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6302,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u55 Z2813 55)⟩,⟨⟨Z403,Z4248,Z403,Z403⟩,⟨(R u85 Z1188 85),(R Z5187 u124 124),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1995 101),Z6726,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 Z3112 57)⟩,⟨⟨Z622,Z4564,Z622,Z622⟩,⟨(R u91 Z1388 91),Z5447,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2281 37),Z6984,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3434⟩,⟨⟨Z760,(R Z4782 u8 8),Z760,Z760⟩,⟨Z1535,Z5996,Z1535,Z1535⟩,⟨Z2444,Z7453,Z2444,Z2444⟩,Z3665⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),(R Z4008 u8 8),(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,⟨(R u18 Z1003 18),Z5057,(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨Z1818,Z6451,Z1818,Z1818⟩,(R u128 Z2905 128)⟩,⟨⟨(R u74 Z501 74),Z4324,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1228,Z5273,Z1228,Z1228⟩,⟨Z2058,Z6781,Z2058,Z2058⟩,(R u128 Z3188 128)⟩,⟨⟨Z679,Z4644,Z679,Z679⟩,⟨(R u91 Z1421 91),Z5547,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2332,Z7073,Z2332,Z2332⟩,Z3493⟩,⟨⟨Z780,(R Z4815 u8 8),Z780,Z780⟩,⟨(R u27 Z1554 27),Z6042,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u128 Z2471 128),Z7697,(R u128 Z2471 128),(R u128 Z2471 128)⟩,Z3724⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35028 ok35028)
