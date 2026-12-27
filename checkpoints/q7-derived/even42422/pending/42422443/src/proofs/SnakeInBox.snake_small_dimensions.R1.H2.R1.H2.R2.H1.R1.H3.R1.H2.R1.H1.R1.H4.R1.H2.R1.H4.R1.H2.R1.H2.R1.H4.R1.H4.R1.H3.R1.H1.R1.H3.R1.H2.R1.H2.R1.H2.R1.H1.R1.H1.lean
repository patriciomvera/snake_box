import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s41912 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 113643749955258445950812216) (lf 9445624755439914237964) (lf 57349)) (node (lf 35736342749209) (lf 3342701) (lf 140746079010896) (lf 35736342749209)) (node (lf 11658900736126696718364) (lf 9150341752166807830558) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 121510733455517) (lf 9298276031209849946212) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 900812293645844612) (lf 141304358887647) (lf 140748495257636) (lf 900812293645844612)) (node (lf 3154436131) (lf 1026913083346157608) (lf 3154436131) (lf 3154436131)) (node (lf 141300197728417) (lf 9298113868637915480104) (lf 141300197728417) (lf 141300197728417)) (node (lf 15772459235) (lf 12013928496) (lf 15772459235) (lf 15772459235))) (node (node (lf 2080579607) (lf 3514795) (lf 8781442893991406600212) (lf 2080579607)) (node (lf 131403519221927) (lf 1144050654123114616) (lf 131403519221927) (lf 131403519221927)) (node (lf 1925259) (lf 1135039059036438640) (lf 1925259) (lf 1925259)) (node (lf 16846266603) (lf 1112511168515915868) (lf 16846266603) (lf 16846266603))) (node (node (lf 51129237069845) (lf 3391803) (lf 8781496943784004911136) (lf 51129237069845)) (node (lf 93696104730989123072213014) (lf 954857689472204828) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1108007568553853078) (lf 8265105220901695832128) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7584194609) (lf 8707863076682223829000) (lf 7584194609) (lf 7584194609)))) (node (node (node (lf 1204359) (lf 16980598971) (lf 9445732841830971326476) (lf 1204359)) (node (lf 123705863938201) (lf 3449251) (lf 123705863938201) (lf 123705863938201)) (node (lf 139100905906333) (lf 8855401012569777553438) (lf 139100905906333) (lf 139100905906333)) (node (lf 52232909938719) (lf 806234502379896840) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 3288604685) (lf 70927023808609) (lf 130854501072956) (lf 3288604685)) (node (lf 3288670245) (lf 1008905281906409524) (lf 3288670245) (lf 3288670245)) (node (lf 15302557896) (lf 9298275998224501112872) (lf 15302557896) (lf 15302557896)) (node (lf 134706081079461) (lf 14765416540) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 18143619768341) (lf 3227925) (lf 6493974574551758274586) (lf 18143619768341)) (node (lf 97318524526761) (lf 1135001674298916888) (lf 97318524526761) (lf 97318524526761)) (node (lf 16040714439) (lf 9150422829054728552500) (lf 16040714439) (lf 16040714439)) (node (lf 139104396091621) (lf 87970057289736) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 88521223397525) (lf 3211591) (lf 990882084149657636) (lf 88521223397525)) (node (lf 1515577) (lf 8412526031313100505116) (lf 1515577) (lf 1515577)) (node (lf 66526963769417) (lf 8855401035659521736776) (lf 66526963769417) (lf 66526963769417)) (node (lf 958547) (lf 5903624713299868942348) (lf 958547) (lf 958547)))) (node (node (node (lf 1122437) (lf 114852675792889672658419772) (lf 87971265249306) (lf 1122437)) (node (lf 1017911383462019235) (lf 3277185) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8523341855) (lf 1116987276863143976) (lf 8523341855) (lf 8523341855)) (node (lf 1843297) (lf 806234502648332300) (lf 1843297) (lf 1843297))) (node (node (lf 10403111059) (lf 116061638510494949099438144) (lf 14898937944) (lf 10403111059)) (node (lf 828759099802173576) (lf 1080969473014235200) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 963883583378350214) (lf 1135009372222488634) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 8121016421) (lf 806241100657721370) (lf 8121016421) (lf 8121016421))) (node (node (lf 101715094446217) (lf 3522845) (lf 8191147086930162090010) (lf 101715094446217)) (node (lf 434227) (lf 7896161310237346398232) (lf 434227) (lf 434227)) (node (lf 14295916691) (lf 9298239976024551850036) (lf 14295916691) (lf 14295916691)) (node (lf 69826438291503) (lf 666607517010395144) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 103914386137229) (lf 3162451) (lf 990888681219424304) (lf 103914386137229)) (node (lf 12953526425) (lf 9150485866255372320796) (lf 12953526425) (lf 12953526425)) (node (lf 6376087579) (lf 8486511196778003169364) (lf 6376087579) (lf 6376087579)) (node (lf 1728691) (lf 8191048000041778364428) (lf 1728691) (lf 1728691)))) (node (node (node (lf 891803995751907463) (lf 139104664395965) (lf 10738073632) (lf 891803995751907463)) (node (lf 95119098552453) (lf 1026906486276390940) (lf 95119098552453) (lf 95119098552453)) (node (lf 70922862534689) (lf 9150422822457658785832) (lf 70922862534689) (lf 70922862534689)) (node (lf 70925010280529) (lf 1112519959240359948) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 117108257235091) (lf 141303956250849) (lf 693635711844433940) (lf 117108257235091)) (node (lf 130304812884133) (lf 1080987065200279648) (lf 130304812884133) (lf 130304812884133)) (node (lf 13490503816) (lf 1008923975818674262) (lf 13490503816) (lf 13490503816)) (node (lf 7583899689) (lf 1112511165563125808) (lf 7583899689) (lf 7583899689))) (node (node (lf 10404224882845128286226) (lf 3309867) (lf 1071941381092147226) (lf 10404224882845128286226)) (node (lf 93091568025196665124454420) (lf 6198817663272125448220) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14832803989) (lf 8855401027962940342330) (lf 14832803989) (lf 14832803989)) (node (lf 9372026984762365821102) (lf 738665111585325064) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10551960982613844549654) (lf 3244383) (lf 108857557385286) (lf 10551960982613844549654)) (node (lf 9224227824150620029082) (lf 9371954881531346681884) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555816989) (lf 9298276023513268551766) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980549813) (lf 8781388846397831544844) (lf 16980549813) (lf 16980549813))))) (node (node (node (node (lf 155655) (lf 136905708437688) (lf 1071933684510752780) (lf 155655)) (node (lf 4362346525) (lf 3285391) (lf 1071978764487606352) (lf 4362346525)) (node (lf 139101174472891) (lf 1008900885134966814) (lf 139101174472891) (lf 139101174472891)) (node (lf 139103053717661) (lf 9298276037806919712880) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 1155211) (lf 140203773386943) (lf 11811881008) (lf 1155211)) (node (lf 11342766215) (lf 105564660129856) (lf 11342766215) (lf 11342766215)) (node (lf 141300197630113) (lf 8412724196293774934056) (lf 141300197630113) (lf 141300197630113)) (node (lf 1053968771944571042) (lf 12617932860) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 5838725143) (lf 3227913) (lf 891794095449096212) (lf 5838725143)) (node (lf 130853696299174) (lf 6641530511643681980440) (lf 130853696299174) (lf 130853696299174)) (node (lf 5436448781) (lf 1144052855360962684) (lf 5436448781) (lf 5436448781)) (node (lf 1941613) (lf 6051162634893771505672) (lf 1941613) (lf 1941613))) (node (node (lf 18143888187405) (lf 3195197) (lf 8191345248612301635616) (lf 18143888187405)) (node (lf 1515671) (lf 1116987276057837596) (lf 1515671) (lf 1515671)) (node (lf 48934106603545) (lf 9150593972437638709312) (lf 48934106603545) (lf 48934106603545)) (node (lf 8657969233) (lf 90169349013516) (lf 8657969233) (lf 8657969233)))) (node (node (node (lf 1335443) (lf 16846250171) (lf 87970862596116) (lf 1335443)) (node (lf 1008894837821505688) (lf 3219847) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 9298023808194401632412) (lf 9298185920734395400222) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 105784551419033653416149022) (lf 98415418146824) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 5436088329) (lf 70927023611969) (lf 120959567364166) (lf 5436088329)) (node (lf 89462576903014139050622984) (lf 1116991672963498036) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 15302557828) (lf 1035923583350390830) (lf 15302557828) (lf 15302557828)) (node (lf 1892455) (lf 16577708126) (lf 1892455) (lf 1892455))) (node (node (lf 48930482233365) (lf 3375385) (lf 8707583863400931000346) (lf 48930482233365)) (node (lf 132504104607919) (lf 8486313005409049673752) (lf 132504104607919) (lf 132504104607919)) (node (lf 7583965263) (lf 8486403092794760036404) (lf 7583965263) (lf 7583965263)) (node (lf 1135039063399416036) (lf 108860778528776) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 86322065875085) (lf 3162443) (lf 990882084149723172) (lf 86322065875085)) (node (lf 8120639541) (lf 9371756723147742019612) (lf 8120639541) (lf 8120639541)) (node (lf 103972048137830297584173128) (lf 8855464086054305038408) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 2007267) (lf 666609716033650700) (lf 2007267) (lf 2007267)))) (node (node (node (lf 11074183301) (lf 141304224768221) (lf 108861986488346) (lf 11074183301)) (node (lf 10773348927599102173218) (lf 837753102903230488) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 17114341567) (lf 8412499016312405999656) (lf 17114341567) (lf 17114341567)) (node (lf 53332690051105) (lf 846775145632071692) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 1220629) (lf 141304359002305) (lf 122060555403356) (lf 1220629)) (node (lf 163831125229602) (lf 1026930675532202056) (lf 163831125229602) (lf 163831125229602)) (node (lf 1646665) (lf 1144019870012129344) (lf 1646665) (lf 1646665)) (node (lf 7584145449) (lf 1112510064575086618) (lf 7584145449) (lf 7584145449))) (node (node (lf 828750302635278484) (lf 3178789) (lf 8117414153830718210074) (lf 828750302635278484)) (node (lf 1482931) (lf 9150539907251877609496) (lf 1482931) (lf 1482931)) (node (lf 1744981) (lf 8265006138411358617658) (lf 1744981) (lf 1744981)) (node (lf 140203907735787) (lf 6493947543058389352456) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 6936696433977169445004) (lf 3227993) (lf 990888681219489840) (lf 6936696433977169445004)) (node (lf 16711622809) (lf 8855392004271011168284) (lf 16711622809) (lf 16711622809)) (node (lf 14967087323) (lf 9298185950421209350228) (lf 14967087323) (lf 14967087323)) (node (lf 8121131093) (lf 6936696424625011425292) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 22541666164743) (lf 9445872513900345000124) (lf 129753110380576) (lf 22541666164743)) (node (lf 125905424130181) (lf 1134992877333479452) (lf 125905424130181) (lf 125905424130181)) (node (lf 96718788228421268288176160) (lf 8486367057400671240232) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 106390194929471084095471648) (lf 16577101844) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 117108525703317) (lf 9482770506747171700960) (lf 8707556838504631844884) (lf 117108525703317)) (node (lf 1062952877965025444) (lf 1144037459983581280) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 876621) (lf 1035951071141085280) (lf 876621) (lf 876621)) (node (lf 13282196226605658472488) (lf 135802974306374) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 6862900449933387776138) (lf 3440943) (lf 1071941381092212762) (lf 6862900449933387776138)) (node (lf 103915996881045) (lf 9371657643955939688476) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 8486511182484352008250) (lf 1761367) (lf 1761367)) (node (lf 7584211053) (lf 8117360100739585015816) (lf 7584211053) (lf 7584211053))) (node (node (lf 122606352326807) (lf 3473761) (lf 1071965570347958342) (lf 122606352326807)) (node (lf 35738222026805) (lf 9298185919634883772444) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725987057741) (lf 9298185957018279116896) (lf 68725987057741) (lf 68725987057741)) (node (lf 991351) (lf 8117360102938608271372) (lf 991351) (lf 991351))))) (node (node (node (node (lf 548883) (lf 8389615675) (lf 1062926485121859596) (lf 548883)) (node (lf 87046201075363972919820312) (lf 3359091) (lf 1062970465587003480) (lf 87046201075363972919820312)) (node (lf 139100906021037) (lf 1144008873956327454) (lf 139100906021037) (lf 139100906021037)) (node (lf 1135028616763703452) (lf 1466487) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 1207006483456303108) (lf 9445881518900173848766) (lf 130853695766576) (lf 1207006483456303108)) (node (lf 11745419399) (lf 131952938975299) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933595480224) (lf 8486529186987256873000) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7852630117) (lf 16577511494) (lf 7852630117) (lf 7852630117))) (node (node (lf 14429659287) (lf 3260685) (lf 990873288056635412) (lf 14429659287)) (node (lf 35737416622121) (lf 8855193843688383250456) (lf 35737416622121) (lf 35737416622121)) (node (lf 1695823) (lf 8855401021365870575662) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314408012) (lf 630578720528236552) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 51129505521677) (lf 3350935) (lf 8117360116132747804708) (lf 51129505521677)) (node (lf 1466519) (lf 7084333436405832597532) (lf 1466519) (lf 1466519)) (node (lf 66526426882121) (lf 9150666030031676768320) (lf 66526426882121) (lf 66526426882121)) (node (lf 141303419363565) (lf 9395896332) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 1409359877) (lf 70926889607261) (lf 108861583835156) (lf 1409359877)) (node (lf 1008911880453062808) (lf 3441021) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 4362592303) (lf 9372062969021915398174) (lf 4362592303) (lf 4362592303)) (node (lf 140202833862815) (lf 12013633548) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 1225023082331373576) (lf 70926889525345) (lf 140750776959046) (lf 1225023082331373576)) (node (lf 101716705222821) (lf 1008908580441292858) (lf 101716705222821) (lf 101716705222821)) (node (lf 98530627489893313900199942) (lf 1080962878159061044) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143526599) (lf 16577822828) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 84628054252200188107210772) (lf 3522841) (lf 738675006653104154) (lf 84628054252200188107210772)) (node (lf 132504104607913) (lf 7084387477402337886232) (lf 132504104607913) (lf 132504104607913)) (node (lf 7583965257) (lf 8855401024664405458996) (lf 7583965257) (lf 7583965257)) (node (lf 1135039063399366828) (lf 122054918258696) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 121506572230797) (lf 3293515) (lf 846773492338098224) (lf 121506572230797)) (node (lf 3825541145) (lf 7896071240443822080028) (lf 3825541145) (lf 3825541145)) (node (lf 103972048137830297449857048) (lf 9150666034429723279432) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2023651) (lf 8707529812508821061644) (lf 2023651) (lf 2023651)))) (node (node (node (lf 4764803079) (lf 141304224719085) (lf 122056126218266) (lf 4764803079)) (node (lf 10773348927599102173188) (lf 94568470110236) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 12819226783) (lf 9297942731852075089960) (lf 12819226783) (lf 12819226783)) (node (lf 70925010329681) (lf 98415686582284) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 46732801187861) (lf 141304358904001) (lf 129757271130206) (lf 46732801187861)) (node (lf 1342130966965370914) (lf 1026937272601968724) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 5973286983) (lf 1080973873275338824) (lf 5973286983) (lf 5973286983)) (node (lf 8121098341) (lf 806241101328810020) (lf 8121098341) (lf 8121098341))) (node (node (lf 1269787) (lf 3309861) (lf 8117459189826991996954) (lf 1269787)) (node (lf 1482805) (lf 9371909843336049639448) (lf 1482805) (lf 1482805)) (node (lf 51133264076821) (lf 9298059835337991585850) (lf 51133264076821) (lf 51133264076821)) (node (lf 140203907735759) (lf 8191047997842755108872) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 8117414155484147122316) (lf 3178845) (lf 8707854091473201627184) (lf 8117414155484147122316)) (node (lf 67624059232283) (lf 8855401011470265925660) (lf 67624059232283) (lf 67624059232283)) (node (lf 14967070931) (lf 9298276022413756923988) (lf 14967070931) (lf 14967070931)) (node (lf 7852564533) (lf 8707583855704349605900) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 92919001325703) (lf 2089087) (lf 103365099356196) (lf 92919001325703)) (node (lf 6641602578041397330052) (lf 864777999202385950) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197744829) (lf 8486403086197690269736) (lf 141300197744829) (lf 141300197744829)) (node (lf 141302345474209) (lf 12013797408) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 117110136348821) (lf 9482770504547611443392) (lf 8117306064141126238228) (lf 117110136348821)) (node (lf 8707709976289488437388) (lf 1135032459752079460) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 876611) (lf 1144037462198173792) (lf 876611) (lf 876611)) (node (lf 7315742819) (lf 122057803939920) (lf 7315742819) (lf 7315742819))) (node (node (lf 8043618172539877081226) (lf 3424565) (lf 9445723842328297963546) (lf 8043618172539877081226)) (node (lf 6936804533563976614036) (lf 7822176177757792567324) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 9150611983537613340730) (lf 48934106488855) (lf 48934106488855)) (node (lf 8657969263) (lf 8117414143935113560072) (lf 8657969263) (lf 8657969263))) (node (node (lf 855771900802187414) (lf 3228009) (lf 1071965570348023878) (lf 855771900802187414)) (node (lf 68723570860085) (lf 9298239962830412316700) (lf 68723570860085) (lf 68723570860085)) (node (lf 105180088500219139439820828) (lf 9150666047623862812768) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2040055) (lf 8117414146134136815628) (lf 2040055) (lf 2040055))))) (node (node (node (node (lf 1138821) (lf 8255135803) (lf 8707854071681992327180) (lf 1138821)) (node (lf 106113677910169) (lf 3539315) (lf 9445732885811436437596) (lf 106113677910169)) (node (lf 106115557073053) (lf 9150422816960100646942) (lf 106115557073053) (lf 106115557073053)) (node (lf 69825498701911) (lf 16577003528) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 94568470126730) (lf 70927023841393) (lf 12617187388) (lf 94568470126730)) (node (lf 1384489) (lf 1026916381881040942) (lf 1384489) (lf 1384489)) (node (lf 680003) (lf 9150620980841263448104) (lf 680003) (lf 680003)) (node (lf 15906676963) (lf 2023504) (lf 15906676963) (lf 15906676963))) (node (node (lf 14429708439) (lf 3440913) (lf 1153002877057892372) (lf 14429708439)) (node (lf 7583703087) (lf 1008900884732313624) (lf 7583703087) (lf 7583703087)) (node (lf 6375989319) (lf 9298239972726016966702) (lf 6375989319) (lf 6375989319)) (node (lf 139104396091627) (lf 8781280757807751200776) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 51131384569877) (lf 3473729) (lf 891802892078989348) (lf 51131384569877)) (node (lf 1368215) (lf 7084360458003596869660) (lf 1368215) (lf 1368215)) (node (lf 66526963769429) (lf 9372062987713613070400) (lf 66526963769429) (lf 66526963769429)) (node (lf 140753663541484) (lf 129751768203276) (lf 140753663541484) (lf 140753663541484)))) (node (node (node (lf 2483200005) (lf 70926889492541) (lf 122055723565076) (lf 2483200005)) (node (lf 811043) (lf 3408255) (lf 811043) (lf 811043)) (node (lf 4228341791) (lf 1008900885806055464) (lf 4228341791) (lf 4228341791)) (node (lf 9371954918371161194654) (lf 1112470481216372748) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 5570207763) (lf 70926621089857) (lf 15838576720) (lf 5570207763)) (node (lf 6789194545579406164104) (lf 1135009370007896122) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 118210990497927) (lf 963872586382098490) (lf 118210990497927) (lf 118210990497927)) (node (lf 1108016365720846502) (lf 17181892736) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 84122774184073) (lf 3277083) (lf 7305703371390492999706) (lf 84122774184073)) (node (lf 1080969475564880044) (lf 7896107267041817853976) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6107619411) (lf 9298167918430513791028) (lf 6107619411) (lf 6107619411)) (node (lf 69826572574823) (lf 5682263782215928414216) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 121506840682645) (lf 3244369) (lf 8191246178216592326704) (lf 121506840682645)) (node (lf 12416622761) (lf 7896107269240841109532) (lf 12416622761) (lf 12416622761)) (node (lf 8255152219) (lf 8412679184486756958292) (lf 8255152219) (lf 8255152219)) (node (lf 2056403) (lf 6936669403027247153164) (lf 2056403) (lf 2056403)))) (node (node (node (lf 11208302727) (lf 141304224653501) (lf 90170691190816) (lf 11208302727)) (node (lf 99517413499043) (lf 900805696709787676) (lf 99517413499043) (lf 99517413499043)) (node (lf 1581121) (lf 9150395800859894513704) (lf 1581121) (lf 1581121)) (node (lf 53332555800609) (lf 1112510063635562508) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 83418980840614172431630340) (lf 141304224751809) (lf 140753327095916) (lf 83418980840614172431630340)) (node (lf 103915728511117) (lf 1026938372113596502) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933703852041) (lf 1080980470345105492) (lf 48933703852041) (lf 48933703852041)) (node (lf 8120999977) (lf 846775148047990832) (lf 8120999977) (lf 8120999977))) (node (node (lf 32437539397651) (lf 3162411) (lf 84668301574170) (lf 32437539397651)) (node (lf 33538661720085) (lf 9150666008041444212760) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832804051) (lf 8486457139288823463994) (lf 14832804051) (lf 14832804051)) (node (lf 140203773255855) (lf 720650713075810312) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 34636831121435) (lf 3293533) (lf 8781541995173441486908) (lf 34636831121435)) (node (lf 138001528627387) (lf 8486511165991677591580) (lf 138001528627387) (lf 138001528627387)) (node (lf 16846119067) (lf 8855464093750886432854) (lf 16846119067) (lf 16846119067)) (node (lf 16712114389) (lf 738667310071709708) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 110511187370117) (lf 115457138711704186634616894) (lf 120957285662756) (lf 110511187370117)) (node (lf 8412526040113556504708) (lf 1116979578335592478) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557171377) (lf 8265096200508301541416) (lf 106115557171377) (lf 106115557171377)) (node (lf 140752589668512) (lf 12013830180) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 7822230218758660702340) (lf 3260675) (lf 792714904183635988) (lf 7822230218758660702340)) (node (lf 61027123601455) (lf 1117024657037197379) (lf 61027123601455) (lf 61027123601455)) (node (lf 1925327) (lf 1080990365949755494) (lf 1925327) (lf 1925327)) (node (lf 876643) (lf 135805658841168) (lf 876643) (lf 876643))) (node (node (lf 33537319477275) (lf 3408183) (lf 8117360113933724549152) (lf 33537319477275)) (node (lf 9002857884217955877012) (lf 8855193845887406506012) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122609976533143) (lf 9372026955618059157562) (lf 122609976533143) (lf 122609976533143)) (node (lf 70926084202545) (lf 74772696924168) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 999903581552459926) (lf 3195245) (lf 120952453791824) (lf 999903581552459926)) (node (lf 68723839311901) (lf 9372080982320913285148) (lf 68723839311901) (lf 68723839311901)) (node (lf 105181121531399715324264476) (lf 9372063005305799114848) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 2039929) (lf 8117459182130410602508) (lf 2039929) (lf 2039929)))))) (node (node (node (node (node (lf 155653) (lf 140754200477940) (lf 76971720179724) (lf 155653)) (node (lf 4362346527) (lf 3162479) (lf 999920069864292432) (lf 4362346527)) (node (lf 106115557187765) (lf 9297915704756752678942) (lf 106115557187765) (lf 106115557187765)) (node (lf 139103322218709) (lf 9150666050922397696102) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 7379454317793297612932) (lf 141304358887615) (lf 103365904662576) (lf 7379454317793297612932)) (node (lf 6912598055) (lf 1080956278874701864) (lf 6912598055) (lf 6912598055)) (node (lf 106115288670369) (lf 8265105207707556298792) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789603) (lf 11812134960) (lf 15369789603) (lf 15369789603))) (node (node (lf 5838675991) (lf 3547567) (lf 7305757411287486660628) (lf 5838675991)) (node (lf 131404458762415) (lf 1144050653250650179) (lf 131404458762415) (lf 131404458762415)) (node (lf 128657491869834) (lf 1144046258291196016) (lf 128657491869834) (lf 128657491869834)) (node (lf 16040943843) (lf 1112518865097424988) (lf 16040943843) (lf 16040943843))) (node (node (lf 33537051025421) (lf 3506491) (lf 990879885126402080) (lf 33537051025421)) (node (lf 1515699) (lf 1008900885000749084) (lf 1515699) (lf 1515699)) (node (lf 53332287348821) (lf 8855401031261475225664) (lf 53332287348821) (lf 53332287348821)) (node (lf 70926084186193) (lf 81373255860236) (lf 70926084186193) (lf 70926084186193)))) (node (node (node (lf 1335431) (lf 17114816747) (lf 9445795892225754628108) (lf 1335431)) (node (lf 123708011454621) (lf 3506553) (lf 123708011454621) (lf 123708011454621)) (node (lf 7084401006900703232156) (lf 8412724190796216795166) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 69825364418591) (lf 1112485874110955528) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 5436088333) (lf 70927023808577) (lf 140750105870396) (lf 5436088333)) (node (lf 3825541157) (lf 1026919680415924276) (lf 3825541157) (lf 3825541157)) (node (lf 14228717700) (lf 9372062974519473537064) (lf 14228717700) (lf 14228717700)) (node (lf 15906676901) (lf 14764925020) (lf 15906676901) (lf 15906676901))) (node (node (lf 48929945346069) (lf 3277077) (lf 6936696432321592819738) (lf 48929945346069)) (node (lf 106114751783085) (lf 1144008873553674264) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040845519) (lf 8265006135112823734324) (lf 16040845519) (lf 16040845519)) (node (lf 132507057823917) (lf 90169080578056) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 88521223397517) (lf 3227975) (lf 999889283538616356) (lf 88521223397517)) (node (lf 4362543157) (lf 8486313007608072929308) (lf 4362543157) (lf 4362543157)) (node (lf 53332287234073) (lf 9150548940839411433544) (lf 53332287234073) (lf 53332287234073)) (node (lf 111830139851395718072385586) (lf 6493920523659648335884) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 10000375941) (lf 114852675792889672658288700) (lf 90170288537626) (lf 10000375941)) (node (lf 1351717) (lf 3309953) (lf 1351717) (lf 1351717)) (node (lf 12953575611) (lf 1135001675372658728) (lf 12953575611) (lf 12953575611)) (node (lf 53332690051161) (lf 1112479277309526028) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 14161207443) (lf 116061638501487749844697152) (lf 15838576728) (lf 14161207443)) (node (lf 828759099802157192) (lf 1116998270033264704) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1035941177416278150) (lf 1080969475228827712) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 6913040425) (lf 1112485875318915098) (lf 6913040425) (lf 6913040425))) (node (node (lf 101715631349897) (lf 3359007) (lf 8707655920994969059354) (lf 101715631349897)) (node (lf 483379) (lf 8265096191712208519192) (lf 483379) (lf 483379)) (node (lf 14698602707) (lf 9372026952319524274228) (lf 14698602707) (lf 14698602707)) (node (lf 110621361578709332567834702) (lf 666607517547266056) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 121506572181645) (lf 3391829) (lf 999895880608383024) (lf 121506572181645)) (node (lf 16711688377) (lf 8265096193911231774748) (lf 16711688377) (lf 16711688377)) (node (lf 6107586587) (lf 8855446078252865290324) (lf 6107586587) (lf 6107586587)) (node (lf 9224480056518695862450) (lf 8707556834106585333772) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1122313) (lf 139104127525053) (lf 10738139168) (lf 1122313)) (node (lf 125905692598437) (lf 1035913685531148316) (lf 125905692598437) (lf 125905692598437)) (node (lf 96716463925156082222497824) (lf 9297996775047603634216) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 53332287299617) (lf 1153057303689166860) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 117108525670547) (lf 141303956250817) (lf 693635712381304852) (lf 117108525670547)) (node (lf 130303739076749) (lf 1117015862219309152) (lf 130303739076749) (lf 130303739076749)) (node (lf 647245) (lf 1080981569856733270) (lf 647245) (lf 647245)) (node (lf 8120770601) (lf 1112510066856788028) (lf 8120770601) (lf 8120770601))) (node (node (lf 10404368998033204142098) (lf 3326251) (lf 1153006175592775706) (lf 10404368998033204142098)) (node (lf 103916265447589) (lf 7895918118056491204636) (lf 103916265447589) (lf 103916265447589)) (node (lf 134705007206549) (lf 9150548933142830039098) (lf 134705007206549) (lf 134705007206549)) (node (lf 9372026984762097385646) (lf 8707601867903835865096) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 88521357615255) (lf 3277151) (lf 990900775847329862) (lf 88521357615255)) (node (lf 1126003273486450842) (lf 8486529180390187106332) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 68725718605853) (lf 9372062999808240975958) (lf 68725718605853) (lf 68725718605853)) (node (lf 16443547861) (lf 7305703363693911605260) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 286727) (lf 140754200477880) (lf 1152998479011381260) (lf 286727)) (node (lf 6509830173) (lf 3309935) (lf 1153043558988234832) (lf 6509830173)) (node (lf 103916399665325) (lf 1080958479173025822) (lf 103916399665325) (lf 103916399665325)) (node (lf 1135030266232520916) (lf 9372063014101892137072) (lf 1135030266232520916) (lf 1135030266232520916))) (node (node (lf 1269899) (lf 9445881521099734106334) (lf 120958090969136) (lf 1269899)) (node (lf 15503532199) (lf 123156846174304) (lf 15503532199) (lf 15503532199)) (node (lf 7121298999747529801888) (lf 8855446054063609479208) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1876069) (lf 12617441340) (lf 1876069) (lf 1876069))) (node (node (lf 10268893331) (lf 3178765) (lf 8117459186528457113620) (lf 10268893331)) (node (lf 130854635831471) (lf 7084252369413516525592) (lf 130854635831471) (lf 130854635831471)) (node (lf 7315628109) (lf 8264952088618760306734) (lf 7315628109) (lf 7315628109)) (node (lf 110016824881924623630630988) (lf 6493884492663606050824) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 33537319477269) (lf 3244349) (lf 9445723845626832846880) (lf 33537319477269)) (node (lf 2023609) (lf 1135001674567352348) (lf 2023609) (lf 2023609)) (node (lf 53332287348809) (lf 9298167925027583557696) (lf 53332287348809) (lf 53332287348809)) (node (lf 8657969201) (lf 96766418878476) (lf 8657969201) (lf 8657969201)))) (node (node (node (lf 729663413244969092) (lf 16846119099) (lf 90169885884436) (lf 729663413244969092)) (node (lf 8265006124671624773784) (lf 3375485) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 9298010295745849426076) (lf 9150666011339979096094) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 140202833862875) (lf 990890333439754248) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 5436219401) (lf 70926889590897) (lf 122059079008326) (lf 5436219401)) (node (lf 97318121824421) (lf 1135006071473012788) (lf 97318121824421) (lf 97318121824421)) (node (lf 1630279) (lf 1080959579624177710) (lf 1630279) (lf 1630279)) (node (lf 6913024071) (lf 15838576691) (lf 6913024071) (lf 6913024071))) (node (node (lf 48929945329673) (lf 3408153) (lf 8781370839695903424538) (lf 48929945329673)) (node (lf 106114751766697) (lf 8855247886883911794712) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510223437) (lf 8855337974269622157364) (lf 6510223437) (lf 6510223437)) (node (lf 1080994218402152620) (lf 9127460872) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 103914386186389) (lf 3195211) (lf 1071946878650351652) (lf 103914386186389)) (node (lf 4362543145) (lf 7822257242551085383708) (lf 4362543145) (lf 4362543145)) (node (lf 103971162662587912732344344) (lf 9150611991234194735176) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2007251) (lf 666609716570521612) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1220741) (lf 139105067180253) (lf 10335420442) (lf 1220741)) (node (lf 10773348921001831055364) (lf 1008889888743620632) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12819325103) (lf 8486285992607378423848) (lf 12819325103) (lf 12819325103)) (node (lf 53332690018385) (lf 1112492471449255948) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 29139004497941) (lf 141304358969585) (lf 129757136912476) (lf 29139004497941)) (node (lf 163834346455074) (lf 1080973871060746312) (lf 163834346455074) (lf 163834346455074)) (node (lf 48933703852103) (lf 963880282963492936) (lf 48933703852103) (lf 48933703852103)) (node (lf 8121016393) (lf 1112511164086730778) (lf 8121016393) (lf 8121016393))) (node (node (lf 828746454143238280) (lf 3195173) (lf 8707709964190497603610) (lf 828746454143238280)) (node (lf 1532083) (lf 8265105198911463276568) (lf 1532083) (lf 1532083)) (node (lf 51133264076883) (lf 8855301948771138011194) (lf 51133264076883) (lf 51133264076883)) (node (lf 132507192090799) (lf 6936669400828223897608) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 8117288054694580748428) (lf 3277145) (lf 1062946276331159600) (lf 8117288054694580748428)) (node (lf 9150449853405299277976) (lf 9150539909450900865052) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14832853203) (lf 8855473099850629562452) (lf 14832853203) (lf 14832853203)) (node (lf 8121131061) (lf 720652911562194956) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1677795333) (lf 9445872513899808129212) (lf 130852622024736) (lf 1677795333)) (node (lf 99517413499013) (lf 1134992876326379548) (lf 99517413499013) (lf 99517413499013)) (node (lf 96718788228421268019740704) (lf 8855301938875533361192) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 141302345490653) (lf 12013748250) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 99516071190661) (lf 9482770506747171700928) (lf 6936696429023057936404) (lf 99516071190661)) (node (lf 1062946280693858444) (lf 1035953267949748324) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 745551) (lf 1080987067414872160) (lf 745551) (lf 745551)) (node (lf 13282196226605524254760) (lf 12013207632) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 8043492070650799079562) (lf 3522863) (lf 1153006175592841242) (lf 8043492070650799079562)) (node (lf 134702859460773) (lf 774711505353768988) (lf 134702859460773) (lf 134702859460773)) (node (lf 48934106587207) (lf 9150593969139103825978) (lf 48934106587207) (lf 48934106587207)) (node (lf 70926084202605) (lf 8191147077034557440008) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 122608365609119) (lf 3514795) (lf 1153030364848586822) (lf 122608365609119)) (node (lf 35738222026781) (lf 8855473069064303984668) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725987057693) (lf 8855473106447699329120) (lf 68725987057693) (lf 68725987057693)) (node (lf 1040503) (lf 8191147079233580695564) (lf 1040503) (lf 1040503))))) (node (node (node (node (lf 548899) (lf 8523833451) (lf 1071933684510818316) (lf 548899)) (node (lf 88521357631641) (lf 3391859) (lf 1153042459476590680) (lf 88521357631641)) (node (lf 106115557138605) (lf 8486313008707584557086) (lf 106115557138605) (lf 106115557138605)) (node (lf 1135030266232471708) (lf 806221308240166920) (lf 1135030266232471708) (lf 1135030266232471708))) (node (node (lf 774704907278172292) (lf 9408965512754617893054) (lf 140749300564016) (lf 774704907278172292)) (node (lf 15503581351) (lf 136350985707640) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933327044768) (lf 8855464068462118993960) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7315693605) (lf 655411) (lf 7315693605) (lf 7315693605))) (node (node (lf 10671546515) (lf 3293453) (lf 999880487445594132) (lf 10671546515)) (node (lf 3288719401) (lf 837764098891923480) (lf 3288719401) (lf 3288719401)) (node (lf 5436465223) (lf 8855446057362144362542) (lf 5436465223) (lf 5436465223)) (node (lf 13429788191944845590604) (lf 8117197971152999383048) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 51131384602653) (lf 3375425) (lf 7305757420083579682852) (lf 51131384602653)) (node (lf 1564839) (lf 8412499009715336232988) (lf 1564839) (lf 1564839)) (node (lf 48934106505241) (lf 9298239982621621616704) (lf 48934106505241) (lf 48934106505241)) (node (lf 132507192107185) (lf 9395961868) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 2483101701) (lf 68727732019261) (lf 9932767252) (lf 2483101701)) (node (lf 1335331) (lf 3539325) (lf 1335331) (lf 1335331)) (node (lf 4362592287) (lf 783720904437121064) (lf 4362592287) (lf 4362592287)) (node (lf 140202699579551) (lf 9396215820) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1204243) (lf 70926889525313) (lf 720976) (lf 1204243)) (node (lf 97318121808009) (lf 1026922978950807610) (lf 97318121808009) (lf 97318121808009)) (node (lf 98531217785703672605851654) (lf 1116991675178090548) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526567) (lf 15973376110) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 84628054252196339615170568) (lf 3162395) (lf 738675007189975066) (lf 84628054252196339615170568)) (node (lf 864788446912544936) (lf 7896044216647034552344) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 7584096337) (lf 9150548929844295155764) (lf 7584096337) (lf 7584096337)) (node (lf 1957999) (lf 129751499767816) (lf 1957999) (lf 1957999))) (node (node (lf 121508719730843) (lf 3342667) (lf 891809488611885104) (lf 121508719730843)) (node (lf 8120639529) (lf 8855301932278463594524) (lf 8120639529) (lf 8120639529)) (node (lf 1794139) (lf 9298239987019668127816) (lf 1794139) (lf 1794139)) (node (lf 2023635) (lf 8781316788803793485836) (lf 2023635) (lf 2023635)))) (node (node (node (lf 4764917767) (lf 141304224719069) (lf 129752707727386) (lf 4764917767)) (node (lf 95119098552483) (lf 94568469520412) (lf 95119098552483) (lf 95119098552483)) (node (lf 17114325167) (lf 6862999535715749363752) (lf 17114325167) (lf 17114325167)) (node (lf 53332689952801) (lf 135799081926668) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 83417800140907063963435012) (lf 141304358772929) (lf 130856782774366) (lf 83417800140907063963435012)) (node (lf 103915728511141) (lf 1117009265149542484) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933166964745) (lf 1117002670294368328) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584129097) (lf 1112485875990003748) (lf 7584129097) (lf 7584129097))) (node (node (lf 17044376608787) (lf 3326245) (lf 8191246166121964421146) (lf 17044376608787)) (node (lf 33538930286613) (lf 8855446045267516456984) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327403610133) (lf 7896161328929044070458) (lf 64327403610133) (lf 64327403610133)) (node (lf 140203907735727) (lf 8707556831907562078216) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 8117414157133615890572) (lf 3195229) (lf 8781641067768174051376) (lf 8117414157133615890572)) (node (lf 4228341787) (lf 9150548916650155622428) (lf 4228341787) (lf 4228341787)) (node (lf 16846151899) (lf 8412724221582542372950) (lf 16846151899) (lf 16846151899)) (node (lf 7852433461) (lf 8781370831999322030092) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 110511187370119) (lf 70927023726687) (lf 108862657576996) (lf 110511187370119)) (node (lf 8412526040113757855906) (lf 963857191004717086) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115691323553) (lf 8855337967672552390696) (lf 106115691323553) (lf 106115691323553)) (node (lf 140752589668572) (lf 10738393120) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 6641530511650192507012) (lf 9482761497348356702400) (lf 8707601874500905631764) (lf 6641530511650192507012)) (node (lf 1433647) (lf 1144039659006836836) (lf 1433647) (lf 1433647)) (node (lf 876635) (lf 1035953270164340836) (lf 876635) (lf 876635)) (node (lf 8255283307) (lf 135804584968272) (lf 8255283307) (lf 8255283307))) (node (node (lf 1286173) (lf 3506485) (lf 8707863086577828479002) (lf 1286173)) (node (lf 9002857885867424759972) (lf 8264898035527627112476) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151126) (lf 9298194943326812946490) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7584211025) (lf 891787498379329544) (lf 7584211025) (lf 7584211025))) (node (node (lf 999887088878043286) (lf 3260777) (lf 8707854103567829532742) (lf 999887088878043286)) (node (lf 68723570860061) (lf 9372026939125384740892) (lf 68723570860061) (lf 68723570860061)) (node (lf 105181121531399715726983196) (lf 9298240000213807661152) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2089207) (lf 8781496932788888633356) (lf 2089207) (lf 2089207))))) (node (node (node (node (lf 1204357) (lf 17114833147) (lf 8781641047976964751372) (lf 1204357)) (node (lf 123705863954585) (lf 3252619) (lf 123705863954585) (lf 123705863954585)) (node (lf 139101174472877) (lf 8265096195010743402526) (lf 139101174472877) (lf 139101174472877)) (node (lf 53332690001951) (lf 806225706286743560) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 2214699017) (lf 70927023841377) (lf 120958896275516) (lf 2214699017)) (node (lf 2751782949) (lf 837768496066019380) (lf 2751782949) (lf 2751782949)) (node (lf 811075) (lf 9298194933431208296488) (lf 811075) (lf 811075)) (node (lf 130307497681061) (lf 1466456) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 14429642887) (lf 3457297) (lf 990873288056700948) (lf 14429642887)) (node (lf 4362477609) (lf 1035922482496585752) (lf 4362477609) (lf 4362477609)) (node (lf 7449731143) (lf 9298276001523035996206) (lf 7449731143) (lf 7449731143)) (node (lf 139104127639781) (lf 9445363544462503018504) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 51131384569869) (lf 3522881) (lf 8117459195324550135844) (lf 51131384569869)) (node (lf 2023591) (lf 7822230220953321111580) (lf 2023591) (lf 2023591)) (node (lf 53332287332377) (lf 9372081002112122585152) (lf 53332287332377) (lf 53332287332377)) (node (lf 132507124990128) (lf 130851279847436) (lf 132507124990128) (lf 132507124990128)))) (node (node (node (lf 9463472261) (lf 70926889361469) (lf 129752305074196) (lf 9463472261)) (node (lf 11208532131) (lf 3441023) (lf 11208532131) (lf 11208532131)) (node (lf 8523341883) (lf 1026915284315570216) (lf 8523341883) (lf 8523341883)) (node (lf 9371954918371161129118) (lf 806229005090111500) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 10134659219) (lf 70926620958785) (lf 15972810832) (lf 10134659219)) (node (lf 828759099802173604) (lf 1144016569262653498) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 127007083520135) (lf 1008908582655885370) (lf 127007083520135) (lf 127007083520135)) (node (lf 1108012517094375590) (lf 806241100255068180) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 88520954929289) (lf 3293467) (lf 792718202181648410) (lf 88520954929289)) (node (lf 1080969475564880040) (lf 8265042148516679974936) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 102157552558725185994768402) (lf 8855473082258443518004) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 69826572574767) (lf 5903624711100845686792) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 103914654638221) (lf 3260753) (lf 8707755012281399296048) (lf 103914654638221)) (node (lf 12416622745) (lf 8265042150715703230492) (lf 12416622745) (lf 12416622745)) (node (lf 6241869851) (lf 8855401042256591503444) (lf 6241869851) (lf 6241869851)) (node (lf 2056371) (lf 7305604284502109274124) (lf 2056371) (lf 2056371)))) (node (node (node (lf 13355786375) (lf 141304224522429) (lf 96767761055776) (lf 13355786375)) (node (lf 125905692565667) (lf 954848892238331932) (lf 125905692565667) (lf 125905692565667)) (node (lf 35738221944865) (lf 7822257249148155150376) (lf 35738221944865) (lf 35738221944865)) (node (lf 70925010313297) (lf 1112511163147206668) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 83418980840616371454885892) (lf 141304224686305) (lf 140753461313646) (lf 83418980840616371454885892)) (node (lf 130304812916909) (lf 1080981567642140758) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436416009) (lf 1117009267364134996) (lf 5436416009) (lf 5436416009)) (node (lf 6778593321) (lf 98418102501424) (lf 6778593321) (lf 6778593321))) (node (node (lf 50031738724379) (lf 3195179) (lf 990876586591518746) (lf 50031738724379)) (node (lf 93091568025198314593337380) (lf 9298239960631389061144) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510330785941) (lf 8855392020763685584954) (lf 121510330785941) (lf 121510330785941)) (node (lf 9372026984762366017742) (lf 8707583853505326350344) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 52229017165851) (lf 3342685) (lf 990895278289256508) (lf 52229017165851)) (node (lf 138001394393243) (lf 8855446047466539712540) (lf 138001394393243) (lf 138001394393243)) (node (lf 9224371956933029675162) (lf 8855473100950141190230) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712114357) (lf 738667310608580620) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 110512261243017) (lf 115457101795695841518534718) (lf 122056797306916) (lf 110512261243017)) (node (lf 8412526040113757855876) (lf 1134993976845107230) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115557171361) (lf 8412670153098246389800) (lf 106115557171361) (lf 106115557171361)) (node (lf 140752589652128) (lf 11006828580) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 7822230220957683957892) (lf 3293443) (lf 8117360107336654782484) (lf 7822230220957683957892)) (node (lf 7449468967) (lf 1135039056821846128) (lf 7449468967) (lf 7449468967)) (node (lf 1695883) (lf 1117019162968784998) (lf 1695883) (lf 1695883)) (node (lf 1007723) (lf 140749501890640) (lf 1007723) (lf 1007723))) (node (node (lf 51129505521691) (lf 3424567) (lf 8191147090228696973344) (lf 51129505521691)) (node (lf 516153) (lf 9150341751067296202780) (lf 516153) (lf 516153)) (node (lf 1108007568553951430) (lf 9298276008120105762874) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 62129856716849) (lf 990866690986868744) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1318945) (lf 3244397) (lf 122052099637328) (lf 1318945)) (node (lf 68723570810909) (lf 6862945487022662680606) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709890978005) (lf 8855473108646722584676) (lf 123709890978005) (lf 123709890978005)) (node (lf 8121131097) (lf 8191246158425383026700) (lf 8121131097) (lf 8121131097)))))) (node (node (node (node (node (lf 286725) (lf 1153058410315284664) (lf 990868890010124300) (lf 286725)) (node (lf 6509830175) (lf 3211631) (lf 1062970465587003472) (lf 6509830175)) (node (lf 106115557187757) (lf 954857689606422558) (lf 106115557187757) (lf 106115557187757)) (node (lf 123709890928797) (lf 9298240003512342544486) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 900812294652502150) (lf 141304358756543) (lf 108863462883376) (lf 900812294652502150)) (node (lf 11342766243) (lf 95669055479854) (lf 11342766243) (lf 11342766243)) (node (lf 141300197695665) (lf 8855401018067335692328) (lf 141300197695665) (lf 141300197695665)) (node (lf 15772475619) (lf 16577331248) (lf 15772475619) (lf 15772475619))) (node (node (lf 5838659603) (lf 3383707) (lf 846758099712180244) (lf 5838659603)) (node (lf 104465417232550) (lf 1144052853146370172) (lf 104465417232550) (lf 104465417232550)) (node (lf 6241787981) (lf 1135043457082949752) (lf 6241787981) (lf 6241787981)) (node (lf 16846282987) (lf 76974940848136) (lf 16846282987) (lf 16846282987))) (node (node (lf 51129237069837) (lf 3522875) (lf 990879885126467616) (lf 51129237069837)) (node (lf 1564857) (lf 1035922482765021212) (lf 1564857) (lf 1564857)) (node (lf 48934106603593) (lf 9150548936441364922432) (lf 48934106603593) (lf 48934106603593)) (node (lf 70926084186161) (lf 84671790792716) (lf 70926084186161) (lf 70926084186161)))) (node (node (node (lf 1204363) (lf 17114816731) (lf 9445804899425009385484) (lf 1204363)) (node (lf 123708011454617) (lf 3539321) (lf 123708011454617) (lf 123708011454617)) (node (lf 9298023808194401697964) (lf 8855446048566051340318) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 69825364353055) (lf 846775145363636232) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 5436219405) (lf 70927023743073) (lf 13288210502) (lf 5436219405)) (node (lf 2751766537) (lf 1080962875944468532) (lf 2751766537) (lf 2751766537)) (node (lf 15302459524) (lf 9372080988917983051816) (lf 15302459524) (lf 15302459524)) (node (lf 16443547813) (lf 16577691740) (lf 16443547813) (lf 16443547813))) (node (node (lf 18143619751945) (lf 3293461) (lf 720660608680460314) (lf 18143619751945)) (node (lf 132503030849709) (lf 9371729699350954491928) (lf 132503030849709) (lf 132503030849709)) (node (lf 130856783569094) (lf 8855301945472603127860) (lf 130856783569094) (lf 130856783569094)) (node (lf 139104396091565) (lf 96766150443016) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 103914654638235) (lf 3260743) (lf 1062939679261327396) (lf 103914654638235)) (node (lf 3825639465) (lf 8855247889082935050268) (lf 3825639465) (lf 3825639465)) (node (lf 66526963769369) (lf 8855446071655795523656) (lf 66526963769369) (lf 66526963769369)) (node (lf 2023669) (lf 6936642381429482881036) (lf 2023669) (lf 2023669)))) (node (node (node (lf 11074117765) (lf 114852675792886373586534460) (lf 96767358402586) (lf 11074117765)) (node (lf 55528088969251) (lf 125353654517827) (lf 55528088969251) (lf 55528088969251)) (node (lf 12953575599) (lf 6862972514117985091624) (lf 12953575599) (lf 12953575599)) (node (lf 53332690051153) (lf 806241099718197260) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 14161240211) (lf 141304359002361) (lf 15972810840) (lf 14161240211)) (node (lf 3959808035) (lf 1135012668542779456) (lf 3959808035) (lf 3959808035)) (node (lf 1035945575462789254) (lf 1116998272247857216) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8121098343) (lf 1112492472388780058) (lf 8121098343) (lf 8121098343))) (node (node (lf 6789122479188201341064) (lf 3440927) (lf 8781442897289941483546) (lf 6789122479188201341064)) (node (lf 417827) (lf 8412670144302153367576) (lf 417827) (lf 417827)) (node (lf 14430134419) (lf 9298276004821570879540) (lf 14430134419) (lf 14430134419)) (node (lf 110620845065368920025317422) (lf 8707529810309797806088) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 121508719730837) (lf 3359063) (lf 1062946276331094064) (lf 121508719730837)) (node (lf 12416524441) (lf 8412670146501176623132) (lf 12416524441) (lf 12416524441)) (node (lf 8255135771) (lf 9150593983432754987092) (lf 8255135771) (lf 8255135771)) (node (lf 2007157) (lf 8781343810401557757964) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1677795335) (lf 9445872513900345131228) (lf 120957017227296) (lf 1677795335)) (node (lf 99517145063557) (lf 1080949679992627228) (lf 99517145063557) (lf 99517145063557)) (node (lf 96718788228421268288241712) (lf 9371783751342576058408) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 70925010280481) (lf 9932529684) (lf 70925010280481) (lf 70925010280481))) (node (node (lf 117110136283283) (lf 141303956119745) (lf 8117261028144852451348) (lf 117110136283283)) (node (lf 130304812884109) (lf 1117015860944044099) (lf 130304812884109) (lf 130304812884109)) (node (lf 630851) (lf 1117010366875762774) (lf 630851) (lf 630851)) (node (lf 13282196226605658701896) (lf 108863664291910) (lf 13282196226605658701896) (lf 13282196226605658701896))) (node (node (lf 10404369013426501156891) (lf 3359023) (lf 990876586591584282) (lf 10404369013426501156891)) (node (lf 103916265447573) (lf 8264852999531353325596) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443416725) (lf 9298122885732774887482) (lf 16443416725) (lf 16443416725)) (node (lf 9372022478413690945710) (lf 792708306576998408) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 105014166282395) (lf 3318163) (lf 999907975236288582) (lf 105014166282395)) (node (lf 1126004372998078618) (lf 8855464061865049227292) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 68725987057749) (lf 8486529217773582450784) (lf 68725987057749) (lf 68725987057749)) (node (lf 16443547829) (lf 792710505600253964) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 548871) (lf 8523849851) (lf 990868890010189836) (lf 548871)) (node (lf 4362346521) (lf 3342703) (lf 1153052355081388112) (lf 4362346521)) (node (lf 139100906021045) (lf 1116987276192055326) (lf 139100906021045) (lf 139100906021045)) (node (lf 1008927827197329564) (lf 9372081028500401651824) (lf 1008927827197329564) (lf 1008927827197329564))) (node (node (lf 1155085) (lf 9445881521099734106302) (lf 122057602613296) (lf 1155085)) (node (lf 11745419427) (lf 125355869429860) (lf 11745419427) (lf 11745419427)) (node (lf 9445602264933595545776) (lf 9150593959243499175976) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7315693667) (lf 16577429564) (lf 7315693667) (lf 7315693667))) (node (node (lf 10671562903) (lf 3195149) (lf 8707754996888236507156) (lf 10671562903)) (node (lf 130854635823270) (lf 8855139800492854706200) (lf 130854635823270) (lf 130854635823270)) (node (lf 6241755149) (lf 8264979110216524578862) (lf 6241755149) (lf 6241755149)) (node (lf 13429788193594314408036) (lf 7305541231908302716936) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 51129505521685) (lf 3277117) (lf 7305703376888051138596) (lf 51129505521685)) (node (lf 1564851) (lf 1144008873822109724) (lf 1564851) (lf 1564851)) (node (lf 66526963769431) (lf 9371954901322555981888) (lf 66526963769431) (lf 66526963769431)) (node (lf 7583965233) (lf 103363488743436) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 1089541) (lf 9372081034554964132026) (lf 96766955749396) (lf 1089541)) (node (lf 1008911880453079196) (lf 3391869) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9298023808193998979228) (lf 9372026940224896368670) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 123710025162911) (lf 1112511162878771208) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 5436219425) (lf 70926889590881) (lf 129755660517446) (lf 5436219425)) (node (lf 92919941079177) (lf 864793392365174842) (lf 92919941079177) (lf 92919941079177)) (node (lf 56630687899719) (lf 1008905284121002036) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449927751) (lf 15839158380) (lf 7449927751) (lf 7449927751))) (node (node (lf 48932092846101) (lf 3424537) (lf 9445453626350655242266) (lf 48932092846101)) (node (lf 132503030833321) (lf 9150395792063801491480) (lf 132503030833321) (lf 132503030833321)) (node (lf 7583965261) (lf 9150485879449511854132) (lf 7583965261) (lf 7583965261)) (node (lf 1135039063399415980) (lf 9127526408) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 121506572230805) (lf 3244363) (lf 8191345250811324891172) (lf 121506572230805)) (node (lf 4362543129) (lf 8264979100320919928860) (lf 4362543129) (lf 4362543129)) (node (lf 103972048106303450790821912) (lf 8855473093253559795784) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2007219) (lf 8117234002149041668108) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1351813) (lf 139105067180221) (lf 10335485978) (lf 1351813)) (node (lf 88255274414891845003001860) (lf 1026904287253135384) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819325087) (lf 8855220874082240544808) (lf 12819325087) (lf 12819325087)) (node (lf 70925010329689) (lf 891811141905858572) (lf 70925010329689) (lf 70925010329689))) (node (node (lf 46731190542357) (lf 141304358969537) (lf 130856648556636) (lf 46731190542357)) (node (lf 163834346553390) (lf 1117002668079775816) (lf 163834346553390) (lf 163834346553390)) (node (lf 5436416071) (lf 1008916279237279816) (lf 5436416071) (lf 5436416071)) (node (lf 8121016361) (lf 1112479278651703328) (lf 8121016361) (lf 8121016361))) (node (node (lf 828750302635278472) (lf 3227941) (lf 8781496940485470027802) (lf 828750302635278472)) (node (lf 1466531) (lf 8855401009271242670104) (lf 1466531) (lf 1466531)) (node (lf 48933972369429) (lf 7822320309438543102010) (lf 48933972369429) (lf 48933972369429)) (node (lf 140203907735783) (lf 693629115311538184) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 8117414157133615939732) (lf 3342681) (lf 1071953475720118320) (lf 8117414157133615939732)) (node (lf 1531963) (lf 8265105201110486532124) (lf 1531963) (lf 1531963)) (node (lf 16846135515) (lf 9150666041026793046100) (lf 16846135515) (lf 16846135515)) (node (lf 8389566549) (lf 720652912099065868) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 2751668233) (lf 9335178535360133824700) (lf 140748226822176) (lf 2751668233)) (node (lf 125906229502117) (lf 94568604327966) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691421873) (lf 9150449844055423057960) (lf 106115691421873) (lf 106115691421873)) (node (lf 123710025212065) (lf 16577151002) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 117108257235077) (lf 9482770506747171569856) (lf 8117288049742616723476) (lf 117108257235077)) (node (lf 1062952877965025420) (lf 1080989264223535204) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 876623) (lf 1117015864433901664) (lf 876623) (lf 876623)) (node (lf 1925227) (lf 16576610384) (lf 1925227) (lf 1925227))) (node (node (lf 8043618172539944263818) (lf 3375413) (lf 8191345245313766752282) (lf 8043618172539944263818)) (node (lf 134702859460757) (lf 6641584557038233780252) (lf 134702859460757) (lf 134702859460757)) (node (lf 52232775721031) (lf 9298167921729048674362) (lf 52232775721031) (lf 52232775721031)) (node (lf 62129856946257) (lf 8781442887394336833544) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 122606218076311) (lf 3195235) (lf 990900775847395398) (lf 122606218076311)) (node (lf 68723839311931) (lf 9150620974244193681436) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718556701) (lf 9150621011627589025888) (lf 68725718556701) (lf 68725718556701)) (node (lf 974951) (lf 8781442889593360089100) (lf 974951) (lf 974951))))) (node (node (node (node (lf 9518817198302440767492) (lf 8523833435) (lf 1152998479011446796) (lf 9518817198302440767492)) (node (lf 106113677910173) (lf 3424627) (lf 1153043558988234840) (lf 106113677910173)) (node (lf 106115557138589) (lf 8855247890182446678046) (lf 106115557138589) (lf 106115557138589)) (node (lf 1826911) (lf 1112466082901360648) (lf 1826911) (lf 1826911))) (node (node (lf 85771370446980) (lf 2105473) (lf 108864268189756) (lf 85771370446980)) (node (lf 15503515783) (lf 136350985551939) (lf 15503515783) (lf 15503515783)) (node (lf 9445602263833815416992) (lf 9150611973642008690728) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7852564517) (lf 1466448) (lf 7852564517) (lf 7852564517))) (node (node (lf 14429642899) (lf 3326221) (lf 1062930883168305172) (lf 14429642899)) (node (lf 62125695688745) (lf 864785696656195608) (lf 62125695688745) (lf 62125695688745)) (node (lf 6376005711) (lf 9298167915131978907694) (lf 6376005711) (lf 6376005711)) (node (lf 13429788193594314358860) (lf 8190984947447971807240) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 33537050976269) (lf 3408193) (lf 8117414159328276348964) (lf 33537050976269)) (node (lf 1564823) (lf 8855220867485170778140) (lf 1564823) (lf 1564823)) (node (lf 66526426882073) (lf 9372026958916594040896) (lf 66526426882073) (lf 66526426882073)) (node (lf 141303419363505) (lf 120955675049996) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 1409392645) (lf 70926889558109) (lf 9932832788) (lf 1409392645)) (node (lf 303139) (lf 3359103) (lf 303139) (lf 303139)) (node (lf 8523358271) (lf 837764099965665320) (lf 8523358271) (lf 8523358271)) (node (lf 9371954918371161194702) (lf 16577036300) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 1543675923) (lf 70926889394241) (lf 14764703824) (lf 1543675923)) (node (lf 101716168319113) (lf 1080966174479351866) (lf 101716168319113) (lf 101716168319113)) (node (lf 118211393167559) (lf 864793394579767354) (lf 118211393167559) (lf 118211393167559)) (node (lf 131407143297191) (lf 16577839214) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 84628054252200188107210760) (lf 3195163) (lf 8117306067439661121562) (lf 84628054252200188107210760)) (node (lf 8855301943827497320616) (lf 8855274908481676066840) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 101553901350691461298487368) (lf 8855446060660679245876) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 62129856929895) (lf 130851011411976) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 88521223348365) (lf 3178833) (lf 891809489148756016) (lf 88521223348365)) (node (lf 8120639513) (lf 9150449837458353291292) (lf 8120639513) (lf 8120639513)) (node (lf 6376104027) (lf 9372062992111659581512) (lf 6376104027) (lf 6376104027)) (node (lf 2023603) (lf 5903651734897633214476) (lf 2023603) (lf 2023603)))) (node (node (node (lf 4765048839) (lf 141304224719037) (lf 130852219371546) (lf 4765048839)) (node (lf 99517145063587) (lf 810733704162213916) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114325151) (lf 8486313014205142695976) (lf 17114325151) (lf 17114325151)) (node (lf 53332555800657) (lf 98415686647820) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 83418980732527781374738436) (lf 141304224751857) (lf 140752387571806) (lf 83418980732527781374738436)) (node (lf 97318390243469) (lf 1135023663659057236) (lf 97318390243469) (lf 97318390243469)) (node (lf 4899528713) (lf 1008922876307046484) (lf 4899528713) (lf 4899528713)) (node (lf 7584129065) (lf 98417297195044) (lf 7584129065) (lf 7584129065))) (node (node (lf 32437673631771) (lf 3375401) (lf 8707755000186771390490) (lf 32437673631771)) (node (lf 31339638464533) (lf 9150593950447406153752) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544200349672429731860) (lf 8265096210403906191418) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 140203773485231) (lf 6051252706886319079432) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1302559) (lf 3244381) (lf 891816086218522684) (lf 1302559)) (node (lf 94905178124558541550665754) (lf 9371909845535072895004) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14967070875) (lf 8855446079352376918102) (lf 14967070875) (lf 14967070875)) (node (lf 16980582645) (lf 6936714439023520940044) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 110512261111943) (lf 115457138711704186634747998) (lf 11006509092) (lf 110512261111943)) (node (lf 8412490009117514285188) (lf 1008893187278503966) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197744817) (lf 9150485872852442087464) (lf 141300197744817) (lf 141300197744817)) (node (lf 123709958095008) (lf 16577200160) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 7822122132367603810436) (lf 3162371) (lf 7305703368091958116372) (lf 7822122132367603810436)) (node (lf 7449485359) (lf 1080990363735162982) (lf 7449485359) (lf 7449485359)) (node (lf 12175328519692063703106) (lf 1080989266438127716) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 893035) (lf 129754385449040) (lf 893035) (lf 893035))) (node (node (lf 18143888236565) (lf 3522869) (lf 8781650062872800903194) (lf 18143888236565)) (node (lf 9002857885867424759956) (lf 8412471988117571960860) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976631495) (lf 9150666026733141884986) (lf 122609976631495) (lf 122609976631495)) (node (lf 7584210993) (lf 891787498916200456) (lf 7584210993) (lf 7584210993))) (node (node (lf 999903581619609754) (lf 3309929) (lf 8781641079862801956934) (lf 999903581619609754)) (node (lf 35738221977629) (lf 9298275991627431346204) (lf 35738221977629) (lf 35738221977629)) (node (lf 105181121531399715726917660) (lf 9372026976508780085344) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2023655) (lf 891789697402585100) (lf 2023655) (lf 2023655))))) (node (node (node (node (lf 1335429) (lf 16980599019) (lf 9445723834631716569100) (lf 1335429)) (node (lf 123708011454623) (lf 3408249) (lf 123708011454623) (lf 123708011454623)) (node (lf 103915996946589) (lf 9150539910550412492830) (lf 103915996946589) (lf 103915996946589)) (node (lf 69825498701855) (lf 806229004821676040) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 3288440841) (lf 70927023841345) (lf 122058407919676) (lf 3288440841)) (node (lf 31339370061861) (lf 864790093830291508) (lf 31339370061861) (lf 31339370061861)) (node (lf 15369674953) (lf 9150666016837537234984) (lf 15369674953) (lf 15369674953)) (node (lf 15369789605) (lf 2023512) (lf 15369789605) (lf 15369789605))) (node (node (lf 7895918115861830975622) (lf 3178773) (lf 1071938082557329428) (lf 7895918115861830975622)) (node (lf 7583703081) (lf 1080958478770372632) (lf 7583703081) (lf 7583703081)) (node (lf 7449862223) (lf 8264979113515059462196) (lf 7449862223) (lf 7449862223)) (node (lf 130307900350637) (lf 81372987424776) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 85837127663781805736280076) (lf 3547567) (lf 8191246171619522560036) (lf 85837127663781805736280076)) (node (lf 2023575) (lf 7896017197248293535772) (lf 2023575) (lf 2023575)) (node (lf 66526426865737) (lf 8855392028460266979400) (lf 66526426865737) (lf 66526426865737)) (node (lf 140753663541424) (lf 140746884644876) (lf 140753663541424) (lf 140753663541424)))) (node (node (node (lf 10000343173) (lf 68727329366077) (lf 130851816718356) (lf 10000343173)) (node (lf 15235063971) (lf 3539327) (lf 15235063971) (lf 15235063971)) (node (lf 4228243487) (lf 1035922483570327592) (lf 4228243487) (lf 4228243487)) (node (lf 9371954918370892693662) (lf 1112473779751305228) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 10403094675) (lf 70926084087873) (lf 17180917840) (lf 10403094675)) (node (lf 792726454291169416) (lf 1008911878976176192) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 127008023044231) (lf 1080966176693944378) (lf 127008023044231) (lf 127008023044231)) (node (lf 1108016365720617126) (lf 135799618797588) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 88520954912905) (lf 3326235) (lf 792718202718519322) (lf 88520954912905)) (node (lf 1080969475564863656) (lf 8855337958876459368472) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14430150867) (lf 9150620987438333214772) (lf 14430150867) (lf 14430150867)) (node (lf 69826438324327) (lf 6493920521460625080328) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 121506840682637) (lf 3293521) (lf 8781541988576371720240) (lf 121506840682637)) (node (lf 16711622837) (lf 8486403079600620503068) (lf 16711622837) (lf 16711622837)) (node (lf 6376087635) (lf 9150548947436481200212) (lf 6376087635) (lf 6376087635)) (node (lf 1859795) (lf 693631313797922828) (lf 1859795) (lf 1859795)))) (node (node (node (lf 13355901063) (lf 139104664527069) (lf 103364830920736) (lf 13355901063)) (node (lf 125906229436579) (lf 1008892087766876188) (lf 125906229436579) (lf 125906229436579)) (node (lf 70922862567473) (lf 8264979106917989695528) (lf 70922862567473) (lf 70922862567473)) (node (lf 53332555735073) (lf 1062947927746248716) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 83418980840616371656237060) (lf 141304224686273) (lf 6936669407425293664276) (lf 83418980840616371656237060)) (node (lf 130304007577741) (lf 1144031962425442390) (lf 130304007577741) (lf 130304007577741)) (node (lf 5973286921) (lf 1135023665873649748) (lf 5973286921) (lf 5973286921)) (node (lf 8121098313) (lf 135801497845808) (lf 8121098313) (lf 8121098313))) (node (node (lf 32437673615379) (lf 3244331) (lf 999883785980477466) (lf 32437673615379)) (node (lf 93091568025198314593337364) (lf 9372026936926361485336) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916693) (lf 9150539925943575281722) (lf 14295916693) (lf 14295916693)) (node (lf 9372026984762366017710) (lf 8781370829800298774536) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 52231030431771) (lf 3162463) (lf 1071960072789884988) (lf 52231030431771)) (node (lf 855787295844221082) (lf 9150593952646429409308) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1810525) (lf 9150666042126304673878) (lf 1810525) (lf 1810525)) (node (lf 16980549861) (lf 8117306059743079727116) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 756688309476966532) (lf 141304358985967) (lf 129753378816036) (lf 756688309476966532)) (node (lf 1368103) (lf 1144001176099864606) (lf 1368103) (lf 1368103)) (node (lf 106115557105825) (lf 8855392010868080934952) (lf 106115557105825) (lf 106115557105825)) (node (lf 106993846205060452603936802) (lf 16577232932) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 7822230220957885309060) (lf 3318163) (lf 8191147083631627206676) (lf 7822230220957885309060)) (node (lf 7449600047) (lf 1144046256076603504) (lf 7449600047) (lf 7449600047)) (node (lf 1925339) (lf 1135033561478299750) (lf 1925339) (lf 1925339)) (node (lf 16040960235) (lf 140754065293392) (lf 16040960235) (lf 16040960235))) (node (node (lf 15944730714125) (lf 3522871) (lf 8117414157129253093408) (lf 15944730714125)) (node (lf 466967) (lf 9297915703657241051164) (lf 466967) (lf 466967)) (node (lf 1108007568553951382) (lf 9372062984415078187066) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8657969261) (lf 1062924286098604040) (lf 8657969261) (lf 8657969261))) (node (node (lf 2214846493) (lf 3260781) (lf 129749620555856) (lf 2214846493)) (node (lf 11658630518499585720348) (lf 7822176178857304195102) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 139103322218715) (lf 9150621013826612281444) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658034777) (lf 8707754992490189996044) (lf 8658034777) (lf 8658034777)))))) (node (node (node (node (node (lf 548869) (lf 1153058410315284664) (lf 999876089399083020) (lf 548869)) (node (lf 2214830105) (lf 3244399) (lf 1153042459476590672) (lf 2214830105)) (node (lf 106115557187741) (lf 963864888861179934) (lf 106115557187741) (lf 106115557187741)) (node (lf 139103322218653) (lf 9298276032309361573990) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 900812294652502148) (lf 140204578824415) (lf 11811815472) (lf 900812294652502148)) (node (lf 11745435815) (lf 102266125246522) (lf 11745435815) (lf 11745435815)) (node (lf 141300197695649) (lf 9150548923247225389096) (lf 141300197695649) (lf 141300197695649)) (node (lf 15504007331) (lf 12616958003) (lf 15504007331) (lf 15504007331))) (node (node (lf 2080563207) (lf 3211529) (lf 8117414150532183326740) (lf 2080563207)) (node (lf 1071961176731410598) (lf 774704908015468568) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7315529805) (lf 1144050656337707128) (lf 7315529805) (lf 7315529805)) (node (lf 1126030764565946594) (lf 5682227753418909384712) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 51131384569883) (lf 3178813) (lf 999887084515426336) (lf 51131384569883)) (node (lf 1515687) (lf 1080958479038808092) (lf 1515687) (lf 1515687)) (node (lf 66526426882133) (lf 8855446067257749012544) (lf 66526426882133) (lf 66526426882133)) (node (lf 62129722499121) (lf 87970325725196) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 1335435) (lf 17114816699) (lf 84672327663636) (lf 1335435)) (node (lf 864779649745649816) (lf 3187075) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 9298023808194401697948) (lf 8855464062964560855070) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 105785658228184424664186958) (lf 1112492471180820488) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 3288604681) (lf 70927023743041) (lf 13288276038) (lf 3288604681)) (node (lf 3288670217) (lf 1080962874132160564) (lf 3288670217) (lf 3288670217)) (node (lf 125358554284164) (lf 1008901985586118702) (lf 125358554284164) (lf 125358554284164)) (node (lf 1099008066820260004) (lf 14899634270) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 31338296188949) (lf 3326229) (lf 8117288053041151606810) (lf 31338296188949)) (node (lf 106114751783081) (lf 6862999526919656341528) (lf 106114751783081) (lf 106114751783081)) (node (lf 6510223439) (lf 9150449850652492824628) (lf 6510223439) (lf 6510223439)) (node (lf 139104127590573) (lf 103363220307976) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 121506840682651) (lf 3293511) (lf 1071946878650286116) (lf 121506840682651)) (node (lf 3825639449) (lf 9150395794262824747036) (lf 3825639449) (lf 3825639449)) (node (lf 66526426767385) (lf 9150593976835685220424) (lf 66526426767385) (lf 66526426767385)) (node (lf 2056437) (lf 7305577262904345001996) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1155205) (lf 141304224768237) (lf 103364428267546) (lf 1155205)) (node (lf 10773132748219717271556) (lf 136348770959427) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12953575583) (lf 7084333443002902364200) (lf 12953575583) (lf 12953575583)) (node (lf 70925010329693) (lf 1112485874379390988) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 7748434236364146507923) (lf 141304359002337) (lf 17180917848) (lf 7748434236364146507923)) (node (lf 7181131823) (lf 1144019867797536832) (lf 7181131823) (lf 7181131823)) (node (lf 1035945575865442438) (lf 1135012670757371968) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7584145481) (lf 135800021516314) (lf 7584145481) (lf 7584145481))) (node (node (lf 720660063086346376) (lf 3211553) (lf 7305757414586021543962) (lf 720660063086346376)) (node (lf 417811) (lf 8855392002071987912728) (lf 417811) (lf 417811)) (node (lf 981902380739747986) (lf 9372062981116543303732) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 132507192090855) (lf 5903651732698609958920) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 121508719730829) (lf 3211609) (lf 1071953475720052784) (lf 121508719730829)) (node (lf 16711622825) (lf 8486457122796149047324) (lf 16711622825) (lf 16711622825)) (node (lf 104576584825608357357961242) (lf 8855464092651374805076) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389599349) (lf 6493974566855176880140) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 2751537159) (lf 9445872513900345131196) (lf 122056528871456) (lf 2751537159)) (node (lf 125906229469349) (lf 1116978478823964700) (lf 125906229469349) (lf 125906229469349)) (node (lf 96718788228421268288241696) (lf 8412580081105698816040) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 106390194929471084095537184) (lf 12013699092) (lf 106390194929471084095537184) (lf 106390194929471084095537184))) (node (node (lf 99516339658901) (lf 141303419248833) (lf 8191048004439824875540) (lf 99516339658901)) (node (lf 846773498580074636) (lf 1135030260728823904) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 745549) (lf 1144031964640034902) (lf 745549) (lf 745549)) (node (lf 13282160192310947151912) (lf 135802974240838) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 10404369013426366930962) (lf 3408175) (lf 999883785980543002) (lf 10404369013426366930962)) (node (lf 101716973625493) (lf 8855148809891132719132) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098999269653364884) (lf 8412724206189379584058) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1974385) (lf 792708307113869320) (lf 1974385) (lf 1974385))) (node (node (lf 122606352326811) (lf 3375457) (lf 1062958370958999622) (lf 122606352326811)) (node (lf 1548349) (lf 9150611967044938924060) (lf 1548349) (lf 1548349)) (node (lf 53332555767837) (lf 8855464099248444571744) (lf 53332555767837) (lf 53332555767837)) (node (lf 16443416757) (lf 792710506137124876) (lf 16443416757) (lf 16443416757))))) (node (node (node (node (lf 286739) (lf 8389615707) (lf 999876089399148556) (lf 286739)) (node (lf 6510092321) (lf 3482023) (lf 999920069864292440) (lf 6510092321)) (node (lf 103916399599773) (lf 1135001674701570078) (lf 103916399599773) (lf 103916399599773)) (node (lf 1135030266232520860) (lf 9372081032898448162936) (lf 1135030266232520860) (lf 1135030266232520860))) (node (node (lf 5167620109) (lf 9445881521099733975230) (lf 129754184122416) (lf 5167620109)) (node (lf 15503515811) (lf 131952939196528) (lf 15503515811) (lf 15503515811)) (node (lf 9445602264933595545760) (lf 9298167911833444024360) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6778806309) (lf 13289021510) (lf 6778806309) (lf 6778806309))) (node (node (lf 10268893319) (lf 3244301) (lf 81369766690836) (lf 10268893319)) (node (lf 1450033) (lf 8264898033328603856920) (lf 1450033) (lf 1450033)) (node (lf 7315496973) (lf 9150422825756193669166) (lf 7315496973) (lf 7315496973)) (node (lf 13429734148749317144652) (lf 630578719991365640) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 33537319477261) (lf 3309885) (lf 792723699739787300) (lf 33537319477261)) (node (lf 1466535) (lf 6862972507520915324956) (lf 1466535) (lf 1466535)) (node (lf 53332287348761) (lf 8855473088855513284672) (lf 53332287348761) (lf 53332287348761)) (node (lf 70926083956785) (lf 108861046964236) (lf 70926083956785) (lf 70926083956785)))) (node (node (node (lf 872488965) (lf 2072701) (lf 103364025614356) (lf 872488965)) (node (lf 1008911880453079192) (lf 3416479) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4362592315) (lf 9298275992726942973982) (lf 4362592315) (lf 4362592315)) (node (lf 140202833862863) (lf 9395658764) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 1225005489071423496) (lf 70926889590849) (lf 130855172161606) (lf 1225005489071423496)) (node (lf 97318121824393) (lf 954865384912748602) (lf 97318121824393) (lf 97318121824393)) (node (lf 98531217821735768226848834) (lf 1035926881885274164) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6912794663) (lf 15838666860) (lf 6912794663) (lf 6912794663))) (node (node (lf 84626873552489231146975240) (lf 3490073) (lf 7305649328194964455450) (lf 84626873552489231146975240)) (node (lf 132504104607917) (lf 9371756720948718764056) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510223433) (lf 8265105214304626065460) (lf 6510223433) (lf 6510223433)) (node (lf 1135037413930598572) (lf 120955406614536) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 103914386186381) (lf 3260747) (lf 8781641061171104284708) (lf 103914386186381)) (node (lf 8120705081) (lf 9150422815860589019164) (lf 8120705081) (lf 8120705081)) (node (lf 103972048137830297584074776) (lf 9150620998433449492552) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2056439) (lf 8191020978444014092300) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1105927) (lf 139105067049149) (lf 120956614574106) (lf 1105927)) (node (lf 10773348927598900822020) (lf 756690508633669660) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 17114325179) (lf 9150368779262130241576) (lf 17114325179) (lf 17114325179)) (node (lf 53332690018337) (lf 1112497969007476748) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 46732801155093) (lf 141304358904033) (lf 140752253354076) (lf 46732801155093)) (node (lf 163834346553378) (lf 1008922874092453972) (lf 163834346553378) (lf 163834346553378)) (node (lf 44535120453641) (lf 1035937877001551944) (lf 44535120453641) (lf 44535120453641)) (node (lf 6912811049) (lf 1112518861070893088) (lf 6912811049) (lf 6912811049))) (node (node (lf 828750302635262088) (lf 3260709) (lf 891797393983979546) (lf 828750302635262088)) (node (lf 1466515) (lf 9150548914451132366872) (lf 1466515) (lf 1466515)) (node (lf 64327672078421) (lf 8855337977568157040698) (lf 64327672078421) (lf 64327672078421)) (node (lf 132507192058063) (lf 8117261021547782684680) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 8117414157133615939724) (lf 3490139) (lf 8191345257408394657840) (lf 8117414157133615939724)) (node (lf 4094124059) (lf 8412679153700431380508) (lf 4094124059) (lf 4094124059)) (node (lf 14832853147) (lf 9372026969911710318676) (lf 14832853147) (lf 14832853147)) (node (lf 8389566517) (lf 8117288045344570212364) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 79791760605869319544422404) (lf 9445872510601273245884) (lf 96768029491236) (lf 79791760605869319544422404)) (node (lf 125906229436549) (lf 837756401438113822) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115691421857) (lf 8412616109902717845544) (lf 106115691421857) (lf 106115691421857)) (node (lf 141302345490593) (lf 10737836064) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 117110136316053) (lf 9482770506746634698944) (lf 738671708118220820) (lf 117110136316053)) (node (lf 1062952877763625100) (lf 1117018061242564708) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 745539) (lf 1135030262943416416) (lf 745539) (lf 745539)) (node (lf 7449976939) (lf 135804450734160) (lf 7449976939) (lf 7449976939))) (node (node (lf 8043618171440365453450) (lf 3391797) (lf 8781641055673546145818) (lf 8043618171440365453450)) (node (lf 134702322458773) (lf 7379454319987958022172) (lf 134702322458773) (lf 134702322458773)) (node (lf 52232775720983) (lf 9371954898024021098554) (lf 52232775720983) (lf 52232775720983)) (node (lf 62129856946225) (lf 846751502642413576) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 122608365592731) (lf 3211625) (lf 1062958370959065158) (lf 122608365592731)) (node (lf 33539064504349) (lf 9150666010240467468316) (lf 33539064504349) (lf 33539064504349)) (node (lf 105181121531399715726983244) (lf 9298194964217533874272) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 974935) (lf 7305757406889440149516) (lf 974935) (lf 974935))))) (node (node (node (node (lf 1106053) (lf 8523833403) (lf 8191345237617185357836) (lf 1106053)) (node (lf 123705863954589) (lf 3506547) (lf 1153051255569743960) (lf 123705863954589)) (node (lf 139101174472885) (lf 7896044219945569435678) (lf 139101174472885) (lf 139101174472885)) (node (lf 69825498701915) (lf 12013600776) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 94567463469188) (lf 70927023841401) (lf 12617121852) (lf 94567463469188)) (node (lf 8486285992611741450374) (lf 138550008963196) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 581699) (lf 8855473075661373751336) (lf 581699) (lf 581699)) (node (lf 64328745918501) (lf 974928) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 10671546503) (lf 3375377) (lf 1071938082557263892) (lf 10671546503)) (node (lf 4362477615) (lf 954857689203769368) (lf 4362477615) (lf 4362477615)) (node (lf 7449747535) (lf 9150666020136072118318) (lf 7449747535) (lf 7449747535)) (node (lf 132507057873125) (lf 8707493781512778776584) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 51129237020685) (lf 3440961) (lf 891802891542118436) (lf 51129237020685)) (node (lf 2023615) (lf 9150368772665060474908) (lf 2023615) (lf 2023615)) (node (lf 53332287332425) (lf 9298276011418640646208) (lf 53332287332425) (lf 53332287332425)) (node (lf 141303419347121) (lf 122055186694156) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 2483134469) (lf 70926889492573) (lf 120956211920916) (lf 2483134469)) (node (lf 319523) (lf 3383707) (lf 319523) (lf 319523)) (node (lf 4228341807) (lf 954857690277511208) (lf 4228341807) (lf 4228341807)) (node (lf 8265145767599913156766) (lf 806225706555179020) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1812111379) (lf 70926621089889) (lf 14898937936) (lf 1812111379)) (node (lf 101716705222793) (lf 1116994971498381370) (lf 101716705222793) (lf 101716705222793)) (node (lf 127008023060679) (lf 954865387127341114) (lf 127008023060679) (lf 127008023060679)) (node (lf 1108016365720846534) (lf 17181335680) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 88520954929301) (lf 3244315) (lf 8707601877799440515098) (lf 88520954929301)) (node (lf 1080961229026328744) (lf 9371810764144247308312) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 5839167571) (lf 9150593965840568942644) (lf 5839167571) (lf 5839167571)) (node (lf 69826572574827) (lf 140746616209416) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 103914654638229) (lf 3211601) (lf 8117459201921619902512) (lf 103914654638229)) (node (lf 12953526453) (lf 9298023790048298139676) (lf 12953526453) (lf 12953526453)) (node (lf 6241869907) (lf 8265105231896812109908) (lf 6241869907) (lf 6241869907)) (node (lf 2056419) (lf 6493947545257412608012) (lf 2056419) (lf 2056419)))) (node (node (node (lf 10134560903) (lf 141304224653533) (lf 140747824168986) (lf 10134560903)) (node (lf 125905424130211) (lf 837755301926486044) (lf 125905424130211) (lf 125905424130211)) (node (lf 9371810785588751483038) (lf 8855247895680004816936) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 70925010313305) (lf 135799081992204) (lf 70925010313305) (lf 70925010313305))) (node (node (lf 83418980840616371656237074) (lf 141304224751841) (lf 130857722298476) (lf 83418980840616371656237074)) (node (lf 130304007577765) (lf 1008923973604081750) (lf 130304007577765) (lf 130304007577765)) (node (lf 5973352521) (lf 1035944474071318612) (lf 5973352521) (lf 5973352521)) (node (lf 8121000009) (lf 1112510065246175268) (lf 8121000009) (lf 8121000009))) (node (node (lf 50029859676187) (lf 3424553) (lf 8781541976481743814682) (lf 50029859676187)) (node (lf 64325255864357) (lf 9150620972045170425880) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544308438262711230484) (lf 8412670162993851039802) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 140203773452463) (lf 6936696422425988169736) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 18144022454295) (lf 3277149) (lf 8117459208518689669180) (lf 18144022454295)) (node (lf 105016045559963) (lf 8412724189696705167388) (lf 105016045559963) (lf 105016045559963)) (node (lf 14698569883) (lf 9150593984532266614870) (lf 14698569883) (lf 14698569883)) (node (lf 16712114405) (lf 7305649320498383061004) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 92919001325701) (lf 115457138711704186634747966) (lf 11006574628) (lf 92919001325701)) (node (lf 8412526037914533249156) (lf 1026907585788018718) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197744801) (lf 7896161319033439420456) (lf 141300197744801) (lf 141300197744801)) (node (lf 1153045214564941984) (lf 11006271524) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 7822230220957885309074) (lf 3227907) (lf 792714903646765076) (lf 7822230220957885309074)) (node (lf 61026184060967) (lf 1117024658312331376) (lf 61026184060967) (lf 61026184060967)) (node (lf 1794255) (lf 1117018063457157220) (lf 1794255) (lf 1794255)) (node (lf 909419) (lf 130853897093200) (lf 909419) (lf 909419))) (node (node (lf 18143888236557) (lf 3359031) (lf 792721500716531744) (lf 18143888236557)) (node (lf 9002839869819446395028) (lf 8486258964412544385052) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976631447) (lf 9298239979323086733370) (lf 122609976631447) (lf 122609976631447)) (node (lf 70926084202577) (lf 8781541966586139164680) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 999903581619609750) (lf 3178861) (lf 8781650087062056714310) (lf 999903581619609750)) (node (lf 68723839311925) (lf 9372062967922403770396) (lf 68723839311925) (lf 68723839311925)) (node (lf 105181121517887267174711324) (lf 9298276029010826690656) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 2023639) (lf 891789697939456012) (lf 2023639) (lf 2023639))))) (node (node (node (node (lf 1138823) (lf 16980599003) (lf 8781650055176219508748) (lf 1138823)) (node (lf 106113677893785) (lf 3424633) (lf 106113677893785) (lf 106113677893785)) (node (lf 139100905971885) (lf 8265105202209998159902) (lf 139100905971885) (lf 139100905971885)) (node (lf 69825364451415) (lf 1112473779482869768) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 5435924489) (lf 70927023808625) (lf 129754989428796) (lf 5435924489)) (node (lf 26940786647049) (lf 900818890849321012) (lf 26940786647049) (lf 26940786647049)) (node (lf 15369576581) (lf 9298239969427482083368) (lf 15369576581) (lf 15369576581)) (node (lf 16443613413) (lf 14764703795) (lf 16443613413) (lf 16443613413))) (node (node (lf 1253401) (lf 3195157) (lf 8781641052375011262484) (lf 1253401)) (node (lf 7583834161) (lf 1116987275789402136) (lf 7583834161) (lf 7583834161)) (node (lf 14966972615) (lf 8855274923874838855732) (lf 14966972615) (lf 14966972615)) (node (lf 139104127639725) (lf 84671522357256) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 85837127663781805736230924) (lf 3162439) (lf 90165859713060) (lf 85837127663781805736230924)) (node (lf 9076653869361316282518) (lf 8264952078723155656732) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 66526426865689) (lf 8265105225299742343240) (lf 66526426865689) (lf 66526426865689)) (node (lf 140753663525040) (lf 5682263784414951669772) (lf 140753663525040) (lf 140753663525040)))) (node (node (node (lf 11074084997) (lf 68726792364093) (lf 140747421515796) (lf 11074084997)) (node (lf 15235080355) (lf 3211649) (lf 15235080355) (lf 15235080355)) (node (lf 8523341871) (lf 1080958479844114472) (lf 8523341871) (lf 8523341871)) (node (lf 9371950412022486253726) (lf 1112477078286237708) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 14161191059) (lf 116061638510497148659695712) (lf 14764703832) (lf 14161191059)) (node (lf 828755251310133384) (lf 1026926277485690944) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1035945575865450695) (lf 1116994973712973882) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 7584145509) (lf 1062947928283119636) (lf 7584145509) (lf 7584145509))) (node (node (lf 101715631349909) (lf 3490077) (lf 8117360110635189665818) (lf 101715631349909)) (node (lf 1466419) (lf 9150485864056349065240) (lf 1466419) (lf 1466419)) (node (lf 14698586323) (lf 9150666023434607001652) (lf 14698586323) (lf 14698586323)) (node (lf 69826438324271) (lf 6936642379230459625480) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 121508719763613) (lf 3342673) (lf 96762929479728) (lf 121508719763613)) (node (lf 12953526441) (lf 8855337961075482624028) (lf 12953526441) (lf 12953526441)) (node (lf 8255168603) (lf 8412724220483030745172) (lf 8255168603) (lf 8255168603)) (node (lf 1859763) (lf 8117261023746805940236) (lf 1859763) (lf 1859763)))) (node (node (node (lf 13356032135) (lf 139104664527037) (lf 108862389141536) (lf 13356032135)) (node (lf 99517413531813) (lf 1008892084880957468) (lf 99517413531813) (lf 99517413531813)) (node (lf 70922862567457) (lf 8855274917277769089064) (lf 70922862567457) (lf 70922862567457)) (node (lf 70925010313249) (lf 1112518859728715788) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 99516071190675) (lf 141304224555201) (lf 7305604288900155785236) (lf 99516071190675)) (node (lf 103915460010125) (lf 1026943869671735392) (lf 103915460010125) (lf 103915460010125)) (node (lf 13490512009) (lf 1144030865128407124) (lf 13490512009) (lf 13490512009)) (node (lf 8121098281) (lf 990890336124108848) (lf 8121098281) (lf 8121098281))) (node (node (lf 50031738740763) (lf 3260715) (lf 1062934181703188506) (lf 50031738740763)) (node (lf 93091568007182266614972436) (lf 9372062965723380514840) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16443482325) (lf 8412679170193105797178) (lf 16443482325) (lf 16443482325)) (node (lf 8855513644349823500462) (lf 738665111048454152) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10551960982613844549658) (lf 3211615) (lf 8781641074365243818044) (lf 10551960982613844549658)) (node (lf 1126004373065261234) (lf 9298167905236374257692) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 68725987057755) (lf 9298239994716249522262) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980549845) (lf 8191093036038052151308) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 900803497552822404) (lf 141304358985951) (lf 130852890460196) (lf 900803497552822404)) (node (lf 3154452519) (lf 94569275416616) (lf 3154452519) (lf 3154452519)) (node (lf 141300197728433) (lf 9150539916047970631720) (lf 141300197728433) (lf 141300197728433)) (node (lf 15504023779) (lf 11811577904) (lf 15504023779) (lf 15504023779))) (node (node (lf 1237015) (lf 3326211) (lf 8707655917696434176020) (lf 1237015)) (node (lf 11142328850567662002214) (lf 1135043454868357240) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1794187) (lf 1117024660526923888) (lf 1794187) (lf 1794187)) (node (lf 15906726115) (lf 135804584968280) (lf 15906726115) (lf 15906726115))) (node (node (lf 33537051025429) (lf 3359035) (lf 8707709967489032486944) (lf 33537051025429)) (node (lf 516119) (lf 810742501396086812) (lf 516119) (lf 516119)) (node (lf 1108003719927611542) (lf 8855337980866691924032) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7584194641) (lf 1152996279988191240) (lf 7584194641) (lf 7584194641))) (node (node (lf 2214846489) (lf 3309933) (lf 130849266401360) (lf 2214846489)) (node (lf 11658900736126696767516) (lf 8264898036627138740254) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 139103053766869) (lf 9150666049822886068324) (lf 139103053766869) (lf 139103053766869)) (node (lf 8120901689) (lf 8781541968785162420236) (lf 8120901689) (lf 8120901689)))))))
set_option maxRecDepth 524288 in
private def p41912 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18748e1492fa5d2288c3e3892e94470f3c537492f8fd24ba444a932b01120f3c5588a49020216941da8801144627ac497927502694d2618282930eb54d1e995905aa68b006400f83c1077e01f29a1c4ff09f618ec99e8634a68328a44fc531781164c5a99fd2c906b9490e1e49242a67b022c223811903e14cee22488d1092549760138019003e13ec088925ca6730f2440553379602226457b43d5868605541ea533586860f52405c7f110154cce045933187120e140f8532f885e10d4537897514f94cb64c98a35946e28d2995c08926533e2c0519086900b4b7c56143c78fe20f1c40253278fb2200a992c22309212af64038abca64702dc0b15321933e27da98fc163263b48ac485531b82324c6629e857ea62f1144182839903e14c564ee8a27136925c65108970a627033c1ae497f946e25fa988c287060a0e1415d530f88a20c12986c0891f0d0c9e2228326828b0e540a24a1194220d72193c287064e0c12985c7f110094c263f89242a60f2bdc58088a515c54c16143830ca5eb1fc41e39242a5e31ee443452e388a61d7a932c7dd25c52af655e9264a4d74bc445b88a115f948d61c0923512a925161c0926b12892af655e92f4a60706647df52fb94ba22b45344975889e4bea481c90312e90d761a0835ca6031fcc40d888a938728bc4e152d58192022c04492d50116022498052ed811602241118415039104ce9768132a60306240ba818d1f7d4bfe1a48417076e1f841ba4afb8e4221aa560cafb115e22ac5604afb95f622e456252eb864a4baa97ec08b0c6207ca97dc08b25f30d2c41383e4a5ef01f495a52f5958e22ec5744a1f9442287a979d2f315d2225c57352f3915a228458252f195c2227c57452ef84ee0bba976c90114450de61a48378957b22844518abca5d71d4c18452e981164b4e1a592d2a5cf0d241db8374a5cb1c8c13b52e187d64b82971c72110cd4b860aa912295572a844568aaa943b25bc50e52dfa5be2b9c4578abca5bf22b445d8ac4a5bb2a2c4568a96a5b7028c79041f5888e07c20f9c1f3072a07d296ad2d5032e06047da463388aa18ca86ed0dd030a441a96cc7e110d14b5e1e78ab69337240c4cd52d5811602247e790ed02fa449a496ca2112594b4e22183dc8c67022c08c8632a5a31fc43ed83bd100928469668130920b241450887a2a59f13fc0df860ca59b25bc49552cb8cfe1aea949c3812526118a964c99512df28bc4b752c7904e223a4bbc90512ee0e024abca2112ad4b163f292bca56b022493a92b4a5874b0c4598899158d4b0e56288a716094b0608e839e9203240449746338c6607e295fc34906e54af61a48376a5770224013801904ee09d420f82eca5732bfc580889d15854ade45a8afea56b0224959cf2b1e4a029478252b18a1e4abe37a8710938b28dc4e2430b90362232184c30907260c2a956c1b904612c5e58f8599162d4aae11d82969247282449152a98b9e05aa953c1e503c605bc437c34b07be1ebc1cf437186920dc2435c86f0f4e21aa952c34b10420f8a951c7f7022214f42be52a18fe21f5c92f529f8fba21b494ec7b70d4d4a6e1a583dca51f1fc494752998fbe21b294bd2970137026c0548f90a52f3e1c04f9060a52b10c42358381252748d44c952919f12027c83a4c838fe2320a24ac7f5051e1a1c35c414f8f4e1ee42b34147829e0e240a34491892a0e14248528f878e1f64404528d9b1a37d445c8df8a5170f140a68399057d4a261c28393057d4a1e6c88e09113a382a942c1b90ac21832941c1bd008e0252940c3c5058149fe0da927d8112010c04a527b829a49e60f5839ea4ef0f0410c814c93eb121423a839e91fb23f44fa5275a4ea02ac04f8f8aa4eb421c04e8f90812f02241718045012d49ce1df82c124e30e4c246525b8086070c04a4c8d8786202a587cc8d0fe22c3c92d8c8ca4df011c252526d85fe0e044b4926b944225ea933c7f124cd49a60448047012d499e1e3880aa4cb2c0457188a91585498e4fc8a2913dd498616a809685870a2c35e42bd857a0e1c161525f878e202292ec10d021618dc5a4c4ff00552d0e5a18b49169e160c5aa525b8792202a641c3c9101131fe63b8c87191a160c63f4c7798ee320c2c38c7898ef16342cc8c7696872d045a5858716852d062c6859916814966149867f0d71495e3eb8802a4ab022404b4959944e2562929c5f524a32444927ca0913ad493637e924d003a090435d86a30eb612a439488250fbe14fc3e1524d851e0a343af496191fa2582925c13d01e525464f28950a49317443e1495b9452256a923c5d50a05491637b82f50595490e3ea8806a483020403f923f878a0aea91eca2f142548ee4a4899f944e267a91cc94b1452241a91bc6f50e1d48d651b8976a4670acc040523192b2289c485522788aa206c913522f8d461caa916c13b073d48ae5138932a45327fc4f28912929b243c1bfca1b12990df61be837f08cd15ce2f287cd108514de29b8572a44f1fcc31888c7111d48962918762a4471fd4145839e87c3113c41383e084d3095c134802aa4430f14088857f2436052c28f805b00f6130a90fc3c1043e052290ed21d1c061b5464c521d8d7e1b0c64e4db985161ae25a2c5990b4a16345a2921b1b71379690e8de50d8a379a90ec6d10d8237aa90dc1110af909861d183e908c9094e12982610055) (q (ReplayFast.packedGroup 6 0x2948f3883f23c54e3e856883f21514df67fe883f1ff14da69ae937d271e4da4852538f905e13ac27185c90cda183c30581730372069c2a4938d1fea44248a78035016e0244485890f144e286c499892102ce0fc406d53698a2a4da29c6c0a51f1d47a68fb91e90a3a47928fbc5170a2a47da9c5c0b701a54d769ae90a4a507022494152df8cde4b7a9c4c8890c754e1e01f8143056a021a9c2c2ed253632f29c1c8810ec14e063ea886ca6ff20841ef537da0be02847c7537b879e0ffa4c4ca2913114de632385f4a6ef158407a537589d6138c4fb89ff144e2794499891302c64dce0018090a6e325644fb536f89d64c8a9b6c13d00fd4dae4fe83ff26bf28244c64915932224529aec4ed09c614549af81d5215a42ac38889f713fa289c504893313ae149c05280ab015a3e3c794905f011200ec0f3904926ba022427584e302c617d405b90a924b640c29b4c0a51ff54d9e44085c9038619ac30693670c69274e51489d2a6cf156c2bf535f8a2e145428884ed09d6138c9af90af215a42ac858909526c2220438890a913fa28244eb936720be19bc31d85d52092061c29385f4a6cf13ac271865d26b14d964fe924f0be94d862e4888126c14d8e2e493618cd618ea9afc8950a2a145c28884ed09d6138c856871113fa28244eb8527014a02ac056905f215e42ac7c78f2926b6022401d90a90bea4d760b98094a6b719b40de85c90c76183430788870fbe219a9acc1930be94d5e0459355817a4aa29a9c0bd0baa05aa9a8c1bd012918fe3fb87f30c7d4d3e3fb87f30c694d361c787bf0d714d2e0df8230a66f0d4413b4939941224e297bd06503ce413a979c7950ec125164a281e0a5bf220431d52c79f2619547ca52b98082020a95bc05b09be130a90cc2d30665480e38891878ea2276223bc477090e0e7a646c34f069a00aa582d2290e212c0658086550cc64622580d20f0cba461a57fd0170caa403a563d0c90caa4302562cac5158e192c32a9218958f2b14903864324152b1632686610cae480a561d223073e130c262828509f6147c01585450af92af60258561094529ee02084a494e3143c01a809124521c3a3a8c9e513fd18f61e2814c8c7318f427b86388e931d443a4850294df04542be488f8fe6113c96343dd8fe6223a1b9c34b08160dd41b983dd0092096405e802a949720343f588990e7621da497c34901ce0eec1ba48cd81160d2c4664807837e06dc2b34805a65600640128173149629ec402836501e604fc82d4805900e2014497817311364cac27f80891012183c11692f290134cac82d8671256e29ba403c805125e226c849880714e205544048975155a2ae44578ab690134ae45618ac5112e2b1a403ca7b149605cc00c80250fe2201c1b687d901f520165258a7b113605cc044932b125e2c04979880525be0da4646845507260e5c1b68abd0576202444d8019003e23b410d92f6957b226c5258173191a29ec044932b125e2c04979880525be11541cb836d212619cc55e4ac3914622bc5824ac195822b0c57f88b315ed4bee2ae87c2991b292c53d889b02e60224995892f16024bcc40292df06d2006404581f9026e323296fc08b0032009421380f3089a04dc0fc480581124cac4978b0125e629ec52581731136022c0f588050f5a1e9c1b683e5084d20164028f0b8fe22022402c089265624bc58092f303d207ac53d8a4b02e6226c2808019003e13ec01292df1c8a3c2c84988050c62086c7f380f3256a0da403e931124461d943fe879d266e2bfa785c08914f605cc44d866f046204f493a8f0aa5bf24bc95bc1852115201640292df256e2b8a979cfc7030a45e2580c173265613fc3078b010cda416a580c4ff02e629ec3078a4b0116006400f802503e6086c079836925e607e41c98b00a5e70064646c01f07322c0695a8aab857601f253dc08915563e2a1bbc429084e097c3f3837694f30e241c281f894e329c453d88af14f12aae497817d205929b6336860e936726cc27a4a4b8116292c8224a57922a26444df4a4ba10602240c18f8a919b11341ee489b919a424c9a3808b0112006400f92b51136088c112821d00fa499c8228f8b149629b452b908894db0064012817d205a03cc201841314da05545434a578ffa299a525c0891f16022c82292e921060f3c0c18a5691374ad49a288cd0032226c3f888070fb21f5c254489ba56a4d14466909309fe226c9798449091a292c54b84190c1e32345374a4ba56a4d14466909311364bcc224848d268e006401288ad1516106420992fb15564d3410c80f31496032c816489ba56a4d14466909309fe2bfc571889b16021124246934b0c1e4bec2f5908aa69b022c45692f314ea25d455881552089242650d8908a697106454952fba5f6299a646c08b208a422c84481850cae297255dc7f1191929be0448f8a919b4d1c24092e92106233455c8a4981160f3c82248cda68e12049748089119a085410c8a2305ce24bc5118019003e009495a807d04be03cc816817f14ae0fc452a48cda68e120497485010112006400f88cd14460b9c1768a49044a239c95a872904c601f2524d347119a120497484ff0112183c4978a490306061c7f44a49879e295a511ca5107e62a1a497c08b20892336240808b0446087c82292e909fe13ec51183cf156224bc55b88e3119a2ad431d8abb0a66) (ReplayFast.packedGroup 6 0x273c2e3453b938214ea27ac9af09e926ae4d684f4935326ac27a497b936213d24bcc9a909e90e064bd838091f325e41c0401591f2005247fc8ff002923ee47d801491ef23dc00a48f591ea00520f9c08b03e5490e3f89242949710fc5254a6f8a8a29ba185c7f306154b2e3fa92caa553022c95452578fe2495a92fc7f124bd49663fa925885871fd4161416d811605b20b4c08b02d105be045816e82e3022c0b8488b8fe6222a1f2c34b07c90f8e1a583e291271fcc449488d8fe622320b5c08b02d5026604480988127022404948038fe2200a448c7f31121031e1a780c686eb0d241ba46bb8fea1aea35bc7f50d6d36e63fa8db88d731fd435c46bd8fea1af2120c34d048102560448094a4371fdc90d457b8fee15ea2bec7f70af916063fb85808f6b1ed49a6532f88664cba4f1ca0913c54c7e0be80b7263e02429ecc05b007e0acc9ebc4df010104fe1cf813f06ce03ca9eac04d0abe4f4e35284a8a7a3148428153cf90e6382a904c5cd24114f3615b82af03ca078c1cf53cb80b604f401e93c989be01fa9e3d3bb14f54f160a182b700f94f0e2b684f5096226ac51489a0a78313dc3064a0b93ca282a9dfc4e115794ef627084a4a7771a2c9dcc6f514e14e9e09e93a6a76f120c9d853b5809209d29d8c05727614ece239830306754ec602c839ea74f4e9c07a535181124d429d7c6ad0dc94eae29185c90cda18da9d3c02100f9021e04481bd00760252042c085002e021a271c4eb09c648f641f85f484f70e043d1923d12f109ce13d801d04e548262e587c2a3d347a428c851b24114e168c38712a703258449d497d870226744be537b91de4e044784935945224d29bac55121314dbe9b78fc91f7205ec7f8536fa6de05dc0c89148a6df45f40c29122921b28a4486536784c60af29b2c04d09494d6e9ad81870332409a9add03702fe413a1f0c34b07c14d4e2cd85f6a6334c6480b81871f814c660c1819b22d9496e41283dca3cf20fc3884ca59942323c4508ca4a24f154406a4fb5807a01f24ffc3cf2709275e4eb818f02f2064c7df49d793ae066c0c38fb493af3f3c0c19126931b13b427584e3107e4d92499c7b70e0a1aec3b2457f8cbe17d21efc34b07bd08468f38513212e08448f3851b0a32144c2888e99216e42ec85c898d03ce07a4825893302e6060c0bf81871f2240cc85a93670cda1724306860f0fbe156c433857f110e18d2499c5130a3242dc0f3904b03aa13b427584e313ae42d441f871113ee289c49983cf02c9275e2898519216e146c85d89d70112079c82581d509da138c0de8a6d105e1c444fb8a2712664dbc92d49d783ce412c0f481d51d32144427684e31f224dd4388882f107220fc85e90b50cde22042e486352632182a4c6d1e70a36144c85d8519216e0844288898d02e6275c7c8808926b642d40c3819920964d4c81949d782e6060c0ca819b209640cc9ab90b4931b479c28990b90a3642ec28c90b70422144427684eb09c627fc7c8935b216a20fc38889fd141226344eb85f50bee19049d3904b275611649bd53ab845a06d4819855121654e9e04481a30baa05b496f83cd217a11741ff535ba6c24d6a4ffc30f09da13ac27193a7216a20fc04e87111e5627f44ff8a0913ca26344eb89130bea02443208035206604f4114822f034211649bd904aa74f144427684e30cda17249b09389217a20e438889ff13ca244c0488035274e06e481953a98fee15fa9d3c22d04520f0424653938a7a1f0a108d1e70a26084484b5365a6ca1c42509ca130f45251e27593a68423479c28990b90422479c28984ed09d6138c4a390b5107e064c9c953a5821a11440f853938e2227f450489d70bea19648595355879e456a51fc02304e927e60118270928f4ebc8f34211a7264ea433c91e70a2642e48f39393274a4ea41878491275e116c2e480890c82144c27684e3217a42cc41c871113f227f45148a09128e28fc4c688c326aa18b4108818b24b7496c8194211a6aa075432083ff04224ec45d8c59517614d5604493ab02e605e40c5904b26aa40ca9d5c08927560ffa9d8c1b1079e412a9d7c51320c14eb6044925aa753479c9c985130a3219ac85b5393a3ce1464289830f09da138c9c98491274a022485b90b920c242f42e4845b10721c444fe8a09131a4ea40b981790316183c306904b20661f7c05e8867104205ba9d4c5190a2642dc2e4851b21763a5474c80890a220ffc1e683cf2752412a9d5c3cd079e412c0d8816ca75306c45db816f0c1a140c06287df26d14e9e1ff81652456261a9c9d1e70a2642e48f3851b0a32144c28884ed09c64e4c38889f713fa289c5048933131a4e9c0448e991d2a42dc85d90610b9222049b0845b0c6a075408c93672066062c9b783ff20960f340d8816f0c1e03144299390a74f479c9d2c51327414e8e345870ea72720bc8f3851b0a32144c2888e99216e42ec2e49392a7433e440509060a73f17c49cec9d3136d4e6e4fc8a29136d479e8f39094920f241c48fca29123d4e6608f822ea71f4e3c30553978abe15649b45277821a49da9cac04b09514e3e2af935d8ab24e4298dc7f72635248650d8920a3cf42949ae938f0a2a479c9ae882f272a06f48558a6d8b9229b29cac0ad20bd4e4e9b088810c164c6c31a5391a6d2140a9bec7f726314da638287030f85479e9ae936926fa))) (q (ReplayFast.packedGroup 6 0x547e35193bcaa3b244c4858951133e12cc364951b8d7e092aa8cc2350495545e4d189b8aa2b16ec4d455138a2642522efc5df0a695446341867f00561314261851f14dd543e335860eaa1b147c951550b8a3e130aa84c5d503ed541e2d9816eaa0b1bf43b05503894613042ac857ca9e31f94a784253856a0ab412980bb073d54064ae837f04954d869b0897aa85750ac0b354ff87be20a428154fd8ffa3622a7dc43724d9517e28d945ea9f3008407c54f78ba61744a6a54f58dea1c3c3a8897aa9e71a0c14682409357268c4d554f184da4afaa77c6f5135153b60d493f6a9d7000c12554e98a424e42a73c6f5059548864b09220a9cb00eca71c1b101295386413844f1119537e226816ea9bb26c431454db85ba4952a6cc7690e1d535e2ec85d729ab1a6434f87c2a9a7493c27a54d18b2e160c25854cf83624fdaa66c56d1b41005649c80149407011c50154cb89be2af2a64c03d0ac2290c07a80fb0fca050495f54c7922a024208cc1190b014ff62dd94a50c9248ac9fe54c58fba1a9aa61c51d12f153060bb85c103b618a44ef89e1126a268c0b18009096152fe1dd8374a97b249c4ed54bb805202cc13b835101a552e62a293a8a96f16cc28154b580120352a59c1ad296302f40b754af8a0605bc41483dea95b15dc2a354ab817e52a62ba8546a94f097401554a583b617040b154a38dee0b2aa50c04d0bb2175c9eb84a8a54f146c953549f85ae09caa4ed46f0a05526e227882707bd52660a093b0a92f008c13b5495a6d2491aa47c551291d524e02f839ea92302dc06a548f82520352a46c85d0ac61842a45c6fd248f022c9235489a8ba1f0aa16c6a32859521e3518a42a90b0eec0a6548380760252a40c96111f551fe1718045012551f637e93d0a8f70b7404c547992462442a3bc56d28e151d61df82baa89303cc3f380f4942b512450a54638ada503ca319470a8e719c430754718a361ab4257546f8e0251b637f87c2a79f1ff49e7546b81e603d4a34c7e7257d519e3f28378a8cb010435182d7056612a413982750fce008c03e813d02860dd2a31c9a313a951862b684b0a8bf1bdc4d4545d817e151aa2dc02904e94ed6351936481fb4ed41ba40f781fa006c07b413f83ca04faa2cc6990d3e127490486110e371c6c28154578bae1f0aa19c85d2865501e0259406a64705f4991542d8dfa0b5ca16545592c224929e4c0412791514e3a28a05140e256c4d1924528a3002c259544f944e01f2a26c8570e51512e26f86a314f551263c985210dfa016c02084df2792128c04084c1028604ec9518ac311120c0c3b04a1580b6010426f93c914f6128c040813d0d320abc35c8a14a88f0ee43f38374a88b0b749345443905e1ca2a20c04d0d4612a2a1fc0b711ed50f647988f11036224aa1dc44f104e224aa1cc67f0d7150de4628868a86b13e43955433a412140aa18c53d0af950be37e942d8f261caaa15c93909e950a62dd8166a45b050c916540f8b6a503a50aca150989509e4f189a4a84b1a7c39787df0951508e3ef8868a8431cbc30484a8a83f011416a8092a83b1504063541b910218d2a0cc0b70302058aa0bc82f0e25505628588370f0a1c52a09c02100fd504611a82caa81f190c2f852478a46491aa06c4a328171f8c35354098072094406d868b280f1524254540580b600aaa01c4fd141d500628588370f0a1c4247fc6f5046a23fc4d953ff845e047c06a53f9a7f20b2a9fec9d10be14fee9d8807ca7f3258c4d953f7808e02529fac87927e7264451d53f18912089a9f7c02100464ec41b38277093a03e29f6c489045d4fae3dc93a8a793016c9e453e9847600aa9f3c4890f2a0cea9f2c9d127c71bd44bc53e1930a28f29efc197006a02429eec36727614f6e3588688945f068451753d78d3a1a943e153b78baa283a9c4c88111dd4dfe09d8a269337266c234413f809204fa9b0ca0b0e894d36020805b27ad4c9e91585bb02ce00444bc531f8b764b7e05b8166a54f1ab4259527b89661d1450589a6a49b00fc926526185660cf2926c2b300f948860b883cd059d47de05e816aa3d311cc9db4fb590e215a431c4b41827a3ed2521c04b0ac212a2520c521098128de3fe8cfe945f02f407a4a2d8b96173434e87c2945319b42e485230c75289e15782b7073d288627b924c9437022c9534a19821a49ea499c7af1265285e3f89326942b14f49104a13806a4c7a507c52325bd282629193889407022493048018b4a2d0229bc7ef0a6d1fa63f4880090f31fac43c48758fd621d243dc7eb10f521de3f58876895f125c25744b3892e12ca1b0c34106c10d6e1a0835a86bf0d041af44b1892e12c2130c42f04c127ae1a5937e935b47a428991f6933b148c9b04985933a26124b5c99d12d525064ce8940926326744984991944226b21c0ca21070123fe4c888fe92c726444b149539322254a49ec9911279249e4c889268cfb28a433e49a9945226a24a5ca291295171e4f585c6927f27ac49f491b941e246a4f8ca2f142527b65178a2c930328bc4c04965946e25924a1ca37128527964f28a42931f27944c749dd941229024e5ca09139523de50d88f6939f286c4f849c9943627224d1ca1b134514ee513853a92f3289c4bc48f5944e23d24e0ca27140526c651389dc8f4728643d149af942e1e8a4d6ca150f4519f64f6867c8b8f) (q (ReplayFast.packedGroup 6 0x4a6ab30c65b2029597e431872cacbb047c1a8808b011240d47c9904d216600d405b817d0a12034c49189110121596e2878090acb302247c980a32165595e24e808094d329a42f385eb15a929a652d85e514d159560448f932ca742cc04f8f2c94e7186430e8a72918b231498456518fb2320ab27c88503d618eab26c3950af9592e99c9267010959262dd83cf2c4a4e04ac356478076587ab22c1c72c75590e0d88092a48b08d4922486190c21f0ab20cc83046158ee022963aac7f4da4ab3563d808a0b7c92a563b85be024aac3c6f72b0d0dc61dd8370941b1bdc11a8745141a0b2aad8c5052b614c9e1e786f7264d262605b891f126a2624069963982c258de10083fcac6b15442d55633a73a17d2a93d5270a6928fe00b8a3eac63008c24a84c2941b258c506562f8cfe1ada483c06f120e034a9a5c47d269558b60f2822689df13bc00884f12c4a0f3cb15c93b2c532584167562783760b640495625879e061c0b356238182078c0b5562187720dc2b0fc1bb012558761b48270ac3706dc240842cac330ab411d8270ac2f02ec09c80f88d431a8434d87c2ac2b120423e879cac270104253561187520d7ab07c83f0dde2c12b06c3b100da0aa2b05c343087225f2b04c3bb01de052ab03c41b10d50dae13a8273047a0dac3e144f58dea0f3c27a897b127225840b3800f2b2958161728098ac07064c32496018b6a142c91e55ffa7361c3a31bc5690c6d57f6417870aabf71a6434f95f9a412182aafbc445060d54860628546a9f756cc04854938fbe159a3d0c8590e61155e2e4866b2a411556a7d82ce8a6f155c3d0855482630e9c0984109821214da02ec05d292518d62e4851f0c6957d602384a8abe70d6458455f180160b3aaf7c3c1091d57b608893a8abd70e541c2814cabd3005ca4b41458782051424755e7805209daaf2d49700f953e601e94f900f9578e02084a8abc3071407b55df8b3e1f243f455dd8c061f7c43246318c621154448550b838e024a076d3a92a1615f2070c0ed01c200aaaedc07b09c157662be8800abaf4f5c638c04d09511b863708c750d8a31c298ec0b7006a059c98e80909c433b540558e20ab930d2c1a495c8999b575c67585311999575e297853319a156e6adc8fe2abab06fc2144b3b821a07e238ac0ef1675043e087810b00551c3638684e90e29574e71a80a51d3157460dc8561009603eaae7c0ab1d0157360df95cb90b6184aae4c1bf0902216c21355c78542324aae0d5c11d015716150835904a1570e3c8956aab8338c40528e949b4f0dfc49b4b5592a2244c0484b4b9f0a02dc7c14b3f822a00aa59dc7e725792ce67cc908f014a42e2429c8530fc6184a2c9c59316722d2c59d858d167d2d2e2ca858f1b4d2ce62c98d9f167216946d145938b262d545a585a1169d2d562d385a31bad164e2c585910b262d5294aca3513cd0c46188827f252931be28a864b0a691b6e36d8c6eab7f13f4481c7910e5121163e783fb06ba21144818a329b5f1f3c4204beb8d9a2faa64cc97f14551b8636f86c91b5d1b1e36386dd0dc23262adec4fd09ee56ee3fa87f30eb53dd6868864b218536de02480f29b5702ec0794b43968636ac26884d51ef136ae5a191e109ba3dca5a1c4cd09b6135c7ba4801968620046d5858f0b1237126d5cdbd0b36375a400c59f100216546db46db9b561b6c37086d319291b6e6d58c9d0db637fa6d5c6dd0dc61b5c6494c6f98de36ac6d486d91b6136ae36a86df1b5531be6398c750da231baadccfeb0ada3f9aadbc6ef0a2e25e2979c88125e518de0ea8636ab6b06142dd8162ab6749442f854dda9ba242aad8c5b50a2a26a2ad7c07f01020a1c91f55ad8076536aaabc16f2aae05aaad5d22b02c156a600d8094ab4f0f1415f4b058a1e2c1404855a588fa0ce2ad1c1eb03d2289aad0c1a7255150662dd9418ab3f1544a07559d92160242a60c5190ada5302a27c13d007a11cc23e848328d64ec405d944eab370e1c0a555998282565e1b280f2ab2b1bd416755939122222c1c287a7261556462ea816cab1f00ac646828d073d563640e881f0a05562e21f8876a56749d49595589802e008c13c558785ea0b32ac2c5b50a0a25eaac1c1bd0c195606950928f094d55fe47888ef0faa497aabec817266955ee3e685ed108555e64068876aaef1f341d683f7262555d644e8467886a119a3a4c749111955ce036820d1ead55c63f0892eaadf04042cf8131819e04c2ab6c5150a6a4c54313556b8dfa1cb2ab4c81b07b94de62da9378aacf1724ab2c5230a05547e026951e9357125c4d555638c8a14d2912c8812449558622a8892aabf196c3bb8534aabb20bc305555b8dda20bc396555992f227dc38854dfa9be47daaabc44d13d5555627e872aaaa7069caa8c5cf0c19553e27e860caa9b19aca0d554b8086070c04955498aca4beaaa3c1a923ed51ee0de947aaa8b173c0b7541b8a46506aaa1c1850b7617c2aa0c005059d54fe0d081e723ed51b6398872b103a51b2a9bd5371e4d54f611a809111ee243aa99c1a72a6554ee25894d12a73163c06a5537a12e027c7c65535a81e16d4a69553383ce08b2a98c60b2a5f1c0437f855f2a5b15643e1552b82560352a94c4890679549e4bc89b4aa4b141c3bf95238dea1a4c387951912a7254c50049aba54e1bbc4d5552190ae182aa4fc6a3293d) (ReplayFast.packedGroup 6 0x2afc54083ab062e10c40fd8089004e00649138af1115e22745778af325a225d45518277155a0bbc2318427037e264c11082170ce6250c5268a770c2a04040f05227acfa2acc9138a610842181c435522786ee29dc9138af311462bbc4cdc7d510050dde045815502ba3c7a047c1fb151a2afc0328153153210c418b82c71502006400f806300fa0204110813d099229840478aa315120ddc9688aef1012228c4578af315e2206c20f87e110cd2026045808920ae3e740be903e86ef0eac18b843103f6022c44a88e10ce2236c467846b15de4d6c5788af3133226543fd880d123627b442180af030a065c813408f84fe0eac18b84310ece19041fa8463132626644ca8965123627b417f80af01621ccc28b86f7011e1e6429a889511c2236c46789b715de2bc457993410f9620343878840858f022419682eb04be2a8cb45879b0746225446d88cf0e6611ac57882c715e5054e55f8089064a4bac17682eb06122bcc1f38733086a056412f815315461e7c21083a3112a2bc4aba82c7a65a55e20acca8106364aea0a9c089064a0bac176828704be0c143cf844b11b6109a032cabf151a07ec045808915da0c7c0a980650436088453b932f14c205641638a9906420bac95a825f00f65a2c56488090a6244ea163c2c7157e0c7c04582c51566055478f904b00f614c456442c587ce0b1455f42c787ce2afc18f808924ea0c8454c815d02aa2acc162c9750822598c961899b1479057604580891f0a027c8254159811259bcb4e8aa300d70fd4a9b406582a60a6455f8aed063e2a340fd8089003229341d682c700c649d4b2a832102562a64218806505de59bc1218aa309524a3c57788b90f9611ac964961080cb2afc2188a4d00ca01ac0449275075a0c7c0fd8a4507ce0b4c2319291132625fc51a96631566562c579969915e2204499a82c52a32252447a815902ba298410b8a76858f2afc52683ad02a62bb418f8a8d03f60224b4d969d07ce0b1c54c8321050e0bac184930f060a097c399932f044e114cb45846308422bcc44a899315e228d4abc42c787ce2afc52683ad063e07ec522843108c6265c4c98999132a25c4496897f146a250c48d89ed2cc62accac58af32d322bc4459881106ee4cd40b98217083a0b1c53b8aa30202057cabb87cf026a02bc05881e11086142429494d3281d5a7604482ed05660bbab4dcabf15da140404484fb25660c8454c969b2cde2a8cb4e8ab312ea59f43b08af315e21cec1fb90a0ad3b0fa4793569b957e10c452683ad063e07ec1f38463132628d4b318ab32b162bccb4c8af1102222ccb4c8af103f62afc2188a4d075a0f9c231899513da266448d8997125a25c414c8377083a2a8c3e7835b015e3ccc05880372a490dde57883e7157e29341d681fb14c2089c213957b0c660d241dc8ad115b20ddc08180c9025d5a662109227044d562e39d88a7102e562ab31c97508222bcc5258af082a72afc576831f151a07ec00c801f15024aec1d5833b02a6293403e806d2cc60f9cb4c8ab312ea1044207840b15e62bc45308aa32aea032c3e7933ead3307ecb3183e707560c7c21784631332246c799877f0161598e045815715663c9c1e78f1e82a72afc546808b0436088453b932f14c2054c169815715660fac0aa904682af022cb314153957e0eac18f81fb01120bbc1f38463132a27b40a9815702aa061455989750822102c5798af125862a8c40687cf1085055e04590530efe412a0a9c3ab063e022417783e708c6266448d8a45011602247c28f891f223e64057815702a6141c2948067006623fab4bc81126695a562298890ad272274b48c80d10f15a3e22583e4ad175a341218089004e006455183a32d1609e417683e708c64b241ad568d81120bac546568b8f8a1f2c1e38aeead130c3c18b830915315a1e12183e709fe009c00c84190826106c2028a61154609dc5788ab30f9e0ea4193881106b62a644b6843712fe4cd40aa8a77043a2b7c30788ad0bd6433ab3fc319063e0c74b3f52ef8112009c00c832b08fa4bbab42c44b0ec15a0e0a795dca577022417582ed004e006413b92bb083a20145305681804e0064968926704ed59fe54c8abf064e2a02556c82f07e22ab2b3ec08b08224a92556caad15360fdc55c567b92b248ac16682c909e6003c0b34a638d9a298a544c08915123e4aad1d5a300f959e64a6824e959f104c20b8aceacef216c3075377803200949bb5307902e21e2935d26b260d59d630381ceace70ee43f28267257959663ed9658ace30ef41ba5659877a3c2ab29c1cb0bba210a96ec3bd0fb64afa567d2dd15252a265448acf006a00dc81a836920ed2b3eb2a8acf0032007cb29807d053259641a880911226254485980a52112493483b9669846a091ab29c50921652a2684c9669159e022c00f83cf2ce20ee4b378a8725d24a6c1f18a8908961e9c54292bf062e42249269652ace3006400f807d2ca959be28080890772097c17382ef257e0cb43f287e10e5159b694d83e3070a1e9c95f566b85e60ceab34c08b209959763f380f125cd5966045904d2cb2061485f5125acba44940c29184acbb05dc0c89164acb359742b09658accb100c974565d959e05cc012801901ea5966045903502fa4132567d65d2cb25992534ca6915ce17b456756678f2e21643965665acaa04f483156638896)))) (q (q (ReplayFast.packedGroup 6 0x97c20f840b05d62bc4559830f06420cb4217881115322bb44598469132626544bf8a3513da4cd4525957b02aa2bcc5688a770c661c5497e8ad9149a163c56f434383fa10745464261840608341048a77149a2984086820781ce05220fed66f1519072e07381c882b30194045808915022a340ac8abf06360eac1038a77265e080c0e5826115e20d0c0fe80c9039229841fc8fc902fa448a1a1c3e7081610742318ab314c2264c408815512fe4cd20feca8d02b22afc1308af104062a041d5831b01120bbc12181fd156625d40ab8af31532227413f846b132e255c94b82a883fb080c04581fd07da448c875815501ce2982130c203011659f420f8ab303fa55c49708a60839701945468159157e081c53b8203265e2a041d5831b0112009c00c8aa304ee0d0c17783e708c6265c4c9899512e225fc4f6826103962bcc208835d0f961f3c5778af107922312208caa3157e080c2088895089a2bc4457933915dd113644a84212486298457780d125aa22ec568860315bd10460648ab3011610442108a6102aa4b5442d912c88232acc1f38aa30116022457884270f9e2044b2941cb84c22acc1f3808b0112205cabe815514c2108457887cf113a0d7442180c90bba072a130c3e712ea10442078af315e229843e7880d113a0d7442185dd25a9081e032808b040e2acc22681f1021a0d0a103c08900ca2a34013801902b22afc103827705de0f9c55181f30c2a4ccc54083ab0636022c2178343021a07c40a4845501922bcc2d08261112a228c44e8aef24862bc22d0c997132625c451a835d260e1f2c44a880b15dd0d0e54680191502056455f801f149a01f4106806d1e41081e0f9861515020eac18d808b1512081c1f3841f081610745788ab314c210bc1048463132628d4b498af325fa18cc22a8adf15b207c42c7810d1499081e99988cd156607f4086814901ce298410483a483fb2a040458019003e293403e820d00da55cc1e78f4682b32a040458089004e0064103824304ee104cb3282ed15660c3c1918343153209fc21b815914ee4cf422381f115b203fc08687ef149a0ec491a960c82b3599455983a503fe08140fe815914990e960458325a0ba0f3c82042078116022417582ef0646104c202846d08322a645518ab314c209fc21b820714ee07f40aa9040840f0e941a0808b267a07c456c80ff021a1fbc4bb8a4d125201b410380cb025d056656f8a6101ce4bb2047c08b27490196546808f256a59540328adf01120564177832515de16842d2858d0b322b245268ad915a2044429e93a9096e2bac36686c515020cb45764325a56a11f4b2a83250792006478587d909510c9656f8a4d0462163c2cd8ad915a214f43ec880682b3023c0328adf004e00640ac8aef064a596413b432580324a3c2544159a56a595401380190b4216942c685991592293456c8ad102224df4b0484b704ee2bac19686c515d9023e0328adf0112023c55f8a8d064a0bb4175815907ce090c12f82b515460e8c2b985e915de22ec3e587e9143a0d6a2f4cadf1016497c947885515a24b3c57885e5217d15ce2f48ac900f629342d2859b0ae517a62d085970ae72bbc9478ad0864b2a340328adf004e006400f832505a60acc9268277028604f454483750fce2ab2192c30f151a023c55f806300ca2b7c0fd808905de15cc192841d0842103c5518af1156622d42f48260864b15cc0448a8d05de023c55f806300ca2b7c0fd84ff011629841188143027a0c947d48fbd03024014307885b2612402c45d8aee864b0f9c1878adf0a662bb4196832515022a641d5843108c617a64cc891b015d15ce0448a8d05de0f9c187808f157e018c0328adf03f6291400c801f0bd214242998aed065a0c94540807d15320eac09e843104fe118c4cb899312ae25fc4b282a905fe00dc37b82350ae6298488a870f13ee2564adb95951032056c99a5115811640ec0be90528bd3022454682ef061e023c55f806515be44c401b9227222a10840df8af1240a17a42b991a4a22b022c8af8a61046205f409e9114a44f00dc1f3830f157e018c56f81fb0a1e469409e8573244e59f420f8ab3154610bc1d184631332246c058522794c22b7c27f808b15e2183c2f5915b02fa44422b9c11f07ce07ec0b9841d0842103c109809115462bc4559932f121e0e8c45a87cf1022118c4908997132626544b8897f13da0d7499a85732921469601b8019003e08c403e81730532024448989512a3144c604482ef15be022c89891a50a1e489c118822f269606dc0ea91a121de16ec5095227811644c408f813d21de05f405b803514c2596c21081bf121e2bc48d089210bca0352556cad10fb616645774377837e59da163c2b304e9023e54680650112006400f808f14ee0864163408f95be022c00c801f03aa023c197832b25de2bb403e96650a66087c559904b02aa2982047c089004e006417682eb2b82104c20d846f083209dc44d8229055a574c91640658112006400f8a8d00ca088c112821d14c229dc04782c780fa0cacb4e82eb0902499cb438aee811f4ad4977966506ee2aca032ca8d03f62afc0328153153210c418b82c715020eac0479655155a225447088db119e11ac5778af115e6264c4068a3510f21b8c3668ac915d6138425b8ad90c46165453b821b14992ab655680891e6e3e7404f90bc955b) (q (ReplayFast.packedGroup 6 0xf409e8a2e94934b8c3ad42c7807e0b1a522c67f1b7128762e489ed8cda18324ebc0492c39249e49389be9333152432e85f0932f06b49ab4993806a0654b2d497189be29ea4b6c5cd29a9238e2e781b30c2123660d283d703ca05a2465c8cb00fe4dfc04048cb80b2015c9168a270109231e0f385d5034a05aa462c2e524a922d6327856d0a3218a2428c03d26d9211609e924c908300fc919480987924c2a403d623073d1f4601e93a68ec726dc29a475d8aa217c23abc51f0a051d560d193f68ea70dfc4ae474181be00aa31ec5fd0a0518ce2da85f48c5b241451588428c4b0b8c39745e982ea5242235c03308d51686005824a8b0b15642fd93908ae7125c2da851912f111ae152952488d3012c9de44658baa54fa231c4a928461ca2226c04109be128a21ad239048d10c629e857a885f16d4a61441d899a4a9a208c4d5254d103e37794d888170864af744058ec613e43ae43f9879e1bdca1543af8c8a56dc4e89600875302f40b443a580be4fa21b0c51928c10d76088814886b72244447844908510d0e3aa87590a050b16408884284c31f441ae420d93ae4dba084c61b021107f63f380ef297d054e1da95de81e3140427d93490611023e04582c480cb022c032808f02a607f45778261157e03c41068ab3058b4a6c1f183850f4e3c2a106c20d0f225a24107420d8a021ca446b820c81e307f40788aee84c307f457780650a02056439488e301e107f603281530a0207f43948af1011e09841a18abf058a2acc95a934506b61e44473830915be2a641898a810ae60bd4862435b811612342248af3112e428c1e7905686870b1455988af2d120fb43c890a2858b4ba40ab8abf062e2a62130caf10a021ca4045889b157e22bc8498791041e0c245598a9912ea4a6c1f18af307261edc35c90910e822baa0fec153011e01940fe87251519083e524908283fb022c9528ab315da59fc99581fd2126083446f88c7157e2bcc1d7842f102e11ac4c98a352b1621dc54c873306110836576967f15be14cc52491b083fb225445c889f157e2bcc224848d268a4ad20a9c08f00ca1404546815315de07f41068aed0e5259fc20d909311722afa106c1fd05c21c94578820d157e22bc849831706362a649888a80841b1c9457887c703fa0f9c38484050832104c5598a6115460ea495a9345041a2a8c530808b0032009444b88ad15e62b7c99d821d044a29dc52680f302aa032c813420d90222104518897106ba032440441fd8e12140427f889510b21ca4578879103fa2afc20c88e708261204530860f15be2a8c96a85eb075221120fec30915322bc43e383e7075e5a242188465100a265453089ed081e21044088ab282a72a341f3808f00ca1c2428080f1112a21643948af111c623843c888cb157e2b7c5799689041e10d4406880508d229844ca841d13da36bc55140f1a4ce006400f80f1267201f2078d2b5011f2a34032850101160b6c16b808f0e522bc43cb8793065e2afc07890a307da0fdc559966d154503c644e88af15e62bbc401880b0f4e0e14446408f80ca023c540872501e22afc0ac815315dd07ce1db815f8fc24afa0acc8d907864c220a9c6df15d903c603282db05ae59f455980f102a6425a078c3e915461f8496e80f115dd054e0328725011e116419d82f32cfa2acc2178a8107562bb416b82db061e291429985290a5a2b7c0a98af3114e205c0ac885111ae2bbc078907108ca264c4bf8a352afa4c1c43b85c1046a1cdc9fc40f187d20fac5518a6115120de4ab880f082b3431c85183e907d62a8c53087e125ba0de4ab88aef01e303c4526859f15a1054e2998adf08a6231c18587570d922baa047c30f00ca1404045808f151a0cac190832d05b62afc54c8aed0e5259bc952843115462acc1d183e908c6264c51a958b15e6425c2998adf118e499c57790990ffa428a047c0650a02022c04481fb011e0cac19682db157e1ca4107820915be59d4530408f83f60194280872b0e5e1e5c1988abf041e082456f8a610c0e19ea032c06502b2098455f815302be080c1068a77149a0434047863d05660d6c1968a8c82bf054c0f9806502b207f45518261157e2a3482c82d320ba0e941fb8ab32cfa2bc20a9c06502b2098455f8a4501164d1cb3f83172d122bb454c8753050e4c5c1828af314ee112c1018ab302a64c34834904120ce143c0af862529e9054e032815904c22afc9a38317153259fc57696890ea64c5c53b8203151a13fc27d81530c7507ce121968d061e090c032815903fa2a8c1308abf07460a640458089151a0bbc190832d07ce2a64576843106860d6c16284631566264c51a83612b16143c01b8af303e629dc820951902aa2d520f9c08b03e618cc22a92fd15b207c456f925d20c6163c526436181121dfc7e5435b95da2a6428084fb04060834107820914ee293456f8a6103e64ccc086928b25fa18b40a4807b15e61d8456c80e915921cec862858515a10d0e0448f9920d2028c85c4261951a07f413083e7064e2a641df8aa301120cac20d840508320bac578889b1566298412188112cfe10dc576933b15e60d0c4b6897f146a4cd417a815510f629dc30a81f286872bc43e78a6109fe0d6c1b083a925aa2bbc947861084c30224546832b05d907f61308abf03fa104c546426187722a2404481fd07ce09841a18a61151a) (ReplayFast.packedGroup 6 0x9c2b9bc303073d5cd61529518ae674c2498587d90c215cc64fa833aad6f0d24b5b572f85a606cc9d292a8ae5b0b4c4eb572b946a21e2b94c1832e4f0f3caca800f02c15c9623f8334ae4711fc19c44019072117c2005721ae3a3caab8fc09f25b55c760469296acab1e943d787f32ca950f63838502a4bf066c0c1915a912750f4abf925f0f4e224ab8dc8392cc54b8e16992e2a43311f490c57198ca214d2b16d62d12255c5e92785f6ae2b016c2625713a3d24932b88c8390e195c3e3f98404ae1b16d42f7570ba09605f481957098cb64dbab82c3692e090076014801d01f54e9e01e93a6ae0f13cc2f75705ad26275ab81c3cd2ba95c063b586ef2dfd4e9e0dc93a6adbf25444b0957b2dbe5462b7fc839032a2c12b7ec6610f0614d252bca570a69598e3b59662adf70654048523585a648d2b72c47d2dc95be604f8f36adef1fc43f988f0adeb323491656f384620434116535b85a64d6ab78c09f1e695bbe0cd8f26addb15b453b56eb8dde1db438856e98dde1db438749eb93d6526c47752ad827a4ab2b73d22d27f55b96169833cac1f066cb0756e388ca410ab70c30311061012acec3cf030659ecace56df853259aa2bfc8370afd5b763f587ed0e8550ae1b4942aadb722144784f6d813e3db2b05c57b0f5614f4b058daf036e4afab5ac17d2d6a5672b6ccdd5044a360ab6bc09124625652319c6490c655b561e7967aada72434b68c9b718dd45fe0c1817722fd572e0e295caad9f21c447656cd834e4ff2b65c1b90c255b260cb883716095b1e28c9326ad8b08f401556c3869203e2b60c363073d5afe14986bcad7b173c0b856bb801212ca94ac879252a199a2e3c5c50b8618b205cc0b9016e171ab5cc1bf0c255ade1db839e85bf011416f56b58a3a4c9ab59c12b03020352b58c66d0b922822ac3c3cf2b0d5abe8c3870c9f6b19047da561fa73614d216fc2df2c3d5ab63fb87f30c715aae41f870cad53097c07b56a785ea1bdc11a93f88dcf1ab437356a5907e061c2fa56a38b8253baab1c5152ac5185e30b8534ad4326e4637569f83fa0dd43f08612a60f00fc0a19306ad3b14d4b4dd39b0e194e2e0bc812506b24e2ab4cc05106c1529649a94a4ad2700a46db568d8dde146c4bc568b8dde146c4d4568991ce1242a9fc83f2a7d5a1e2248890935f0f3c2e3c5c7135d5a062da94eeaae71bd4ab9567f90520f8ab3ec6b5098d59d60bc83cf262d59be43a8d78acdb08f4344536b88ba4daaa87c5c92a1d599641f96638dde1c42b2ec887105952c60d494b085f30be413d565590da23aab29c5c109e9562e2da88b482830504ac5564f8b7644c2a61d4c30a6958b63a8870c87f317041fc5625910219ac478561d8b7644c44fb561986920d3413b561787120aeab08c65d239d58360e382e8a7d31ab49f4560b807a04e405d80f4ac0305041b295e0abbf0d9c0a080f8ab9b0ad4156839eab8b06ac0b755b78ada5242accc10d073d562e1b38db6ab0b267c953557dac5e36b2421ca31108555ee37a9410aaef16ec0c384f49603194c58055758a9216a29f4c6f727d1529e01f82b5294d114e229844511d955ce41c8710aae329bc01555018b765402ab7c6f52a32557e4a98712aab3034c490898aaa7f1bbc3b79558a6d71e1441c936b0e2154f61b48424aa23003c06d550182f617c2a6cc10d01824aa2a69c57313a2580aa61d13113694cde99b80daa96706c42e78610a94f0d9c13854a3aa025042a48c1db0b8218a2901d603107e480aa30c17909e923e64c088f8a8b7582c3d1542b817a06ac6db53fd8b9e05b2970c5d525c14fa617a8744a7bf111c24553bd8b9e52ca9dbc26f294d4e9600d945aa7230d241a68278a6ff063c0cd9182a6fb074c97081cea6df16ec9b6c1850be94d6e1b481b722fb11f421650ed89fa1cb2875d0ed0336065c87550eda2fa06548764f398306065479c53578a2e1ddc9a4c6610a694d1e2dd85b51ea13dde28b85131eed4d1616d88630e614cf63fa84c6a6770b6cb2f5333846a528a997c72909fa182a996c5170ee614d2993c5c112f14c7e2da86f729854b8e15892e2a3eb145c28991f4a63b16ec2da915ca62f17040ed8164a6230d3c1a5816ea61b044c0868db692cb259417f41e182ce05842e081e0a60f0ad403e52fd817a06ac024836901f54bbe27e872ea5db1ff42d852eb8ffa35d2971c36304e54b8605e8170a5ab13e439752cf8fca4afa964c425034a0f92961c753048d4aee431928b837e29b24e0c9c1136949763fe8d20a47304340a4523586d209ca919c187264d489e01c95c486230eac18851b18f6254428d2c0372a790d6e980835aa2bf05f498e51318a0e56da896c3a72add448e28a9584a22b145caaf4fcb82f64ff27a3c5bb2c4929a60b98a688dc3495cb4046c78cde593a277c01309dd19f636386e08a7700f4acc449b893619f224cc4990a75102e223840a8213160c0844daf807a585a5aac03f2c312bce3ec8f0a95e319c4ae64aef887655f2576c50d27bd2bae0f393b695bf060498f4ad9882a59720f9c41703e52b4602384a28e2b0eec38a4a6f8fee29ba564c7d7078d2afe27c872c95671bdc1674aad88fa0cf207ec0fd04e52a8e2e793d0953348c41674a8d8b9e069c3074a8190c6238a53bc5b50c5129862a48a4a949b00f4428813d0342232c8f4962c9497))) (q (ReplayFast.packedGroup 6 0x601c73c82351ce2511471880370a12125c28984cd153639ac045931130365e9c7508ea7009e2bb4322890d2a3a1d8a54dd4451c62601c73c80370a120d2c1a480b702fa02448d28911009e493cbd397091d120d641e78a9aaea30d241a7813d2ea1314e73895c105c66084c13927f18a5005605b84ef002a2b7a629c38f07060aec1a583491d123a0473c8e671cd60a841e7835918a5492e01e924ab0330b6cc0c581b8baa0d2c1a7981ab053148c9c156b990c65ae2c13c1bb2c094c460d39310b04b1bf4ab356c3827a5b0ac11c34b069211f41698422b043068ca41581f861a0ccac0ec5672be95c262848e7106960d2416d847d303210942118ea1105e21640d28eb72e1239aac0dc1e702e101a60058068b0330d2c1a48863037e10aac0bc07700e200aac02c8590e5150fe02682e1300939c6a1f80ad1ce160561fb83ed1a3d0b8e02382e33009600627985f6afcb0fc4aca548186fe091aa30c0b729025652a1fce810f7e1eec3d687c11ce202a40518e171c6256b4c058ead2eba141c28987bf0f821eb43dd980b2eba125cc088e792b5a3ab4c099269009e0b6474486f5046a50fc735980129da3a84733883f00720d6434997e50e2550fe11a8e71079e5184aca8ea112ba4eb47338039287d602e044980ab02702240238c8cb0230b54b9c580f846a5dc601c9770b01b0b640e6580b80765012c04c04b0ac25b0ac03c2d72e7160161a683490d4609e2c01c6930efe1c3ab9cc2b32e7150161a6834f280960060d89310afff1f3c16257fd85ca024a988c5cf26215fee9158f4681eb03d41dd80faaff351b442e8730a263003489855f1879e57c2a0bc68b282e182abfbc68b0a92129aae2c0bd07b65712bdcc1932f7154f6169953cae37143cb8d57f58cc64032bf9c6850d713de6acf8f78afe3195429a4f598caa3d627e6c6551f995fbe0e28610ab0b56144fb57ed858658bc24a8274afd713dc30857e9918627744dd4f5ba88a3d6abf3c4e124dd5f964a9824eafc71414ad889b72ac55f8616c9268afbf013c25857cb846a5f2abeec54915a15a7e1dd969eafb712aca8f57d989c24d92bebc2d70d461e5c398555da7aa0134254868b0d3a1c2c904955c8bbf065c01a850915da2c14485890d12f226dc2ef4a578a12295abeac857265d01b60368246abfb1a2cafe51158a0a44524b6c5cb12d95a8626796a12d3110460288410afa7143490257d1a41219ac30588ef0ab221fc3e157cf8cf633aa52bc65514ae2bb2be6c87317195f2e05b83cf11ee2574559563986b202dc1e78ab312ba257c490893926be58e4bc957c9817a5712be3c24f07e22acabe2c29900dd5f0e1e78ab2af83531c50043ff90720ffabdfc2f308fe0cea990d2a726421c3abdec1990bf15eee0cc97b9907e17e2bdbc5130a0e1dfc29a89b9139226d44cf89b726821bd42b684af0b5e1b0438757b58dde146c3a28a05140e256c4d1945129cd5ece346856b27e55ec6a37974caf5f510416b86a301de09caba0c0352e815eb63fe89bd11fa1ba2a60c4d129815eae4a9870e924f14d44939792af53065c57692512b3d57fe37a86930efe57fc29a57a780823232a30c5bb0a165182bd2c1832f4700dc04857a1a7024b7a39ac4af0e6a31babcfc4cd0ee65a84a3b579d893a5d32bcdc68b2bc551de26894768c2f145c489890b121a282c4bc89b70c2e1d0abccc6d5048d5a864d196a0a333135c26691988dcf1334373579780161072bcac5492bc530ee3498c3aaf031a4cbc057938072062c1ac80d2af2315b46ea578f82221602559c23515655e362e0817f2f170f3cb15c2350dee58ac96f577186b2093ab3cc19506b259e40485491939e26e20b1c56d03b652442e0817913be278449a89a32ee2058a71ec001254d38ee71e8e3b073d5ce601f9738af13248c4a7501f8a2e145480f4c3b99e630ec3668cf6af0f05f48a454c18c9e5302b8cc7892e314bc63d592f0adeb01e4b7a50e5891219c411850dda1ba060c0cd90e4af0b0b6cbc2572385b61e5cb9157858f2e5ceabc1c337066611fc3cc57818dde1da45384861909e2182bbfc3c102915df60db836908455d8653c8226977f2efc5de86c5178145febb09065031e426a79cc55b017e03d26d6c67d1b6236b43668c7282cb3ce47a5817d1e7d05860b08165001e452e27982cea25345fc8a5818f22510ffe22f83fea74b5de49d25509aa1205babbdc66125d92f1e5b88bc70d9a2f2abbcc2b105560e7abbbc1e507ae5b32bbac46520a55dce2038170a68b06fc23e82db10c610b49a2967315595dc60048360aedf563c148839e80d3091c004806901a55db60c4819520b95da61c39768aed7028c83452438b3e166c6764159a48605641185769870a0c32a46c0bd034205ba50dca1b02d55226a46861110965222bb3c4eb09da5d960b3800f059d5d8e16d873110be51b24f6c5c9037227b2bb0c19103364172bafc1b708fa08c2baece8f1d221f0abadc2db0f415d6627e8610ae27145c869544f827a5c4ca27575788860ceabaac83b0bf15d4e05e9751834203ca206c40d01f55d3e09c93faae9b218c397574b8d925462a4cc03d010252640425749ae364e6c9ab574781464172ba2c4490ec15d0ea4d8404ae6f0c04b9b56c3869e5b0aba0c18901215cfe0d591f6ae7b11b49d8573b88fe0cf2b9cc349069a) (q (ReplayFast.packedGroup 6 0x29bc01584bd02361602babd24f12bd112e94d844b2ead1a1e1478687048152be94d83df017a1764a575839a34a0ba2bfdc5df1401570e4a99236a93b53dca4e55478bbe276aa7fc5d52a8e52c40f78ebb29fd55962ae856528d91c76a7b871d0a054cfe0f481eb2b99339e37e956499c3177c4d94ca789ee516264cc4470919304605b85bb006260e2574d7fb12392b7605b817f01a92b5e2a0853f02dd2b169fb926903760ba2542c269307529f664c933488cf0ee40af43a387464cfc2334a7594ea427c41b91da94eb20e441d921094e729cc5748ad70c4629d2539ca7315ba186c53e4a7f8c2a2b146534315951e29fc18a8a84980f301c6708c090c4633c2603cce7180e18646084ce78c36187467352879b2e4a1cae18d94b07b016c26f8041279202049518a452e29566e020959ab077010426f805b01055ffe0c88189220d365e4388d96af530fc4bff575b8a1a5ea2b63c4972d8d5ba628396e8add7141cb7555638a0a558a551c08b15452c060fd8b00a8bf125ca2f55838cda560aa6fc0bd29bd0d7e3e9835ea9571744a5556b18f2e5d6aa5cc1eb2d61045608a94b89deb005477a43af8a0a0ebaa57c08b295d2b0e02e8ac29313062c4c449078062241a1b5d61906d526ae28d89aaa977006ca5d56999046140a269c4d32d3160e62a8875d297a5aca3aec5050caa1d72c1bc08900820b54acd4a2f8fc6159a4cbc5cf009615844cb9285043628baac1c5c92b0558d63219634ad1b125cb4652f38a464bca344c6b10d1160d63cb885721da51cac19c1b5283d60c63de86a694931d6c524925ab05f29ec020868b09461c4c2a4980089f313e4394582d8f7a1ea42b3582ba4ae285c9ca43c1845208b41e0814aa827006ca095823a61e089ac0cc13d036e089a929c19724a62bb2c09c7fd09a236c2bb2c19b2f455d463b486ad0dde146c3a2546389a2518ab9cc7fd19a55c2600d802101015b0e2288b3aac17065cbc055d1888a114411755c5ab864a1c707d5c31c1d365e6cb92872b8657126cbc89f114e22646cb4e0f9166383aae1c8b91146570aae2c89f112e364aae1c8af1c1951d6a3a8084ab671764ae2559b92e2137c02d91b11d8153269049488916b0d84a1388b4a92f010405e81ad0ac25324206c40d11c551ce42b9472a7df5fec4e853a78d1657d29cbd5f501321c9c3085389808229ec25187e326fb1a04353536f8e0213e402d844d1c4214f4260531ba6fa56423abc5d501161d5a988c2e52a154856a978502a41f147c02d84c3148a02024f6c56113d946960e0927c9f731bbc285876f23cd3c260f395a09dbf19bc9c44ed981122b44768d3972acd3b1601d88c49d8325c4a05844c9d7f14349b74ebb835e58ea4c3c3cf2cf6261c1fe4eb7851e1a1c35d440d838a02f420693bc9d6715849d34ead807a232c09e884505664fba753d60b0b013a263ec853d0acd0d7e1d380cf06bd399e0c28ec49cbb4a447844d8d8306065481348bd9b1a22f46c488a71bf122f645288bd1b31363645c88b7113e3632722c04906d209e271bcff11f4a06047dc4ca79c6e484c3229200987330e41898ca69c6f191c32891f89c572b1490a91fb0cb6483a344c6ff0d1138961cc959a9c4353544b84e1b8b92506c98d899c9c2700fca4b80828c5f18bc31585029c23215cae14c47836a520a54ec545022a031a4b1c7d926150c7e4b1831f0632311a4b1cc4d062e31aa2efc93d12c65d921a5c33f09ae3a6a19fc5df1c26386c7598e79067e387400a93d91d1e1ab4bda433f8bbe39e47388015009a384c75986f51c22386c28381fb067e0d341a4834f06962254244809f1c2e5ce415982d304ee3a24345870f13ee27ec5008959133e273c48a93d91d1e1b9c953800b009e000402995950056596c18883ef1539386e3bf80149c27177c709834b9ce200541a4834f0dea3adc73c878306963a2441c8e1b032a066c73395d11d41386e00a92b11402258c7388b05013e001401a8e172b2a399c1e787631cd50d2e00a87091ce21eec3d6834b069211f4c1182d3037e21942124e138bbe39c400a834d069212243ca86f51cf201343bf8e131cd6386c744982305a605cc0db82792776399a70dc34b06920f3c0c18d4b1a3e0fdc9588b0513ee00144ac95949c27005473885df1cf21dfc37a85072622606c7508ea72ac626dc9a095b125622a4441f82d31d112a6e27e81d5141d177e00a82431ce21c243df87ad0efe1a4c35380651536399c04f8e170082501474784970a261bd42ef8a711d4205f49888e6a95373874738834f06925744750804b006e0054283813d0ec65b0c54d80f28ec700f4ba840159ce21d8c00a8e211c2602ac70d8e5d24fe3afa70dce1b1c6e511475d4e1b9ce249fc7184e139c2649fc70d4e218ec6387200ac763002a387604f8e16802b1d8c75691a51ce23914c0982e3304e4a0c9fb804f1c42068c11a80391d8202ac7128e2b002a3872760ced91dbe3b0400ac3cf002938867108ed09c8b39140558e12a34b51147184c53816e08d462947638ec63ab2629c8f7126e3d1a3b1c0411ce20d241a78c53288a601c7188e790a1200dc3b18e672ba204f4b6180f32ea23a8454dc54902e63a6c73585bb01221954ad94763b00e39e411a8e71288a38c401b85090f5a1f0406487631d1e11344b8868b0ace59e4c0c8e888ec7) (ReplayFast.packedGroup 6 0x2de693f8b7897f3396c716809d1dc12fae02e844506092ebe22282912d6d2a261dd80df2a1129fe53f8e2a94b7299c52d8a889757017c290967c86470c8c455889717e529765d58baf0b322eb252dca5b0b3229725f2d4a102d92f660b9969f15f52f1e11d827496f32de45e38e671dc52f1e0cd81831d912de61cd83971cb238ec0c38e4a96d344a47e84afb9f3e2bec86e81972f0d2bee7cf8e36952f022c0448f9f220e45240be8ff094474a5c782492fae8e3e3207ec3a9043203f2371c14d0d9f289ca4c467dae2a1304290849488171fc43f988e886472fc45fa889f17f10176b2c805c84fb1b3c6d6867d0d961b8c64b4109821209f45bb86c516f109f636f8bea82132dec5f786c917d903f6223987080bb48740fe944103fa042413e87e5125e2f9463d80fd178e3104511840b243a507c1dd83750f4e0c8c1978cf3069201741b7886b16d21ff454b90a330da2becb5b86cd0fee31da5e3c61324ca17343064b69875221ac5e390a3242e484c8b5818716d12f1e53a8ca50d9a33f25b2c6390c32427202ec39b07264aac9d8805d09c12bee57d859919ad2bee6f783f31ad12a5e5e3859917b21b345b94a238fca24bc1dd8375065e1e9c0fe87f516ca11ccb5b8b6309fe2a2430687fd21462bec5118a9696cb19fcaf7839330be1aea07ecc7b243a09f412e87e5021233cc1dd848916ca617c07e4b6584fa1f944978be503fa042446e861311a2122423a8c7b243a507c1dd837501be0c8c67987a7029a01cc64a92ab041a07c4b5b87f72d5a2d925b7cb6f0d961b8c5bb4c7ba43a09f45dec26f03fa128a5b7cb6f0d9a2ef25f2d21d04fa0eec1378323021207f45f28c3d894601ccc324c278a8e20b43e14be591ce0894af7844907260eec90e814d10820eec3f2837501be07f4a20985f30ae1e6496584fb0a021d9213ec1fd04fa271607584a886df1fcc22496b684fb0eec0a583bb06ea1e94084832f243a0b1c11d96b708e60522084c32319e652bc90e83bb066e096413680650db62f8461e82950e8209f490f810884fb086491c4109a95e33cc90e8323066e09b41dd8be104b2019436d8c3d052a1d041ba921d07760dbc0a5921d06de1eaca578cf318820c8c19b826d17ca096403286db17c230f413e8243061e07f403196bd044a1224b4f985d18f60ecc36f82a91b8e37646138de712aa27140844c7b992631ec6448c77116e179c9094be597ca1b7c5ba4c3d8fea0eecb5b847330c21d040a44323988233cc19183291ae230f436f86cd19f130f661f86c5187931066798cf7065235c46208be09ae311143fa82932d6d310667b8329064633cc1dd83491ae233ec62086c919fd35c63fa973724b11b3e6d6867d1c061b3c64e4cf78f4e4c0c6b88cbf07761e9c90e94af260635c467b87e506ea037c6798337283e07f45498c411712336c9db986930ca618c67685e730da61bc10c9871992a07c2c37cb89075230340aa904eb0db111c23983a9041961ae33f8b6309761aeac34c05900e6016c66992cb0d9e33eac33cbc116f61b3c5f658638c264f04c315865844a0532c31c8dd24ca1c8443585cd103a140a6b8ccf3295e487412c826d05ae0cbc0328be70db62f846ff8d7116c61d04c30c073097601826b8d4af0f4e35c41dd92ff1c020fcc84f877d214612240a44207843e081a679d4af243a0cac1338cf7243a0acc1dd814d243a099c1958331295e0eec1a48473244633d43628cf2b0bf137c0a656bd87760522981c0e7243d07260e996bd03913f467e181791fa13e7ec2f93031f3e061c7d6530382fe4c0ac2fc19521b94c665b58639180e4c62a84c3750f56031aa57c68b24ef48740fe8c70a43b07f41b883bb259e4e528fbca670db2293a6fec07b094d37065f686c316f53256a84816896c70a3c5b147a78776110c3d3985f257d2f86648921d1bfe32546fe4b63852a1d023d3c44307760d245f08b6307be1ebc8fb87a690df17b42f58dc08f4f4ba41dd844307be1e9c1ba886f0e8103f619787952c5e03f28fbd3b124ed2f86c2f892e96d320fc5c54b658c323aa25b1d86108862d8c8fb929a96c713dca57461b88860f7a30cc6190c362f343118be08c37187430d8bd48c332d945b1861916d161861dd844306ea617e3d383deb0bb12dc9d4585b813a3dc2c2ccb83171617945c0486f847621bac2bd3b7259d1d060758740a9030a24a4049679302259abeed5630be21324bee54c38a0e530ab59c0310aa25acac2ac045012960f64b880810a7a1304b8a85211489483e907983cb0a71dc43fe8e0ab0a31c7c435584f8e0a140a9a9c5bb0a1a4d4c75f584d8cae20dc75f5379906e4de20edc64f03b5612e40192570faa1ca2233c25f08cd5206142802a8a870464537857b0a8605c24c5c235079e261c1fe83132902262a411c823111561262b6864d0b5156de1ac8248a94b4f5caeb87c30fce09e29b2d36520e9094644284510c750926128800504914e0649a895b2e4d22d61e79675046a4e04aca41638a32058a0edc5c103b6134428c95b7116a277c00494a4b08f1594afa529d8f4e4a72c22c683048134e669c83e91b15610e1e18f0aae6b00ccb9a53718dea08d43899371059d6106b8b89fc9bf755fc19d4c958d923252648cc911bf6324c3608c969bf71b643668dfa99231b7c36286d1192160fe3ee95f4897b))))) (q (q (q (ReplayFast.packedGroup 6 0x35f43a0825506e20dd42c1826b0f56358c5f2921a833f04242f683bb00ba039c1c9848d112a122c10f8219044a07ec3d3819f18ba2fec2cc820d04aa31944688c5f0632311461a8d7129e2324212ac80d0c3a110494a419f877601740738393091608943d3819f197653c436c8d66841b420c12a8151030638b493f8fe8833f17b4103416983960eec02e80e70726122c10f822503fa184c084848d112a08640b485ed0f9a0fcc408820d210628ac519897f1282067c1ba87e5058a0ecc6558bff0db2308a1d9c05d210604241dd80e70726122c10f8219044a1234600831d185623441d98c3102a22bba162c43907a9067e0fd80c9027a616c0cf4169877601740738393091608940b48df7191e2b9c1628b630d9a37ba162c3bb06ea1f9436c8de882d30eec02e80e70726122c10c8169181e30bc60194f10db230a20b4c1090396179c1dd805d01ce0e4c245821f044a07f430982190f4e05540b48ca11886166425b837104d60b1225bc3a922c905a63d3805d0776039c1c9848b0432087c11281fd0c26179c12a8169075204f41538f4e82d31e9c02e83bb01ce0e4c2458219043e08940fe861302d20ece9fb8bd882d3179c0b4801b058b02547154255a27e0ea40b495a91c4d072e1dd81fd039637446408cdd29e21b646e441cb8776017407383930916087c11281fd0c260424246889504321e9c0e58c791b8a306c6aa87c7087205541f98811266a26145198cd50db20834a788dbe839704241dd805d01ce0e4c24688950916087c10c87a703fa17ac0e58c1d1aba10e40aa83f310224cd48a48985075228cc1ba87c50419072e08485eb077601740738393091a22542458219044a0e6c3d381fd06921f1c0e583b30db21b3412a83f3041a420c51882a1054e287c8ca8f710fd24ec401f813d06ea2a5c3d587e517ca2d1212ac1fd07762abc6ab8d590fca2d8c1ba420d87e60b120e5cbfd18b610e40aa83f3102229f41624109acb2072c1dd805d01ce0e4c245821f044a12340fe88df097235c410692ff11ba0422106cb690c26293c25d8b7d16e21794103c599217d072e1dd805d01ce0e4c245821f044a07f43f292cf04ba09bc1ba80df027a596452d83a50e820a542708b6e821359645b1810881cf596410380e703962a24106805d096e0eec15d928100ee01c403d826704aa186440f86d714ce00aa40fc0650055186652c802a896f207c10380e70396083430c8447072e2fac02e81fd069230f45bc8613096e2da452784bb16fa2d845b888ad0bca0814867847720c912ee36c8be9172612ec5e24a4f97962fd45cb8b7b09771794189908a897312e46e08be6897312e45ba86c116ed12e636686d917c512de10380e70396207c0fe805d187a2de43098a89041a1864223839706de1e9c1dd94f1177a12dc25d8a4f00e6018425c8b6517124c643668b84949f0eec3f28375259e09743a044bb94ce298c52744b78fca0d24965867f287212ec25b874730ae13fc6134bbd87762ef49674c3d840e039c0e5820d03fa0eec93b87e5259e0974a78826f06ea294471d8c3d0e81237e8fb8064903f07f4106820701ce072c1dd815f25fe017446f881f272a38ee075825d04ce042452d874130d6128a40fc05d11be4bfc10380e7039607f446e8e3b24ca1c8440f860d10d538ee0fe939491bf089446f8490995716648ed41cb843e072a073d30301ce4eb465540e780ba039c248821f27ed38de8319089015a42ca5b7cb6f30cd039e1dd81fd040e0d2430c839708ee039c7334cabb0aa0dc2073c0e70399176684b9083015a4172103c3bb040e17625ebc6490c8a45da2ecc619088e0e5c3d381fd06920ea40b4816d06e203142ec95d696f30894b444b6997ba2f5c36c8b72841b186422387a7077605cc5bc8225041a0ea40a4420d877607f402e836f17d62de4112849111ce237c10681730c32520caf5420d82e60834bac97eb0ec22da4a2694f10e592de60b98619088e2fac1b7805d0f4e07f45bc84911c6e0ea471d820d0c26553c9e0885711ba1d845b4c2ed16d23b0c7638ec919563edc0c791209d933f140c7912a9d8f05e40c18fc719563f4a761d083195645348c081771fe532ae3b782f519552da65b4909e9b7f36fc2f385eb1b9136fe6df85ed1bd1399eafa94f10131392e11e87c29c7705cc93e8e3796f25af2715ce2b1f292f960b9969f06e256445448afb012609640154b798c32111c1cb87a716f205cc1b8985517c938b684190fb02fe44fa5f2c17306e207f41a48be517b138ae81b81952135389e84190fb032a3fa25bcc61902e6111c02e87a7075204f45bc8ca524fe371c70f9083227e060c7f44e1f813a3e526e3cf4f1e26060c7b84dad9e5e35a605590b4994b04f493f8ca499ef3c7c055904a99e7420c84b80ab1e4d32966498ca51f1a061404e8f4a994b066c0c38f849927420c0cd81871f6d322663c85ed191d31ee8b287fd22e131de2cc88ad24253106851909d0ca2425a5bcd3ad14bb04f495946198776017424596b70f4a0dd409e87a70432087c1d48225091a0dbc0fe861914ba420c7138b79275a02747254a5d8f4a0dd495f96ad0fe21fdc52e8ec71d96387c7618c0704be0a9c63f4a5dad5a060c0c38a5d16f21fdc9d6861310ae0bb46034a5d9cb64eb47804619ad5a1fc43fb861916ca3bfc76583cf14b9) (q (ReplayFast.packedGroup 6 0x5a436e80f10bda0894103841319ae017420a841300f259cc06f80eb0776119c2388349244605a436e80f10bda1e9c4698895044a081cb2c840307ce0ae4b5b94810d8a2b4a15cc4bb0bda1fdcb8a82b919be0ecc6a98d4d1aba12b42c88ee8876710ec39c8aef27c255e215cc17b030a38fa078c05d08e211fc112820700f2105c1dd80f115aa0ecc64082672ce603ac06f94812d6e0ae43d8807104c90ece02e8417044a081c07896591ba21b7c3d340f18f4e0174b2c8403082e03c46bd83b30dbe318a1d9c05d082e100c07896591af62ae4238847f00f20eec1a4922304ce59cc2338d7301d6037c6a894810b3a5adc15c87f72e2a0ecc6b240f191a60174209841701e234221d9c4ad1dd103c63d386dd02d2234c473805d08e211fc44a822500f2104c20a83e70876205c39d887714722604577817b030a0ecc2f296b701e259cc14380eb080a024c7e945e5813238fa078c05d082e104c47388d308e211fc078822507760e6c0a4805d01be03ac46988e7044a104c20a83bb013217942028fd28767239c02e847108fe08941dd834924460eca39dd65900ba105c39d87390f660a643a08d1b1ae2381a3d9c05d0826105c1dd8cfd069235c49118c508f4f1b740b488e700ba08941038413082e33642f68d008dbb239c02e8413082a2e1c1a483bb00ba1054209965908e2239c5c486df16d6488c23386dd177d1d0602e841707761b7c3668e0507670ecc0a4446780f661920b4c2250776052402e8413082a03ac049816900ba0da44738471044a081c03c87e50826105420b83bb2eb20534b2f84670f621a9a233c05d082e1054148836901be03ac03c87e507760c7435341698e82089402e847f02d2119a3a0c22500ba11fc0b48fe88daf1854603844907b918ee0738a228bcb11145d7958e850b2f245ed85e517e101e603c82852c111876237861924590a1602e841300f21c5414480ef0fce0a1430e86192d6d187602e807901de0eec23781488c331ecc2b34289807e0a222f3c1811f6d12ee01d8092896f37dc2f38dd087ab520415d407980f21282050c0a1211501e6b2c807881cf5c7cb9040a1813a3cba03cc28500ba104c20a84170776028403c9865029a122c23e908a81430284142805d0826105420184170776039c11282192bc6052c07583a90126122c25b83d5181230146078c77181912de6608cbb196e31dc65f448bb0b2122c25d8cee891717b42f58cd487ab0f540aa8b8117122e0c21ccc7717150f567a7809d1f7d0426084861d0bd617945b841099902323c2f38b7c81cf0c3c050828500ba104c20a8417077605240a6849301d601ec222809301ce19ecc2c86191871039e08484391f9d028614280e700ba0eec2408149029a03ac06f807b00e60f54209841501260db41b4847108fe1204201841706920284245863b30b212dc5348191030a0c7489097c92b66515a31dc4b71fce3f1c32c985919aa17b4677461d99122dca25bd85914d212dc30cc5eb0977179c66e44b7ab1e30e2245c093033d119e0848fce82d305a48bc8439814a460a050c7f5097210e46df84670d263b4c76680a11c85119e72f81911d9d10e63fa8f0318763b5a1eac05d077612040a4847108fe239c1d98be081e3226c07883148767017420984170fea35c4b5b8b6306e30c5444d436f8a0200aa146c5cf0b96031a142c285044a081caf1828c863b0d24b5b93b1063308fc015429189fe1842146c285044a5212142c05d082a105c309960900ba105420b86130e2a104c01f828505130ab45e3428580ba039c1a4828508fa11bc91684810fea1fc453d807b0f3e2f82142c05d082a105c103861284cb0da41208740840f0eec077814882bf0da40a440e781ce03ac07784a881cf0eec02e80e7040e0d2420b841306de0524112821908de48b40af8ea90fee301a103c0e706de017420b8413290a089423e821908de609c0af96b70fee301c5fc40e78776039c10389c50295081eb0480e781ce017420982070e2a08ec01f8274840f017420b8413040e1bf439742559f5a444405290fa841b462480b817722d9081e02e841307260eec1cd8349082e1cc4073961500f252640a4407980f212a20b4c0a102d1072e05180a520b5067e83281091fd205a605191c082bf4b54977863a81cf0eec073807701d6052a073c3bb01ce1c54077819e81cf37f4073410981423e52073c05d082e104c398833107760af41b4814a80bb0eec3d3805d01ce0e4c24582250432087c084815f02d20dc40cfc2ad029505a60fe8613050a0a2407580df075204f4b2c819f194a00ac04482071009057e0738109077601741c9848b043e057c97f846704ca024c0b4419f94b652020b4c39314ba122a084c3bb00ba039c1c9848b043e08643d3810902d2057c97f80eb039629749a8819e83970e4c2458219043e0ea409e8ca5041a4eb4959416982120eec02e80e70726122c10f8219044a1e9c0fe861302d21f6c96e8375075204f40e58ca5041b6154103ce1f1b8d072e1dd805d01ce0e4c245821f044a07f430982190f4e067e1d48ca5041905a61dd805d01ce0e4c245821f044a07f430981090f4e072c0b4819f1ada35ec2f38206833f04241dd805d01ce0e4c24688950916087c10c822503f61e9c2f6819f1ad62adc60c8c61041a0c741898cbf1aea343c4688291051a) (ReplayFast.packedGroup 6 0x1ab417a97b48b23144c2b6864b0c51052608781488b0b1bd48f344bb8c0a1804304938e896f1bf43c9933a895b49a4c0693f689271bbc3b484d12641122e2af858488e3012c25494ab00ed114606093a488931bf433a867b0a461e449c143c387864c2a21dc92f212d10e6228959886bf1f64404413186be4b3409844178082520495c437d875a24ac1be4415875a25cc4b7890106fb26541be812e877b1f6cb3843918fb60ef495e411b82362cfa1c6c53d01d90dc641193010e590dbe41f96ea869b51fc35194412a5e1824312434b8a924e9a19fd2692c1a4fda18ec1c72c090c1e2b684f309d213b4265864b060e278c31387370e7a31bca8b84ae860f132c2b684e909da26944dd8734850b145c7cd426f89123b7a0fac6f70a3626ca0a6ce81029a018674a806103ea0c1a106c88126f5053674080611c3a3a52084c56d1bb9018674a87bf0f5a39c400a870900c24a0c501814c80c30184726810903eb005438481f480c3018402080470211018613780150e1239c43df87ad063a09bc25580150e1203c43df87ad071e0e0c1c88e41050a018435d86a70efe13343498da900ea0832142c26f1c82005464687090f7e1eb434986a700c909be5018e3084cb365cae28d9a841b3c2c5f040f19d2a0a1410680150e1239c407887bf0f5a387413286a714060422132c26f1c820134132832d272109be941826e850b090c00a87091ce21efc3d68285063b4a0c0a6d27f0d4e0532142c109041b03c4142820c860f0cfc74784cb1d350a160789811002a1c2473887bf0f5a1a9c142425dad8e242a078c0f104ba57041c783830f36025c15d42b9884208c212ec0f1060e0c7415c825d054e38a212ec0f1063a0ae412e879a86930d241a7924a863b03c418e42b981e20ae418ec3071db50ae607882b9060f0054384879a857303c43cd80f11dee03c43da87ad071e0e341c182f5060e30cc625872318921b047858c4e850b021c137d27f02990996026961884bb1c2400a834d06920a641508ed5007e4b9413840f181e20866ae08e95041b0d2c71841f58f7e4f6476040f181e21efc3d6838f071a0e0c01d980b0d7607d438494db0f22231404b801524aa4c2c246909705763b5476d8efb0e4611741508c6d18ce1b0463441f59dea03c43b381f51d2a141cc058e8f0a26602c7478497010e3a8493f9821029a39ac345820b8b7653d20face711d29067e349969c829b1eb43e0981c81e303c43ca8e17029a573c76d414d9c2e02ac74a40f19d2a03c4084ce17013e38c2078c0150e121e7c5018e17002a11ac73c40eba62a18a2050c1bb27ed01e6265853480ef1a7ca4e405d80ee0eec0a6807900ba104c20a83bb01420b7c04980eb2589028603b960900ba11f408480f10826105420b819f091602820cfc05d082e105420980f100ee5824084848b1f29042603b80f100ba105420b96090c2501de078965900f2017420a841707760d2403b847d08de120409e92c52ce604240cf807327621fd49da879f04f9067e309826f2ce6595a084c079077601dc09e92c504de59cc3f2805d0692042430e849d02bf0164040410986920eec02e8403082a01dc10c846f027a01e4962825d04de5964078847d0902104cb238109033e105c0af909303ea122c7f490fb041a082c33091c0841b05f489f959102da496c60391ce84172f0c5e6858717b907d684983bb258a472487c8fe7032e51048e5879f237e1e0c142419f8fee4ec40158a6f2b222a720afc07700ba104cb2380f1082a105c2458f9500ba105420980f1082e122c05290b4821359cc20a8417003e020424e8a5b14d22b3c867407780ba0eec0af807681fb45ec5eb917880ef0eec03c92c50e2a03c402e80772b9603f423f8413082a105c245819e81fb01742098415097501de1dd805d02be01da06fd0291f06028c819407780ee03c4b2c80790fca017420984150806105c1dd92c50e2a03ac06f831d057202641b8847101fa128c226807303ea124c3c98c952c5e04245c48b830c26122c21c8b808213184c0848ced041a082c8c591850cc2460a106c5eb096d0426309820d04ca0424366886e84cb31ec7ca8177224a1ff48c5420d99fa1b3462141f587261124236826525961e7427d876481fb0174201841300f20eec18e82b9082a4b1404c80df01d61c5403b80f12cb2105c3d887bd0f6e19fc34180fd03ea10ec224820d00e6016caf6863906de2dba106c05d082a105c07886132cb200ac52d8a692686486c539820c88770d2421d44718fca0ae41a486a70f6219fc341879f08da10eeb5b93b1052d0dc638b937c86df184c24586d704190c7602e83bb00f24b1406f84170826596407880770e2a03ac1b8843b00e60cdca7984130fca105c1b7831d0e5a1a9a18ec46d082a105c309841306921ec43db831d2e6e22349a18a7f151510ee23692c5069210ec1cd86ce887711c4b5b437189260e4c2228371087601cc02d92cb04f910ee1c9843a80ef01e4133807700f61c54251443bb08a00aa103c5d52f9103c60788225040e017420a84170cf619e4bac97eb087511c63fa827c88cf5d64b2f443b852205a21d9c6e302910ca685e8f9d014641b215cc4450652124a0b4c5c90a0503c615c81690dba03c42f687a700ba08941039659082630dc36f8cda857308941dd814d0776017423883492446))) (q (ReplayFast.packedGroup 6 0x102c38480150d461a6434f92090c1615842ac849d2a5e535499d8379186e14cc2978d2b104e42743259098904f36cc1fb83f11afe353c2428827186930de20597d1090a21fc61acf0b11d130ce4909510985f503453d4c2b8fce4b9a614c7e32725045e0e1954b0112173c08b4a4f907e293a1b9c5492c25045e05e8043296205aca6f81f7102e043408b944906e603ca06ed1e30c86479206bc0dd0006035a49fc4df26de1d5a162d4e1304a223a14ac3b904ce4b3a0cec155033a24fc162428f851e0a540154c27806a031c0484c23892e16d49e14a2f8b9228ba60ec059052d306e287840e930326044794c19899a144c14c8c6f0ada192c4da89b9133e27241b084af009e1b3403e811f0b5d30464fb89fb0ea2267c4e789bd28e24ebc2c68534981f12044794c0d87160e5c2464c09835e5ff2603c5b52d4d1f5640d87d5286d30161e7913a88132084221840907bd300eae98e84980346cc35691c697ff02ac7994bfd8fe21fcc4754bfb85ea421a5fcc0392cf12fae1a4944e91bf06fc46f47db8a0a1f6a2c2c50b0b0909be3ca826e97d30b6cb3343778cd60dda1a6c3a7262507d624b81f485c70b8c1a6467d80b619f25cbc50b26f1229e4538b9697cf06046084be5806a5c02544c10b1511017e290805e97c7192cbdb4a21ab7a2882034c00100d12f660ba963897af01ccb7a4bcd806a5ad205cc34701710fe628e83f8875f16d41d74bcb8a0e57fa5e2c0352dfd2f0e01a96c8977f141cba44bbd8a16480a5d7c2dd306d2e5e3b38e0e972714349294b8b831a523a5c1c66b1c351b9e3b986e69703142cbdc4b7d89ae5dea5bdc7f12ca915fe285857e96f3142c8f34b7780664e2a5bac4972d1529363b18a4c8807110c1db840309192dce0aa8f85018e409a247c3b70886100c2474b71888a5d125b7c1010261113e22792f8861711541854b65870e49c25b1c3cf02c1262e3f383788ecb1fd41cb839b0fe60c143b247e9801e091a2cac3cf046a262c18d8317048e59ec4a4426b8ba6613a12cc25904d600aa100c101040204ba1dac05b00ae4ea2099c103076a165409987e896032c048fc864923f528be02085d114f628bc2514b619b0e0c5c6894b4580c2289a59fc1952f452cee04585cf28f92c5e2dd81810eb92bbe33692ac95cf069456ac1e72b212b4e32d9754959f193c0b14ab9870e0dd45aa4a7d8a2a5c62508c789212522de53e8a11031e064c0c58fac914b0a4c965875a913f2ae44528cf1113e33b2452c8a5116e341a55cccff1a0622846754ab7867a4aca35dc7c709491a1635d86bd0d0a22242918760955f0c0c9794a978a162b4493785490d165abc2fb4a8ba682274c283865b106e5c1ca0049018a3649ea21cc3c50871179e48085e71fd129f68758a111f4206647e745a5962e166c2d28cda94bb529c014814094232844bff8a5d1fe128468758fc892ef137c35d4433820210cc4bb47cf874e032c3e783fb1421043e1e2810f302e052a539c517298529a612f962093072b24398493f927e260a3ecc7d907851d26b4c874888270edc209848c94c74cc49ef42938eb60a4c3b04a5d831a064c7d24a5b9d6e00aa52cc051025601ba402c04109451f7640287dc949f16ec0c396af0be928ce42c836905c2586a21cc287087128c61708730945b5b0c1164a23ab1a219250fca43250a4f5451649c58ac25b2a4a0c2e12f6122b6521855b27ad05f6426885f28821a8c2ae8e4b0f6502ee169935b2efa02ec410856510c9031e0be88ad018e3c7a457cdf11be622bc6c348df8ce259da44dcb3b04590c663ec9640818f226c480818902fa41040ca80c902e614244a0830f029a411c736847d209a010446f85c90cda29b41bb860d046208b4b79815920ae15640a181eb0cc21ff443080c7276248b4571831891bf03244e29053008241348288a232092287c8269049099641440b9877f18de26e44e48a3121ca415c46f897f0ffa03345ac4a31a0a2413482484cb0c96047cbdb4a238082137c02d93d92792566c09d84fb2a05287e3b3864b099615b463789b913925e7c82a879520ae237c3fe80cd0b5d27168268e6d25764d1450a90510f264124bcf9054932b5b3c3a14985889a15642af897100b6137c02084f709fe173425f940523621f0a4c0c74d11d925fe92b8a17095125ce2408ede928305f405290449203065c0be904e91cf1b1429a48dfa0ae1ff4c2448d38efa1a4c38644bf8fee1fd425f48d192da4bba456c09f11370324b85488d8ffa19342d7486f8f2655aa40fd20926b9205e1c4838503ed202629185212f1d20164028cc7112e3312402c8a3113a34123eecd09199222bc683446790c6119a206c04b0ac210323edc4d70caa4cb23e3d4f719cd1f162e4866b1c36182a3dfc4ab0d5a58bc70147b5876e0efc13b47b385c239123d8c7e106e90b061c9838505810dde2e483768f5b274c4d4955b0be9024e16e80928f4f04a42d84741816e5aca39ec5d502d51cee054905c8e6b0224acd46e38082483a36ed3690fba4e3a36bd52f28991b3e37a952688474ca482d40bb86d2012c00e80fb1c8a275c05f80bb27ae5de423683d9084518960a795f48c3b15242f5455b817e01240e283690ab603ea309ce092b1a5772261ccd126ce31ca02fc05f0d6a130a300c6550bd714149cf85348bcb1ab417a8a0c8b3b) (q (ReplayFast.packedGroup 6 0x192c2b68c6f136e26d44dc9341133e272438784af0d161b04aba95e295271bd43bf8041099a14242898e710a463414194897f0cc25bf43fe8cdf136e24bc9a082d30e1e33b4549868b0916578a682c5c90a4601042848e710f2a22043e2866b1a9e2e0ca0d882f160a578c08a8001114a140436e4cdf8a125bf441c8cde998b418c2668513006e142437a95ff1942192c3308a0120ce0ca448a8d4f2cb520363bf850920ca203482c82b30dea418c6608c6d14ae24bc4db80df26824e8c91a480d8bc2419236ec513092e12a4345870f13ee1d444cf8979137a12c42d985350ad2140c32085470db9178637a85e08b431cec1058cc9099a03bc68785090a2650b437e87931e42416401b880d267610ec2d087890652215ca2687c50d16419c11a8bf901be525c66290412f4a17040c1890b2a3a48ac00481668b433324077942d1a1e1cec10585130a12133482c87930dfa3c844069063006e010466e8857289a14bc3e2868b0a6a419c4db89b50ada30644a5899f0b4212c266ec32912fe19843fe8af71be2559c33c480da0c6416401b86fd099a14242899065101a1e241948be9087645fcbd1890b133e48ac4898951046a54740048f472082522c833856d109b12bc35f974a901b418c8328655006e1e4c37e850918da26dc486809122fe0b6c5f497ce866f1e4c42640ef9a1e1424664820b19ba41ac7378e731cea418cbcf906701de41a468290651822416415984cd0ee61ab4bda82f3066e22543358d4f101a244c4d38e3d2cb5203626687730d5a5ed417e86ef0a125e7c2898e710ea22034aae856b0ac251c406f89a1006a2434b2d4d4f8cd617240b9950f0c1a216c2b0976d01bd2036377875114164ac43878743101a5a44348868d27e5353635697b505fa1bbc4db89bd136a4d04505899f25621c3c3a19471101a5a4434897b2866f0ca43cc8bbf066e0b4c4974c118dde13343b985090a261a4c6088ca09a0b41ac83486ef099a1dcc2898c6d136e26f44da93411416267cba892a705e60004b07892f1942416415982d32f0503be6648d0f20d6142410590632f3e419c26687730d5a33740208e751ce203bc682832926ae1ff44de89b5137223f44cf89c9275e1ba4953868b0532013caf1807d0a9234ae08f8b7c9a3701041598c349a0b1e5c2ab8d050daf127436b40ef9992343c10580ef19b932ee3fe8cec81df1334835851320c61dcc8328c6d136a267c953804f137a282c4db85092f3e419c35686f728be1d142dd82f32082346c82c82b3293e0b5ca20924d0fce03bc1dd83330ace15040fe92391975346e832906b0a12144c266877318da26dca2f85bb208226d44cf92a70002256c486979f20ce2acc52b8091079a037c103917e8bc3142401b8bcb194227dc5008979122a1784b2d4d0f84163e1a684c2d32e7534163cb8cfdaafa29ea61ac2d728821a8c2ac952f0e5e212c61a4cf185a65c9266fc9b726824ac2426c2db109a55aa66ec20b0c7505f6170817d0e5d336e145875e9993082c6554ca58dea3294abd4cc5879a0f3c9de9040998331b49cd858499771754bb9873c996f0bd437b94529957072c7c34ca7814a420a652c95913ee32862839802992b5e64c074c918dda3382639c69318d31bd4634420b84161cec82f8f21092e144cad690690a0e49a450182d920b241743498c7320ca4eb4a728c9098e71bd4abb883f20821c4ca7689fb20520dfcc0743258b6a17aa105c73b1e42417c10594e520824eb481480b727ee071c2ec905b194241a43c385071cea05cc28984971ce20cfc19286f509ea4dac2e0906d18e6419c335906b17062674aae81d52b5627da105d05b194241a43c3850727ee144c24b9065192a58f40d7905920821a4c1054c95a0ca32842ec905b20d21e1c28985850ea226f42668c949943416c9fb81730a2600ec04b88c520b217643c684cd0bca41ac65093ad29ca40a42ca90409943025c82c905b05421e3401d8235118a17649fb9065194240a40e6803906b2522c123906712a226f4ab14ca1846a4fdc0b994ed20820c9471b85bb0caa31b42f589b70a9224d44a595f528521a2ca754c9598da418a648d02920ba0c9482c86f5046a1a4c16787538ea6603a647c57313ed323625786c10b5113c600984f12f56092a644c787107e2a5a640c5bb09de003c9fc4c7b90560f8a63cc5b50c8a17d263bc4ef2aed31ce266859c98db1414bf8459580720d642ca4c6786b231860bf859498bb247c4a594088e77018c31d8c5d0156417c028849720b6011c9348a0305b2416401982350e7641949d694e32052410419294608e7702ac82d8a0320b21bd493482d90e764fdc0b980470a0e144c26784972aee20fc82094ed20520d64630853318ce1a2c634d55f301d319e254854920c631962fc812b18c7275449080d698c330ec47ac65520c509160698925123a1d4447a82450e1d3176031863b0156416c62dd44520d107d637b85bb079e177c0fa4c518fea5c3a627c2d92a15312e44088a498931724aa64c458d461cc2621cabd0ac2070c5218ca7272d155611a86f50aaa55ea61ec19b247930ee41f85070e222634b0f4c398e265f9412745db8f56176a61bc1a70c2130d613a8273047a1f9c3e143a9817a012c015434783420ea21a2c345068e23d2413c7e707724af2145c28b259514be320879710ae) (ReplayFast.packedGroup 6 0x484e4f68acca407425c37e9203241f522c8bd5203a12e12ac0ee81a70b9e588ca3991710b02612c9018fe51fb23ea4803900320160d642b6878b1a61480e8439033217a397c0ca878b17dd07767c890ef21c2421c7498e9720ea42dc825903321660a8428c85c1016e0d64268856d18ba26841b084af0016015402986ab048e25244a7922b12464c8c96f80d301b607741e8812d0a9a154c13d51fb89ee555c39441659e0a3c7c7918f2702ca3c742848235006e0244918914aa3ef011c46251e5a0c2029c79551b18a1a16ec0c294faa3233c74055902ca31708d45fc4c5391462fca016c4972566609c679802d22f6319c792906f205a422c82280510066314a633c0ab18ce3c8c01c8f1ca2f741d48198039231500b6959982719e64ad424b9351005a462c6338f2520de40b4822917b1c3d319e0558cf71e46319c78e518ba0ea421c8258c672065452e1e7914b22bd1fa63f480daa313108c9d09185815a03ba7a7c0a51e9d372601c8235079e23dc05b8dc8a30300f4ba7517faeb642228bdc0510b8223da8bcc56d0ffa0d6469950ef806e00d4877517785e65b527dec1871f7945ce2b68b9ca2e30de43f3885d0c214386063818321c145b62a49848a293412c72f92d6a25742cc85b94c12095397e85987fd21792b36020813d03723ce42b08a430af6397a370c6e1159944a60c29352a24b0f3c8af5121817a0684a354a0983d62822580c64f1601082e135820a95d32ba406d50eb88d21a6402586fd0a4656ec45288872a92138425148078f260b6c55681a51c6250bc15782b70606535c40346338a1a19643198ebf21d51f563ea8be0a20f247c4a58dc08bb756342ed8868a1db418485a90b30cb2421c84b845b217a124433d982b29f943ae85b948b2095437604594d70a0541b605f94d4a0bf417c7b282a11ebd417e15382a5231d410637e82e1245d3f4e0458fd2a02f11947984fd3817a0c3c0a6804d05a60da47d296c50d3a5622518c6a31461371e78f81851b8d10e6116843904613f46337820c87b321843e1839f07b210aa7e4c2b324313f1e2b0801c9f8b060c8274db786d206dc6db4fbfa76e03ea7d8c19b21050076169801c9f5b0bccace90529f4b56ccaa492fc82fb51042b2855d28de1a8c0be4fa18336426c0c28bfc9f3f42fc0cd90988f6706dc3d98369027a5a4a70ec13d1c391ffe09e942a89371b9424d87fe9463218c5184f7f8b9e013416981b32e5e4aa40b6869d005203141ed94a49ee3172404594951da2548200ec9d7038a0da400e4f4f8f1e3e72789c2e12e9924ce37e87910eb51fbe44389328fd71fac3f7956c8df716fc37d47a185c21e82781cfb10aa25ef26aac7911aa93c069ea804d095259b4a964e738f2239ca77fc66115c13bee3fe8ddc9deb609495d866d1c1e52e45c18f8d1f0a4a6c7ce83cf1dd319845584ee388ca54547c24ee19f0a522c7cb4edb8a0a1914b864ed7836e03da76ac5bb2d493b4e0d283db02d93b3e0bf8f849d9b1564a204ecb8cc23e72764c66120393b1e00d95e69d871bfcb364e9b88623752747c8570ce212244778883008239cc4654e799f2e3e546248f9c8f4f15443d347ff8ffe1fec13d4e758b721bea739c8571aaa19c434f8699093a57e2738c7730f1a3fb20b8d74302e139beb71902a9c1f4aec0d38e0e97fb42748178465208d119e431879708fe2fa42338bfd2a5d39b642b867121da102ca98872c9cd71564a6a887d11d223bc2438f0a9ccf55fca944e5f8d3e1a64a6447a18f221e82726c8d10c213916b30900c9c8702dc0bf80da9c83141c28290189c7f48b49604e3d8a764ec271dc19521392bbe0dc8beb15dd38b633787971c5938c616d95a49c5b11d4b6d4e2b823e388a714c56115e1389e2e788de9c470d640ca80d69c3f4234c1290909c3b31244ce81b91e7207a49d44e1b85ce1caa70bc6511efd355e3f3856693e30f34aca4697a80660a21b9c68b06e50d5e31386a91aad0a764f8897d06ae1a5c14e82489c1f3c2433681e72b220454a4d86389b4f3d8c7a980b7301e369c7a3488991121d82703c199107e16d454b49898f2e34ea147c28f12ed0a061e786f502ea26dc4da895b270259ec16781d903ae0a04002926d06a62622702c6f5194137f60ea97269bdf3b44ac14de9a3a2025c8c8420d84d608326e4c8fb09e658a26e2c65d01dd370601c819906b21fa41ac94089b7f06ecbfe4da98fca57d247bc17f016e08d41e788f7126e4b7a6cdcf512b5a45ca621c9b712960922049c1c30086024c7118c42937f177c4df4d7f808602242548cc50a921c0ca5b85f08fa304f4b5487d09afb01645a04c4b8a46312a6bdc1872da935ce32a8645218135c65758f309acf20fcb838b7884d7148c13541f5830e07d26b2c7952449357637695149ab308cc01541f1873a0e5c0f8863e9aaf21c42024c438112310a6aac6fd2899354e01c97ca8aab1bd42524345868a1552252c83f008e2b4425285490d164e145c04d51835e4fda6a7c83f18d1343e41f93589a0b1fb43f784ae9993148cade934e998b57d4c2392fa8df71bec4d44a938a465634105480d8a921f1c25445a186b215442d0473b86b2035a2d0c12901ad082e29195bb2492140a077d05f04161cec24b85131992343c28480ef099a16847908e7520d21dfc4069063198a416437a8a9320ce)))) (q (q (ReplayFast.packedGroup 6 0x3a3cb1183d09747192c28281990b6a1544acf85eb13b225442a74b6d8a2656b4815902f1f06142401b8235099a40d45b68311204e5e8c1e78913121624344b0922b133e26dc167816109e607540b3800906c212c4a8e90390ad231b49d5903696db40d4ad68f831cd201043c984ab0dfa491c81c856d174240dc0d385cf1d1e588c4bf8b6d207d2e8626680370a12144c0cd97a31226242c488890d12a2267c92789b7247a558a5a7d09d2132428c2b68b4e8a9f08d41ac80391929152e2a7854b13212db62c08b4f8f123bea533d3ef162d25ce94d8ee891331e243fe8d3e906b1be4255812d2b5a1e4c37e90971f2241d4819819506b220d49238831216e370485a4835a12e0d64ad68f9120960f3c41a90b50a1a16ec8af4835a12e412c1e78e9900820c3c0a687931d1e42f44bf8e5f1a7e34841f092a51a8e22646a248318082069c2e78ba528e625fc5d386df0da21b145b68ba105162e8a37cc3790fce1a7caf1457186b22cfc5fc8c33121d0c460638d8d205d04b60fd8497025a6084a418087304e311c0b9812f0a2615c48378e831cfe40b4822908b2106133401c8359016e14146e483cf046a3d1c029893b127225444b0898f1376091c16483fd243e0c422b8c513290605cc6239827010e6084266878d0ae240bc84d90470b764dd42f58655213115c63c6948302e600ec04398210ae2187437c90430542441c4db8c6d20991be63c680b70b2a3d1c49c89bb18da41da30ed0790b2a413a2b8c78d0e120054a418173188e021cc1080891cd240ac8139037054216ec10790390f8e40d4afa86550c39083e2dd86452ac617ac4db8549126a252caf18f470d16000ca8c41dd80720d64913978901b504be8bd9096825b018c0fd849709561ccc60195c103ba144c020820f025a03249098f95099a14147c48f8b1c5e38cc7c982a10f1a195440689b7137a26d44dc89d3129623f44f2899f13622724418861508ca3e142dd95150df220d44b98f9d0ffa1bac34584a90a9216a42b8856b025d20d62dd85051f1a0b9c0c387ad049a1e447ce48319f26141409e8f970b6a16440ea88311f1a06dcc0c8229090219ca418cf9306c20004005813d0082483c123818706a25d4c7c2412f8bde16c441a88311322241451d8929025e0dec1d6896d90f62302126c505107658cc90f412d841e077428986fd1f123e2c7c184cd05421e3401c812d0a0a20344db89b51372274c4a5899f13923e4c32a8551162e3e149238f970ada0d84acf84af2c6a16a400580cb0d820932406cc6d1f2504b61078f891f160a840ee84cd1f060104ae08c0309563e547c9812d10c606fc95d896d1f2e25fc7ce856d0ffa0f546438bd31b4601ec5a780cd019636f44138d3287ab10c42bd85cb0c2104b67c48f8300720a847c68359025a522c6308f84825b3e0c7c48f8d06b212ac7cb856d025a069c2e7962322e251cc1e8c58112fe0f547ce412d8ada3e0c1ac8039099a38cc717851316963e140bf85c118ba26844ef8361095e1644005805500a61aac1238949129e48ac49192df01b6034c1e8854d0aa604b4a2d43d58ffa34ca107c04103ba144cae08c0309560294284906f099a00dc107902d2426422c84486552492420c0db83d5208a16ec0c28bdd101a25ce3c8885912e5203632a909330561e243fe8a67101a17aa5eec1b7211a15b45ee848130320754a6e809097bb424cc1586730ffa2f72924c655006e1334284851309561bf40cd97a31226242c488890d12a2267c92789b7243e14d48498767247a423429184651102411445294431d7d48f62b6920f0d931b24257420f83ba0294107908b032e48f4a4590450b7642243ae89db122a2bb291ec1dd014a083c912d08b22fe4232107c1dd014a133428480412b82300c844820f257642344b690930f1229f43fe8c19137a26e447e89c90dd66124543c68b2f2925b66aa896d11bd083e052906f0e66420c911908d1c3e522ca5c820f25360b9c54352238a122cfc48689b71216267c266851306c215b4637800b095e1afc5fc521f8cb61e2429a4bc194fa424a0eecf9100820774ae08c031782421c83a90b521660a8401b850d243a425c1ea904b030a16ec048891312222544927921709521524481521da166134428680370082066cbd18913121624444a8899f249e483c85b921709521524481921b88ca16ec82549038dfa17c42fb8657105e240c85e52178d165462907c361281e002c2a4979b04952f060ee86fd21de42d48198bc12096491c85b8dc1aeb642ca5e0d075210e0a840208aed1226254448789211b82425c488924f032e14342dd80b714260754859855101aa17c408f86410cae08bc24090bc87ab06dc09e803d011602f446c853b07aa4fea0eecf9117821e4402084ab1806570490981dd257606fc4bf920f0b9e588c5408581210e41d485b90332166397c150856d09a2321c6d18bd32bb6209c5a780cb1a65483e020897f095642dc859970b1cbe15b45c48bd30e4645e621895e283bb425c907909712fe12ac0ee81a70b9e588c8b88581242e3f647d4900b200645e480352198ada34ca90bd0b7206642cc72f856d240706545e94bc1ab82300c25586fd0082484c9018863037e1ca434f86992412237c308860f3096156424e94d517820f6caa296cd0436504a5e0cf9121665c2c72f84d11781) (q (ReplayFast.packedGroup 6 0x83c3c9830f029a43aca22804b0956138455e84a30a920f4404f85091e463c9c7978f2d1e62066c21ad7a324a2503a1e8c4ab099a11a43458e5d1e0a01447c98f9706af0d8491d9734841f51143c9812d0dfa083c16d847d1c622fa455b942f0602569c5648357095613845a18e5f19a50d5e25584e1099a0d5c04f8f2d2e723cda1abc3571f063e4c7ce812b0f122cf21abcf111e361ff43c48db0841f511409684ab07a22d0c84b835721de3cac83a903321660a9410743579cba3c3c7d4900309aa0d5a1e8c12d0dfa0f4404f8f231e3a3c9c79681652446491c79843d1825a133472e8f051f1a3e0c7c98357854a00cc107c359046a10d452c412d87a204f401e812d061e05343c986fd06ae083c38e84d121651c76096820f0e3a425c1e88295061e05343c98e9920ea42cc85a921d006e14340cd829901222d04485804f23d2267c19d836105e642dcb6a87ef88ca412a38ec12d041e1aa6ad68f908aef066c0c2904688970f74452420f87a204f401e812d061e05343c986fd041e0d5e99d82db1c622fa419b975f155a5094a178673055f0adc08e420f87a2144c09e803d025a0c3c0a687930dfa0a541078509055e3e7c74e9077217e133401b97a3046a2444486924f136e487c8638489089643046b985b518f2558c2f8882f2a3a15244378729009e15dc9e294f0855f083c284812d07a20a54289803d061e05343c984ab0dfa132c1ab85232b76112c15784631682007c13587c725b21ca2225c523027a00f43c984ab0dfa12243378edf110208c4417957f114a24cc0b98b4109521aa400f804f0a92339c25985b3134224344e980910bee00dc83c43578996083c284812d07a20a54289813d007a0d5c864909d20f6195411a819b006e5e8c485890d245626dc29a951d009e00249e28f47224241421abc4cb041e142409683d1052a144c09e803d061e05343c986fd0c96112c38e8357305619cc3f793b316824fec8f48a79045d1fbe2b6813d0f2612ac15b8ea71baa367c6eb8801093a1b446e9471d9d1a39f45d08ea486af12242b68295027a00f43c9835708c64ecc5a093fb009e29e41b08227134205cc48689350122000c01b907120863d1c83c4357891204f401e87930dfa20d414a803d09561e4c37e82b71d4e1c74254942f0e5215249478321105e4a941ab909b209e0f3c51b8d6086af16d42f789d1133e26c41ab84ae8e3b0adc244813d007a20c418197370e3a232a225c4cb027a00f404581a1149602f4ba9912108c60e2c04287ef093a16cc8fd8502841f04b41e882950a260c3c0a695ad0f26018c0fd84970dfa1ccc2668f8d1f263e240578f95046a246448b85050caa24b451a820f0c2a11947c283cf0b76061c1268f9d091219bc9798aaf110227ac1798d6f27f2204c43a420fab5a3e4c14a8f950caa3e347c48e350a2604f401e80c90f26018c2558f970ada16d43f78f85079e061c1268f9d041e0d4423193b31682112c9fd93e700ae0e8453c82f30b02305c4c382011665083e244813d007a1e4c37e820f106b4ecc9fd808529f229e41e5849d27da235c394420f8912061c1e7813d007a1e4c37e8299056e083c7538835106212a4394928f254a28de6b186d11abd20c61458830906b0c0c190929b197120c634c879306721014393887d2a9215da3f7c13d007a06848908beb044e4f140ea804f0b22509c1b04295827a290c2b081b91d660a5407b4463856e0a54a3484a8855f60ac3c986fd0a4656ec09e803d055e4ecc5a093fb23d20f2a157c7930dfa148cadd803d055e0adc231830306425cdc465942f0e3b12746d744638a461bf43af87ef2596118a2bbcdaf29f24a84513888311d50f46096830f029a12acad687930dfa01041e8933b05b638c45f48337155a5094a17886f06060c0415b828b105e611408e83dd0eb613ec10585771ca63bbc75e8ef31dfa16d43238b928aef04b4187814d0f260f44718833705b650bc55682b709560c04c2286fd05160c0c5f48041284a04741ee875b09f6082c437882f078e4cecad6871d1d4a38d475485b50c8a2e4a105c303008220c208ec69906020c0c3c986fd0a46082cadd8025003e5cdca6a922d03d215dc08e4831ae6e53549d880c300551c763c9903f0f1228dc81a43d1825a0c3c0a6883516da1be43c983d10a1220c438e90711cfa410c83b80b7079e299c8af90790b823a3c83d9081304a19b43c48efe8e3b14242898793184e2444486924f136e1c7474690472132133458b909b1d1e428c550c78926911c76284879306b21c745508b7f2446309c4898961169e4132550d8250cda2a842998aa496ff309c489896120a22d3e11a914a8e3b0d6418880412b5a1e4c37e81d117ba29545bf852319ce56ec38e85d10952524c3944831806a14243c986fd248e20c48388e7d20f641dc26681952eb6024483c890d1d1e26dc53e908090631bf492380410f2612ac4188e8d213a4264bad909b034e173c747962312fe16045a74831895606541ac883117b930ce2c0917297bb142459f890d136e244c4a884cd17ba42fc860854f2ac52f762668509167e244c4a88513244643242a78a5687a31be402095ad0f2638d47c48f8d1f260d641e88b4b1f0a299c7ca8e8f12fe22647ce43d186b256b47c984cd1c6a144c020879309561bf49238f970ada2e8c7ca81a70b9e) (ReplayFast.packedGroup 6 0x5e6cc07416382e200b4255873301de02b40b1932b2312387ca729483208a05cc0ed8e3682c700b4ad684cd02e21bf43c9933b087612ac07780a300823e4c331820910ae1f147cb816303ee525c7c241f782e256b401684ab01de028c7c986fd0f26010410488570f8a3e5c2b68709002a38d46aa869f0d3248243318f89267610ec37c80df06b204a40fb852d154a2cac28188091a61082666e8789065107de26685130956355442b868b0f8a603c7cb8949129e25442b6899f139626f425788e70b5d05c60b881f71d8a00b483090b50956462416d87930dfa2fa439583290cbe19ec92b8e5f19d907de0b8802d095603bc0518513092e1bf402088c523123e54266879305b62fa4282865d10de0ca44178789243e26dc4de89e503ee082446182038ffa3e4a0fbc9d30a0a1eb463c85bb1dc105c60fb9097005a12ac37e8171231202249fb8173040606a474c8e95216a41848258e3721da16ec0ed86590f2242dc3e398292bea1ca41798549105e5b544e885f2840712ac01681f702e246249fb8173212e1bf437c81cd248e41d484390b520c240cc85b835900720a8422d82350c92091c4a7935f07fa0f342558e370cea150c2b68d2e82e307dc85a87932b5a00b4255806104060f440fb9075006e08d484b937f0dfa14340488913122225444b0924f1d32418485986590c6620bc41d872906521a2c127951907e20a6416482f308924bcc19d83fb225642dc242856d02e10f460fb8f90840700b4ad6879303ee425c06f81d3116e1be4101907507a225444898aed21690f461ac854f1749080e35481f7805a12ac07780a3015a1c2400a85130dfa07dc8458f8b0bb24cac74284cd0a0a19740c9820329da411471b81db0b76423412685230f8e09ac8498d7f0f220906c14917713a1080e01684ab01de07dc05680a31f164fdc2ec908b099a41bc28986fd205a0734923908d174638da0fbd5ad005a12ac07780a307a23e4c21d8f950326197428284cd0f26144c37e81f71f0a076c2dd8f97049a148c19492f311020bcc45296d5272a27444cc41f7ab5a00b425580ef01460f447c9843b1f2a064c32e84cd1c6a1e4c38480150a261bf49238f970cea16d42b6824d06520fec0b88389102e12142c08c1f040636020b8c6fd248e02f4045879300824ec41d48a5b048208fc5108399060207dc0b84241873e0904c2291810f7a4e546f2928f0af6375a1fdc303110611d46fd43d1805a12ac07795ad0876028c7ca81930cba38d47c487930e12005437e80df03a61be41ac8a55173e3e4c33a867b0aa21f1c67395bf17361f7cc168a92826f01241b481b7026e36aa12cc30308e60ce2016c02d2fb6096401693b50d465104a16803f012e1bf460195c107f60b840be8f130f421cbca1282890ace20bc23483d1209642cc81990b5217a16ec32b8b9287f700b4a1680971806570412c93b5099251042a486a3007e12ac84b85e707f6412c8598183079e180485a92131ce625fc81990bd1cbe1c7485b982529724a6c8a4471d8b82612496f893d1399180628685bb1026240a2f3c02d285a025c60195c104b24ed426494410a921a8c01f84ab0dfa491c21883fb216642dc2b685e7216a265c0d38e73206625fc72f92028bcf15b428c850d03365d6c321940f206627444ea81a1133e27246468bce87f700b41e8c0971f2109661e8802d012e02947c98709002a144c9da84c90d465104a16803f0dfa300c3c6825905c205f478987a10e5e50941448f831f2a159c4068469136e3e144e98b1684b30f440168097014a1e347c98513276a1324a2085491f1a09647c283fb290e3e542dd81870c010fee016809707a2029412c8f851f1a50b46018709002a3e4c9da9441007e12ac7c18b4b02fe299c7ca8e731dea25fc7ce84311f2e19843fe856d1bae18145e9425987a200b404b80a50f1a3e4c28993b5099251042a486a3007e1bf404592471f2e0feca43813d017a5d4c7ca880d136e26d44e9899f1db60d84417804f04b21cba1fdc3d1005a025c0528f930dfa491c7cb864b0ada12aca208431285a3e343c68c030e12005428993b50992152401f8f830b2a3e540d38e7312fe3e7422e87fd17a637746728d850e4a30ac6f083fb1a6516562da81990bd50f4638480150a2600b49da84c928821524351942d007e025c37e8c0321120f44170904102fa3c4c3d0872f284a0a243b3902d2126159c33084690bce411484585bb0bd511a62a0808b034a491c56b88d917ae19cc204823087a300b4a1690830e120054a208549276a025c2558c03211216541e8904503060f3c2f8908b24261c748168469211917c628485bb0caa17c4409c9d113b648ac48a937302cd1c763848015304a39cc33694b912e6424a2cac513276a1324a2085490d4650b401f84ab0dfa491c21883d1211a15b43258469205a521c09e81a12ea6422cb2c819b0b6a2f4c2f586d1179d11a62848709002a13240ca80352eb60244845890d1ce626dc5e043d1a85a025c7c5420f8e5220bc76d412d82fe1652016c12d041e4acc9fb81a324fe1ccc0164357a59245f2107c30f029a1e4c09684ab288a083c234869906ae0b6c23e8e31036e0cdc55b8301057e569c1c583b92a9203da1abc12d0956083c3c9830f029a43aca2283d1095611a43458b431e56014494890b306ae42da1e8c12d0956))) (q (ReplayFast.packedGroup 6 0x142407c8b3b0a4211243848015023a1bf43c984b72b760b24798863b1e3e3c9c00c97a51e6e24344db8a7c8593148437e95bb02af60942e483210c5e00940ab869f0d320b24425965c8893112404f802d1f1d112608e92b301f22cec290809f0e12005408e86fd0f2612dcadd863b1f1a3e1415283cf00323e743c484490d3e1a64904947d15062ad4944929a88933e747c28f8d079e1ca4c258f93254a4baa00ccd550d3e1a642249209003251f2319d4d52e9918be1909825004a148437e95bb2a0a1d7c44386b10d3e0b22190d825004e009429086fd2b761ca442e884b0d120b262e487c30aea15642a340f9823a03e4791929101f3047407c862f1e5d03e608e92b30c5e0c8401b85090c6614843848015023a1f1c798863b1e5a0b2426b80f885931bf43c995bb006e0b2439590dd1e3e061404842c985b65bbc04840f98e12005437e8913122224344a88961249e26dc53e95631e6e2fa4793854f05923c7434586b501f11f1e01b850929163cb478f8655030a18ec3e38ebf298e276a3e3c82f10de09bc16d8f3710763c9a3d0c6551e591e460ea93988c5f027c190cf95023a4acc3d08633023a1e4431d85210dfa1e4cadd8709002a3e5c152948b1f263e1432a8be71f061fa4c158f9d0f121ff46f88af7193a18bc9e887c72a0a0c84aaa47918f42136c08e87910c75201e1a897528f23191430a86330f421e4c08e86fd100e3e743c487911f25201e28a8709002a1bf45f48f8d0fd23e0c5d18f928fd31bf45f48f8d0a421e4cadd80f905e61ad434590dd2e6a3e146bd89488fab16ec0c3824c859308d42829519049e0a649f382f305920fc41f78c788f43047478247918ffa612c3398df08d6b1bf45f485210f2656eca178729272a0c8442395490d621f5449940f98096148437e87932b761d7c3b093e70d6a1ac443e82bf2b4e0ee4aa480f920da12a238ec0a301dd1aee05480ee8d530c3c9594633823a00b42a1cf8f097f027c7944423a0061ff480543b3a742108a08ec543023a602c319411d8a86148402d811d005a1bf422684df055e4f249a68a41097e1e4c03083c502220ecc95197371111192632e8663217d18ce044803b0c66148426f84bf0d7518ce37e808927a256b402d844d09be14fc520805f08d11806bc292a111d5150e01690a5005a047407785430be302b484245e7805a05c22a1c11d005a4294ad6852d81de0cde0518f8e823b0474043852d30160cda296c11d290605cc01d8dbf188e021cc10802d0a5a465c84b914f23c644248f08359016e00e42a88ae88a5b047401d8dbf188e021cc10802d0a23425485390a92092096481844ed8ce633b2231c78d1421112e1a8842c887709bc7ce4383819616c218ac359032a1fa208ec11d0876137c02d8521089a4adc4c28a4100be12fc59d855928fa112c23492bb29720b9c23183051c420e0c0788e8105760c52234d2a30afa585cc1d446390961bf4173956b0e9a20b4466929b14525932225c061142910ee016843b055d11266aa87911ce619c442b869f1cd6128a21dc11d005a018485287930dfa4cec14a86f900823a447479073212a429c81890b112fe0d6444c433792e2113426f805b14821a6429084bf185221440a7411d805a0474157c1710413137c9e4934d00be48fa0b8d0a502c73e3c0529084823b00b408e8061214a137c29084bf142904760308793008200b437e81712b7628548548163055e119421d82db066e38c410481b7284a50bc08e80250a7510ee282843b09da544c8398f8f2092066c1e797a3046a2a6221dc5051f1e15dc8399095214e412401b84d70caa16ecace824d05e660a485842af805a01840b1813d0f261bf40b895bb142a42a428282af08762fa4339975e8877082c2828f8f0aee41cc84a90a7215641246b98037079e135c2da824d0be25674858854905e6578c66d93e6855f04f43c986fd2b762854020808b100e43748908a4b0342140c39484830a9208c42d9882f0c8217bc4ed891520e64254bb28f8e82c71e4c37e81712b762854854804102c6522c21d82db066e38c45569425055e50ba21dd0a915f610ec84a90a7206241241e785510be110ee7dd8fef1f4e3fdc12cc0b714cd058e3c986fd0416058c16d833717d20964225942e8417145485541718082144427d85230a4242a42828e9102e208240b1813d1f1e15dc8399095214e42ac8248d73006e0f3c26b85f10b6a5674126854905e642c4af193e70912118c41842098f260b6c19b8e31155a50bc18082b7308a082a0b8c5211d22148c28887930dfa201c0b880bd14960684526849d23f505c6403816382e23fbc7eb8ff709ae058a0b8d0a720625d6c85541639ff63e9c5d18ff6805b058c0168097095650b48c44163805a058c31d817104120f468f29086841300b40b194450c7505c625580ef015a02a4a228f2482c700b4255817102c608248c494e51d8a4eb4097420982c656b47c8802d20c212ac0b886fd0f264cec21d80410412158452194972256148cc128557114a25fc4ba9148841300b4ad6816302e242cc26890610dfa1e4c99d843b1f22063c83a8037046a037c37c83590252082427483d1301e153c123868b0db2578c6aa8a171a7d0f464a4894f12b2267c49182cf01a60f3c004904b06c2491c85b4209ae822fe4487868b1242578c2a48e2283ef) (q (ReplayFast.packedGroup 6 0x21a616b861b00321a8ca208673245e1f7c40e86ff10d211f497196e51c624984155830d072a0e5c52a95d095270064980882a94cf06940b647b190c60b5c35194410ab2290ca3294352ff2547c1c588090f62562252ad549029520ae53f867304c91d7e5f78c5317651a6e68983131915186e30d869b037a51fa34dc61b14aa0064351944114b215649ea87310e5251bc16b8823181a024c8498e63014a3bf230dc09700322a8cb438a6714aa2a945b295f70d7a1a6c52c86a328821ca4380861b0ce620ac601954914fe30ac3af8a931112118e2318a9886470c8c5f749f993f24c1a552c2d718892a8e04b8019188a0b5c52c86a30e52208c04988a695331dc43c591c694cf025c5334a93901a2fec9064a67a896299c6224a73969200ac974882c896f12dc94d808b0a05299e16b92b294b3285ca204a5585c23112527c1b7027a5c1241ad67f10692936282921e949302346e3428f80820a3a3d3c6590f4d28de3ba93e89453601c68d4a218a16343a50dc50b187928462858c7693d7142cabb48a5a4ae22924e6c615160126662858ed482fb50fc0be49878fee30a21d6c5cf186d08061d6820092eb1744a5449738f2a5b82105c51304151f4e2848e40858b25d416243a981160ea21a6c7d30699030e2e880c28d371a6c761495f8a1660ba49ec4d717c51efe39987be9267142c527459d8ede16722f2c7750bc924b63b68a728d0b0e4c34249038a0a2b4a478c5072df910ce1d68432882f016420b46e3893a1b8a191c7f90645239e04594fe916f0e6c45b48cdaeb6442245cc221010922de1cb830518a1030e06194ac9167150c85248b1804e09da457c7a90f6e21a21e4c03f25a24c24af483c900f91ad611e827684a70ad49d8825285bb3b1c0728d568033006404b82dc8bcf3f8c7d891b685bb0b7435a85e6913b0f0c44e48ab814a3b3c7c148a7901a42f2149cb7105252296968926704e50f2e58c924319a9020e290805b1012017c916808286c70ad41b1847b02860f2a444cdf1111237ca44ecac906790f1e96883c704e5194eb2c88ea81fb03f43299610913337d46f9889d1b0d0d5e23e83568d6b006404b86b484af148402d8809007e020c520825702365732409d0970c964272224c813089120ae84b9083214631043c7882b1be2222644b8df4910f286c91c816a876f0edc84b48838916352c69283f11b2521d654e802a90df2c2c5d88bb4906b526cb42929a906322bc4188df71172362a418c8b3116222ac6c4482ba12e420c620878f1be5205e1148c990461204e53f87608aef15dc7e2480da12602947ce48098fee4cf23f4cb1d196233fc67187cb02651f1e3c990968d6b0064a2586b48f27420c0528f8c8ec31d8469c8d6c8ec31d841fb83f11a911d8668e83ed1a451d7e6868d1507e2342a1d9c3b30e5732ac0e580ad1f151bf662686d91a2d1ad616e92b285270a4c18287608893112484b448bb02a35041f48d768893112484e431d863a425a224c8f32106428c3c78651115d0ede1db900503323ea21dbc19b032a444218ed25f1f7a401216ed42d00310b26440866f11e1099645e928d1be2228c6c3412fadf23e7208ec0e900f9024e6cb8265250e229c4558d98805b00b41c28443258a10b2016c42b08520edc96240198d6a00b42248019023a024c1e8927f025d024e016811d089200649fb81a307a100b6049811d005a3ca4016809300320b2408e82dd0156421216ed47b01de02a4794409380320b2418e80190e12005416482dd0dfa2a8c08e809319e64eb4633409380321bf4164811d0e12005416e872b0a421d9415e90830dfa2a8c384801505ba3d2404498251ed651f42e585cd0a42024c02394d51e7a12a46aa817f1ece12ec2458a170c962da2395c0190e12005416482dd015602a4941905a85bb0224a3e8521304a1bf43c982dd10de56ec70894330d62292225bc82b07bd0b2639584b705911cae00c926900320b7425b80ab20dd1ad68fb8018896f00648fb84b68d13424c3fe91c8896f12dc2248019023a1a2467984e924fe319c7b48f491ece096479e4689896e112400c811d0eaa13a679280ad1e4112de22484b709d118be849865b0cc24722274c019023a02ac0548cf3208a422c82d818724fe464425f80b71e8e13bc49d89371b9201a64a8892100d112fe8418359205912de2248019015602a43aa905a8893511400c43218a0a31e207cc4552ad1006607c8019023a4a447af40f9805a006485280191f220c8408e80f9096e4aca07cc11d2566006408e80f9054a3caa07cc3210a421bf43c995bb061e053407c8019212e2cec8258183006e42dc11a83cf0b8212fcbd184e9059e25744af837f1272112225fc913121625449158449aa324b7c3458a4320650c8608e92b300323e4400c8321023a3caa190c019054a42d428680370dfa0c8485b92472166412c0c285bb0122244c487891112a2248492792170e82240ca0390328643143401b87930dfa0c8482581850122244c4888951249e54643458729105e3afc32190b2864316d428685210dfa1e4cadd830f029a4374a17872905b620bc85990970c86066c2fa92512f45006608e80191cba006404f82c9823a3c8a00cc11d089200b400c8157897e3c3200cc449023a006478240f9896e1e4c37e815680330064224811d09ae3cb200cc11d2566) (ReplayFast.packedGroup 6 0x954020821d033a2264303860312fe5104af187270bfe089460681f3242633fc5c38817014a2c7465880cb22010676431867282db006444a8017260201ac0b6804724d24fdc462872709521824a118a1704ca124493f862482db0064328832308e621cc5708895002e4c040358709002a09541d9816d033a266c6f88265181a07cc69a821d056a484c425833506e21564a9794d51c350dc602093c12bc651642514335843e18245a98dc30b3e033c88e42b596ca266c6f8930125e222bc35c8deb0af6188c223848d077e1b34645421d92e21b8c226419d912a0ad20b6c89510be200c132841b19d50336066872724d1033602384a90c0619ca00bc32300d6194444a8019019a21cc23980170cf24a0c44c4017803211cc44a8679003211cc19a889503f60dc42ee801702da5a1c10e8223044a382c7068b5d17e630b408084a11a86100c6bc83f31022329c0ce4371803222642394335a3ee225433c8709002a226400b816d06e24aca0b6c709002a0f0c95940cd864601ac32888950032033419a84910cf205b219ac65100d60c8c066889500320cd4941867307910cd63848015112a006412a83c9113221a41e18223044a4f2444a8b65181a006415a852508260cd4a3a441385ce1cc21e1c8950032024c5608891103a0e4c1c28525056a0aec9a640cd819a47dc1d940cd8e12005444a8019304e033444c8a31037e21a412a837101262b04a1d8631103a109c11387152fd50dc60df982708f611bc11293c9008200646018525276201fc19a87292a5e12a219ad459093a0a4212ac255014a1de212acf6d1fd90336c138895003211cc0b680cd10e211ec23788890bda4c2c20987d908321a7c9ca8254819b22546f9847302da225c0668df0864701ac44a801908c501ae0358651112a00643c4832310e619e4239432380d600640aad445104503363ec83c30d3e4cba035c1550eee21cca2281fb066a19443848015112a006423983232602266c70583710bba1ec4303860317e6373c035821d044a07cc6168b5d1a8644b4066859f1256270c29b406b8c0e2fcc301885d1b2a340c3938a432bc60de40358d4286e30554439877700322254328867308e50c8e3848015112a0064191968706e2564c16b87b2864707ec7068899002e382c0498483043a088c1128c2d06462d7408084a11a86131c398872914860b5c27e9170898f1a8c96744a18ffa1f3a00bc8950032285c92b984b1016200c4bf95e309f212841c483870f56005c270857d2fe6131a239c8951bea5a1c9808830865700cc39641558f12511419a8651112a00640aa847326021c9c19588990c061692195c71f0e4e22546f3984b1be2099419586d9191511ce32883350f12055416b94450e12005444a8019079221a43d9848308e60894195835700823ad49fd47b3912a006456080930fe62244b4a881d07260e1419d87b3057d21a650b92570b4b578c1ab43c9912a05b4b438abb111105b644a886882ab1c2400a8895003216941e48ceb113221742fe860710062e1c2ff821d03e61024605816d197a22a40aa4899912a19ca0aac1552299222e3fe90c48f67285429243c98f620f222d2c8950e621a7c44e8cff0b4a1eca434c8991063564c41848258b8244921abd6f11f350cd6328889500320b6c3c48357104a21cc33c8334904b0d5c16d801924d2208e7cd80a320d51b2e97a833c8bdb0f0c984869f0e610d5e23e82db067a00642f6889506e21b2c1ab45ff912a22843d94335912a17fc6fa845926025a54418898306692076411888b104a140a40bc7fd20251f460548f348f6b4c742e0915a8f670dc4681477981563c62396c3590b8223dc1e7817f25be24ec03489368d974bd4415461ba0e2301c84d45ff9bea5a1c6c345ed912a218c99d81bf05b611f48be882325a2024a2edc6cb19fd0d5e16d847d0e620dc4396869f01261c0498592d1070a0d5a2d2c8971a0109566f98d3517b6370c2f680d104a90ad604b82b4879716941e543c9a88248bc40e9422856b21a44538a99007e21a430d82b5027a0f24425886310ba06e479c8c030f861a8411e97f90fa2180c95687b5102d0f2654c82b5027a186c1e4886900324c0445185ff0f664bc42ed83670ce612342238395102e2b64aec8a7f0afa422486086230ef23d3c8ff46239bea30943118dd48bb71ecc09e83c9007e5d4c3398019260249ac44f98510bb625c4292471b8a4a1c6a2ffc6730032186c3938a9907924c0444f45db8bb6140a15ac61b056a218c54c83c910d20064980824313f2102460687c708c622ec9359441289654bc2ff8aa38a4a140a45dd2ff03f6180c303821d044a4ff445d8aa3182a2dcc68f4aa387de35d46ad8b3501a2167c81a48bb961a2fbc5e4859f11752a4e0528f9293f3186c15a8a990792006498082650c065102454cb8719620fbc65e42b58c362a641e4886900320c2498086a311520ad453f8673105627e4978848d072a111c2be84631bea344c6128dd50c46434c17a908c93f30b8444f48bd833206547ca48bb961a2d9c5e48b6f174922a61e4803f00324c0441592ff04ee12545f048a38c362a6454983c991464bd41e448a3807e1c9c564930925a227e2450ccff1146330a132c8bd04ca228445d88a91c15228613288bd1b2a22846c84a99a56621a630d87b110d1295671a809f1c31)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x478c06e914f0d2624ca087c693021d04ce84b868b253e043c098856d23c60374499914e8263425c6ef883f234244441508359190a29a4698410fa3f2467c88796ab12a6489a081c04115a260b461740cf886215ec07295f480e3104c15a8071021e03fc08180cf2bc604c48598ce30ada47ac3388ceb0b1a163c67f9651163904c6209810f019e04c48f58ee51dce04ca098c2b5082601c408780ff0206033c09890b28267089417641318ada376409a82ed0432089485e40cf856a104c038810f01fe040c03180cf02a604c47fa91e323c25d6c6718cf507ba1a4409e8b1d026633fcb2c928f04e5054e09891e119c633641ee8589027a2c72098d0b30ada338a067c171056a104c038810f01fe040c06790b30ada3764098807b2ca2321436c8ddc82630ad42098071021e03fc08180cf05da42cc2b68dd9026a04c47c841358fea1fc415d413187ce15b45a68dd915b6018c0fd848d019215740db8db706d20d2416e8d3104a60e9c130846f12de0df46c140cf819e04f41ee84a102bd033e0b8806303f642cc2b6827d169a36ecb2c859b1a62375433988e511ae033c6c183f71bbd040e24e86a50206127414686a50d3a1a2c09a81310ada054c6dd8c851906377418d85992db104c68f58ee51fea3b9c33892090a1e287caa9860b026244220a9c56d04fa2d346dd92570b36120a09ad2011dda3bac80186712412143c50f95530c16443c098c82f2c5a309a081c28d0d160efc38f824300c607ec6718cd9187e040c58e813d069a0f72081c3b10b12040c09a8131126232c4512965902a633fa1dfc71f0d160efc09e83dd02be123420243dd9fea100c8f143bf84da1c7c345806303f60efc92b8f0b090e0f741f380cf08320d362b68404819f2d346dd8d311b060d340678414880b146424b840487bb425c1ee90b30ada2d346dd8d311b06166c1fb8dd511ae377a1dfc71f077e105c20ccff523c64784bad8ed72211105e24b851904fa101632791f8877f425c1df83dd9fea478c8f080dd0b6a5aac8c38a1a877f09f4859428d80c601ec950826304ce1cb207fc04103f610c42bd85810f7a0e6402b8977095215ec3d5858107123c2c537828b01fe2bd454186cd15ed03fe2c080ff2f1e29bc21885690486046c9db825b0b4632c458e85a502610a2e1348263151d043e15a810f05160a321dcc67110b6303a15dcddd0d82376a146c2eb19ea338c3498536851701042c0978f07120e6402b8aaa821f01c415a849d01ca15ec087807b0515043e072857b021e03942bd82b505170bac61f8ce3054214da087c0632542043c06482eb19b22c7467f8ce30f9204ca13ec56d169a37742cf8dba821f4a8403196730e6103963d5983080e301c4072810f2c2609f4b2886da84fb384cb2c86da821f01c407280850d4a0104087415fa0061c9c2b68dba821f320c0af40e5808229ecac08263051633442ed8cf880e30ad403886792c2501c63bc87a90cfe01c40728c8304f9039604280718ef219fc341929d0d161c6c9c480410826039455e84a30a920aec09d8071247e043cad7839301660a342818525080a0f7446f83bf212e400c8cf910f032a077215dc04101ca128c2a48abd2b021de43de857b0d16104c15a84190a1e43bc15d83b911be0efc84b919f09f2443a1dcd20108e647aa15dc5fb0b2642ca072c7790082104c072813d305a128a072c0412b021de43de871b08262014c1687b101ca0ee420b82ba8f6303242bd80630fd20bc40db941301e5106620c8ff50ada400a3bcc041185d057e0af827c8e630bac396ccd9163a32c406787e88e4f40147d4855120050f5e0f283d714cd1c7e287850b20091c6e1758a8e8d9731f40678c568827104c1e8464f8b6a53d2209c7812742104c2f6c44d12e249a49a685ed0dc5104e9d082b520c24fdc0b980471c6e42942b8864f03b6412ca7194ed0cea104c8198dd502521544218978f168d19e621886318ae217fc6d046238d26571a2ffd0b309a242922f6c263041116962bd87ab0f7a169435345a7871216022d2d78f0b020e2408d8f0b04b633fc2cf8b1c8b4733646dd825b2ae1104e33a91f9230644443c08413139a04a4bc78b5282bf4b2c145815e8b2f16d42858643107e17ba2c5c18b2be515f695180f28ae342cc2b690a48a6f465c2b6919e89f306542b844c380b2015c23b44a1a1661236819975b216910668018041083210c425144838ce23752239c56d083336845a685a71bb9104e8c191e3139a5e42201c8cd23c10ad615a908c87e7135c6d242b5a1a242dc0558f31216e1e1c15a8323010e4fdc93f9821014205cc84e90c9207241442dd8c890992137c10590c11ae60cd21e2c4c324dd052e1e2814a8793135c66043c385d633421dfc67111be0bc46758cd1077e165c66c43bf8ce2237c1788cd119d6168c2c58b1d2546338a1b8c95304910cd62a885ea864702947cb42b5a16e02b4833425581b652f42fb422590b64f54026848111be2bc433885cd0b96482447993d7047a5964947827683e721b494c93d2833b0bb4680416d827a36da065c30f029a0b5c9ea80ca819b2254365826481971a8c766946c80d757ec9974017912a05b433c816d0032225400b9301064601ac065887315fa033410e88990c0617f438d95e2819b01ac00b816d112a033495940cb912a033400c8709002a) (q (ReplayFast.packedGroup 6 0x11ca7180ef02334214822908909962b3a07ec483056a0a341f9807101fa19d408c85378bda14c208cc0ef210a42242b6877f023114c627480a920b50fce146807107e6011c25a43f3856a01c41f9828c89bb4fdc93f9089034640b45f3904487e70fcc2da80a1210620fc9fb817309aa191428385f5249e26ec3bf956289ab13242988a96896b4d4484543f387e63d948df928327ee49fc8e08173034643dc285959f22762754490874087e7021c8e080a1304217b4841913b2366125c28c89ea82333754bc7811916a607fc612428d851a0eca19ac77f07e50a369598483056a01c4849828d1f16057c28a84b509be016c84588511ae642242da902d0efe135c0cb8334896b126425a44c3832e1d7225ad08b22fe40b224cc48130320754283851502e2422c84484970b6a1644a7789de84a7016c26f804108e60da4156825314821314a1c8a7a891706dc118448380e2421a227c4f711bd0a360389093056a421c395844f0ce2421c844864b0efe0a32239c97109be0104acd8c2f09f619fc95b44558082290ca4b8561035a02f47df4453806a5bea227c3b3210e3e2c84184172565112626b84cd2369105e84585b5107e19143bf8b93082e40b426484cd10a2016c0b844198ed2583a20bd08b1f16105641f819b04c1104e0df867110b6120411696f311de11540fc4405807e22dc1f4d5cd01050c86175844f08510a7633892ad09862d020f9c4cb2fc503762648c3a80e301c40f9840501ba0f7420940dd880a01c48c282b500e207cc20283e9053a0374562411b8f1a0cd206ec041015a4fdc934963d01de06d40d1909f0642037420a878d219616d49fb817324d214541df86a504c6046c8614415a3e644348aa825923dd104e0528f98880b0a742f683e88807016c07180e915090fa603881f317fd0c86325864524210a7659c81f380e20a7419083e903e6021c8c243c58c96191485f41f387d201c48c2829d07d20ad4038832103e62b121d8c693235107ce8c280470a0e1e1c28a93f724fe608416f817324d20ec4201868b0d4a09b413183c5136e14d42648ad1270e020445c8085029e0fd42b38f0b00b2015c34d821f03e60f8c3e0844908a60e7a201d82105be4fdc0b983b124fe141c3c3851524de57d426485490a6a26dc4e993410a22125c201940f2d46413a201d0bf057a42621fac7a50c310f169a085070f0e48da1d8c5070a2a192c32283c523b60ec48b243e9864217b414e43dda50646121e2c64b0c8a47b21dfd26f2bea152426485ea8763125cb29432180e20c841a543898d2641e2190c321158a0a721bec6931e450c860388321069702ac2744321853a4a0c14e82df056a01c428a8dad19e64fdc0d18a1119ed0af6b55834b1acd0a7614e872b00e10a7695980710f0e0ad405282bd06420a747c9864b1f1e15b418c81531ba90a7615a80710642029428387870c8a16d47c9837d092e132c2b68c6f0fd63e24717956d136e26d44a5899f13620d842c8800900aa014c89884412fc61bcc3788877147228ec51e854b09320a721bec07125660af40b84349a00219c47fc4321856a01c495982bd014a1e1c1908349101a3e5418c82bb05190d3626594cc869316d428387870a2a3e4c26b8c6f136e3e3c24b94ee8643192c7c942bd857a1e1c067431fa04a19c480d43199f3a19c47ca42bd89be02943c38f9309ae33449a6826312e10a9e2648abd09ae3d0a146c2ed19d50986ab1939d0641097e02d85410a7a19f4015407180e242e20afc671037e12041dc831915e101c63c0841304c24a0c209826102be0b7c03882b504be0a9c7b98f7b051a1bd42858c8e854f098412f8071214a0a9c26a84e10789097e0af841304c20b7c84b8071056a097c7bd828d13fa493c15e927f1e810af628581991ef10a3684b85851ef5097e0af841304c20b7c84b8071056a0a34903886b107e0a9c64f8d010582097c9398d411b260fd42458bf103464a6a146d27f051a40cc15382df212e0ec415e849d27ee49a4110826d04c61b2c58842bd85be425c026862503e635a49fb90b3107e08841a6428d871240cc352869d054e0b7c84b808907620d243dc831f0f760af4146431f893a1a9415382df212e0224243837d1e16563425a92692166098c63f428d86120a3418f4349854e0b7c84b804d03e60df49bd88f329365964950834887630f1426e8e0723f10e2616f804d2bea18940f982a7212e0e241be903287134dec479949b2cb24a3c1a4437d9ad24fdc859883f043e0d360958b5a8693315c62f83e918d50af645b87c30a424da443e958d052623ba15dd5c90902089633896f704490a36160889284c301c4959425394de15f407d415f8f0201c415e905f0826057c61f80a105d1057e038905f057a0bac61f40718f0201c20a9c4310af60394af1410f8b020e24753407180e2043c098c97109be016c226813114821b8a098c05b14de4a8c145983a821f1cd4067c71b2b3501c60208413056a01c49fb927f3042021c0dd9269212e084406780dd0262043cafa814f03e60f8c099856d1bbe358441f9354826747e45089158821f1a2c35282630236043a098d1e31422453a08dc4d10ada3684642849d0636360c111821f30862002087d1f923c2142c20240dd811210c42c095f504b6046a067d097019e04ccafa814f253204c429b810f0ada) (ReplayFast.packedGroup 6 0x1dbc2e48e931d2e4294859850f0cde0bdc8259285206600d405b845314e22c14489890b121e1a2c419883d14165a3449095e30b86152409142f78cde079c78481a7151a045411688c90c71048e06d80d52ea21a341a9812305ee0be2183c3070692130e0cb818507f31fbc8194349a1761dbc240866f07f20d2426143f9834a0c2485d8bfb17290c1e28790972176429418384970a362bb4a9f921b20650fce59c806b07e60fe43378cc90a463a5485a899d297207a402084df256e020c35895cd185d0fe61fc84811dbe216c85a43f98a1e2bac84b84c5216a412c4ce81d507f240cc2298913121625849159726898b425c57590e1063a0fe601e8e1c87e701ac59c83f309023b7c417850d0cde0fe4261caed2066122e09e848a87f3244c3a88781255d0fce84b883f0bba2bac18e850d0a4642cc82585bb05da20d437a83cf22be177c81989db027a44a458943499672242c28690a5209616ecb46430792261d447dc8b3882371a5cc1482150a020832035c06b0bda046a0f9c6f705ea3204b24411b860e01c40359483037605cc0438c47012e608400c8709135a046c84181f31bd2473c8e990fb227e1704bc541f3a10614140f9834907e646e48da918d08922e8a1f9c50503ea4504bcf913c8693473412c914483e743f487c91012f3e43d208dc071003226b4183806b290606ec0b98087188e025cc10811b03e60d241f991d7233604b48a843f3803226b430e85e523290d2688585e521e107ce8ef91af223e04b48b7411b988e021c04b948303761be40b99821023607cc1a483f32326451c8ea92452eae2c5a1f9d09d0a0a125c30d43498ef614141fc834907e613bc5538359225d0fe63bd850503ea0fe426584838d5a32da1fcc5e522650c7e322859483e714140f9909d220a5e7c88141f38ef614140f990df069213bc1f941f38a0a125c37b81f521ce07cc871411ba90606ec0b9809730420fe418f909d23b247742da86450996046a18fc31f0906132c12c85510f1a19542ca9174890746ac096916887f3311c81e43f38dee0bd4b5393f9233a44bc00783f8869316ec2da9152863f47c412c9156860f01c40359483037605cc0438c47012e608400c9097063e17b4183431fa38e470c8c7913b21ee30143da962a860f01c400c89ad00d6520c0dd9097010e311c04b982105ce0ad615a9109229e04b48cb42b5856a17948d042b5856a1dd435684d1196d0b9e88b9161025a469a15ad10f22b204d605b964880d701c400c821d00e21c2415a8015026a0064173806b21263fac7238fe72b7219c442b8e710c960fca035c709002a0c1c8108e5b0ce2215c0af8acd00d62a3484e8faf0a9254bc7e0817f289a02dc34586a303ba3f7a183c5dd203e1c2400a831f0ef60c1c8008e4f1fee0d2442b864b09ae0c4e03586d71b490c1e3bd85dd099a3e4c18386ad28ee269c50588fd0e861d1443883130dd21fe4406831910ae23a218fc5dd0e1200547309013204a0c7c7ff864b0ada215c3c683f39d3601aa1dcc5052f3d0b9e09a8f9700e204d400c82b51f360b9c0b8420f8a92127410742e79f265e7c2828f94856b04d40388019043a0ad2076c13d01d90ad68038019201214747f290030a7a3fd209ac0710e1204d400a82b5014a424c338885702be39b420582e6856b04d40388019014a0ee423489ad211a112415a91b721ea46d48de85b50fb64e7426142b58a120fccbcf91c9056a43e40cb89b7006a243404843f3a39a44048e9864b0ada15442da84c3032e27444ea85eb133e272425786c50b510ee609a80a5211a01c400c813d01da05c40388135014a006428490912f3e422210bc64b07e504d60388135042e424c7408edd0989085e0388135042e0ee49058ef11de6444c338885702be01ac54690970a9254bc063915d289a02dc34586a303ba468a1dcc0710032087409a807102e2120c28e83b90a7b51dc4d38537941628da262c67110ae057c73682e780d654bca2686a305cd120e10b8019241a3be477b91170ce2215c0af806b151a425c2a4952f018e4584a2680b70d161a8c0ee91a68773085c77692011dd6443c338885702be01ac54690970a9254bc0639159289a02dc34586a303ba467a10bca43027a521c2b094cb301206e434f921301ee0e2c3f88efd07724afa09ac071003204d48e391c3237e470428685b50c86085c87b8469032e1544a3191b2842f470c00c91c70a3a46fc09e80ed180246cc10b84970ada51dc4d089a51352278c31387370e7e376cb5f8d10826b42dc09a84a088d3010426f844d12e2016c34f983d0acd0806b1786b7305a12a209ad0b700e242cc07e90bd216a006409e80ed026a0802076c4df089a25c4c1d944b00b6157434c8db9098a03b41cc8468840304f400c8063042e1dd406490a50c8615b46ea904b030a2f441118d8306363a5c7498c850586080209ac13d2792085c3ba8a4b0aba15943b181a10c62127409a856d02e104d65e88dd9033604d484b946f300910ce2b680370122244c4858951133e0d84257800b2a35085e2189441021d08066ea8ddb169a2f4410b82230d5e30846c18433125208021f9c56d09960c1c24b85b52fc656c44d089df095e1ce431342b5a3924734322932c81fb006485d407181fa01c4847428d84b2420a07ec071056a0a341f9848301fa14dc9fb81c72106))) (q (ReplayFast.packedGroup 6 0xe9e44a897f0952039450e857b0ffa2d646e685891bb90e3e3fe86931bfd0dce2878785233e0dcc01b952286e70a848cf43418f0a1c7c80291a1006e0c9e150952281f301ac3c283c30082128c53d85ff04121b8a03fc06b0f0a142c03f80f909920c9a07cc07f019201ac41b85dd0f0a225407c90030e4e195c1a08db31b3a5a0c6d2434180d601fc1b980f91ca6394409d814300820d0402d934d15860e4c92043418682400a1b9c07f00d61e142858373064f0c9c10f8aed0aa2244c8cf87510d2650521b9c07f00d6132407c900327920d062688ff481f3142c3c2821f15da152448996130ea21a2ca0a407f81f201fc03587850bba0a0c81988370bba1e140208895036e046c19390752096397c0c282e724ce2fba193c785112a3f6421182a10d261bac931941485cf0a843119257193901fe03f80f9827a40ca03fc4c900d61e142ee8283106e010410c8c0300fe504c02c805720660b9c44a81b70236606429d927901f10c161b994148507225484b883905e20a0a15ec69305190ad641b883921350a363c188372d362932141c86b1a01087e0cb883715da2f0c48884f32e2d048e6c983171a3103e60db889514fe19cc6f98ceb045603e420f8a791056258c07b411b836e119405e95b314fe19cca2488651be504069f189f7255d01ae09182b5010e608493f80a100d6428c8679057207e0964863406b856a028493f9821010e048c035908b208a40b4146908880d701ac33782b527ee05cc05085ed24fe6084043803b0246185408d8019012e0c24100878d0df21444080846f042b14ac32a81f2820307ec6f58d1316c234d43f68283043e08541a08b53184a04041d3843d128907ce826909903ea431208dc2b5014217b49fb808700760224091806b0f1a08440f990cb215242fc265811b0b3a43320f9c78d0cde49a49fb8173014217b493f9821010e00ec0448505158a144408d8309057a435c82981f3213d0af6282820d0caa132c29a869b136e098c4e99341077e0af42dd9046841b41345089098823719bc664811b041a11141828487043e0c9c1c793fa88f7284489e446fa06e187484d43e18a0a07d215ac123101a01ac15a801902461c2400a821d07c219bc601908902e2132c84887730d5a11ec84887730082422c32a8deb04020b0c6be86bc87c301ac3378123056a1c2400a8019008208740528c0302e23e6c7c984cb0ef61ab41f0846f08f7155c42b952f19fa1274394446f9f2a080432a8dea87c33e4c142821d0cde11944f683f91f0a3e543c986550b76061c6f585eb2c5e501a19ac4d7214d0be60c385ea856b2ce417c8f8b00d60ad417c8c031d02424c02083350a3e4f2426f934d028604ec51786c715850cd603582f902460ad4844902d212619bc0b8851309960cd4848876d14ae422c2e482f7208a02dc063851309961db452b908b0dde00d428386ad184e2c14485890f121a20bc4cf8921136e182c25785350a9254e219acaeb018e41143bf830721162e0c9dd95e285f32ce415a812300d602944068f831f260be47c7851309960cd42ce8f9a866b02943c38aeb1f0a0c1c7ca8377297227fc3c943078caa15442dd81810bd50be628f84df256e1e1c17c83071f2a0ddc53d844d0fc619fca1c940b05da2ae2183c4df0cde3e4c32a833485f3016c28f880909be0be472a97a709ae2b2a15ac06b056a27b4845806b056a424c1fc8b39056a01ac2328123027a4f240b88513092e420c4f5904485cf11ec237839e856b0ad4091806b07f2203215ac06b08ca04f409189ed167202947ca879327921e1c7c282111421048e8438123060e025c01d8dbf212e311cc108019010e17b417384c305690c1e0918087216a42e4050909727ee05cc93f98210a1620fc81983072bea1a2c82585bb216615442fb89d90ea21e04b554307a12e20fc28581730a92412c2dd80b727de17da091d08702463e42114c8ef11e60f84b2c88828247048c03584c502e60c1c95d85c9212e51cc1144307898a01ac85e83070cde12041a4904b030a42d2262c12300d6131485e866d0032155c42b840b043a0064ae081712a5e42eca2687750bfe1ab424e957c898b42f42628123003201ac3378859090223cc29e804108d208040b890b5217642cc81985510eea1ab46c78dcb06364a3c64b453d80d60fe4262d0bd212e048c035866f098a14f428690b48a7b00640208469040203f42619033006a114c485890f133e248485a90b3214a15443ba86ad09a237ac25792a70b1e52d2262c06b0246006409e8465098a147c95b983b148a25c2262d097209603f485a84c30a1a07ca261c51b21490fe6240866f0915048e091908687e7505c2544353890219bc1a442f98cde137c17c805f027a48b45178a08863b1e4406a412382463e42183c31d08ca0eda17cc88100b619bc26f983b1482017cabf857908ed0a76240848a8247048c85e4229830606548b184652231048e59c83f300d6048c18390b521760ddc84b82f90dde1dbc74a805b0a3e2024114903314e21a2c4b842298cde04f40dc829d04522e1c99f82f0860f42cc18384c3212e1204287866f0692412c2dd848b206600d45768551016e284c48781d512424ffa1a4c1e7034a08b2183d0bb0ede583c01a93cb2065048e1838123212e0ddc85a4123a16a048c17cc183032a0fe2091d0bb0dde) (q (ReplayFast.packedGroup 6 0x1ba45768299168240b2091d08701fb03f403f806b0246025c44a8a590032118c0528f9b1f261ff418482f51a2d048e07e807f003201ac44a8463008204c4043897f271a02940968f931f121ab43fe8122826303f403f801900d6225423180a5025a145c098982124fe0284288811b0a0a07cc2658c6d026714dc4de4131814a05c47ca8f89062e3e4c356911505425eb2096cf9b304249fc05080ce81fb01fc00c806b112a118c07e8a590d46006485290bb1cbe1ab46ff8e0306122fec16186fc82470a8409140fd80fe03f4852907509861792091ce030586327208dd04f20f2426c0969036819f41fc850903d025a415203fc07f023601fc098806b00fe033c8e291d10cb646ec28991cb09962ce4c1080a122861f5484f411b8bda2ce207fc65b0cc24842067c13300d6046c3c7807f0082225409d80ff01124fdc0508283213e21ac06781231076432a08dc06b0f16046a09dcac501fd04ce03f8130823701fc08d8131810e2ce208dc07f00d6225490280ff27ee028484f886b107611746c993251be6195c8fe40ff967201fe020806b112a01fc07f808727ee60842f682df050605cc435811b210620e409887830c5e3824344844901f104c68e091bf236644ec32b877d092e26344f5411b80fe03fc043806b112a0b7c4358041050617b4c1093f701121e14108811b019e0ad4091c06b112a37cc33982230126048c31583430611046e3c29097107204cc3fe8e0881ff01fc0a980ff1d02046c226897109be016c9e4934d0dc60ab452087f7254652e4916411b80d6046c3c180ff02a6010444a807f12fe4f5409881bf027620bc53683d502e242243fe8ddd0ada423209dc06b0f06010444a897f02e24224289866109961ff44788df11c1226dc301934109521a2c38641318f062254841883902e24224289866109961ff44788df11c1226f4303886713ca2fbc41088c307d635d208dd08701ff054c03f806b01fe046c41788390262016c26f93c912e2113409d86e3014a290495194b914da10140df8e48826301ac08d8839105e03fc3c28153008222544bf87c7037e29b41ea80a502e20c8c7c9856d1df5046e07f815300fe046c02d84df27924d344b8844d04c61b8c52092a30cda333208dc0ff00d60c143308a9281ff01ac0a9807f01fe20bc41c9097037e29b43c28131105e20e484b81bf14da0f54020889512fe1e1472f8ddd0ae242da07fc06b0f0a054c020889500fe25fc9ea811b037e0d8c07f805b27924d344b8844d02760ab4133826305161a742ac86e3069e22dc1ec40ff9f22080c0a9811b00d601fc020889512fe067442781bf0f0a0bc433686030bfa086460184a32bae22b472f903301fe54840638bee84073e44320806b00fe054c020889512fe046c0ce81bf0f0a08646018a1f2166397c819864d19fe2fbc06390b708360d220cec7850579046e0a9804100d622544bf87850406425c0ce845d0f0a22544bf82f10c0612a4345870d13fa277408d88c285e3397c6f84203857a01aa0cec153008201ac44a807f12fe4f54320819d10ce206c176889e833b01ac3c2819c82a701ac0a98203106e422a101c06b112a010403f828304061e0c0a9831b0682016c26f885105e10d060b8806b02a6080c44a862f0f06141c8448079136e4d049588f8a863701ac70487fd2111080e035889500fe054c0208fe5238246fc41b877d0ffa080c1418e0917de21ac2108cfe840706140cb819b227643dc3ff909682a701ac0a98203106e02947ca420380d6225403f815300820a0c18d805b09be21441788202863701ac0a980cf06090c5e26b84cd1fed0c162838785014a05c47c9807927364aba101c7851c12029410142f1889a1f7c0a7886482a701ac0a988372169054e035889500fe054c178830513361e1408d8cff2c0e10846c883170636345c64e82ad00f6608a182c06b112a01fc0a982f12c961e14020811b19fe581c2108d91062e0c6c68b8c9d055a098c98784a730325a0c11642f18f0a010444a8283057b046c7044283a6724b4493392572bc9054e0358785112a21ac84b883908ba364c55d8e5f1c11046e44a8e5e80ff2b1403f40f98a0e30ec4c684f32c6614d2067c65b0cc242fa03fc06b01f201fc3c180ce80ff01fc837806b00fe03e408d81712112144c2658bca8237198484441098a26133415e40f980d603e43be80ce81f301ac3be807f023646fc8d9918f008201ac44a80f912fe1ff41c78cff093a0bc40df8a1d2386054c08440f980fe03e48d9411b80d61df403f918f1fca47048df806b106e010444a82830d261c344fe8a01249e2454c268aed227643dc09e811a81f301ac8df88952c96604a03fc06b00fe1e14067407f81f23e2418280f900fe01ac1a084c90a0e1e147c78f930a2619841b994910a690d063c2804109463e3c7c984cb0cc236943368431069a3e5a182c0f91f1203e403f806b0682137c7ca82091f260c147cd83a7936e1f6a1b9c78505421ff426b86930dd50d0607c834109923e5403f80f900d63e3c28982bc868303e47ca807f01f2141c03587850cb63e4c18289b702e201e62898078860b4d041828a8a85cf14547cb40f9814a01fe03587850082225403f80f909be0d044bf837320063f64211838f05ce33fc24e807b05e206fc1d34373808201ac44a897f0f0a0dcc3fe82eb19fd) (ReplayFast.packedGroup 6 0x1fa0eec08f095601ac03f8615027a0064240804101e21ffcba9810f06a2122c32090b303ba07540f485b5216907a62b685190c52277c85c907512960a84349824883bb02f446c81b70a76292cad9973f09ee13f43b29549276238fc11f83a8826758bc35e8a5b09520e64a0e40f78b36036a067c6450649023e07b808f01ee033c10e40ed92e21a6409e983b026603b2067c06b00fe03dc2f680cf210603c400c81e9279611cc08d820905da077459c42ed9f6e3fa47d182591fcd0826109934c83d3006407b84df0bda033c841804100d61d9c8e091c51fca1c7c41f819b03d243dc01a8453160a244c48884f30ea2493c38697f70bed07a69e580f783d2021c0b880cf01ee07a4843831b00d61e6c04390911f16033c35684cd00d601fc3388857138a40b454690830a1241146138913121625844cf9451229507a607b80cf00d61d9c3cd908703d24fdcc10926902e61c8c18d9089211619541df85bb208907a60679087063601ac3b381e902e242248168f8b099a295c84541e9819e420c07b9087063605c484890891f161424bcf908b211a1f6c23289b52466411207bc1e9010e0064067806b00fe03dc59c908700fe0064283908902e240b426690830ece0bb47c584532da642320f4c019019e420c035876703d24fdcc10927f02e6421c18d820923a246ec8e584cd22860c1c87f4209a10e422c18d8449078611ea0f4c0cf00d601fc00c90830ece2ce40f48aeb04120c6c3e982f9062e3f9c7f48fb718da20fc64986550b7658ca17cd08305f242242bb84cd0786422a17cd083236e179c8da844907850826067908683d3033c59c9087019e420c7c581dd882e4232067c0cf00b6137c04781dd019e023c0f485ed00d603c43b3801900fe4f2c3e38473023602941738f951f260f247cc41dd83ba0822156c4df00b65c541c6844c8427137c02d8a4114de022c134897080bf016c26f813d257214844048a4100be19bc99f8579141e11dc27f8971089a100c11541e9819e023c0f4821c84131e6c03541e98bda3e4485984df00b601ac078807f0412214408d848d216d023e26f8a7b089a1b8c22685590abe261402d804100d603c4290807f256e202433887470d621d34a7487c3004a009c424882d14e6023c47641dd88d225c409e80ed0d324ae4099c51f1b724ada08dc4df00b629042908579145e1b1c15640fd878a2b1a067c1e9019e021c9c6806b0ece07740f480cf010e144c0528212819f01ac0ee81e901fa1d9c06790a9066a429c81890af0a2e0c1c82480a530423e3a067c06b03ba1e6c0f480fd0ece144c17c9821012e49a40678723023649bc2828215099204cc29a42f9814a144c035876704270c5c2418f9a81fb07a403581dd0ece49fc0528f9502e20a1418b8f9b1f26141432a979f18da3e5c4da8465133e3e1420e94710b76013c07e858705f21e4a0f4c06b03ba1d9c85d90a509861ab42ff8cb683bb01ac03f8767003208441a6834f03ba021c07b8f93062e3e3c7c68f991c6a3e0c24b850705da3e5c63789b712960dcc7c483a51156594c7c241dd869e01ac3b38019042201fc07883cb304249fc0f481dd212a426484d9047043240ba0f4d0ad2186432c8298219207507769fb817330420f540ee90a9066a0f0a0eec50727ee05cc93f98210082125c26583c3209e40dc75280b703ba13d42d985c1219219bc5078a09283607540f482130ad24e0419189a12fbd07761e1850720f20e2401c82a106b20dcc0ee8c5d129e26dc49185350b36034a1eac20d217d0f2e0358767003208441a6834f062e3e543e98f931f1a3e646368655136e0f0c4e99341117a061c6b38f8314c23e121e1c83f0caa03e21a7c34d069e021c7c842ed8ce217244ce87c51706183410988d505da0f2a1d2d3d50ce203c404585cf2aa62a342ac884926d24f5c281874f1e010d3e00c90b9212e0d3403587670032084485a8f9130422844825434d814a0064046806b0ece084403f9097069a19c407b8b3902e240cc2878497032a114c4898751069e20bc54687c52096594c85b43738d26489a1a7c767255d03de338804101e204f44cb89ed148615840dc8f39250a214cb65954f01ee4f042e688dd0eca4f5c1168a79257d0d3684b8019011a01ac3b38341167242d4859819b069e40cc229855106990d3e0468171092e42d484b8019167220fc1a0806b0ece08440808a110b6a412c23290b6869b20fc48989110ea2493cc008b78868700d427c43418a1e5f4a191c03f2b9a01f218dc51321090c1628b909085e3006415a42bd8a2a5c4a15ac8570ce203c417092bb2c2a237caea943b0b9a172c97788ed0fe21a82156c05b0a42202401f83e885170d640ca80d284cf2a24763421989960c1a101c4e72f4106762658cc082a720fc07c413ba05e40ec4f590268263135c183412d975629bc1d2407f8f3e00643ce406b80fe006410e806a824716ec7c240fd8d5a01044de89b911fa27249d786e90d160a64254807d0a92047c2d8406b824601fc07e801900d6021cc1080a121064214848908b07c24112035c12d02e201fc020806b112a25fc091801908c603f47408c032122422433087fd1be21efc57b866d2bc614942fd9214825b05c4091807f003201ac44a846301fa424426686ad1f16422c88a89b7137a26d448688fd133e107402790890ffa)))) (q (q (ReplayFast.packedGroup 6 0x3e4a191d39b00f10c864598755014241245089094863f136466042f9813e1aec28282f9099e0bc4a2280fd9f26195407e42f9a15a51147c742f19f321d54050905303ea427a176c4ef06550ad628a864514ed0a860f385d5118e18fc14eced3018a4f5c16985d507ae1144463416d853a05b40a68357013e00647cc84db0efe3e4c15082e71f2e0bb417c8f8300323e6415a82f085db027c00c8f990efe136c63689b9139224244db85b50a0a00c40958551063e2df4a9b812f0f2a11aca779291001a5f1468442a1813e3e4c00c8f990efe136c15082ed1f06119417882f988d63972178cf8500323e6452a85dd05e254dc23e935b05a65df405d88210f2a5a3c19c42f1830e0f0a05dc1b701750bb632a84db013e14145f3812b0aa23e14575812f16fa271c4e589d3137617bc2758a4c85d720fc0cc80f885c3119482442b5998208fa157c2d32e090a86417883708750a760b6863a821f043c510423f9c6a3e347e98f8282db011c0b6944524d21d5493f962705aa4fdc0b9823f00d3427c829903b20fa16ec01880b71e8e13bc1ac893b126e01a447b423fa7ee05cc93482d5008e589c93f8755047d0a2650891d8847f086411f846b205508fe5f3823e84930924289846b04a72844838424988d641ca11fc46b20ed08660238505204e411c821883f06b231a434584a90a92413432a8c6484275104351956483bb5404a5e85e882db05b40ee4209a0aa006482941e9a15e006485641dd815241a400c906a82e306346318b8082db280c054846b20b1046e2dd86f72f862584277897a821f0f3caa340fd8822545c99640f18efe03e2075c76d2c1d02961b48a5d2e7e537c5aa930d073d023e221844725c1020e2ea931a80d706fc2e48a6d0cda148c9a7886080bf023c050806b00fe043c02f808306ee0774052801905e23e2c80f81711f3617947c440a5810601ac03f808f01421e6c10481e88107029402f810f00d601fc04780a10ece020c1a980eb08d201ac3b3808f0142043c02f80a5010601fc1a980eb01e21e6c08d847281d70c5c7c785131f2a03b47c94083814a017c087808f014201ac078876701d611a4239879b01063e541738f9309ae03b67c183071f0903ae04780a100be043c07580191f3605c47ca8f9307723e5a075c08f0142017c087806b0ece05c47ca849716723e5c37a84cd2fc50296035807f011e38a4035807f011e0fe404781b7027a0294c1d8253003203b2052c06b021e023c050807f00be0c5c240876702e20b9c7ca98191f263e5c07e81d50ada31b42da80ea80bf043c047806b00fe028402f879b014a084c95d81dd02d9084e035807f011e08641a9823f014a017c3cd810f01421d9c2348212843308fc035805f0f3611a4052808f00be086211fc06b00fe023c1fc806b00be1e6c076808f014a086608780a102db05c4284909121125e7c846405f80d601fc04780f104920824052821900b6137c520805f14de05b411f4219843201ac047807f04920824052810f01421d9c1448aeb04250a26035808f00fe092410480a5043208fe912902c843301ac047807f049208240528019047d084e18d902d02e2422484582192089082624080f1037e216c2278af111be0ddc27e85cd0ab219c454687650411020e26f805b148229bc02082130105092604780a1003211cc0b8808f014201ac03f801903d211cc052810f063609243b3902d2116133452b90888493023c050806b00fe00640f48473014a08fe087806b00fe023c0508b3907f2126484641e9890207a2052c0a5021f043c04780a11f2107764c288de821f01ac03f808f021e02840ee88df130a05c20eec06b03ba1e6c08790a501da11a20eec10f00d601fc04781dd11be261485241dd83ba043c047806b00fe0284078823f02e2017e02f811a847f42dc087808f03ba429426f805b148229bc0b684a08107236404141e9837e216c3388a8d138a07a20eec10f011e028415741158a361792087c08f01423e4484381dd011e01ac087879b022a4aec85b411580d601fc047810f0f3612ac02090bb0d5a04541708a3317f60c241008ca8822b42ec25584c30229043e0ee806b00fe023c0878377216d0776843851900d601fc04781dd0f3608fc15a8114847f01ac03f808f03ba1e6c11f8a33094108fe28c811483bb077430a808f00d601fc24080a101e2006408781bf10b6113c57888df0ce215842ac84fd0b9a1d940f48209a7ae3c04116898114f22bca0f4c32105d623b41c8842c83bb01ac03f808f01e2389c0ee81e90f36043c84341e98ffe389c0d2848110b2510435182e107ea0a24977842d07ae588cb6041dd8a32421c047806b00fe389c0878115a0ea179485d410f80320d04047806b00fe12040788767021e07740f48115216e19bc44090b3216a3a64b85904b206616ec5768551142624440ea924f141e18e42fb85d30ba2575c4178e8911d907a600c90b715d642e4b85907520661a4c9dc41dd8942043e047806b00fe043c1fc90b6822b0d4c85b410f811e06dc09e80c9003212ac035807f090222541f381fb03ba082432088cf11c2043c0b68369022a42d4859856d03d221bc5e98bd5173a1fec1d141e9830a412a087c6150f6a06dc09e80c909560f9c0fd810f216615b4c0c90b5209607540c281e910de2f4c5ea87cb07450826047806b053a) (q (ReplayFast.packedGroup 6 0x15440b8415381f614140a98f2924d20b6479a8f1f03ea3c9a0a9c0fb0a0a1d546a880ef1b8a1f44a2294ed1e663c9c78e876d0dde0bac26484a481f7141407d801902a6150c24b85130c76083c32d85330c8a04bc7828f1f1e663cc42dd826f105e4f8c4fb92b0841f18ec2898497003214141078f1f1e6616ec0c2828d2a6e11f437a93e31366242c4e885df184e596c75f83cd1e3a00dc417953d1e45083e78385bb00323c5c28984970a0a083c26686ce82a703ec78285430c76054c32d86451ae204ba146d3e51435054e00c8f330efe0a342668f270336054a07dc0fb06ae3ddc4598f1f0f4216ec24b85050ee6133437b952681f73c1431d80fb06ae0c7c48689b706550c86266932c863f11945768f1c854311f41a440fb9eee0d5c4598f31042e3cb203bc06900ed02ee37b83cf09de338203bc0770176011c79a8019140649a404a82d901f63ccc18f82a103520df47938f1f0efe24ca150c5051e460df47938d4f1e3903ee023809502e649a416c80190eaa49fc07d82a10a4e14a44c68f2685430c843bf84d707863d2c0988f3e81f700643aa80a124fe3d4c84f8f4504b23df205dc077029a03ec1a082a10c760d5c07d85051e0a3ccc1468f1f0b76061437a834d1e460b4c05d8795069e14542938f310cde33aa05dcf330c7611f452a85dd025e02ec5e18f1c869f2a445c393e3036e242c6138f1c851b18ec28286f5069e3c8c1a6828d032e145480b8f1c869f1bd431d81a514aa0b4c7e98f1d032e2f0c5c38795025d0a3631d80370d263294a9282f305324f9c0978f2d09ae0a3215fc365057d0a8607d953705420d063bf8f3285433c140cd8f331e5a135c1e1420f8efe3c5a07dc01906ad01de2828077008e51145019269012a0b640b980fb1e661bbc3b68f271e4220fc32e84a5099203e207dc0890a2e1ccc28285dd0eaa49fc107876d01f6147c150832118da13249378ad10fc660b42b3814f0ba250f207dc51701f619149a38505077e1a2c1a096e913fa1d4492789bd2fb90d0684f8da71e890c867be909914223d32150c5170a0a26dc4e982a11e7e3d2c58b8f6e854326dc9a089b52cca48cc7a9420fa13e3d4c08d8f6281f742747c08a111ea101de0a680fb1e0a18ec52a820f1e5a147c28b87730fb626dc9a080771e661bbc6508f2305423c7c2dd8131069e3c7203bc4d70caa147c16d80771e3e16ec0c281310bd63c742a481b714a211c203bc47d0116175446381a50036031403b420f9e0a05341908f1f1e6216d431d80fb0a2e1dcc1078f3306820d3e28281850dde0d3479182d308fa5df479683cd137e1f6a1a6c0372f823282107c77306423c7c798864501f6145c2ee820f06833c740988f2c864318ec07d81a51e62295428283211e661bbc1a08f2305a63f4c78e8197006a596c4858a53085d0d063778ca10ea226f4195c7db1e590c863b98f3114aa03ec28b832102fa4ed4a208f1d099215240cb80ce86430b6c31d81a51e62191439985dd041e3c740cb8341025e0d6cbe6420f85b6295431d8733041e3cb4097982b0ce632ea18fc65d1eb10ad65f496b10d3e51ba03bc2db0a0601dcbb1946f09521c643f3842c84930b6c42c87970ca610b2107c17d068103ee07d85171e0a1dcc78e8f2d09ae295a0b6c9d90ea2161207dc63b01f61db4a9b883f02da083cb078f1f2dd6001cb0e420f9e0e145c508416d88ca06840b6819b041e3cc20b6cf1102da0e9a107c645107e1db42ee83af14ca297c53588db0ce505b69a0836e81f703ec79995370a2e14142ee816d14923c7c79685bb0caa1dcc26b87db0bd626dc2a4890d28825e8c791416d8a2e14147888f070fb648cc4da40fb88ca0684799953714aa02f428280f50a9215942ae946f01f64ed4782819b1e623cb421a8f2281f7152428b84c901f6066c7988773019d03ee2a48f111e2a1f6c4db89d3041e05b476d40f580964e5407a84c701f505b641d87971e3501a6034816c84334c5415a40d987be20a425b406981b25f8406c82190eda01a428b80a920ba0c7c831421980d203f2091d09f20fa046c82940fd8152316a034c0470a2e1d54934944524fe0b5404a817300d21db410c820d09b22f9c1e1902e81b318ec06c80fd013e1db428b8f8d0b0a1d444de82491f2503f606c814d013e3e647c98f8d1c6a145c28286550fb626dc4da89d31296256c9198f8501fa3e2416b94410a92048c0cc8f83042611943cb8f971f3a20ec76d4123a882152428289030bf23e7441797d681fb00cc15282351566091c1e683f106b20fbc2fa8f830b66523206cc63b01fa145c0a681230dde1db404f84db1f261f6c4db89d32682247c32a847d0a0a2f2c7c482d3064203240188551025603b40d280d91f2e147c15040d9afc63b6c008882f08960362190cf8326b620bc388412388fa1ccc0a6809f09b63e6416d87731f261f6c4db89bd1372274c47e89c906563e2415283411f3a1ff4375868b02463e0c2a8832082473e747c986551c6a14142ee804b036e12a42a4855d0aca2df4a37811f0e5e08c4113882f0ce6079c09185ee86830b6c3cb95292e464a24982432b9c6a5104351817d0a925ac47c18f9d064304ac5be42f9a13a330450891668493136463640fd85f2027c35d8517064203f402387550142280c04a927f02e6092410c40fd899e141407e43259982) (ReplayFast.packedGroup 6 0x31bc4db9341073232842e685cb27ae3c8a112c9ed0372290c2b08e151e2e032c34f809f8d3203d49048a6f29110036112800d00d2027a07ecc7b0555027e04f80a9250603f2054c0192195027e04f846b2506280c05442abacfe4f42054c0a920b10a365bb94552f850a161bc855f1b5101b61ac8235016e0f3caca895d12420dfc03680d2844b00340348047044a0a149a880fc850b51148654225813e02a4023935120d6011c9a893ad189e1bbc501905920ba40a41ac8ca10d260a941b8409fa4d20b542359078801b027c006412f818e4ee2037c47d0f2a089200dd3d50b921484336934f037e287453685591da2213c430936927ae009c9ed4013915a213c9ad400d803601a40a6800d0c7600647cc85071f2a004c7c98f971f1e1dfcb5040138b92148c336934f1f261364270846b252201342518b831da204bc3fe86e0801b18ec0a680191f321dfc26d850714aa14847ca8f93051a0b9c7cb864b18de26dc4de89b51372256c47e890913920a141558f83006204ac37a846b25224f5400694ef264e16cc0ae8f8511be53a409785592a4215a4446400d85a611f426d8013001a01bc14c96e506661e54179874b025e229416887fd079a291c572863d2ba90aae26d856114862bc4345812f0ffa1bac14c82a51f8e4a42142c0191f32141c26d877f18de26dc49a93411f2a54dc14282ab0116173c0d385030dda1c4441788390632183a155cf831f0a17040bf83cf25bd0a16a9b80191f321dfc2838a43050a1a2cb88812e851b3e4c00c8f990efe295429085c90cda52e42359291009a4f54122812f12fe1ff43308ae31be258fc3a485750c690a16521868b0ce2271441786f50e1509169ea804d0b9219b4290934f0f2a09bc2448c4911022124b1285752afe4f5cb2c88b12c7d05ae91897c282973894ad340cb85b6218c0df8e4c80a3215c3cb86710625009602682b11869006e034801b004a052c065809f1f1e3e6c7cc849700a2547c31d8f8913da4aec7c18f8d1aa6383c7c240cb813e141c1428f8f1f36032c948841113424d0420780cd8d165f62065cf8f0c761db4267850702d626dc29a863b13da3e4c06586612a6e0ddc09740cb9f063e4c09580311f1e18ec3b686ef00a2133c24b8507177e0d6409782f71f0a2d2c146817f04890096034801b013e05340658f950c760a147cd82ab1f2613642e487090a3e27b43368f83006204ac0668f8d177e0e9c0978c710c161a7419888490e0e25d40128502819b06fc169847d11be183c1168f9d0f320c2c06643a78ab2152433689ed27aa01347c985c91c6a2efc09784890d8e0cc41d3860f21ca5bcc42496092ef21ad43e143a79f0619b42e48173034e3e145a583cf01aa249448e891f0ea2282c4b0922b138e0ea40b086370b590cc63368e350d164f5cb74887f109227dc9b18a8d14da48ac4ac81d51f0a05ccb9342ab88d63e220b5d34112b65bac0b5882f25163e32065cf951c6a3e6c7cc82ab019618ea155cf8900660a9431d823513da4aec7c18f8d06b24b0c0b5cab32f860f347c281e72d99032e336804d05ae51043518c35019654bca10833105560ac41168a190461006e15e8069029a006c38485070296027c31d8a5506ae3e5c377876d1f26136463789b7136a26e49a089c9074e11f40df816b1f0604ac1d6929105a60ee42a48b7d025e0c6442d90e52de658248be43b9837e3e4c3778f970e12557457883190f3222941ad93ce875b027c1d68f9282d71584578879902d50eb628384d90eda31bc4db93410dde32821d3c507013e3e5c15e814b06ae18ec7c984d90eda31bc4dc89c9137a282c4db93410c961bbc52a9537177e04bc18c8489074e287caae8f830a9204ac2d883a98ff21db437785072dd21c44360882f13290e9e65092908733158452195fd0c2105ae7ce8f930ffa1034c158f8515f24c9a0a5c09f1f29006e04f863b14aa0d5c7ca8f971f323e4c00d84d908fa06fc16d8863306a0d0421688d1025e596430887fd10e654bcbce8db4803754dc04f8f9706ae295431d8f9309b2192c1cc812f002e21cc3fe814b0eee006a0a5cecd27aa0b5ca2086a314b251bc39793010c0637e200dcf930ffa54dc31d9291054a006c2b0855f142e3e0c1bc812b06b234dc5968c5907521814a6c814a80370a947c987fd0036495c1d38db518ea4a24448401b948612a47c1801b02560d641d485cf034e55441d6816b22e24c0410d8b2e87533e0c1ac80331f0a2d2c0bf828d01a6002c4928951048d0e9e34587210d3e1a6424f86eb075a48244f789f30c22247c4a589dd02e606e445f88c116963e0c1fb94088733215c3cb8aa507310d9616d847f2e460d94b478424874b1dcc86b43a38ee61e2486d4399891219c447788f328764b743b0438d8ee63e6a1b9c77321990d96b3992c52ed20cca1a7c99715020f6c2af8559257a0e2ca6a97b0868350ec1ad885908510cae32088570f2e14bca26840b2a5e5f5218fc67110ae2712146c0b702fe0d64483407795fe192c806406980d201dc792424d800a596a087c17b0b76043a07dd83924d101de034853100d21374959406980d201dc07d420f8996295a0a9c4cd049902ee0c285bb017503ee07d815300323ca4289926905b2083c78f8f3314223c9a107d26905b2280c3aa94ed01de37147998f271e463c741ac8f2d0252))) (q (ReplayFast.packedGroup 6 0x1db432a8497099624b42dd821714ae2ff216cc219057a1db428b8f8d099a0c92107d099041e40ba15ecf8f212a20fc075819b000e00d4b7583af206227dc85584652c9e4122098c76d0dde145c10c80dd01de003402f85050262125c15e82b31f925b94179879905b21ab426693612fc616ec860835320990b66ba889c10fb50af610c80dd01de003402f813105b2125c282830520ee4664bcf865520f624b42dd904308ca0af2182c4970a2e13342f042d99f12145c963831c857b125c3b685170a0a132c32a8079125a26dc4869341057a295c81542bd8a0a00dc15e809082631db428b800d1f1e0b6483982b305a65b945278799214e0cd48188131032e154482480cf06a642aa16cc6ef19421d444de82898fb6429a0cecfd5033a3f6a13dc28922ad0376282821903f6197406e80ad07664fdc182908f212242140b986ef0eda125c2668321187626dc2ec9515035e411206ec65d03f6086406e8823140642bc86b907f0247144c18e40dd81ba1db41d240dd8a2e197428282190626280c93493f705b205cc18c849701ba41f47558eaf213e048c11a86ad099a0c840d486f7141a549c4db89b520760bf417d85b90b6e252c4cf803906b25dc4123c41d048e1a3c34a8053054609ea06ec5170cba1bbc06e831d20e1037632e850501ba155218ec4cd17950c6628b865d0a0a42b4839831909922f2a18cd0ad212a1bbc25243138432028c7cc86ef01463e3c24b85170cba141426683211796549c4db89b51f1216ec9a0891f133e3e142c2841d047e0004004830b97163e4a173c4792e790aae1c3814884330874006413589be49bc3718ad081d300342f6872a81c3038432e8fcc81c35fd47e7409989be016c28f84c10aea4adc044926f15a21f8c5228567257203a4070809904b61a1a055c4cb0ada0862006c2ab015604d40068787061e13a49fb928301423cbc793817303460b9c41f83c319ee16ec26a42e781563cb2168c64911ea419203bc0770c8a2bfa15ec5e32dd50ac66b990be826b00345ff800d061e04d41559283069504d615580ab001a36b400c8f35001a0c3c02388c506964fdc93f81a302690aae354800c854302246f74285895253cc0154265aa96590c54e42198432558a09acf271e3a04d478f40ab8156003212ec8572049094e00c870921423d1c104424585b60d0442c87970c025ac2112c01905b6607a0b5c7950825055e8489045023641ba087c3cf2ecd033637a810e80d3381483b401b84a6410a006c01b008e003403484b50a61006e00692b2802706fc50e400d801a01a40098f2f019a011c627815700325f9c34593ad14063c9c7998f1d00363c8a0abd28301de4eb45018244819b01a400680131e5e055c31d80191e66141c2a18513277e3c1478e84cd019a3cc437a816b034e173c2708f2d2c46192c2b685811796332c5dc8f2305a60654a9b40cd8efe141c0b286f5018e0d3453880cd1e4505ae0b58f1e82af01a4006801302ae3cba0b5c25d184d0566229902a82af18ec1ab814d02ae3ccca8f85431e0a142479181592a6e03f478f899702ca3c7479692231e61056695d816a82af0d5c28381571e0a05640b2816b9e5a5e7c7984159892e1bbc3b685070e123c7c9df8f1d179a05647984165834e19b40f3959114da102411640fd82d65e92009c00d00d2004c797816500323ccc501804725064eb40a38c4f01120a14112826529c63c9c7918f1d01fa3c7c1ac8129079e2c9a132cf611e86099484c40178d26005a112d3ad008e313c9418f3b1eaa09947ab4165802601a40068f2f02ca280c11242658d26006a112c225048b011c62787d129c63c9c7918f1d17b23c7a112c047189e4a0c7ae8f3b1eaa3d5c7ad85070d26005c2074165802601a400693ad1e5d006e702801792a6603a009c00d00d2053400b863b1e5e3c1400c8f330efe142470c8f2d09ae059402686f500263c7401a801b1e6231bc4db890d2682114cb2d8c270e1e3c9c0b9808b0b9e588cbbb868b025a4b8c1cf401b8dea091400d8f37178a3c9a009ce1913da287c0098f310ce23c9c28a8cdf1e6d059626b80191e661dfc284837d1e46089478e81650cda08d49dc8bf9018e0a84793422580323ccc79184d713da05967988515004b192c5e54017829a01a40068f2f044a099400b8e1902ca01349ea82d70d463b34012946f12820dd439782791096392a0b2c2651e5a005c78284d71e6a1dcc70c8f1d0a123c8c0b28f31055631bc02889b7137a3cdc48689e50ffa21cc59f88c1117e3c9c22c882f037e0b6c065834122fa10a450b834f018e2fda0b2ce190cda4aec0b287572a5e554a132c63b1e663c1400b8f350eda145c2848f1d1e5a135c0ac8f310c9631bc5e589b71e4624349a08453184e4ac47939777105e11f471382d311223cdc45287dc82b319b41588f2708fa06fc1bb8a6d02b208b43cc8f3706160992158c0351c321bbc5f2819508a63cdcbc08b051226242c48784891e4620bc3a8896124562484aae8a8d0a923c7c05b831d2e510aae195864b1c2d0a9e345840e802f005c112d2db1e09005e15580c9054e290c2b08997037227b41128f33063e60ac34c869f0a123cd470c8f2d1e3e3cc415e8f370746482437b864b0b821ff400b86112a4e1c9454a42ab8c7606e44f6850701920a9c5218f351c323cb479887730dde) (q (ReplayFast.packedGroup 6 0x426c02f80eb01db608493f94451406413c81b90cb20f20e243a997c2818342a400680ef015a028c8458f952b5a280c86590790c920c72041c01b219a0304041800d00be028410c801b23ea3e5428480ed06e642fc35684cd023641e41598fc92f0a0bcc37b90cf0e8a27049ab411b8182006c041800d01da1ab402f8373043247d485f82db08fa283417997230666499c86782c30ffa33ea076c00d0106028400d80c11f2a142402f90cb0dde1db4076907905660b4c7e496e5149e0bcc3cc86ad099a42fc81b975112025e7c01a8a05140e282c02780092192247c4d189bd249a0d4ca388321023e031c2c180d481db0284075cf95182242fa060c219003642a2041c01b043203bc05680a321165f847ca401b84320034020850500361c2404180c101d6017ca32944503d2428483f8f9b099a144c0cd80372f4624344db80ed18da4312076c00d20fe08d4485922b1226254428984cd2142153ca8e903d009e002409e93c52242094a075c0ef015a055484840c18106006c3848219001a0104060805f1b7e11f416d8eb503d23e6c2668513218a03ac83f944105661a8c0be96e5029e2f1c1b5903d0ece089429f830707ae0822075c0370a26133423e8709046a03ac52690db17d25ac4b9197850dda1a2c1798299294503ae32a85130a0a00344db89b5121a26c45768091207a0614c0c820903aa1194b7690d28183020c00d800d0082055406740838432006c041800d00be0304075850501da046c3ed8321023a141481a81f308ca0ac208ec00d0036020c060805f28ca086407580ed0236010426691150fb61ab43b980c90df2080484c9077218e0d644c4411b8a0a26dc4da890d133e10740008aed01223e7cbcf8fa081db086400d8083001a017c06080eb092e5194a22830f03f6145c282804100c602bc7c6838d1f12245c35684cd0dee07d44a18a0d2fc63e1417e8f9708ca079c0ef8f830df20d641008c1281d70034a3294450a0a42547c7907303365e8c48689b705110306041800d00be006c10c847d023603ac06080ed0fb640d2076c505001a122c3208320818303ac07682190036020c08d89b5133e26f447e89b7126a003402f82db08fa145c28287730d5a133420e804f0012030424598191682075414c95b50dce1ba434596b10ce6119408e40c1937a282c4da89b7092e11f473486f728be4c7ca8a87450b6640e481382f307ae231c19980c1168903ae10c801b0106046c006805f019203ac23e800d0a0a133419087db222a055c86382db08fa1e5c5f496b110b204c20abc641069235ca098d2610e020d9208ed04d0ffa415a075c0eb01db086400d80830236125c006805f08fa511428b8505071a03b47c1848b0c823e4c190979f136e3e5c37b8ee281db5114266847d0a2e14140648f932f3e1f6c07685511f2e26e40d283490cde079c4e48f9d1a56089a08dc00d00be0b6c23e94450e1200542828e911f1e046c818981902fa429c83987db006e26dc486895b01224ccc0c282f320924f34199411b801a017ca228f8f214e1f6c075c9b7121a2bb206ec2450ce5020e28b801b0a0a08640778dc5010603740758497015a0ecc2ec80971d0639fc0ab87730d5a0c8483794ed136e26d411a945f1cea283481684bf1296267cbb885b705f60bf401c824681d717c407740dd801a0104067c8c50765020e10c80ef0146006c067800d2b5a08646e280ef0a0a0e347c78321136e26d448f899f083a013c00080090616037c0418f8905665ebc9264083801a56b42828321136a267c20e85171f26085c7cb84cd28e215ac0298055009e002c4de88fd136e3e347198e351c5e256c24b84cd0d5a0034ad685170e12005428280410dee07d4a2f94111cea2acc7c285b305fa0f3405e849b010605bc34581ed03de12a4513811c819f086407780a30432006c077800d2b5a3714282838d1f1e1ab4266932d136a267c20e80010012141400695ad265a26dc4e982db019e13cc3768be90652037406f982b1f2619ec65d40dd831a1d747c940cf8a0a0034ad6932d137a282c4db891f05b6145c3a282f32e460ca47c9867b17161ff406f982b19d9006e00d90d70036003410c80dd01de017c06790af2142144c075819b0efe13341e190c481d70864077800d00be3e6c501907f001a086408d8131304203ac8ee8a1122d104c67f9883f0efe1334349870d0ea226f4636901282373ffcc10827a819f00340508f9b215e144c3bf84cd02360acc16996e5149e1e64862903d032e154418380cf20aa0d4c869411b892e144c26680a11f36178483f40eb8caa0c7200dc21901ba03bc006805f0a0a006c85682f101d6427c0cd811b2f4641f486187db136e26d448f899f083a013c0008009249a211408f91272075046e48689b70fb6430a075c00d04320374077805f003642b428b83a5099a03ac83e82b305a65b945278799218640ec10b830721a20d4c82940eb8036086406e80ef215a430c24b85170a0a1f6c10b89b721a2256c37b8ab32a2a0f3457390528037145c10c80dd01de003402f85050eda03acc1080a11406006c08d821901ba03bc006805f3042028493f84970276280c081820d042a132418382eb208d046e84a811b209103ae10c80dd01de04c415e82d9060a4264266883f01d60004ac296ea860b1db4282865500f226dc9a0836f0a2e) (ReplayFast.packedGroup 6 0x6c00680eb0ee61e6c01680550956017c07780ad27ee071c841817329ca4eb499584970a2e010471b902d208a04642668663177e04a427a908d0d5a4cb484985b319fa26dc335934107e62d4c6f5849d00f601cc1338a5a81d7014c00d833f00a9024e255800d00be03bc0568e37205a411483784cb0cc604a405b892680ab003402f872a80a700b42558517001a006c02993ad14862af434584c900aa0acc75980ef0146058c7cc87730a0e14d44db93412dd1015600d80530ac2290c01693ad001a12ac0728055027a3acc14a89ed037211f49a593772bc24a8457885250af620743cc836d0d4e1a0431e80930746431c13e90d480ab12ac07780a301d5014e006802d0956006c0208053189e4a0c50194e501de0154265866302361db4083411ba13e41f481d8bd920a5041e016801b001a53945018041189e145c2838535136e26d49a0895b133e1bbc650841d20e257c48214055a13241dc81a8bd92099014e016801b02621dcc25580530a12028c077805521865e7c868816500aa142481d909f20a6114c489890b12c2267cbcb914a80ab133425580a301de142424b85170dde015429a9527136a267c4de8a0b136e243437786ad28e21d0c30f8107205e42740b28c26820f1bbc4de8a0b2dba26dc9a0890d08a65c6c7328d4d2069015626686ef0956028c07785090bba015484c8813205e3a1c745866102ca00d41888c27208e2c14538890b0d221a342e3968c80ab1ab437780a30a12125c28b85dd00aa40d4bda803508a606545f282fd160a244c30b86671066282c4f3972b0e85015635686ef0956028c07785090a2e1774bcf866100aa40fc81c82f70622409c1e78107134212cc00580012dad041e486895b2a82596a02ac6ef006a114c0ca89131216243c5828a711416267cb468921101e20f434696dd28e202e408d40538956145c2ee83171c6638bc7c68f931f321ab428386ef2f3e041c29a89b7137a26d44ad8a0b11fa267c3a18745096651c421f800b00aa014c898856b102a126c16786910d1a26ba083c00d1f2e1bbc2838f931f1a3e0c18784970956145c03186630cc203bc0578f9d122e0bdc51a89431f0a2d2c0bf97b509ea0f3c17e85c510f21d0c5028a07126a4e044d181e1020e12ca0acc15920e103de05b817f01ee034a0efd46706f2157caf140eb8956145c077816301d504c6006802d0956145c09882b305a6053c07780a30ee613340b18f990a0e14d44de8a0b2ea20bccbc141318ee604c40ef801b005a12ac05180ef0c824d2c08f81ed20fa41dc49e866120f60ddc84041ed803600b425580a301de11f401b81ed218640d465295252f020bcc14c80c70676389c3cc41ed8956028c0778c110cc23dd41bb90d883bf04c401686410956006c0b180ef2696047c255816301de3e4c7cc893d0cc23e5c1bb8f9c82c7198c7c94131805a12ac00d813101de11f40b191991f121424996902b20ee26dcbcf890d03be41ea0b1c51702c614242668535136e24349a081ed00d2430a0f6c50918225e7c81d90d103bf19b41a48c2682df16f44c841638a2e0c747cc41318a2e028c075cf99063a3e22016c01b043200b407593ad02c503ae0758219005a04c404b81628263006c0758219005a04c4006805f01de058c1ee94e5231a43d489c8bd9210504c600680412622058a016c0eb0432003400d95ad005a04c414a852c8263006c2b082190e12005443182db038a184474888d0805b003407595ad0432006c0168a2927aa0acc1c583970736393ca4f830d01460dd47e480ee805b03ac10c802d003504467fb8661200100b6088868b001a56b40168f8f0a1241cc818918b212900b6088886305b604c407781bf08fa45f401692c52ce60e1c11241118ee600340888a7b099256b409880ef1f1e142485390732062425407e8453121a41244db8e0f18de42aa098c00d2b5a0cda088c00d2bc615642af886305b61cbc38086ff2eb9030626f8041018204c41ae8111070e1ae4156413180b65c54260943909f60aaa075c0eb003608640b78130831b071c9fb416f87ba4212098c0eb0432058a075c219215a086407580ef003604c40a7816f001a0acc759876d0dde141c0308e912062425401a845317ca0654489890b121e42c43a8896124562484338955d02ae15248248b63016e075406a811f27d905be10c80eb01de047400d4157834e173c546955321ca555c424855903fa4f5c763414f801a0acc00d81bf08fa3f24b7287990ce243941bb8e27145904c63b686ef0a0e0474853833520e632841a68751137a4d5c63790b1215627b41bb82f70621047600680871f1d03b623e81bf22fa29b438a9761257903ae10c801b01d6280c19b40eb801a01040518f8f189e520ca7281c320e640c484a8bd920910306b18950d0cf9020e0d983db0855006e00d90cd0106086400d91f5001a42a484d80c103f6017c0768f950a1203ac865946506e641e437b80fd209e047459f903708ca42fcbcf90c8823b133435684971226242c48686171416267c4db90c90e8612bc19092f71f6903ae006909b00be03b47ca85091d423a947518e9f0eda03ac83c84cd217e5e7c5df90c9219e19bc6a68321023a40dc09e8ead03d64fb208ec6ad0dde114c01a81952772242c4878b050d221a344cf968d124220cc05c84af0237160ca9c40eb801a))))) (q (q (q (ReplayFast.packedGroup 6 0x4443bf903a8223005439981290efe08242a780b7129e248cbc940eb8efe41f2004c0ef0cc600340ef84cd0a26005400c80eb020e00245e5903a820f144c18e909e801303bc33184cd002a00643998359020e002403c850704122b3c8684009825226dc4da891f133e5e4c00480b706c24142083c0ef0cc60034030801500321ccc29185c92ace07c425d86ed0e0659fcaf186a7298a1a2c3eb87c501da082486c83cf24b903b628383230e1d03ae331830f00321ccc73d8e7720e241f481590430a0e033e14080788183133428980150032014e7cc816317963e2200dc00d002a0a540ef8053001a021c18b80191fee3ff47eb8fef1f4e141c349877f06b203047fd864b18de006c4db80eb2001030600680871fae3fbc1ac80190182033c0884053801a021c0298f9281d74d04b8840cf8f2a0bbc6584053801a021c00a801900a61dfc7cc40c18cda0bbc1ac8cac80a700340438317052a005400c80411f1a3e247cc8f8306b2141c34980531f2e30646218c6e80a700340438f8d1f12005400c82951f060d640ef866d05de32b4658879500a9006e3ca86711a69005600d800d00be005407480ef015a4242016c00d00be072a00dc015003600b410c805302aa0034030847d01da28a4159839707360892029c02d002a055410c8015215e014c284800d00360a5401694650df200540208513099a4284862907f207a0d6491190d30b9219b40418549019e436c4bf888b0cc234da041cb3f121e2484485899f122625440ca8359006e13e418a80db0d865aea029c00d00360a5401694650df256b410c8061002a010473090131fe63f847d9835900a61a6434f920901060304067902512fe1e243fe8d371a7e2aa433687171545033e42b86710c150306320866104ba182a041c00d00c200b4029869f2b5a0054730801b0d32482410c831720260104a97849d11962a7c1c285031e1614947168d2d0ffa4092029c00d005a56b400a801b2026398410c80610082578ca978051204a25fc33087fd1a6e2aa433685fb154501463cb944c805b005400d800d008200b4627882300a200340168015029e11cc8574051895600b400680150036053c02890d7218a3ad483f877f00a6020c81e8561027a3acc577960115e24a848698ea70f3209f2041c015218a1334289847d0106434c325831c8107006c0df801500260ddc3368349093a436c06386611775014e00a90d70d261dfc255800d00360104af1805306ee19c486984310c9615b46e94053a1ae436c3cc897f071d0146016801b001a01046278050805b003400a8053005a04d4857402d805a0054411405da99611344b8983b0d3a0302029c02d002a12ac28980ef1046280c86b90c520fe198c18e402d801a00b49ec8015215e003401693d900360a5400a8513099a014c28490d7207a4284862877f006a065422989131216243c4868961133e24844db807911e231bc86d90d305ee415405b953b0016452a029c01b001a021c028c0151f3500b600d800d052a005423990af218a144c016850921ae40f4850907f0efe00d42298693121624345fc84f9133e26dc00594d100f100b600680871f350056006804100a6005402f80cf001a005402f8053005a025c395402d801a005402f801b005a4eb4395402d805a12ac006801500be03bc0569083003602b4006805f076641bc81694e517b2411200ac05300360034020801514524f5435182b305ae521c1ce838b072e0e6c51f949f06ea01f402e8224802b003402995ad0e12005401684ab0036014443182db01da03bc0518e3511a2020c2b097ee8107003400d80530e120054028886305b600b425580ed01de56b40518e3502323e4c35680df010604a4b2c80eb020e5e143fe83288233578ca97872e820f58bc96283bb16ad020e006801b005a12ac0298709002a014407680ef2b5a028c7c980df1c6a058c35682db10c60104083897f06521ff408c82e702362a0404185592a5e18ca08dc46d05b6218cad680411f0a05d408d8131080e0f945f687b70d6d04c621586052bc658bc67d411b95c604cc6f64119808225fc16d8863084a53843ee410785b6218c5f4847f08ce5c8c380842503665a3a076c2db10c64aec23e81bf2baa10b41a780ed073a0e2c1cb87a503f2606495e40ed85b6218c23e95d5037e10b41a792130196157c07640ebace6209caf14051801a014cad6802d0956006c02880ef125e028c3b984cd1f263e240758a430ac2525c3458f85159e5f0c7cb895d0aae273c19487fd275d03ae01684ab00a203bc00680532b5a028c7c4892f0036058c7c986ad0ee6010406f86f906b2062c075879712fe0ca422f87fd1a4e0cbc65940eb9a7634d45d2962f0c0a578a028c7730036003414a80530e12005401684970956145c26680eb00a2142429a89b7137a26d44868a0b133e1074a3886ad00020244188808b1c1e173c29285030dda549c3a1861f1c7640e2028c2950df256b425580411f2638d47c48f8d1f060144356835912fe3e743fe8aa91a6e34f43368eb7097a48647cb40eb80a61c2400a802d0956006c29580eb0656041c84c9077218e03f4328904d1c1e4302083c6610c96420485190d501fa383c82b40eb8c820034ad68f8d00aa215c3cb8489151a08a202acecb1f25014e01684ab001a014c02f80ef015a423c377850700a6) (q (ReplayFast.packedGroup 6 0x3c437a834c81e341c483b8cdf21010386289877f00121424006804101c214d44db89bd121a23f40ac84530d264264851909d0ffa306437540e1806a144c3bf85091882114c489890b121a1d444cf89b7004a1a4c27c8bf90e1a002c41c94d1218d009683b8c6f20f5002600a8019004a5f840048f98815302bc23e826f0cde0ae2004c0f1004a02a400697e100120424070877f1f0e3e4c37a811127b23e3a088c015001a0094bf084d70566006400487d307ce125c28980792a4e26e42dd805513923e147ce823f0ffa1e9a084c00d004a5f840048061002a006402080a905660b4c7e48055114a293c181830106c65b9c3d287af1cb20fd471c8e571cc621942a888370ffa3742054c00d002a006405480252fc20c5c01297e100124b1c7c78f890a262f2a081c0211c7903c601297e100123e5203bc0ef032620fc6e28337099a03c2012c0251406005400c8f9900ee00340128a0300123e549ec892f062e03bc19b85131f261dfc660402580ee0024081802481bf082c00c873303d2434406f90d882070034934801500322ebc0778103213e432c6e2800d24d22ebc00a80190e6607a483e90c30a26133408890d10212436441d8a4d0ffa1e2422f97e88223144c00a8019159e2e8c82994ed2075042600a8795001a1ccc0f48513092e00647588505290605cc0308109136e14d4088903b29da414c2dd83cf02363244625411b811209ac2918cc51afe1c0c12041118a9e5e242d04109811209ac2918eb113a6247c2d0903b29da35fc8298d5d1895040e0069269175e03bc00a8019020637140848107a0e2041c84a41098a0e0034a418173107e042426484a509e61352084c83f001a520c0b980f0820742a483c82d10245009600a80191f3200340048077002a00643e980a9004903fe2a88359025205c2012c0ef066e03bc7ca892f03260c5c0708513004a1dfc1e14077802a0064006807701b34f64054c521256e1ac4760407780ee00340548009304249fc28840a99f1e01de0048077001a520c0b98a03304249fc04480150032040c26480d90f2a12247e880ff0152430c84f85130212044484f8513092e096409d4111801a018c6cd8ba321d1042689b825921e503fe28980ff0212426441f877f04c20be2084c77f0caa0f0c083907081ff42fc07f864b219103fe3bf85070a26125c29a89b7063a53bc89a85c12359036600c80d9213e02a486c80ff0a261f5482940d98a2603640849099107e04443c1865b01f10446508916a82131dfc1e190710212428a06cc507219e030484c91a914ea0ec4634911a8183144c33088f127361e0c2838513255e20e418e919480ef0054004801901b20c5c0608f9900ee00643e98f950efe144c24b8535136e4d04b408585213903060068015003200243e9851300c203ac06081112032427c80890230faa293441d8fc3136e11944e98f028223030400c87d30a261dfc29a89b7268204442c28f8c82233fc4ab9901c8183030472240eb85661e5457584890cde4f9c66483fb06023ab491681d10461037e2da815281b3005400c8009062e037c7cc807701b1037e00a801905de00243e980af1f32144c06f900d2cc2009206fc0c101b3144c3bf831d0a2606747ee40c18caa3b22057c795091222043378e66804b403484c8fdb107e1dfc0cf4009801a00249ec802480df0acc0208fc900de014e181830112fe0d8cb734025804a002450180530a5901a600b822880a70474012c00d00120acc9ea80150486018418780190e66018c24b851314060c5c0128fc700a603bc06f8f9902c61dfc37a8e351f2638cc71785072a4e04a429a893d137a26e47cb88fd13ca272402a83290ffa2df42d785490a9a154c2b495e31ee21a2c7c286eb0dca171435586af120a26444aa8a3b05520dec1d5896c80ab1e5468440538012280c00682b300c200540208fc900de0c0c180897f06c638d4b734025801a002450183170a2600542ee8019004a03bc4978f9902c61dfc37a8f930a0e03b429a868b136e26e4af18a43268227242a480df0e2204a441c85ab127a15a473c40258012280c7c981fb001a002450183170a26125c00a830f0032018c0578f991c6638bc48c877f0a0e1bd40128f970c9603b4a9386910d1a16fc0b7402583f60034031830f015e245c51a8015003200245018f990a0e1dfc14a8f831f1a144c24b80410a4652e4336816501b23e140bf83cf09ea1714029897f00aa00947ce40538c2a1ccc44a8795110259ba012c7fd1ad5005e33881568013005400c800d08e600340208009189e3e3c00680410012313c00a80190a260c5c00b805301dd005e00680410012313c18b847d004a4ab4320800d002a144c0208c4f0032005c5e58f98804b003400a80610012006c0208c4f0a26006401290111f563f6c80780392a4a0c7465282990ca20bcc9f39014804b003400a80610012006c0208c4f062e144c00c80171f3200947cb401b837e11f429185c92972004c3368a6d0abe15649a5934f2de62184b1f8143245a289c01397370d66307200bc00d0082313c7c44009801a005400c801b01de002419b948329ca05cc8539073215a198c84a833520922f2c37a8e05079e13acbfd4009803603bc0068015003203040449483275a539400490c3213241dc81a801700d1002607780150032198c00480eb020e) (ReplayFast.packedGroup 6 0x156283805500c301849fb8173001a002402f80ef0cc6141c84284cb00f20f0c4db908313a646940d7902d162e4112030c009211501569fb800d0012017ca7293ad038e0c6c84280930bb1014e0048f8a803f148495b86b100b6137c5208041011249bc568898704be09ac951964d04ad006e006800900be03a40774009802a0064004801f2ed6003400f801500323ac4030804100ea036400d907d05663f2402a80528037007c00a80192186003400f801500321ccc0f484cd0a26002401b807508fa3ac400d80610082195403b903b3032075404290d10ada02acb7689df13c2252c4d1884c810b11f4c0c81b7027a07ac08195a280ef007c00a80190e6607a4266851300ea006c004807721b21e2452b4077804a5d6c8684075801a005400c80d90036002400a8019003e427c0cd800d1d62018439981e90a26133403a82b32186195403b903b1d5a0c0c9f390d901be1f54bba4077802a006400f800d00ea430c00484cd0a26006c2ee808d00c2295cbad878921a203ac86c4075803e005400c801b0012430c00c8513099a427c284819b20fa5e8c48689b7149a4364485899f011a31b403490d10ada1b24219406985de02ba00dc01f0012005400c976b001a006c1598015003e0024284806100321ccc06c90cb1d6207a4861806f1d66135c289909f2076065401a8091121a26dc0348aa121b101a684f8eb10ce2055c7d693e68037007c004801500325dac00f80090a120034030801500321ccc020907d219611cc86181e9099601a400d80211eea434486c856d14fa1e243fe89bd1372306447e89c90dd62a1c2d440698a26005400c801f001a430c26580090a12427c14a903b08a6020c489854912a207da012c79508fa09bc16480a910aa320a010c79502bd007e0068015003203643bf801f001214240068061002a0094010871d05a60acc0208fc9149e0424181830105060d8cb738e9d1d7239a42a8821e804300940048509001a010405180ef004241cc01b8693046a1bd4702834d13f6065c0c2837f20624124127813d100d00860048025014603bc2668513092e1dfc284802118da295c4db89b50dea17842b995151cde41ea012c01f001200340308015004a1c7416982b300823f24084830306020a0c1b196e70fee3a9474e8eb91d22006c3fe8ea90ada3392012c0090e3a007c0068061002a0094289820b003642a2012c01f001214240068061008200940348e9120e642a446586f5157a5ddc1a680c7206101a6012800d0efe007c0048061061e00543998041092e133403480372a4a08d4702829905360a8c4fb8751010225644cf804f1a0a12c41a2810511f501a602090791cfa2af453d88cb20561a2cbbb812e804b003400f8061002a132401290732152429c5e5801b0c9642aa012c009003e0f9c284830f002a1ccc24b86f5004a00dca928235194a38141a6829b13ee25649f1959502b610dc40c933512ce0bfa012c6f5092e003426480090efe007c1f3850900c2005483c8e7b1cee41dc00d907b004a192c2b689b7136a26e4076952726821bec4cf89c90d161a4434685bd256212bcaf1862d0d8245b200fc00d003e016c26f8841001a005400c8472803f01a400f8009011a1dfc84a819b107e1bd42c28b0513ee1d440018007006a01dc91591231e8e40c417090aa80d30034004801f014603bc28984970a121dfc266807500d2083c84c80c9108a31b437a804f136e308ca8a8bfc80d3003400485dd011a018400a819b107e105403480f92182196c07590c680eb13343bf8009003e005428984970032008432a810700d3066c1e140218bc241da00fc0090e3a1dfc0068009004201a41598085027a007c84a9031032a4f1a00fc00d1082015c9c382b30efe002403080150a26133400f90bf21363a9466f973727ce433a00fc513001a0acc042813d10820164b849387001229ec00f868b02224ee40b980c70b9e221a034c02100121424006806920e6425485482350d260a545fc903080d30024046801500320bbc3bf84cd19a21e5407090bf0182433a010c00d00121dfc00a806100ea0acc010909521523a4437a8295206200d40ca8bc5160a42c44178795091219c40344021801a01d415984c90efe0024284808d00c200540208513004242fc84d8ea519be433c3ca80eb27ce4ecc86483010ada3064b7385a719090086289800d00ea0acc26480090efe0054284806100820a5400f82830dea044401080b92132428c620909d0ffa03b42b68c190d1645e464340b98a12114c5e2890d21aa5b4486340218c2a148c2e4866d02ca4d3c18886f5092e010401a8c2727722c14485890f0d161a44346882f133e4f8c49095e3271e341440780b90a92009c99b401f801a0acc004850900c200540208795091219c49f396f727660c040ab96e7245a4c1c1178021003e013c53c95671da2148c37686dc80eb1324004808d002a00641778075215242fc83c80c1006e54948678299021101d6004800d011a005400c82ef09921dfc2848061052a01d40709073212a40c411a869317f1038600682950a2603c4070407580821e54244867102125bdc19c8a8f056e01ec03a957f08725cdc11787590976044c14240e18a261dfc00480e1022340d481f8cdf205d04263ca952881e3003414a8009011a005400c82ef0efe14240b280af0622))) (q (ReplayFast.packedGroup 6 0xb6c1a0820d3056055427640dd8b6a190c286813101ea066c2a494fa8177029404a850d0062041407881130b76061408a93cb01d2134405d80df1356013c0008845030203e205dc1050062025408a93cb01d2146c08980ef0246029406e80bb026104560528113030a1434070802f022a037c20c81310dde00bc3b4818101f24d6c4178b0483031a4c1128090822b03840528113030a14340778123022a06dc16d81810aba0ad4c15815517110606091817d01f200bc9ca868b01222534b9a4115833e044c0778123026204542ae946f030203e416b86a3245e1cbc3cb8a17079e4a940aa8cbe830304c405280fd8a1a03f208ac131014a1434a2080fd01f100c6052810501e2031c0b88115020e15440c080a90cb200c40e080df04fa354409841c1820e06040548047018e041460481310502026604b80f8806303c40b88115020e02940c080a9025219642a88105022616ec05b81c101be142c0ee95011f9600c44e8810301c25a3404c80e8838303c40b88115014a060402380c7020a23140548107014a04c40e6828128fe03e20c0c10503021d540894181820e154406385bb0302070406f82170429070608380b7008e36fcb248130822b04540bdd4ed02250456052927f0152196406381050b7605ec08a80df0ede0a0c09881c1029e0c243cd8b9485073ee48c38a20822b49fc063810502ae025c07c85ed02290a06104892512c2491213ecb81230e3ee2131c2632cb509ee286954284f31724287804d0dea0fca115c18f07fd07ae2bf84f3048904de187814d036e11f409b82af045607acbbc410f821e284213ac3cf26e1097e37a825e807700eca7288748197555c546409f833e27b42b08a430372032c04f426f809a1a8ca208ecd05ae4f544a0952f03d21cbc24a884b1e0104460d385cf022251cc4bf42698a1e309a0f7c8370285074650b92572be9031650182df011209ac29181a303ce606c2ea8ad50c7e1cf41ef80c527ae575c16081ee805b1544016417f8aa2165a038c7670f0a01c20a1c1970aa205fc57640eb83ce0c3c0a681d0815f0c3c0a680af004a03ac177406b8a461724336934f061e0534a5c8041119611f400981bf26963b442ac96f3028601cc916807b004e01acb9b86b3052d09863ca8489061e05341598d0927662dec75641e5827a06849f887950912079405e813d061e05349e693fb067a09841774267a5124eca12cc57b1bb9034634980350a1e08d49dc923713f60dfc4e4824f01a20e0a0f9c08b2aa6096438181f284cb0674131d2511435095e23e82d3026e095a130c1b72b2d091641b824484830acc29187951102006c120425f8efa2f0a12ec77d1789096604585cf0a05095e19c833d06065de212ad487292d094e2488a63133904e605e808b00963e941b4942b0d3a08f4c0b827680f30f3c098401d838a00741b482d32e0a158c52e8b55027201e2124c55b10c1091e3499734803f007cacd42458efa1c2a120c75b1d6e296c9ee8276847f1c143819549095108a67048af7144508969148c1a843f066c41f817f2cb5084e16b821284331a4c3b4893282db05b402a42178a163ee441f9840842b0284098420f8d2600cc152956e841b11fc124420b806254aa104c1990b41015628580548177143405d41fd807e0a0a0fcc5192dd906be27281ae803f602c00f41f7811611520fac5d72a4107ce2af881e83e3142ca6941ef8a820b720f6ca1724ae31c20f4c275288e09e20f0c50d0dde1da48f341cbab3e27444ea81cb263d07462ea829d118d072e490801101a906be00384f0833f1a7c2b2939481bb06dc23e803d010a0374245419d8a1a5d920bfd25102eb17e427385f28013002439d813082e30ecc02f92b282d30d6408d858901b5046e01b828a8223069c2e794732c4606541ac8ba70ffa383c0888c33023502ae0d881fb026205a40b7818b06b2116c0558b9882df06c4098858b02d30de43f087e7296505965908b1507da2c4a055d4d92efd016e50181fb018e03c40ab812305c6037c399805b015603a20b1ca0302ad045608a80e882bf07ec0ab415b8cca4bb20acc6ad09a2333a004c009076d055e00483d082ab002472f4153801247920a7c00917f504ee0049364826b0024b8541318012425a097c0091d2d048e0048e98823b0024334411b8012482a089c0092095044600491ea816300240584107801240ca082c0092175040e00490b681f3002483a40f1801242ca077c0091d2903b60048e9281d3002485240e180123caa06fc0092171033e00490bc818f0024843405d8cda17240d3962303ce0f0202dc05b007602244b884df00ba1a7413182691b720994b8a40c185663aca05cc51f02d102b69ec8472812706e404940ab89a21672054c00920c1028e05180a5801242d2036c03100d9028e00480952506418204ac0091f21024e5f592ac80f30da42ad81c507b101de01d962680eb00ec0e3809480c306ac05240558aa25eea016c3590b7602dc12a401b86061a144b94015861e053401e8084801b19b4a994009803600340048015003202b4847400d801a002402f80e90059014e2a58a3a805b0024016800d0012017c07780ad00a600248444053801a002402f80ef015a1dfc029806100120154b1e9083001a4eb4a72800d0012017c07786630a0e00543998e7f1d06421481680cf2089) (q (ReplayFast.packedGroup 6 0x9403480df005a0ddc713816b006100b6012803d048604c40ef802c80d302a401e81070f2e02c2016c02501e2021c04a8671007a041c4c9890f124200b408981a72aa643942a48e2a805b264c487892112262544384804106b2065401c8243016e03dc7218169023650246978549023e0a64af1807d01ca0ed2012c03d020e00e405280bf01be142c0128131107e014c04a802d01e1014e0528107011a0024078975b015e040a012c03d020e01dc04a80a5001203c4bad8025020500f61218123025e03b401e8093014a01a4320866f001203c408187330032037c06e813100ee02540f280370226061406c965b00a603a206ec5b504ca02ee93f809480d3048c04980a5027a1224121812f01da5d7c118813102e606d404a8037017e037c9e4841901d2002407880690176040a049c671012502c60548489112a00640828243061e018c06480bf0bba19c49a28857026223bc4798a8d29360e4408987612f1a0474058891b13d102fe00c80088177142c04880538a3215b428586430b6a242c48889b10ae6493c0fc86270de21bcca078b970bea11040299578816b24ec49c896112220934aca4031891206fc33890e515e20ddc46f885b045a59442e6956111d9002e28794f4801300c400497e1001200c405281310016041c05a80df0a1620fc5018c7301f100b60cc87551406044c01680f8816b00c4a22800880170024078810500620294a2280df0262002c026ca0301f1002e93f80a90cb208640bd40098062029408280f1012a002c08385510012013405d80a9025202fc06f80b501f20b4c15981970a1a2bb4489890f0ea2248406b8351054e09ca05ac0350a1a154432c812903ba0f9c0cb812f01da2bb40a18913121e25844908b8b01ae02d41aa957b15660bec17e88f92d2d02fe052800b020e03c42a880bb015219640268041001200c4082846901d2080435682db19d2335c0ac867b093a5ac205dc04d0012002c08380950062048c052810501e202ec06f80dd0b6a16ec081811301d602fc07c40dd8a1a582c07c8fc927b20bcc074975116ea281205dc031009a010400480a5012a002c083819701e21544286810505b611a40748201092e146c3569463020602ec06e8113034a2e1206ec5510a1a16ec13d89d10dee25e205dc2db01de048c3208657019e0ad43cb88592e465e142e88abf050e0944186404d812a039c0708009014a02540058107032e03c42a8850d0062048c082804d01be1bbc05d8113017e03e407581030a3a567ca9a89d50022248410540bfaeb62bb4081891315ce25840d740bb81c2041c01a81970e82020e49189112cb50136005810701e203840958009012a00d405281970aa214340188123020a0b6c0268113010603e407581cb0205020e0d2810701e203840958243054a2c1c0a58b6a809b0b6c23e8107032e154428685bb0e822474490922b13aa506456f827b0bee07541e686410cae20bc212822f019e0eecb5886a3258900260058107012a00c4052810501e204c404180a90cb2002406f883f0285002601880a5012a002c08380f10aa2041404180a90252002407c819703a6039c159804d05ae1a8c234949f2fda0ef425c4083826202540838035014a020c20c80de810704c405281070aa2025428680bb02560384234946501d203e428d84d1010502ee0528095020e02ec0898035032e1544286800901f20b5c02694410d4607a437b81cb005208cc5768103122617540f39220801304c40ce9479001102ee09880350aa202ec3a08e4301c20d64a3280f88177248c4888aec8017029404a850d0062048c08280f1017602a432c8191017e002c0988fd3035603e401b86f70122244c485896115660f3410381030cea297c217400b814a025405d80a903221434018810501e2002c06f80e7083207840be800113ee03e44cf93d901d21344953400b817e03c405280bb015219640258095006203bc091810501ce002c07c82d72896084c07497ed0f2e1ab408a400b814a039c0cf80bd011602a40c88659009614340778123033a00dc489890b122225444b0899f249e037407486ad09a251dc95394710206002c027856914b604543cb81b70a9215740ba946f105e1ca434597c6836f17540cf80ef02464e540fa946f29aa21fc423882d035f0f3455940dd81de048c226893f0a92503c08140bf814a025405d80a9032214340188105022616ec31d80dd017e037c377876902fa03e415992350d161c3c4fb968d269a03a20bec037030102fe06e80f10176044c05280a90cb20254091817d01f200dc05f8549236102fe05d80a90226029404a819102460374077803101e21964082863b043a03a40ed810309a21ab428d849705b616ec28693952c5e53dc08a82b50f2e02fc2a387ad0ad22684a3841158cf660ac0aa8dec81bb03c405d8113014a02a432c8131039e037407ec0cd01bd03760828031017618ec052809501520644025819f01fa03e416b86a30566512c52e97ed1e1612e205dc0310246029408280f10176068423281030c86147406e80e1279604f45f580e9044e51dc2b681d5134a278c53b40dd820a02ec23281030a3a02942da80f10c8602542868031024600bc06e80df01ea04c47e980f90ed21a4c15281af29e903d60cd826281bb029407880bb08ca040c32181a1017a025401880dd08fa) (ReplayFast.packedGroup 6 0xa4497481c8801f1d9c4b0801701f20acc02c800f00590166098800b001a025400e81070a1e5d0448789210ece00d44b0801701f21bd401282b301a60fc4b3582cc80af005c07c801d020e003404a86f5004a29c43b387510a1e1c4c4178031006e01840059741121e248401a8961007e0acc09180ef06a209b4032806901a652ec007802b29ce016402b82f32e6101a6029800a80c304c4083803f0566002c16382710fca0ef4a5f92e711d6526c0b28053825203c201bc0a5112a002c0068095003a041c2879741121e24844178767006a258400b80f90dea009401f82b3025e03b41f382d319e211fc17994e7059a003c1198237079a2044138842906a206cc06980db0226048409387cd07a60e044214031802e03e437a8751001a02542878713003a041c0128a71107e04c43b3801701f20acc67882f30016003404a801d020e143cba0890f124200d44b094e7001e2e2c078401d92c21d4400b80f90dea0acc00680950a1e0074052803102620b4c91a89d70d1608cc389870f29ce20dc3b382f319e2033a018c751001a025400e80a512c21bd4287883f0b0a1c4c0188105006e013e3be80ce806f002c00b80f90ece03c432c80cd022602f4045868b0dea00fc09180ef0da61b4411f80370a92584c26f80e9048207c40814037801619640068095043e2e0400289d113aa539c4d889c905e616c4c14811f03fe040c9e4958b01d100764b080370226263c00b80f90dea0094159800d012a002c09180ef009e0e541c9801d00a65cb40818131079e02d4166822b02c20bcc06781d513ea19ac442936308ae18e428f93eb07c5014e01b8113002e03e437a80250566003404a800b003a5cb40308130809f258401b8113002e03e437a8025001a0254005804f00a607142e4813102060186b3a83cf0169014e4b080370226005c07c801d009e07140988961006e044c4c78751002e03e401282b3001a0254287800b024604bc07680ef25360f3c05a9317059e08ac0b08103001e08dc11c80cf03ae076433581670b861714029806127620e841b3897d2bd21e8c345883d0e25018600b80f9007e003404a850f0056038c1f94053840a2ac2027c961006e044c4c7801701f20094159800d012a002c37a801d2e5a04c494d83cf016a4c5c11581610206033c335820517590076159812301de08cc11e82cf003a01e201bc01701f200fc09180ef0116173c0d693bd017a537c1e6814127621bd46ac82ce804b003404a800b024603bc0c48177031e06440838113026202942e782d300c1005e00b800d012a00dc287800b008200940528abd14f6041c078868b094604a40c497410a92244c487834312c2248409885e901aa044c059800f036627c4aa24025802e003404a803700160644b2d891312221d449278025026220fc4af403d8bba00c63998008805b59aca734025801a025401b800b0322596c488924f12261d44287869303d6033c23f8693006e0644b2d89130ea2143c0c081051222493c0f580cf0f2a5b7a00bc00d012a00dc287800b0d26005c09886f5046a00940c8965b12261d444a889610e1e091412594e70ece033c14c97be804b08d4005800d012a005c09886f50d2600dc287830f014a0094016965b12261d444a889610e261c3c127824b2b2a539c3be97a9053610dc4b28a2a805b06240bb8107081a044a012c00d012a1a4c26f80e901e2143c005817d092606240bb804f020e07dc0894017801a025434980370a1e002c0c7965b12261d444a889610dea08d461c400d801656b406f8a0301f25f8409886f5046a03c4349800d020e603c4a4894f12b2248c1678209079e029400ad4e5022500369d680a5107e142c13a817a8017002c07c800d14060252006c00d0262002c07c80a901e2519406f8015014a002441f819b002e041c13081fd019e055443586570efa2fd44c681a11422044a00bc0a501be032412f8053019d005600681310152002c07c946501be4f6407480f10566048c09780ed01de030408381951326242c00a81050dea097406793e7002e0bccb6a8112802b264c485899f1226282c3a88035032a143c26886ef2ea2146c356971b0ed25a34207947728e22c143a1880f0a721a34348843f27e9003600580f9056602a41698a4f020e5b9400680a5001200643ca80df04be033a006c00b01f20b4c15980a9001a033c0848030801b02a400580f905665b9409180ef112a00340378798801b002c07c81231451002e0548025019e002c06f8019017e003423e82db10c606fc95d835b22fa59643ee400d8016037c05f95ad012a006408282430262010414a81df043a03c40aa897f020e03a408883590d5a2aa469e86bd00b204ca005c0cf001602940068077012a005412f8106802b010409180ef027a5d7c0428672801b04c405288370a161a4c3be870d140224540ce809524fe31a4083400b819e021c04a800b02620a5441c81071326244c3a888d28017021c04a8041019e048c23e81bf001625fc0aa802d0efa2fbc00a800d026900b608180f100821c240678243015a25fc0aa86930efa03a46ff856d01ca0962005c087012a03c40208709019e048c0778767005a040c005864d132e5ddc08388cb09920554068402d80d61e62005c1130ece1c2408185c10f32040c04380950e1203640748693092e146400540258152)))) (q (q (ReplayFast.packedGroup 6 0x2a342a480f100a2044a01ac0a5006a00ea02cc001011a1aa2009c0a500264a0c04a4053824603bc01b82a10209004e009805301be00d695d813101de048c4f6810700b6044c01a8059018d016e336808b1c1e554ca9780b880b327b495d813100af0f3c08380b70e66000407080ef024603c4137812b01f22acca2a811a80a7004c37b800101c200bc067866d0b921dac4f6810717ca04c40df860f105e2c1402e8134802700ec08280df01e2148c00080e1005e03bc091866d13da041c09581f3022609a409a80b71226243c3a8892101a6082c2a4801304f204c41ac80f880a302dc105404f8cae07ba01ac3cf032a00d417a958704065672023c895106e1df43fe8803045101164a695b68083190c078403f80020384082802524e900561e78014807b009401dc019020900e60448094804b000401c80c702a6009406f80990072031c00080e1004a037c019829f24d20b94098924512ba0dfcb34835924fe041a01cc025288a037a01bc0a527ee009406f809701f2000407081b1037a071c0e18113015204c41468106804b1ccc004802501f200c60229351003500b645a8112804b00940638001007a02949d6802b81c24a0c0548107024a011c62781310316090c0a3816f005301b408940258e660094013c5dd00110096012808d0145009600080a701c1008e57b86131be1007e05e81e3027d007600080e0803700040b14017800218ea00ac6f50b0a16ecbfd400d8e1201c2005ca8102610006000805f0766005c000805f001602940068015022602a4063949701f203c408381290155005600a8131002f002c03a80a4802b000402f80a901e2002c052800d02f2031c07c845b07ce05441e78015020e04a401c8359016e55641fe40158386552c1748019020a0c240a78b9125a62e3a006c00b014a4eb400580a5002a054400080c700160294078805f0152016c082801901be1e04b228131020e062c094845b0112048c07783cf003e03a40ed81031db2559c1298ed12cfe31c46a58cb51662096c03f807300763122005c0f10002017c05485dd0cb2002400c80df0016003408980cd2c7a04c2006c5dd0012006406f8001018e1e0400580f100be02a432c800d020e05b475d8130801b1774004801901be0004063878100161bd402f80a9024603bc0068103177a04e4098400d8a46239a005c5dd0012006406f850b01e2000402f80a901f2002c0988017020e00346a88112802f17740048019000203ea007c781064d003632c8129007215440ee400b8bba002400c80df0002031c078805f0152196407f81070f021a4c499817a8003000406f801900120874077800d02620b6c0918863023258bc34f800b01e2003c0838129020a03a43568b1b02b201ec641978502aa33ea006c00b01e2003c08381290002037c00c81050012087407486ad09a2048c51480f90082003404a80ef07ce0d6437c801709521524a978e2300a2247c06789c702b5005e34f962f1a522ca4657807b19061c8c62a8d3d0dbe34ea007c00101be00640828009043a03a435680f1001a025400582550ac2290c089962f02ee076c0818557019e495c0aa87711c061c8c67d4001802e03e401186a50d3a007400789a712261bd4012803f0566003404a850f00160c3c09180ef00c65d040488107000a00049a680e901e213442498361020a040c01387950036312ca4c850109fa4da424e945d0a8a030c1478d652bbe5dba013c0f1019e05543be86650e1e27dc4fd89fd12b2273c4ee82cf29ce1bac21b827f05fe25a44b58957147a0aa423088c31182204443d4023803a003c4ec89a71276244c00b80f9004a00fc159800d012a143c384800b024603bc032965b2e8200040018107148648d49a680a5026203a407880092c0620fc7a384d10cb208fc08181131702138c05e84b10482161c43581fd1c01007600789d9134e24ec489801701f2009401f82b3001a0254287800b03f6048c077868b2cb65d040008003020e290c91a934d014a04c407480f10012580c7a384d10cb208fc08181131702138c04580bd096212cc12085890b0e1b0c33d8b0e801f005c07c80250566003404a850f001600740839741001e243c34589210056008caf4835100a6035a011c02b002e03e400e800f0d16002c0068095020e143cba08911249e243c490803512c21d4437a8025056607ec01180290466009c11e82cf079a01a42f480d702260d4413982d302620fc4958802d0bba17dc0e99506805b1a2c052813b2bc6551414786090daa1afc64d402b950e003a011c01701f20074007868b0016003404a81070a1e5d044878921121648ac01a898f12c2009401f82b3058e09dc16983510262008c015808b022602dc1e797272c6e034a011c00b001a025400e81070a1e5d044878921001e1a2c01a801701f2009415980532975003e00e8107002e03e437a8025001a0254538804f003a041c0068095002e03e437a802514e21d442878713006200dc09880a500161d9c4b0803f056607ec09180ef001e00a411980230476452c16794e702260f34179954503920cec03e810d13e9003e00e8107001a025400b80f90dea009453887510a1e1c4c0188037014a20bc01f82b300ae09dc0168069001d00b600b80f9007e0acc006800b03f6048c0778475090a4ec404093fb093a5dfc0a492390216) (q (ReplayFast.packedGroup 6 0xc0528007037e003c52192570f320554c298af70027207498097ea801f00140828025012a037c067876b0006029400381bf08fa04d400780f905a607b43cc835b0ebd003e01280950a1e05f2003c013000b00040038157000a0254003801b001e03e2003c005000e0252002c015020e023400280cf0032037c000801701f218ec37a801d005e000c05280ef024606e49ea85611486265c34e81130efa4824308882f04922c140c18130802f001400b401f932e044a00bc01901be007428780cf0efa005a00ac01901be143c00e8005019e1df400a80f9002f1a4cae18246802b0234000863b0032037c00280cf0efa143c0818003014a03bc091801d27aa005437a8bc5026211f416981bf002e280448a82690b9e0f5cb1180f102aa07b4bbc864d02562c7c7bf821b19d9005e3be870f0e221a2c41783c70852223c3ee4015811a05c2002c001000a4acc00180a5002a19c400c80df000a0254287810301de048c00e8795002e287c15d81070262264c485899f104a044c0f980f10a42134c07440178006029400c80df003a001404a801509121e54338800101f20a94349802104ce04c400b81070372265c44d90e4802f01144c94015802e0016000800501f2001c0ab800f801a04c40548003014a006406f8103001e045c016400f8006029406f800100550036001818d0149001e00192830149001600180310149000e0028095003a5c7400280012566001404a8009020616d400180270032037c2858123000e0034488924f001e041c7e9935b01e2044c417864326d9003e0048103000a007a006c007004e001404a8037019e1e5400180ef02462bb412b8106800f0004013801901be001404a86f5006e033c0018481003a00bc28580f9046a001cb2d8aed02e60614083815d0226012c05e820f048e20bc4a4895905960b3c17983cd27ce109ca4082be800f009c00c80df003a244c4a88246800b000c05080030bba35448d280010079000e00280071406009c00c80df0262000c0b9801d012a00bcb2d891312162584915810f0226005c00481a1020600340834005800204c407c800f012a001431d400f800e003c01180a8801f009c00c80df026203c432c80ff019a05ec08340078002055c013801901be031c3c08171000605cc09880270032037c0d180150225000e001800127ee18ea001c131000603e40078005804e00740198009020616d400c800701bd000e00481030262000c0838005018e507c00fc095001b5d6c0784005804e006406f8103107e142c187800d255e27f4927817f01e1000e09880030012040c2da80270032037c00280c730660254003c04101e9001600e809d0175000e0248009020616d4013801901be04c441f850b01de048c00e80050006001c0178039012a280c063800d255e04044fb8211245625647a39595025a044c1e6801f068d00de013801901be01340638785008e00ec0898037015200240818647106e142c00e92af13fa493c4cc81312c7a010a026c047009a011c9fb80470076044c01b80a90012040c00e81bb036a04c41768106808f00ec0898037015200240818647004e006406f8837003a025401781851d7e276c48a965a807700dc05480090206191c2da80270032037c00e803b0346069404a8131005e03d201dc03701521d540008095256600dc0548009020616d400e802f0c8e009c00c80df01ea04c401d8107106e142c0918fd30087083c07c403b806e02a400481030c8e16d4013801901be20dc9fb8b93012900de01b803b234a00ec01b81fb000217746a8803d895a055a01dc1fb002d00de00e803b006e026a01dc00102bd00de098845f032600040138019112a177443581fb01be20dc00e8037020e049401d840106b203e416a8b21028a331a01dc1070cbe009c00c80df131e276402a80f0806f07ec000863b0262117c0c9865f03f6009c00c80df106e22542ee8043006e044c05e81a917be2edc33b85d5011e52c4af7848f01e500de013801901f900d60048027020a00dc31d40138152007404d80250209003e9fb80948013000400792b3006a044c2328107001e025400985dd001203c400c8aeb01be013c0674035800203840078095002600d40838185005e177400480f100321d0404180de806b003c04a8013030a0004070802f0246177400480f10032037cb2d8913121624444a889612456493c123810f309a03e409880cf26b611f43378795059221546418136801f003c011c03d01be00040708a030eaa02849fb927f01f2044c098817300da041a007c025020a148c009800f0c8219bc063803d01be033c3c2883701e2177403f81d102aa011c7048023307d003e050800f019e004c0788657018e00f406f86f5280227f49278837004a041400085dd10d604c4677899905d20314089400f818e004c01e80df0a1600940828089000203841358035037658ec07c8033001d00d6012810515d6044c440803d01be148c00985dd0262061c508883f079e00543b3937b08b20a4c54d89468027029400980530129004e02c814d014a004c3378123006a037c4f68377020e04c40ca89931226242c4b0922b0076041429181f3133a37f4089403b806a037c05280130002038402c8377026227b40838993121e24844898751032a143c0178123029a19bc377876902fa2c1407c882f2aba) (ReplayFast.packedGroup 4 0x37c3778007003a009404a802f000602940078131002a0044067876b10722f9458281070306007a008c003014a001c3389553022600740028105004a025401781832cb6242c91581030b82147428786ef264e00441e78166802b00140828025012a04c400180a5000e007401785490ac203c40838be5032a264c09580cf121e19c4490820b15ba02cc08985cf034e032a007c003014a00140828025012a037c2878007003a00bc23e800f1c4e237c42d867115e2044c2d980f1138a15240838135016e04ac06a891d02fa48ac07c92df05a65c0a007c003014a00140828025012a037c2878103019e1dac43980f10c9a003c00a88e3105e598c4fe89dd02aa22fa00ac0f1003a001c00180a5132e041c09580050b9e0f5c44881bf2c46041408180cf10e611f41f3830f03f603b40979431002a5ccc1af83a12ed22c9459b8b5105f60bf42b79292802b000c05285cf000e06fcb11943101e200744cb8107025600141eb88910206033c3268155000a04140128095000e000c052810310e61dac287801d005e14747058b5f160637e46838de304360b4c19695a1186203e465180670166188447f400f81e200140828003014a009404a80df003a00bc089800f0a9215840838135016e04ac04180d4801f001408280f10206037c06788730ed6))) (q (q (ReplayFast.packedGroup 3 0x3bc09188570ce22a34089801100ae156415a81308027002c00185610149002e00180a5001e001c07781230022002c04f81068017000c052800f000e00140828103002a03e400596b92aa604c4bc681128017002c00a80f90192004400180a5001e001c0028105020619c4067887300260b6c09883592f1a044c2e781a70c2245c49808ba8802700140828103000602940038671019e21cc00580f1003a04ac00780170025002e064800f000a041401280950006029409a81950015005e33881bf0442088c303813116460b140b24013971a29440094015a882003a008c005007d003e0028105004a00049598005020a) (ReplayFast.packedGroup 2 0x40c00880cf10e6002c00780070006029400a847d037e0b6c431842d06b61c54591401581f2040c00880cf0c9a004c083801d0256002c2a48007000a0414012809500060294098898b032a0d64711978d124a044c4b081a715662c245cf83cd04365b32008c0130016000c052800f000e00140828025012a)) (q (ReplayFast.packedGroup 1 0x7494b800d275a006c098810701f2062ca678028800b00040028105004a4acc0788013000a003c00180a501de048c1378013020e00740958005020a) (ReplayFast.packedGroup 0 0x2001401a801901be00240548003014a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41912 : (runProg 6 (evenMask 217) (s41912,get4 s41912 0) p41912).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [4, 32] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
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
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h7 h8 h21 h22 h52 h71 h85 h98 h102 h104 h108
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s41912 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3075,Z7008,(R u1 Z3 1)⟩,⟨Z783,Z3817,(R (R Z7802 u104 104) u108 108),Z783⟩,⟨(R Z1526 u22 22),Z5205,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2362,Z5860,Z2362,Z2362⟩⟩,⟨⟨(R Z190 u72 72),Z3245,(R (R Z7094 u7 7) u71 71),(R Z190 u72 72)⟩,⟨(R u27 Z947 27),Z4290,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1648,Z5388,Z1648,Z1648⟩,⟨(R u121 Z2519 121),(R (R Z6122 u7 7) u71 71),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R u27 Z518 27),Z3337,Z7236,(R u27 Z518 27)⟩,⟨Z1181,Z4726,Z1181,Z1181⟩,⟨(R u101 Z1903 101),(R Z5504 u22 22),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u101 Z2734 101),Z6656,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z678,Z3591,Z7442,Z678⟩,⟨(R u27 Z1377 27),(R Z5093 u22 22),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2221 u108 108),Z5725,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u52 Z2872 52),Z6875,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z3138 121),Z7030,(R u65 Z25 65)⟩,⟨Z816,Z3861,Z816,Z816⟩,⟨Z1546,Z5288,Z1546,Z1546⟩,⟨Z2395,Z5974,Z2395,Z2395⟩⟩,⟨⟨(R u8 Z367 8),Z3270,(R (R Z7126 u7 7) u71 71),(R u8 Z367 8)⟩,⟨(R u52 Z1002 52),Z4442,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z5415,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2585,(R (R Z6146 u7 7) u71 71),Z2585,Z2585⟩⟩,⟨⟨Z566,Z3415,Z7295,Z566⟩,⟨Z1228,(R Z4964 u22 22),Z1228,Z1228⟩,⟨(R u101 Z1996 101),Z5595,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2790,(R (R Z6733 u7 7) u71 71),Z2790,Z2790⟩⟩,⟨⟨Z698,Z3644,(R Z7540 u104 104),Z698⟩,⟨Z1394,Z5121,Z1394,Z1394⟩,⟨Z2240,Z5764,Z2240,Z2240⟩,⟨(R u57 Z2917 57),Z6902,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3180,(R (R Z7053 u7 7) u71 71),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z878 u85 85),Z3890,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1572 27),(R Z5324 u22 22),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2435,Z6046,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z443 65),Z3289,(R (R (R Z7153 u7 7) u71 71) u108 108),(R u65 Z443 65)⟩,⟨(R Z1040 u116 116),Z4538,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1813 u97 97),(R Z5452 u22 22),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u52 Z2649 52),Z6246,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨Z605,Z3458,Z7338,Z605⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5021,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2100 121),Z5648,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2824,(R Z6756 u104 104),Z2824,Z2824⟩⟩,⟨⟨Z714,Z3697,(R Z7661 u104 104),Z714⟩,⟨(R u91 Z1426 91),Z5154,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2291 37),Z5797,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2944 121),Z6927,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3203,(R (R (R Z7074 u7 7) u71 71) u104 104),(R Z139 u71 71)⟩,⟨Z921,Z4166,Z921,Z921⟩,⟨Z1625,Z5360,Z1625,Z1625⟩,⟨Z2452,Z6096,Z2452,Z2452⟩⟩,⟨⟨Z489,Z3307,(R Z7180 u104 104),Z489⟩,⟨Z1139,Z4658,Z1139,Z1139⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R Z5481 u22 22),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R u52 Z2666 52),Z6476,(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨(R Z639 u5 5),Z3524,(R Z7375 u104 104),(R Z639 u5 5)⟩,⟨Z1332,Z5057,Z1332,Z1332⟩,⟨(R u98 Z2161 98),Z5683,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨Z2856,(R Z6799 u108 108),Z2856,Z2856⟩⟩,⟨⟨(R Z749 u7 7),Z3753,(R (R Z7769 u104 104) u108 108),(R Z749 u7 7)⟩,⟨Z1496,Z5177,Z1496,Z1496⟩,⟨Z2333,Z5835,Z2333,Z2333⟩,⟨(R u121 Z2979 121),Z6957,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3102 u108 108) u116 116),(R Z7014 u104 104),(R u1 Z9 1)⟩,⟨(R u8 Z791 8),Z3823,(R Z7810 u104 104),(R u8 Z791 8)⟩,⟨Z1530,(R Z5215 u22 22),Z1530,Z1530⟩,⟨Z2374,Z5869,Z2374,Z2374⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3257,(R (R (R Z7111 u7 7) u71 71) u108 108),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z970 91),(R Z4326 u22 22),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1652,Z5397,Z1652,Z1652⟩,⟨(R Z2537 u97 97),(R (R Z6126 u7 7) u71 71),(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨(R u27 Z531 27),Z3353,(R Z7257 u104 104),(R u27 Z531 27)⟩,⟨(R (R Z1197 u71 71) u85 85),Z4908,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u37 Z1909 37),(R Z5508 u22 22),(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2753,Z6717,Z2753,Z2753⟩⟩,⟨⟨Z682,Z3599,Z7474,Z682⟩,⟨(R u91 Z1381 91),(R Z5099 u22 22),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2227,Z5735,Z2227,Z2227⟩,⟨(R u52 Z2876 52),(R (R Z6887 u7 7) u71 71),(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z3149 121),(R (R Z7038 u7 7) u71 71),(R u65 Z31 65)⟩,⟨(R Z825 u72 72),Z3868,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1550,Z5301,Z1550,Z1550⟩,⟨Z2404,(R Z5998 u104 104),Z2404,Z2404⟩⟩,⟨⟨(R u8 Z371 8),Z3274,(R (R Z7139 u7 7) u71 71),(R u8 Z371 8)⟩,⟨Z1010,Z4458,Z1010,Z1010⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R Z5426 u22 22),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2594,(R (R Z6152 u7 7) u71 71),Z2594,Z2594⟩⟩,⟨⟨Z578,Z3432,Z7304,Z578⟩,⟨Z1236,Z4986,Z1236,Z1236⟩,⟨(R u8 Z2021 8),Z5612,(R u8 Z2021 8),(R u8 Z2021 8)⟩,⟨(R Z2800 u102 102),(R (R Z6739 u7 7) u71 71),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z702,Z3661,(R Z7546 u108 108),Z702⟩,⟨(R u27 Z1398 27),Z5126,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2244,Z5775,Z2244,Z2244⟩,⟨(R u121 Z2932 121),(R Z6909 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3187,(R (R Z7059 u7 7) u71 71),(R u65 Z69 65)⟩,⟨(R Z905 u22 22),Z4074,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u91 Z1586 91),Z5334,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2439,Z6058,Z2439,Z2439⟩⟩,⟨⟨Z459,Z3294,(R (R Z7158 u7 7) u71 71),Z459⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z4566,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨Z1818,(R Z5463 u22 22),Z1818,Z1818⟩,⟨(R u52 Z2654 52),Z6272,(R u52 Z2654 52),(R u52 Z2654 52)⟩⟩,⟨⟨(R Z614 u108 108),Z3488,Z7347,(R Z614 u108 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5026,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2117,Z5656,Z2117,Z2117⟩,⟨Z2834,Z6767,Z2834,Z2834⟩⟩,⟨⟨Z718,Z3727,(R Z7667 u108 108),Z718⟩,⟨(R u91 Z1430 91),Z5161,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2304 101),Z5805,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2949 57),Z6935,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨Z149,Z3207,(R (R Z7079 u7 7) u71 71),Z149⟩,⟨Z925,Z4182,Z925,Z925⟩,⟨Z1630,Z5368,Z1630,Z1630⟩,⟨Z2459,(R (R Z6104 u7 7) u71 71),Z2459,Z2459⟩⟩,⟨⟨Z498,Z3311,Z7185,Z498⟩,⟨(R Z1143 u85 85),Z4670,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1876 37),(R Z5489 u22 22),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u52 Z2672 52),(R Z6576 u108 108),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z665,Z3539,(R Z7381 u108 108),Z665⟩,⟨Z1350,Z5072,Z1350,Z1350⟩,⟨Z2170,Z5688,Z2170,Z2170⟩,⟨(R u52 Z2860 52),Z6823,(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨Z757,Z3761,(R Z7774 u104 104),Z757⟩,⟨Z1501,Z5181,Z1501,Z1501⟩,⟨Z2343,Z5841,Z2343,Z2343⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6976,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z3112 57),(R Z7019 u108 108),(R u1 Z16 1)⟩,⟨Z800,Z3833,(R Z7820 u108 108),Z800⟩,⟨Z1535,(R Z5221 u22 22),Z1535,Z1535⟩,⟨(R Z2380 u102 102),(R (R Z5883 u7 7) u71 71),(R Z2380 u102 102),(R Z2380 u102 102)⟩⟩,⟨⟨(R (R Z272 u5 5) u22 22),Z3262,(R (R Z7116 u7 7) u71 71),(R (R Z272 u5 5) u22 22)⟩,⟨(R u91 Z979 91),(R Z4355 u22 22),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1656,Z5403,Z1656,Z1656⟩,⟨(R u52 Z2552 52),(R (R Z6136 u7 7) u71 71),(R u52 Z2552 52),(R u52 Z2552 52)⟩⟩,⟨⟨(R u91 Z548 91),Z3376,(R Z7266 u104 104),(R u91 Z548 91)⟩,⟨Z1206,Z4948,Z1206,Z1206⟩,⟨Z1958,Z5562,Z1958,Z1958⟩,⟨(R Z2777 u22 22),(R Z6724 u108 108),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z686,Z3613,Z7506,Z686⟩,⟨(R u91 Z1385 91),Z5104,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2231,Z5747,Z2231,Z2231⟩,⟨Z2887,(R (R (R Z6893 u7 7) u71 71) u104 104),Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3161,(R (R Z7044 u7 7) u71 71),(R u1 Z37 1)⟩,⟨(R Z829 u72 72),Z3876,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1558 27),Z5311,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2418,(R (R Z6030 u7 7) u71 71),Z2418,Z2418⟩⟩,⟨⟨(R u8 (R Z378 u7 7) 8),Z3278,(R (R Z7144 u7 7) u71 71),(R u8 (R Z378 u7 7) 8)⟩,⟨Z1026,Z4486,Z1026,Z1026⟩,⟨Z1787,(R Z5439 u22 22),Z1787,Z1787⟩,⟨Z2632,(R (R Z6160 u7 7) u71 71),Z2632,Z2632⟩⟩,⟨⟨Z588,Z3439,(R Z7312 u104 104),Z588⟩,⟨Z1245,Z4991,Z1245,Z1245⟩,⟨(R u8 Z2030 8),Z5628,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨(R Z2805 u102 102),(R (R Z6743 u7 7) u71 71),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z706,Z3668,(R Z7635 u104 104),Z706⟩,⟨(R u27 Z1402 27),Z5140,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2249,Z5783,Z2249,Z2249⟩,⟨(R u121 Z2936 121),Z6914,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3195,(R (R Z7063 u7 7) u71 71),(R u1 Z92 1)⟩,⟨(R Z909 u22 22),(R Z4130 u22 22),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u91 Z1596 91),Z5338,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2443,(R Z6070 u104 104),Z2443,Z2443⟩⟩,⟨⟨Z478,Z3299,(R (R Z7164 u7 7) u71 71),Z478⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4598,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u52 Z1826 52),(R Z5469 u22 22),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u52 Z2658 52),Z6354,(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨Z618,Z3495,Z7364,Z618⟩,⟨Z1307,Z5035,Z1307,Z1307⟩,⟨Z2130,Z5670,Z2130,Z2130⟩,⟨Z2840,Z6774,Z2840,Z2840⟩⟩,⟨⟨Z722,Z3742,Z7675,Z722⟩,⟨Z1457,Z5168,Z1457,Z1457⟩,⟨(R u101 Z2313 101),Z5814,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2955 57),Z6943,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨Z175,Z3211,(R (R Z7084 u7 7) u71 71),Z175⟩,⟨Z930,Z4210,Z930,Z930⟩,⟨Z1636,Z5377,Z1636,Z1636⟩,⟨Z2477,(R (R Z6110 u7 7) u71 71),Z2477,Z2477⟩⟩,⟨⟨Z504,Z3315,Z7209,Z504⟩,⟨Z1147,Z4686,Z1147,Z1147⟩,⟨(R u37 Z1883 37),(R Z5493 u22 22),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u37 Z2706 37),(R Z6610 u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z670,Z3566,Z7387,Z670⟩,⟨Z1354,Z5079,Z1354,Z1354⟩,⟨Z2179,Z5695,Z2179,Z2179⟩,⟨(R u52 Z2864 52),Z6833,(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨(R Z771 u71 71),Z3795,(R Z7780 u108 108),(R Z771 u71 71)⟩,⟨Z1507,Z5188,Z1507,Z1507⟩,⟨Z2351,Z5847,Z2351,Z2351⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6986,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u57 Z3124 57),Z7024,(R u65 Z20 65)⟩,⟨Z809,Z3841,Z7836,Z809⟩,⟨Z1540,Z5255,Z1540,Z1540⟩,⟨Z2388,(R (R Z5960 u7 7) u71 71),Z2388,Z2388⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3266,(R (R (R Z7121 u7 7) u71 71) u108 108),(R (R Z297 u72 72) u102 102)⟩,⟨Z989,Z4398,Z989,Z989⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5409,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u98 Z2573 98),(R (R (R Z6140 u7 7) u71 71) u104 104),(R u98 Z2573 98),(R u98 Z2573 98)⟩⟩,⟨⟨(R u91 Z557 91),Z3394,(R Z7271 u104 104),(R u91 Z557 91)⟩,⟨(R u8 Z1211 8),(R Z4959 u22 22),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u37 Z1969 37),Z5582,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2781,Z6729,Z2781,Z2781⟩⟩,⟨⟨Z690,Z3617,(R Z7532 u108 108),Z690⟩,⟨(R u91 Z1390 91),Z5116,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2235,Z5751,Z2235,Z2235⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z6898 u7 7) u71 71),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3173,(R (R Z7048 u7 7) u71 71),(R u1 Z43 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z3882,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u27 Z1565 27),(R Z5320 u22 22),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2431,Z6036,Z2431,Z2431⟩⟩,⟨⟨(R u1 Z415 1),Z3282,(R (R (R Z7149 u7 7) u71 71) u104 104),(R u1 Z415 1)⟩,⟨Z1036,Z4506,Z1036,Z1036⟩,⟨Z1800,(R Z5446 u22 22),Z1800,Z1800⟩,⟨(R Z2642 u116 116),(R (R Z6168 u7 7) u71 71),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨Z593,Z3446,Z7334,Z593⟩,⟨(R Z1251 u72 72),Z5013,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u57 Z2076 57),Z5636,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2811,Z6748,Z2811,Z2811⟩⟩,⟨⟨Z710,Z3691,Z7655,Z710⟩,⟨(R u91 Z1422 91),Z5149,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2284 37),Z5790,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2940 121),Z6921,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3199,(R (R Z7068 u7 7) u71 71),(R u65 Z117 65)⟩,⟨Z914,Z4150,Z914,Z914⟩,⟨Z1606,Z5349,Z1606,Z1606⟩,⟨Z2448,Z6080,Z2448,Z2448⟩⟩,⟨⟨Z483,Z3303,(R (R Z7171 u7 7) u71 71),Z483⟩,⟨Z1135,Z4626,Z1135,Z1135⟩,⟨Z1836,(R Z5477 u22 22),Z1836,Z1836⟩,⟨(R u52 Z2662 52),Z6450,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨Z624,Z3517,(R (R Z7370 u104 104) u108 108),Z624⟩,⟨Z1324,Z5051,Z1324,Z1324⟩,⟨(R u98 Z2148 98),Z5675,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z2852,(R Z6786 u108 108),Z2852,Z2852⟩⟩,⟨⟨Z727,Z3747,Z7703,Z727⟩,⟨Z1477,Z5173,Z1477,Z1477⟩,⟨(R u101 Z2322 101),Z5824,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2975 121),(R Z6951 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨Z182,Z3234,(R (R Z7089 u7 7) u71 71),Z182⟩,⟨Z934,Z4242,Z934,Z934⟩,⟨Z1643,Z5383,Z1643,Z1643⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z6114 u7 7) u71 71),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩⟩,⟨⟨Z509,Z3323,(R Z7231 u108 108),Z509⟩,⟨Z1157,Z4711,Z1157,Z1157⟩,⟨(R u101 Z1896 101),(R Z5499 u22 22),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z6624 u104 104),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z674,Z3574,Z7428,Z674⟩,⟨Z1358,Z5084,Z1358,Z1358⟩,⟨Z2214,Z5704,Z2214,Z2214⟩,⟨Z2868,(R (R Z6856 u104 104) u108 108),Z2868,Z2868⟩⟩,⟨⟨(R Z776 u71 71),Z3811,(R (R Z7797 u104 104) u108 108),(R Z776 u71 71)⟩,⟨Z1516,Z5192,Z1516,Z1516⟩,⟨Z2355,Z5851,Z2355,Z2355⟩,⟨Z3052,Z7003,Z3052,Z3052⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3099 u108 108) u116 116),(R (R Z7009 u104 104) u108 108),(R u1 Z5 1)⟩,⟨(R u8 Z785 8),Z3818,(R Z7803 u104 104),(R u8 Z785 8)⟩,⟨Z1527,Z5206,Z1527,Z1527⟩,⟨Z2367,Z5863,Z2367,Z2367⟩⟩,⟨⟨Z191,Z3246,(R (R Z7107 u7 7) u71 71),Z191⟩,⟨(R u27 Z954 27),Z4298,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1649,Z5390,Z1649,Z1649⟩,⟨(R u121 Z2523 121),(R (R Z6123 u7 7) u71 71),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u27 Z522 27),Z3339,Z7239,(R u27 Z522 27)⟩,⟨Z1183,Z4727,Z1183,Z1183⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),(R Z5505 u22 22),(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨(R u101 Z2738 101),Z6664,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z679,Z3595,(R Z7462 u104 104),Z679⟩,⟨(R u91 Z1378 91),(R Z5095 u22 22),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2224,Z5728,Z2224,Z2224⟩,⟨Z2873,(R (R Z6884 u7 7) u71 71),Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z3142 121),Z7035,(R u65 Z26 65)⟩,⟨Z819,Z3863,Z819,Z819⟩,⟨Z1547,Z5292,Z1547,Z1547⟩,⟨Z2401,Z5984,Z2401,Z2401⟩⟩,⟨⟨(R u8 Z368 8),Z3271,(R (R Z7127 u7 7) u71 71),(R u8 Z368 8)⟩,⟨(R u52 Z1004 52),Z4446,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z5416,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R u98 Z2586 98),(R (R Z6147 u7 7) u71 71),(R u98 Z2586 98),(R u98 Z2586 98)⟩⟩,⟨⟨Z569,Z3417,Z7296,Z569⟩,⟨Z1229,(R Z4965 u22 22),Z1229,Z1229⟩,⟨(R u101 Z1998 101),Z5601,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2792,(R (R Z6734 u7 7) u71 71),Z2792,Z2792⟩⟩,⟨⟨Z699,Z3645,(R Z7541 u104 104),Z699⟩,⟨(R u27 Z1395 27),Z5122,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2241,Z5765,Z2241,Z2241⟩,⟨(R u57 Z2929 57),Z6905,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3181,(R (R Z7054 u7 7) u71 71),(R u65 Z66 65)⟩,⟨Z883,Z3891,Z883,Z883⟩,⟨(R u91 Z1580 91),(R Z5325 u22 22),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2436,Z6048,Z2436,Z2436⟩⟩,⟨⟨(R u65 Z447 65),Z3290,(R (R (R Z7155 u7 7) u71 71) u108 108),(R u65 Z447 65)⟩,⟨(R Z1041 u116 116),Z4542,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z1814 u97 97),(R Z5460 u22 22),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u52 Z2651 52),Z6248,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨Z608,Z3460,Z7340,Z608⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5022,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2102 121),Z5649,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2827,(R Z6757 u108 108),Z2827,Z2827⟩⟩,⟨⟨Z715,Z3708,(R Z7662 u104 104),Z715⟩,⟨(R u91 Z1427 91),Z5158,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 Z2294 37),Z5798,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2945 121),Z6929,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨Z141,Z3204,(R (R (R Z7075 u7 7) u71 71) u108 108),Z141⟩,⟨Z922,Z4170,Z922,Z922⟩,⟨Z1627,Z5361,Z1627,Z1627⟩,⟨Z2453,Z6100,Z2453,Z2453⟩⟩,⟨⟨Z492,Z3308,(R Z7181 u108 108),Z492⟩,⟨Z1140,Z4662,Z1140,Z1140⟩,⟨(R u37 Z1873 37),(R Z5484 u22 22),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u52 Z2667 52),Z6512,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R Z640 u5 5),Z3525,(R Z7376 u104 104),(R Z640 u5 5)⟩,⟨Z1344,Z5065,Z1344,Z1344⟩,⟨Z2162,Z5684,Z2162,Z2162⟩,⟨Z2857,Z6803,Z2857,Z2857⟩⟩,⟨⟨Z751,Z3754,(R Z7770 u104 104),Z751⟩,⟨(R Z1498 u85 85),Z5178,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2339,Z5836,Z2339,Z2339⟩,⟨(R u121 Z2980 121),Z6973,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3103 u108 108) u116 116),(R Z7015 u104 104),(R u1 Z10 1)⟩,⟨(R u8 Z792 8),Z3824,(R Z7811 u104 104),(R u8 Z792 8)⟩,⟨Z1531,(R Z5218 u22 22),Z1531,Z1531⟩,⟨(R Z2376 u102 102),Z5870,(R Z2376 u102 102),(R Z2376 u102 102)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3258,(R (R Z7112 u7 7) u71 71),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z971 91),(R Z4342 u22 22),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1653,Z5399,Z1653,Z1653⟩,⟨Z2541,(R (R Z6127 u7 7) u71 71),Z2541,Z2541⟩⟩,⟨⟨(R u91 Z541 91),Z3372,Z7259,(R u91 Z541 91)⟩,⟨(R (R Z1198 u71 71) u85 85),Z4910,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u37 Z1913 37),Z5514,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2774,Z6719,Z2774,Z2774⟩⟩,⟨⟨Z683,Z3601,Z7478,Z683⟩,⟨(R u91 Z1382 91),(R Z5100 u22 22),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2228,Z5736,Z2228,Z2228⟩,⟨(R u52 Z2877 52),(R (R Z6889 u7 7) u71 71),(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R u121 Z3150 121),(R (R Z7039 u7 7) u71 71),(R (R u65 Z34 65) u97 97)⟩,⟨Z826,Z3873,Z826,Z826⟩,⟨Z1551,Z5307,Z1551,Z1551⟩,⟨Z2411,Z6006,Z2411,Z2411⟩⟩,⟨⟨(R u8 Z372 8),Z3275,(R (R Z7140 u7 7) u71 71),(R u8 Z372 8)⟩,⟨Z1016,Z4462,Z1016,Z1016⟩,⟨Z1765,(R Z5427 u22 22),Z1765,Z1765⟩,⟨(R u52 Z2597 52),(R (R Z6157 u7 7) u71 71),(R u52 Z2597 52),(R u52 Z2597 52)⟩⟩,⟨⟨Z580,Z3433,Z7305,Z580⟩,⟨Z1238,Z4987,Z1238,Z1238⟩,⟨(R u8 Z2026 8),Z5613,(R u8 Z2026 8),(R u8 Z2026 8)⟩,⟨(R Z2802 u102 102),(R (R (R Z6740 u7 7) u71 71) u104 104),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z703,Z3663,(R Z7550 u108 108),Z703⟩,⟨(R u27 Z1399 27),Z5129,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2245,Z5776,Z2245,Z2245⟩,⟨(R u121 Z2933 121),(R Z6910 u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3192,(R (R (R Z7060 u7 7) u71 71) u104 104),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z906 u22 22),Z4094,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u91 Z1590 91),Z5335,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2440,Z6060,Z2440,Z2440⟩⟩,⟨⟨Z471,Z3295,(R (R Z7160 u7 7) u71 71),Z471⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z4574,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨Z1823,(R Z5465 u22 22),Z1823,Z1823⟩,⟨(R u52 Z2655 52),Z6276,(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R Z615 u108 108),Z3489,Z7350,(R Z615 u108 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5029,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2118,Z5659,Z2118,Z2118⟩,⟨Z2836,Z6768,Z2836,Z2836⟩⟩,⟨⟨Z719,Z3729,(R Z7670 u108 108),Z719⟩,⟨Z1446,Z5162,Z1446,Z1446⟩,⟨(R u101 Z2307 101),Z5807,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2950 57),(R Z6938 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3208,(R (R Z7080 u7 7) u71 71),(R u8 Z152 8)⟩,⟨Z926,Z4183,Z926,Z926⟩,⟨Z1631,Z5369,Z1631,Z1631⟩,⟨Z2464,(R (R Z6106 u7 7) u71 71),Z2464,Z2464⟩⟩,⟨⟨Z499,Z3312,Z7191,Z499⟩,⟨(R Z1144 u85 85),Z4674,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1879 37),(R Z5490 u22 22),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u52 Z2673 52),(R (R Z6602 u104 104) u108 108),(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨Z666,Z3543,(R Z7382 u108 108),Z666⟩,⟨Z1351,(R Z5073 u22 22),Z1351,Z1351⟩,⟨Z2172,Z5690,Z2172,Z2172⟩,⟨Z2861,Z6824,Z2861,Z2861⟩⟩,⟨⟨Z760,Z3763,(R Z7775 u104 104),Z760⟩,⟨Z1503,Z5183,Z1503,Z1503⟩,⟨Z2345,Z5843,Z2345,Z2345⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6977,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z3116 57),(R Z7020 u108 108),(R u1 Z17 1)⟩,⟨Z804,Z3835,(R Z7822 u108 108),Z804⟩,⟨Z1537,Z5242,Z1537,Z1537⟩,⟨(R Z2381 u102 102),Z5954,(R Z2381 u102 102),(R Z2381 u102 102)⟩⟩,⟨⟨(R Z294 u72 72),Z3263,(R (R Z7117 u7 7) u71 71),(R Z294 u72 72)⟩,⟨(R u91 Z980 91),(R Z4358 u22 22),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1657,Z5404,Z1657,Z1657⟩,⟨(R u52 Z2554 52),(R (R (R Z6137 u7 7) u71 71) u104 104),(R u52 Z2554 52),(R u52 Z2554 52)⟩⟩,⟨⟨(R u91 Z550 91),Z3378,(R Z7267 u104 104),(R u91 Z550 91)⟩,⟨(R u8 Z1207 8),(R Z4954 u22 22),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u37 Z1959 37),Z5568,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2778 u22 22),Z6725,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z687,Z3614,Z7513,Z687⟩,⟨(R u91 Z1387 91),Z5109,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2232,Z5748,Z2232,Z2232⟩,⟨Z2889,(R (R (R Z6894 u7 7) u71 71) u108 108),Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3167,(R (R (R Z7045 u7 7) u71 71) u104 104),(R u1 Z38 1)⟩,⟨Z830,Z3879,Z830,Z830⟩,⟨(R u27 Z1559 27),(R Z5313 u22 22),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2427,(R (R Z6031 u7 7) u71 71),Z2427,Z2427⟩⟩,⟨⟨Z406,Z3279,(R (R (R (R Z7145 u7 7) u71 71) u104 104) u108 108),Z406⟩,⟨Z1027,Z4490,Z1027,Z1027⟩,⟨Z1788,(R Z5440 u22 22),Z1788,Z1788⟩,⟨Z2633,(R (R Z6162 u7 7) u71 71),Z2633,Z2633⟩⟩,⟨⟨Z589,Z3441,(R Z7313 u108 108),Z589⟩,⟨(R Z1248 u72 72),Z4994,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u8 Z2031 8),Z5629,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2806,(R (R Z6745 u7 7) u71 71),Z2806,Z2806⟩⟩,⟨⟨Z707,Z3670,(R Z7652 u104 104),Z707⟩,⟨(R u27 Z1403 27),Z5144,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2276,Z5784,Z2276,Z2276⟩,⟨(R u121 Z2937 121),Z6915,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3196,(R (R Z7065 u7 7) u71 71),(R u1 Z103 1)⟩,⟨Z910,(R Z4131 u22 22),Z910,Z910⟩,⟨(R u91 Z1597 91),Z5340,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2444,(R Z6072 u104 104),Z2444,Z2444⟩⟩,⟨⟨Z480,Z3300,(R (R Z7165 u7 7) u71 71),Z480⟩,⟨Z1132,Z4610,Z1132,Z1132⟩,⟨Z1827,(R Z5470 u22 22),Z1827,Z1827⟩,⟨(R u52 Z2659 52),Z6356,(R u52 Z2659 52),(R u52 Z2659 52)⟩⟩,⟨⟨Z619,Z3496,Z7365,Z619⟩,⟨Z1319,Z5038,Z1319,Z1319⟩,⟨Z2133,Z5672,Z2133,Z2133⟩,⟨Z2841,Z6776,Z2841,Z2841⟩⟩,⟨⟨Z723,Z3743,Z7676,Z723⟩,⟨(R u21 Z1461 21),Z5169,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u101 Z2316 101),Z5817,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2956 57),Z6944,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨Z176,Z3219,(R (R Z7086 u7 7) u71 71),Z176⟩,⟨Z931,Z4222,Z931,Z931⟩,⟨Z1640,Z5378,Z1640,Z1640⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z6111 u7 7) u71 71),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩⟩,⟨⟨Z506,Z3316,Z7212,Z506⟩,⟨Z1148,Z4690,Z1148,Z1148⟩,⟨(R u37 Z1885 37),(R Z5494 u22 22),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2708 37),(R Z6612 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z671,Z3569,Z7389,Z671⟩,⟨Z1355,Z5081,Z1355,Z1355⟩,⟨Z2193,Z5700,Z2193,Z2193⟩,⟨(R u52 Z2865 52),(R Z6848 u104 104),(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨(R Z772 u71 71),Z3797,Z7784,(R Z772 u71 71)⟩,⟨Z1510,Z5189,Z1510,Z1510⟩,⟨Z2352,Z5848,Z2352,Z2352⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6990,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z3132 121),Z7025,(R u65 Z21 65)⟩,⟨Z810,Z3854,Z810,Z810⟩,⟨Z1541,Z5278,Z1541,Z1541⟩,⟨Z2389,Z5962,Z2389,Z2389⟩⟩,⟨⟨(R u8 Z364 8),Z3267,(R (R Z7122 u7 7) u71 71),(R u8 Z364 8)⟩,⟨(R u52 Z993 52),Z4422,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5410,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2574,(R (R (R Z6142 u7 7) u71 71) u108 108),Z2574,Z2574⟩⟩,⟨⟨(R u91 Z558 91),Z3395,(R Z7272 u108 108),(R u91 Z558 91)⟩,⟨(R u8 Z1218 8),(R Z4961 u22 22),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u37 Z1970 37),Z5584,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2784,Z6730,Z2784,Z2784⟩⟩,⟨⟨Z691,Z3619,Z7533,Z691⟩,⟨(R u91 Z1391 91),Z5118,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2236,Z5752,Z2236,Z2236⟩,⟨(R (R Z2908 u104 104) u116 116),(R (R Z6899 u7 7) u71 71),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3174,(R (R Z7050 u7 7) u71 71),(R u65 Z62 65)⟩,⟨(R u65 Z859 65),Z3883,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1566 27),(R Z5321 u22 22),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2432,Z6038,Z2432,Z2432⟩⟩,⟨⟨(R u65 Z434 65),Z3283,(R (R (R Z7150 u7 7) u71 71) u104 104),(R u65 Z434 65)⟩,⟨(R Z1037 u116 116),Z4510,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1801,(R Z5447 u22 22),Z1801,Z1801⟩,⟨(R Z2644 u116 116),Z6186,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨Z596,Z3447,(R Z7335 u104 104),Z596⟩,⟨(R Z1252 u72 72),Z5014,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2086,Z5643,Z2086,Z2086⟩,⟨Z2815,Z6749,Z2815,Z2815⟩⟩,⟨⟨Z711,Z3692,Z7657,Z711⟩,⟨(R u91 Z1423 91),Z5150,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2285 37),Z5792,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2941 121),Z6923,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3200,(R (R Z7070 u7 7) u71 71),(R u65 Z118 65)⟩,⟨Z916,Z4154,Z916,Z916⟩,⟨Z1620,Z5354,Z1620,Z1620⟩,⟨Z2449,Z6084,Z2449,Z2449⟩⟩,⟨⟨Z484,Z3304,(R (R Z7172 u7 7) u71 71),Z484⟩,⟨Z1136,Z4634,Z1136,Z1136⟩,⟨(R u52 Z1837 52),(R Z5478 u22 22),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 Z2663 52),(R Z6462 u104 104),(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨Z628,Z3519,(R Z7371 u104 104),Z628⟩,⟨Z1329,Z5052,Z1329,Z1329⟩,⟨Z2150,Z5676,Z2150,Z2150⟩,⟨Z2853,Z6790,Z2853,Z2853⟩⟩,⟨⟨Z728,Z3749,(R Z7712 u108 108),Z728⟩,⟨Z1483,Z5174,Z1483,Z1483⟩,⟨Z2325,Z5828,Z2325,Z2325⟩,⟨(R u121 Z2976 121),(R Z6952 u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨Z187,Z3237,(R (R Z7090 u7 7) u71 71),Z187⟩,⟨Z935,Z4246,Z935,Z935⟩,⟨Z1644,Z5384,Z1644,Z1644⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z6115 u7 7) u71 71),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩⟩,⟨⟨Z510,Z3325,Z7232,Z510⟩,⟨(R u21 Z1161 21),Z4714,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z1897 101),(R Z5500 u22 22),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z6626 u104 104),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z675,Z3575,Z7429,Z675⟩,⟨(R u27 Z1363 27),Z5085,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2217 u108 108),Z5705,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2869,(R Z6857 u104 104),Z2869,Z2869⟩⟩,⟨⟨Z777,Z3813,(R (R Z7798 u104 104) u108 108),Z777⟩,⟨Z1519,Z5196,Z1519,Z1519⟩,⟨Z2356,Z5853,Z2356,Z2356⟩,⟨(R u52 Z3066 52),Z7004,(R u52 Z3066 52),(R u52 Z3066 52)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3100 u116 116),(R Z7010 u104 104),(R u1 Z6 1)⟩,⟨(R u8 Z786 8),Z3820,(R Z7805 u104 104),(R u8 Z786 8)⟩,⟨Z1528,(R Z5213 u22 22),Z1528,Z1528⟩,⟨Z2368,Z5864,Z2368,Z2368⟩⟩,⟨⟨(R Z192 u72 72),Z3247,(R (R Z7109 u7 7) u71 71),(R Z192 u72 72)⟩,⟨(R u91 Z964 91),(R Z4314 u22 22),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1650,Z5393,Z1650,Z1650⟩,⟨(R u121 Z2525 121),(R (R Z6124 u7 7) u71 71),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u27 Z528 27),Z3341,(R Z7241 u108 108),(R u27 Z528 27)⟩,⟨(R (R Z1195 u71 71) u85 85),Z4730,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u37 Z1907 37),(R Z5506 u22 22),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R u101 Z2740 101),(R (R Z6713 u7 7) u71 71),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z680,Z3596,(R Z7468 u108 108),Z680⟩,⟨(R u91 Z1379 91),(R Z5097 u22 22),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2225,Z5729,Z2225,Z2225⟩,⟨Z2874,(R (R Z6885 u7 7) u71 71),Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u121 Z3143 121),Z7036,(R u65 Z28 65)⟩,⟨Z822,Z3864,Z822,Z822⟩,⟨Z1548,Z5294,Z1548,Z1548⟩,⟨Z2402,Z5986,Z2402,Z2402⟩⟩,⟨⟨(R u8 Z369 8),Z3272,(R (R (R Z7137 u7 7) u71 71) u104 104),(R u8 Z369 8)⟩,⟨(R u52 Z1005 52),Z4454,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z5417,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R u98 Z2587 98),(R (R Z6148 u7 7) u71 71),(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨Z576,Z3418,(R Z7300 u108 108),Z576⟩,⟨Z1231,Z4978,Z1231,Z1231⟩,⟨(R (R Z2009 u71 71) u104 104),Z5604,(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨Z2794,(R (R Z6736 u7 7) u71 71),Z2794,Z2794⟩⟩,⟨⟨Z700,Z3647,(R Z7543 u104 104),Z700⟩,⟨(R u27 Z1396 27),Z5123,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2242,Z5770,Z2242,Z2242⟩,⟨(R u121 Z2930 121),Z6906,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3184,(R (R Z7056 u7 7) u71 71),(R u65 Z67 65)⟩,⟨Z887,Z3951,Z887,Z887⟩,⟨(R u91 Z1584 91),Z5328,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2437,Z6054,Z2437,Z2437⟩⟩,⟨⟨(R u65 Z450 65),Z3291,(R (R (R Z7156 u7 7) u71 71) u108 108),(R u65 Z450 65)⟩,⟨(R u21 Z1053 21),Z4546,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R Z1815 u97 97),(R Z5461 u22 22),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u52 Z2652 52),Z6252,(R u52 Z2652 52),(R u52 Z2652 52)⟩⟩,⟨⟨Z612,Z3463,Z7341,Z612⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5023,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u121 Z2106 121),Z5650,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2829,Z6761,Z2829,Z2829⟩⟩,⟨⟨Z716,Z3716,(R Z7664 u104 104),Z716⟩,⟨(R u91 Z1428 91),Z5159,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2296 37),Z5799,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z2946,Z6930,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3205,(R (R Z7076 u7 7) u71 71),(R u8 Z146 8)⟩,⟨Z923,Z4175,Z923,Z923⟩,⟨Z1628,Z5362,Z1628,Z1628⟩,⟨Z2454,(R (R Z6101 u7 7) u71 71),Z2454,Z2454⟩⟩,⟨⟨Z495,Z3309,Z7182,Z495⟩,⟨Z1141,Z4663,Z1141,Z1141⟩,⟨(R u37 Z1874 37),(R Z5485 u22 22),(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨(R u52 Z2668 52),(R Z6570 u104 104),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R Z642 u5 5),Z3536,(R Z7377 u108 108),(R Z642 u5 5)⟩,⟨Z1345,Z5066,Z1345,Z1345⟩,⟨(R u98 Z2163 98),Z5685,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨Z2858,(R Z6821 u104 104),Z2858,Z2858⟩⟩,⟨⟨Z753,Z3756,(R Z7771 u104 104),Z753⟩,⟨(R Z1499 u85 85),Z5179,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2341,Z5838,Z2341,Z2341⟩,⟨(R u121 Z2981 121),(R Z6974 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u57 Z3106 57),(R Z7016 u108 108),(R u1 Z11 1)⟩,⟨(R u8 Z794 8),Z3825,(R Z7817 u104 104),(R u8 Z794 8)⟩,⟨Z1533,(R Z5219 u22 22),Z1533,Z1533⟩,⟨(R Z2377 u102 102),Z5871,(R Z2377 u102 102),(R Z2377 u102 102)⟩⟩,⟨⟨Z247,Z3259,(R (R Z7113 u7 7) u71 71),Z247⟩,⟨(R u91 Z973 91),(R Z4346 u22 22),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1654,Z5400,Z1654,Z1654⟩,⟨(R u52 Z2542 52),(R (R Z6128 u7 7) u71 71),(R u52 Z2542 52),(R u52 Z2542 52)⟩⟩,⟨⟨(R u91 Z544 91),Z3373,Z7262,(R u91 Z544 91)⟩,⟨(R (R Z1200 u71 71) u85 85),Z4917,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u37 Z1914 37),Z5525,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R Z2775 u22 22),Z6722,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z684,Z3602,Z7503,Z684⟩,⟨(R u91 Z1383 91),(R Z5101 u22 22),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2229,Z5737,Z2229,Z2229⟩,⟨(R u52 Z2878 52),(R (R Z6890 u7 7) u71 71),(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩⟩,⟨⟨⟨Z35,Z3155,(R (R Z7041 u7 7) u71 71),Z35⟩,⟨(R Z827 u72 72),Z3874,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1552,Z5309,Z1552,Z1552⟩,⟨Z2415,Z6012,Z2415,Z2415⟩⟩,⟨⟨(R u8 Z373 8),Z3276,(R (R Z7142 u7 7) u71 71),(R u8 Z373 8)⟩,⟨Z1018,Z4470,Z1018,Z1018⟩,⟨Z1773,(R Z5436 u22 22),Z1773,Z1773⟩,⟨(R u52 Z2600 52),(R (R Z6158 u7 7) u71 71),(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨Z581,Z3434,Z7306,Z581⟩,⟨Z1240,Z4988,Z1240,Z1240⟩,⟨(R u8 Z2027 8),Z5614,(R u8 Z2027 8),(R u8 Z2027 8)⟩,⟨(R Z2803 u102 102),(R (R (R Z6741 u7 7) u71 71) u108 108),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z704,Z3665,Z7552,Z704⟩,⟨(R u27 Z1400 27),Z5131,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2247,Z5779,Z2247,Z2247⟩,⟨(R u121 Z2934 121),Z6911,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3193,(R (R (R Z7061 u7 7) u71 71) u108 108),(R u98 (R u65 Z71 65) 98)⟩,⟨Z907,Z4098,Z907,Z907⟩,⟨(R u91 Z1591 91),Z5336,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2441,Z6066,Z2441,Z2441⟩⟩,⟨⟨Z472,Z3297,(R (R Z7161 u7 7) u71 71),Z472⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z4578,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u52 Z1824 52),(R Z5466 u22 22),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2656 52),Z6296,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R Z616 u108 108),Z3491,Z7351,(R Z616 u108 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5032,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2121,Z5663,Z2121,Z2121⟩,⟨Z2837,(R Z6772 u108 108),Z2837,Z2837⟩⟩,⟨⟨Z720,Z3732,(R Z7671 u108 108),Z720⟩,⟨Z1447,Z5165,Z1447,Z1447⟩,⟨(R u101 Z2310 101),Z5811,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2952 57),(R Z6939 u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3209,(R (R Z7081 u7 7) u71 71),(R u8 Z158 8)⟩,⟨Z927,(R Z4194 u22 22),Z927,Z927⟩,⟨Z1634,Z5370,Z1634,Z1634⟩,⟨Z2465,(R (R Z6108 u7 7) u71 71),Z2465,Z2465⟩⟩,⟨⟨Z500,Z3313,Z7196,Z500⟩,⟨(R Z1145 u85 85),Z4678,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1880 37),(R Z5491 u22 22),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2700,(R (R Z6604 u104 104) u108 108),Z2700,Z2700⟩⟩,⟨⟨Z668,Z3563,Z7383,Z668⟩,⟨Z1352,Z5075,Z1352,Z1352⟩,⟨Z2175,Z5691,Z2175,Z2175⟩,⟨Z2862,Z6827,Z2862,Z2862⟩⟩,⟨⟨Z763,Z3767,(R Z7776 u108 108),Z763⟩,⟨Z1504,Z5184,Z1504,Z1504⟩,⟨Z2348,Z5844,Z2348,Z2348⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6980,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z3117 57),(R Z7021 u108 108),(R (R u1 Z18 1) u5 5)⟩,⟨Z806,Z3837,(R Z7826 u108 108),Z806⟩,⟨Z1538,Z5243,Z1538,Z1538⟩,⟨Z2382,Z5956,Z2382,Z2382⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3264,(R (R Z7119 u7 7) u71 71),(R (R Z295 u72 72) u102 102)⟩,⟨(R u91 Z982 91),(R Z4359 u22 22),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1658,Z5405,Z1658,Z1658⟩,⟨(R u52 Z2556 52),(R (R (R Z6138 u7 7) u71 71) u104 104),(R u52 Z2556 52),(R u52 Z2556 52)⟩⟩,⟨⟨(R u91 Z554 91),Z3380,(R Z7269 u104 104),(R u91 Z554 91)⟩,⟨Z1208,(R Z4955 u22 22),Z1208,Z1208⟩,⟨(R u37 Z1960 37),Z5570,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2779 u22 22),Z6726,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨Z688,Z3615,Z7516,Z688⟩,⟨(R u91 Z1388 91),Z5111,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2233,Z5749,Z2233,Z2233⟩,⟨Z2894,(R (R Z6895 u7 7) u71 71),Z2894,Z2894⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3170,(R (R (R Z7046 u7 7) u71 71) u108 108),(R u1 Z40 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z3880,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1560 27),(R Z5315 u22 22),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2429,(R (R Z6032 u7 7) u71 71),Z2429,Z2429⟩⟩,⟨⟨(R u1 Z408 1),Z3280,(R (R (R Z7146 u7 7) u71 71) u104 104),(R u1 Z408 1)⟩,⟨Z1029,Z4498,Z1029,Z1029⟩,⟨Z1796,(R Z5443 u22 22),Z1796,Z1796⟩,⟨Z2639,(R (R Z6164 u7 7) u71 71),Z2639,Z2639⟩⟩,⟨⟨Z590,Z3443,Z7314,Z590⟩,⟨Z1249,Z4998,Z1249,Z1249⟩,⟨Z2032,Z5634,Z2032,Z2032⟩,⟨Z2807,(R (R Z6746 u7 7) u71 71),Z2807,Z2807⟩⟩,⟨⟨Z708,Z3689,(R Z7653 u108 108),Z708⟩,⟨(R u27 Z1404 27),Z5145,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2278 37),Z5787,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2938 121),Z6917,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3197,(R (R Z7066 u7 7) u71 71),(R u1 Z104 1)⟩,⟨Z911,Z4138,Z911,Z911⟩,⟨(R u91 Z1598 91),Z5347,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2446,(R Z6074 u108 108),Z2446,Z2446⟩⟩,⟨⟨Z481,Z3301,(R (R Z7166 u7 7) u71 71),Z481⟩,⟨Z1133,Z4614,Z1133,Z1133⟩,⟨(R u52 Z1828 52),(R Z5474 u22 22),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2660 52),(R Z6370 u104 104),(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨Z621,Z3508,Z7367,Z621⟩,⟨Z1321,Z5039,Z1321,Z1321⟩,⟨(R Z2139 u34 34),Z5673,(R Z2139 u34 34),(R Z2139 u34 34)⟩,⟨Z2847,Z6779,Z2847,Z2847⟩⟩,⟨⟨Z724,Z3745,(R Z7698 u108 108),Z724⟩,⟨Z1470,Z5171,Z1470,Z1470⟩,⟨(R u101 Z2317 101),Z5819,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2973 121),Z6948,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨Z177,Z3232,(R (R (R Z7087 u7 7) u71 71) u104 104),Z177⟩,⟨Z932,Z4226,Z932,Z932⟩,⟨Z1641,Z5379,Z1641,Z1641⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z6112 u7 7) u71 71),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩⟩,⟨⟨Z507,Z3317,Z7229,Z507⟩,⟨(R u21 Z1152 21),Z4694,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 (R Z1888 u5 5) 37),(R Z5495 u22 22),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6618 u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z672,Z3570,Z7390,Z672⟩,⟨Z1356,Z5082,Z1356,Z1356⟩,⟨Z2207,Z5702,Z2207,Z2207⟩,⟨(R u52 Z2866 52),(R Z6849 u108 108),(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨(R Z774 u71 71),Z3799,Z7785,(R Z774 u71 71)⟩,⟨Z1512,Z5190,Z1512,Z1512⟩,⟨Z2353,Z5849,Z2353,Z2353⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7001 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z3136 121),Z7026,(R u65 Z22 65)⟩,⟨Z813,Z3859,Z813,Z813⟩,⟨Z1543,Z5282,Z1543,Z1543⟩,⟨Z2392,Z5966,Z2392,Z2392⟩⟩,⟨⟨(R u8 Z365 8),Z3268,(R (R Z7123 u7 7) u71 71),(R u8 Z365 8)⟩,⟨Z1000,Z4426,Z1000,Z1000⟩,⟨(R u98 Z1752 98),Z5412,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u98 Z2577 98),(R (R (R Z6144 u7 7) u71 71) u108 108),(R u98 Z2577 98),(R u98 Z2577 98)⟩⟩,⟨⟨Z560,Z3412,(R Z7276 u108 108),Z560⟩,⟨(R u8 Z1220 8),(R Z4962 u22 22),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u37 Z1972 37),Z5591,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2786,(R (R Z6731 u7 7) u71 71),Z2786,Z2786⟩⟩,⟨⟨Z695,Z3620,Z7534,Z695⟩,⟨(R u91 Z1392 91),Z5119,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2237,Z5757,Z2237,Z2237⟩,⟨(R (R Z2910 u104 104) u116 116),(R (R Z6900 u7 7) u71 71),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3176,(R (R Z7051 u7 7) u71 71),(R u65 Z63 65)⟩,⟨(R u65 Z866 65),Z3886,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1570 27),(R Z5322 u22 22),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2433,Z6040,Z2433,Z2433⟩⟩,⟨⟨(R u65 Z437 65),Z3284,(R (R (R Z7151 u7 7) u71 71) u104 104),(R u65 Z437 65)⟩,⟨(R Z1038 u116 116),Z4526,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1811,(R Z5450 u22 22),Z1811,Z1811⟩,⟨(R Z2645 u116 116),(R Z6204 u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z602,Z3449,(R Z7336 u108 108),Z602⟩,⟨(R Z1253 u72 72),Z5017,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u121 Z2093 121),Z5644,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2817,Z6752,Z2817,Z2817⟩⟩,⟨⟨Z712,Z3694,Z7658,Z712⟩,⟨(R u91 Z1424 91),Z5152,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2287 37),Z5793,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2942 121),(R Z6924 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3201,(R (R Z7071 u7 7) u71 71),(R u65 Z129 65)⟩,⟨Z918,Z4162,Z918,Z918⟩,⟨Z1621,Z5356,Z1621,Z1621⟩,⟨Z2450,Z6090,Z2450,Z2450⟩⟩,⟨⟨Z485,Z3305,Z7177,Z485⟩,⟨Z1137,Z4646,Z1137,Z1137⟩,⟨(R u52 Z1838 52),(R Z5479 u22 22),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u52 Z2664 52),(R Z6464 u104 104),(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨Z630,Z3521,(R Z7372 u104 104),Z630⟩,⟨Z1330,Z5053,Z1330,Z1330⟩,⟨(R u98 Z2152 98),Z5677,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨Z2854,Z6791,Z2854,Z2854⟩⟩,⟨⟨Z740,Z3750,(R Z7716 u108 108),Z740⟩,⟨(R Z1494 u85 85),Z5175,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2329,Z5832,Z2329,Z2329⟩,⟨(R u121 Z2977 121),Z6953,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3239,(R (R Z7092 u7 7) u71 71),(R Z188 u72 72)⟩,⟨Z936,Z4250,Z936,Z936⟩,⟨Z1646,Z5386,Z1646,Z1646⟩,⟨Z2511,(R (R Z6116 u7 7) u71 71),Z2511,Z2511⟩⟩,⟨⟨Z511,Z3326,Z7233,Z511⟩,⟨(R u21 Z1163 21),Z4718,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u101 Z1901 101),(R Z5501 u22 22),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2729 101),(R Z6628 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z676,Z3579,Z7438,Z676⟩,⟨(R u27 Z1365 27),Z5086,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2219 u108 108),Z5706,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u52 Z2870 52),(R Z6866 u108 108),(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨(R u8 Z779 8),Z3814,(R (R Z7800 u104 104) u108 108),(R u8 Z779 8)⟩,⟨(R Z1521 u22 22),Z5199,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2358,Z5854,Z2358,Z2358⟩,⟨(R u52 Z3069 52),Z7006,(R u52 Z3069 52),(R u52 Z3069 52)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3101 u108 108),(R Z7011 u104 104),(R u1 Z7 1)⟩,⟨(R u8 Z788 8),Z3821,(R Z7807 u104 104),(R u8 Z788 8)⟩,⟨Z1529,(R Z5214 u22 22),Z1529,Z1529⟩,⟨Z2371,Z5866,Z2371,Z2371⟩⟩,⟨⟨(R Z193 u72 72),Z3251,(R (R (R Z7110 u7 7) u71 71) u104 104),(R Z193 u72 72)⟩,⟨(R u91 Z967 91),(R Z4322 u22 22),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1651,Z5394,Z1651,Z1651⟩,⟨(R u121 Z2529 121),(R (R Z6125 u7 7) u71 71),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u27 Z529 27),Z3352,Z7242,(R u27 Z529 27)⟩,⟨(R Z1196 u85 85),(R Z4906 u22 22),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1908 37),(R Z5507 u22 22),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R Z2748 u85 85),Z6715,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z681,Z3598,(R Z7469 u108 108),Z681⟩,⟨(R u91 Z1380 91),(R Z5098 u22 22),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2226,Z5734,Z2226,Z2226⟩,⟨Z2875,(R (R Z6886 u7 7) u71 71),Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u121 Z3144 121),(R (R Z7037 u7 7) u71 71),(R u65 Z29 65)⟩,⟨(R Z824 u72 72),Z3866,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1549,Z5299,Z1549,Z1549⟩,⟨Z2403,Z5988,Z2403,Z2403⟩⟩,⟨⟨(R u8 Z370 8),Z3273,(R (R (R Z7138 u7 7) u71 71) u108 108),(R u8 Z370 8)⟩,⟨(R u52 Z1008 52),Z4455,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z5424 u22 22),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R Z2589 u116 116),(R (R Z6150 u7 7) u71 71),(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨Z577,Z3420,Z7301,Z577⟩,⟨Z1232,Z4979,Z1232,Z1232⟩,⟨(R u8 Z2020 8),Z5605,(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨Z2797,(R (R Z6737 u7 7) u71 71),Z2797,Z2797⟩⟩,⟨⟨Z701,Z3649,(R Z7544 u104 104),Z701⟩,⟨(R u27 Z1397 27),Z5124,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2243,Z5771,Z2243,Z2243⟩,⟨(R u121 Z2931 121),Z6908,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3186,(R (R Z7057 u7 7) u71 71),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z904 u22 22),Z3963,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u91 Z1585 91),Z5329,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2438,Z6056,Z2438,Z2438⟩⟩,⟨⟨Z455,Z3293,(R (R (R Z7157 u7 7) u71 71) u108 108),Z455⟩,⟨(R u21 Z1057 21),Z4550,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R Z1817 u97 97),(R Z5462 u22 22),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u52 Z2653 52),(R Z6268 u108 108),(R u52 Z2653 52),(R u52 Z2653 52)⟩⟩,⟨⟨(R Z613 u108 108),Z3470,Z7344,(R Z613 u108 108)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5025,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2112 u97 97),Z5651,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2833,Z6764,Z2833,Z2833⟩⟩,⟨⟨Z717,Z3726,(R Z7665 u104 104),Z717⟩,⟨(R u91 Z1429 91),Z5160,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2299,Z5803,Z2299,Z2299⟩,⟨(R u57 Z2947 57),Z6934,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3206,(R (R Z7077 u7 7) u71 71),(R u8 Z147 8)⟩,⟨Z924,Z4178,Z924,Z924⟩,⟨Z1629,Z5367,Z1629,Z1629⟩,⟨Z2458,(R (R Z6102 u7 7) u71 71),Z2458,Z2458⟩⟩,⟨⟨Z497,Z3310,Z7183,Z497⟩,⟨(R Z1142 u85 85),Z4666,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z1875 37),(R Z5487 u22 22),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u52 Z2670 52),(R Z6572 u104 104),(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R Z643 u5 5),Z3538,(R Z7378 u108 108),(R Z643 u5 5)⟩,⟨Z1347,Z5069,Z1347,Z1347⟩,⟨(R Z2166 u108 108),Z5687,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2859,(R Z6822 u108 108),Z2859,Z2859⟩⟩,⟨⟨Z754,Z3758,(R Z7773 u104 104),Z754⟩,⟨Z1500,Z5180,Z1500,Z1500⟩,⟨Z2342,Z5839,Z2342,Z2342⟩,⟨(R u121 Z2982 121),(R Z6975 u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z3111 57),(R Z7017 u108 108),(R u1 Z15 1)⟩,⟨(R u8 Z797 8),Z3830,(R Z7818 u108 108),(R u8 Z797 8)⟩,⟨Z1534,(R Z5220 u22 22),Z1534,Z1534⟩,⟨(R Z2379 u102 102),Z5872,(R Z2379 u102 102),(R Z2379 u102 102)⟩⟩,⟨⟨(R u8 Z262 8),Z3260,(R (R Z7115 u7 7) u71 71),(R u8 Z262 8)⟩,⟨(R u91 Z977 91),(R Z4354 u22 22),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1655,Z5401,Z1655,Z1655⟩,⟨(R u52 Z2545 52),(R (R Z6134 u7 7) u71 71),(R u52 Z2545 52),(R u52 Z2545 52)⟩⟩,⟨⟨(R u91 Z546 91),Z3375,(R (R Z7265 u104 104) u108 108),(R u91 Z546 91)⟩,⟨Z1201,Z4945,Z1201,Z1201⟩,⟨(R u37 Z1915 37),Z5529,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R Z2776 u22 22),(R Z6723 u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z685,Z3603,(R Z7504 u104 104),Z685⟩,⟨(R u91 Z1384 91),Z5103,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2230,Z5743,Z2230,Z2230⟩,⟨Z2879,(R (R Z6892 u7 7) u71 71),Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3158,(R (R Z7042 u7 7) u71 71),(R u1 Z36 1)⟩,⟨(R Z828 u72 72),Z3875,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1554 27),Z5310,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2416,(R (R Z6029 u7 7) u71 71),Z2416,Z2416⟩⟩,⟨⟨(R u8 (R Z374 u7 7) 8),Z3277,(R (R Z7143 u7 7) u71 71),(R u8 (R Z374 u7 7) 8)⟩,⟨Z1021,Z4478,Z1021,Z1021⟩,⟨Z1786,(R Z5438 u22 22),Z1786,Z1786⟩,⟨(R u52 Z2604 52),(R (R Z6159 u7 7) u71 71),(R u52 Z2604 52),(R u52 Z2604 52)⟩⟩,⟨⟨Z586,Z3437,Z7311,Z586⟩,⟨Z1242,Z4990,Z1242,Z1242⟩,⟨(R u8 Z2029 8),Z5625,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R Z2804 u102 102),(R (R Z6742 u7 7) u71 71),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z705,Z3666,Z7555,Z705⟩,⟨(R u27 Z1401 27),Z5135,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2248,Z5780,Z2248,Z2248⟩,⟨(R u121 Z2935 121),Z6912,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨Z88,Z3194,(R (R Z7062 u7 7) u71 71),Z88⟩,⟨(R Z908 u22 22),Z4126,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u91 Z1592 91),Z5337,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2442,Z6068,Z2442,Z2442⟩⟩,⟨⟨Z475,Z3298,(R (R Z7162 u7 7) u71 71),Z475⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z4594,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨Z1825,(R Z5468 u22 22),Z1825,Z1825⟩,⟨(R u52 Z2657 52),Z6340,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R Z617 u108 108),Z3493,(R Z7362 u104 104),(R Z617 u108 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5033,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2129,Z5668,Z2129,Z2129⟩,⟨Z2838,Z6773,Z2838,Z2838⟩⟩,⟨⟨Z721,Z3739,Z7673,Z721⟩,⟨(R u21 Z1455 21),Z5166,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u101 Z2311 101),Z5813,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2953 57),Z6940,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨Z165,Z3210,(R (R Z7083 u7 7) u71 71),Z165⟩,⟨Z929,Z4206,Z929,Z929⟩,⟨Z1635,Z5376,Z1635,Z1635⟩,⟨Z2471,(R (R Z6109 u7 7) u71 71),Z2471,Z2471⟩⟩,⟨⟨Z501,Z3314,(R Z7207 u104 104),Z501⟩,⟨(R Z1146 u85 85),Z4682,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1882 37),(R Z5492 u22 22),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u37 Z2703 37),(R Z6608 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z669,Z3564,Z7386,Z669⟩,⟨Z1353,Z5078,Z1353,Z1353⟩,⟨Z2177,Z5692,Z2177,Z2177⟩,⟨Z2863,(R Z6832 u108 108),Z2863,Z2863⟩⟩,⟨⟨Z766,Z3794,(R Z7779 u108 108),Z766⟩,⟨Z1506,Z5187,Z1506,Z1506⟩,⟨Z2350,Z5845,Z2350,Z2350⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6983,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u57 Z3118 57),Z7022,(R u65 Z19 65)⟩,⟨Z807,Z3840,(R Z7831 u108 108),Z807⟩,⟨Z1539,Z5250,Z1539,Z1539⟩,⟨Z2385,(R (R Z5958 u7 7) u71 71),Z2385,Z2385⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3265,(R (R (R Z7120 u7 7) u71 71) u104 104),(R (R Z296 u72 72) u102 102)⟩,⟨Z985,(R Z4362 u22 22),Z985,Z985⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5408,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2559,(R (R (R Z6139 u7 7) u71 71) u104 104),Z2559,Z2559⟩⟩,⟨⟨(R u91 Z555 91),Z3392,(R Z7270 u104 104),(R u91 Z555 91)⟩,⟨(R u8 Z1209 8),(R Z4957 u22 22),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u37 Z1961 37),Z5581,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2780,Z6728,Z2780,Z2780⟩⟩,⟨⟨Z689,Z3616,(R Z7531 u104 104),Z689⟩,⟨(R u91 Z1389 91),Z5112,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2234,Z5750,Z2234,Z2234⟩,⟨Z2900,(R (R Z6896 u7 7) u71 71),Z2900,Z2900⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3172,(R (R Z7047 u7 7) u71 71),(R u1 Z41 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z3881,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u27 Z1564 27),(R Z5318 u22 22),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2430,Z6034,Z2430,Z2430⟩⟩,⟨⟨(R u1 Z411 1),Z3281,(R (R (R Z7147 u7 7) u71 71) u104 104),(R u1 Z411 1)⟩,⟨Z1032,Z4502,Z1032,Z1032⟩,⟨Z1799,(R Z5445 u22 22),Z1799,Z1799⟩,⟨(R Z2641 u116 116),(R (R Z6166 u7 7) u71 71),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨Z592,Z3445,Z7317,Z592⟩,⟨(R Z1250 u72 72),Z5011,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u57 Z2067 57),Z5635,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2808,(R (R Z6747 u7 7) u71 71),Z2808,Z2808⟩⟩,⟨⟨Z709,Z3690,Z7654,Z709⟩,⟨(R u91 Z1421 91),Z5146,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2281 37),Z5789,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2939 121),Z6920,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3198,(R (R Z7067 u7 7) u71 71),(R u65 Z116 65)⟩,⟨Z913,Z4142,Z913,Z913⟩,⟨Z1603,Z5348,Z1603,Z1603⟩,⟨Z2447,(R Z6076 u108 108),Z2447,Z2447⟩⟩,⟨⟨Z482,Z3302,(R (R Z7170 u7 7) u71 71),Z482⟩,⟨Z1134,Z4622,Z1134,Z1134⟩,⟨(R u52 Z1835 52),(R Z5476 u22 22),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u52 Z2661 52),Z6380,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨Z622,Z3510,Z7368,Z622⟩,⟨Z1322,Z5048,Z1322,Z1322⟩,⟨(R Z2143 u34 34),Z5674,(R Z2143 u34 34),(R Z2143 u34 34)⟩,⟨Z2850,Z6782,Z2850,Z2850⟩⟩,⟨⟨Z725,Z3746,Z7699,Z725⟩,⟨Z1476,Z5172,Z1476,Z1476⟩,⟨(R u101 Z2320 101),Z5820,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2974 121),Z6950,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨Z181,Z3233,(R (R (R Z7088 u7 7) u71 71) u108 108),Z181⟩,⟨Z933,Z4230,Z933,Z933⟩,⟨Z1642,Z5382,Z1642,Z1642⟩,⟨(R Z2485 u104 104),(R (R Z6113 u7 7) u71 71),(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨Z508,Z3321,(R Z7230 u104 104),Z508⟩,⟨Z1155,Z4710,Z1155,Z1155⟩,⟨(R u101 Z1895 101),(R Z5496 u22 22),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6622 u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z673,Z3572,(R Z7426 u104 104),Z673⟩,⟨Z1357,Z5083,Z1357,Z1357⟩,⟨Z2209,Z5703,Z2209,Z2209⟩,⟨Z2867,Z6854,Z2867,Z2867⟩⟩,⟨⟨(R Z775 u71 71),Z3810,Z7789,(R Z775 u71 71)⟩,⟨Z1513,Z5191,Z1513,Z1513⟩,⟨Z2354,Z5850,Z2354,Z2354⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7002 u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u121 Z3137 121),Z7029,(R u65 Z24 65)⟩,⟨Z815,Z3860,Z815,Z815⟩,⟨Z1544,Z5285,Z1544,Z1544⟩,⟨Z2394,Z5968,Z2394,Z2394⟩⟩,⟨⟨(R u8 Z366 8),Z3269,(R (R Z7125 u7 7) u71 71),(R u8 Z366 8)⟩,⟨Z1001,Z4430,Z1001,Z1001⟩,⟨(R u98 Z1754 98),Z5413,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u98 Z2584 98),(R (R Z6145 u7 7) u71 71),(R u98 Z2584 98),(R u98 Z2584 98)⟩⟩,⟨⟨Z565,Z3413,Z7281,Z565⟩,⟨(R u8 Z1221 8),(R Z4963 u22 22),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u101 Z1995 101),Z5594,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2788,(R (R Z6732 u7 7) u71 71),Z2788,Z2788⟩⟩,⟨⟨Z697,Z3642,(R (R Z7539 u104 104) u108 108),Z697⟩,⟨(R u91 Z1393 91),Z5120,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2239,Z5761,Z2239,Z2239⟩,⟨(R (R Z2911 u104 104) u116 116),Z6901,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3178,(R (R Z7052 u7 7) u71 71),(R u65 Z64 65)⟩,⟨(R u65 Z872 65),Z3888,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u27 Z1571 27),(R Z5323 u22 22),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2434,Z6044,Z2434,Z2434⟩⟩,⟨⟨(R u65 Z441 65),Z3285,(R (R (R Z7152 u7 7) u71 71) u108 108),(R u65 Z441 65)⟩,⟨(R Z1039 u116 116),Z4530,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R Z1812 u97 97),(R Z5451 u22 22),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u52 Z2648 52),Z6222,(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨Z603,Z3456,Z7337,Z603⟩,⟨Z1254,Z5018,Z1254,Z1254⟩,⟨(R u121 Z2096 121),Z5647,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2821,Z6753,Z2821,Z2821⟩⟩,⟨⟨Z713,Z3696,(R (R Z7660 u104 104) u108 108),Z713⟩,⟨(R u91 Z1425 91),Z5153,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2290 37),Z5796,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2943 121),Z6926,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3202,(R (R Z7073 u7 7) u71 71),(R u65 Z130 65)⟩,⟨Z920,Z4163,Z920,Z920⟩,⟨Z1622,Z5359,Z1622,Z1622⟩,⟨Z2451,Z6092,Z2451,Z2451⟩⟩,⟨⟨Z488,Z3306,Z7179,Z488⟩,⟨Z1138,Z4650,Z1138,Z1138⟩,⟨(R u98 Z1848 98),(R Z5480 u22 22),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u52 Z2665 52),Z6470,(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨Z634,Z3522,(R Z7374 u104 104),Z634⟩,⟨Z1331,Z5055,Z1331,Z1331⟩,⟨(R u98 Z2160 98),Z5681,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z2855,(R Z6798 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R Z748 u7 7),Z3752,Z7721,(R Z748 u7 7)⟩,⟨(R Z1495 u85 85),Z5176,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2332,Z5833,Z2332,Z2332⟩,⟨(R u121 Z2978 121),Z6954,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3240,(R (R Z7093 u7 7) u71 71),(R Z189 u72 72)⟩,⟨(R u27 Z941 27),(R Z4254 u22 22),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1647,Z5387,Z1647,Z1647⟩,⟨(R u121 Z2516 121),(R (R Z6121 u7 7) u71 71),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z512,Z3327,Z7235,Z512⟩,⟨(R Z1173 u7 7),Z4722,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u101 Z1902 101),(R Z5503 u22 22),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u101 Z2732 101),(R Z6636 u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z677,Z3589,Z7441,Z677⟩,⟨(R u27 Z1372 27),(R Z5089 u22 22),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2220 u108 108),Z5713,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u52 Z2871 52),(R Z6868 u108 108),(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨(R u8 Z782 8),Z3816,(R (R Z7801 u104 104) u108 108),(R u8 Z782 8)⟩,⟨(R Z1524 u22 22),Z5201,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2361,Z5857,Z2361,Z2361⟩,⟨(R u52 Z3072 52),Z7007,(R u52 Z3072 52),(R u52 Z3072 52)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41912 ok41912)
