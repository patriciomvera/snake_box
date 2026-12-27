import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s11325 : Store4 := (node (node (node (node (node (lf 155655) (lf 141300197630113) (lf 3473785) (lf 155655)) (node (lf 2080563219) (lf 17248821409) (lf 140747018862606) (lf 2080563219)) (node (lf 1008911880453062808) (lf 7584211049) (lf 140750776959046) (lf 1008911880453062808)) (node (lf 11216124835161333678124) (lf 3244301) (lf 11216124835161333678124) (lf 11216124835161333678124))) (node (node (lf 2617368583) (lf 876623) (lf 138550143057966) (lf 2617368583)) (node (lf 828750302635278484) (lf 1892455) (lf 127553684439066) (lf 828750302635278484)) (node (lf 11745419427) (lf 8389599349) (lf 140750776959046) (lf 11745419427)) (node (lf 1098981675520925844) (lf 3375413) (lf 1098981675520925844) (lf 1098981675520925844))) (node (node (lf 900803497552822404) (lf 14430134419) (lf 9445471630853560107016) (lf 900803497552822404)) (node (lf 103914654638235) (lf 13282196226605860028456) (lf 122056528871456) (lf 103914654638235)) (node (lf 128104984289445) (lf 17114833147) (lf 128104984289445) (lf 128104984289445)) (node (lf 68723839311931) (lf 3162443) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 5570256915) (lf 138553499222172) (lf 84671925010446) (lf 5570256915)) (node (lf 122606218076303) (lf 1639378441600843876) (lf 122056797306916) (lf 122606218076303)) (node (lf 1433647) (lf 70926889394241) (lf 1433647) (lf 1433647)) (node (lf 12819226783) (lf 3490145) (lf 12819226783) (lf 12819226783)))) (node (node (node (lf 1335429) (lf 1468229559387799623) (lf 3391869) (lf 1335429)) (node (lf 10671546515) (lf 15504007331) (lf 90169885884436) (lf 10671546515)) (node (lf 55528357437477) (lf 925745) (lf 2097280) (lf 55528357437477)) (node (lf 8855301943827497320616) (lf 3211535) (lf 8855301943827497320616) (lf 8855301943827497320616))) (node (node (lf 10134560903) (lf 909391) (lf 16913072252) (lf 10134560903)) (node (lf 10404368998033204142098) (lf 13208364209916567371814) (lf 130852219371546) (lf 10404368998033204142098)) (node (lf 1384489) (lf 16980549813) (lf 1384489) (lf 1384489)) (node (lf 4362543157) (lf 3309885) (lf 4362543157) (lf 4362543157))) (node (node (lf 17985536028) (lf 16443416725) (lf 127552476479496) (lf 17985536028)) (node (lf 12684861595) (lf 9150666052579048063144) (lf 108862657576996) (lf 12684861595)) (node (lf 101716705222793) (lf 8658067517) (lf 101716705222793) (lf 101716705222793)) (node (lf 95509714816837451367415836) (lf 3211601) (lf 95509714816837451367415836) (lf 95509714816837451367415836))) (node (node (lf 10403111059) (lf 69825364451359) (lf 8560027918612425900046) (lf 10403111059)) (node (lf 1318945) (lf 1957999) (lf 8781695104366632828964) (lf 1318945)) (node (lf 105015240155279) (lf 9482761497348356702400) (lf 105015240155279) (lf 105015240155279)) (node (lf 35738221944865) (lf 3457383) (lf 35738221944865) (lf 35738221944865)))) (node (node (node (lf 10000343173) (lf 126457260597382) (lf 131951596797976) (lf 10000343173)) (node (lf 18143619768329) (lf 860261) (lf 127553281785876) (lf 18143619768329)) (node (lf 8412526037914533249156) (lf 141303419314353) (lf 130857453863016) (lf 8412526037914533249156)) (node (lf 1080969475564863656) (lf 3162395) (lf 1080969475564863656) (lf 1080969475564863656))) (node (node (lf 11208351879) (lf 184725470445646) (lf 1080989268317175908) (lf 11208351879)) (node (lf 86871888846994) (lf 131407277777063) (lf 103364830920736) (lf 86871888846994)) (node (lf 97318121824421) (lf 136905641238713) (lf 97318121824421) (lf 97318121824421)) (node (lf 12953526453) (lf 3195205) (lf 12953526453) (lf 12953526453))) (node (node (lf 1216014783430647814) (lf 122609976533143) (lf 108860778528776) (lf 1216014783430647814)) (node (lf 86441664369572614550765582) (lf 9150666052578913616040) (lf 130852890460196) (lf 86441664369572614550765582)) (node (lf 1417261) (lf 14093889002893577404478) (lf 1417261) (lf 1417261)) (node (lf 9298010295745849426076) (lf 3375445) (lf 9298010295745849426076) (lf 9298010295745849426076))) (node (node (lf 86321931657349) (lf 1843297) (lf 127552879132686) (lf 86321931657349)) (node (lf 53330676293663) (lf 140203907735727) (lf 1540156) (lf 53330676293663)) (node (lf 131404458745999) (lf 3547567) (lf 131404458745999) (lf 131404458745999)) (node (lf 141300197744801) (lf 3162479) (lf 141300197744801) (lf 141300197744801)))) (node (node (node (lf 1006706695) (lf 13490503816) (lf 13423181868) (lf 1006706695)) (node (lf 88520954929289) (lf 134705812644005) (lf 130851816718356) (lf 88520954929289)) (node (lf 3154452519) (lf 2007267) (lf 130854501072956) (lf 3154452519)) (node (lf 103916265447589) (lf 3457321) (lf 103916265447589) (lf 103916265447589))) (node (node (lf 145138219294726) (lf 22549495904) (lf 87970057289736) (lf 145138219294726)) (node (lf 2214830107) (lf 1908841) (lf 127554087092256) (lf 2214830107)) (node (lf 128104984289447) (lf 8523849851) (lf 128104984289447) (lf 128104984289447)) (node (lf 138001394393243) (lf 3162439) (lf 138001394393243) (lf 138001394393243))) (node (node (lf 11678113926) (lf 8255168603) (lf 130851011411976) (lf 11678113926)) (node (lf 105014166282383) (lf 7181475885) (lf 8781496945983028166692) (lf 105014166282383)) (node (lf 368677) (lf 1153061709118423230) (lf 368677) (lf 368677)) (node (lf 8523341871) (lf 3408215) (lf 8523341871) (lf 8523341871))) (node (node (lf 7822230220957885309074) (lf 1585337444088922144) (lf 8560136005003482988558) (lf 7822230220957885309074)) (node (lf 106113677910169) (lf 1974385) (lf 1622086) (lf 106113677910169)) (node (lf 62125695688749) (lf 3227913) (lf 62125695688749) (lf 62125695688749)) (node (lf 141300197728417) (lf 3391859) (lf 141300197728417) (lf 141300197728417))))) (node (node (node (node (lf 141839281831942) (lf 2654292) (lf 3187075) (lf 141839281831942)) (node (lf 5838725143) (lf 6913040483) (lf 8781695092272004923406) (lf 5838725143)) (node (lf 11208532131) (lf 7584210993) (lf 1818718) (lf 11208532131)) (node (lf 132503030849705) (lf 3293453) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 4764852231) (lf 181426532859982) (lf 13423345728) (lf 4764852231)) (node (lf 828750302635278472) (lf 61029942616163) (lf 130852219371546) (lf 828750302635278472)) (node (lf 15503515811) (lf 16712114389) (lf 8781650087062056714310) (lf 15503515811)) (node (lf 1396149973103722518) (lf 3522869) (lf 1396149973103722518) (lf 1396149973103722518))) (node (node (lf 900812293645844612) (lf 1744981) (lf 103363220307976) (lf 900812293645844612)) (node (lf 10805813403) (lf 132506789404873) (lf 130852622024736) (lf 10805813403)) (node (lf 101716168319113) (lf 16980598971) (lf 101716168319113) (lf 101716168319113)) (node (lf 68723570860061) (lf 3195211) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 10109185061857406386195) (lf 53332690034775) (lf 87970459942926) (lf 10109185061857406386195)) (node (lf 122606218043535) (lf 1639371844128374828) (lf 127554355527716) (lf 122606218043535)) (node (lf 11142112670088899641358) (lf 141304358969537) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 17114325151) (lf 3514795) (lf 17114325151) (lf 17114325151)))) (node (node (node (lf 1335431) (lf 1468220762757849094) (lf 3416479) (lf 1335431)) (node (lf 14429642899) (lf 126459139874978) (lf 108861583835156) (lf 14429642899)) (node (lf 6641602578041397330052) (lf 141303419363561) (lf 127558247841886) (lf 6641602578041397330052)) (node (lf 1080961229026328744) (lf 3326223) (lf 1080961229026328744) (lf 1080961229026328744))) (node (node (lf 11208302727) (lf 647183) (lf 17047289982) (lf 11208302727)) (node (lf 10404369013426501156891) (lf 13208337187768711561254) (lf 90170691190816) (lf 10404369013426501156891)) (node (lf 26940786663433) (lf 16443547861) (lf 26940786663433) (lf 26940786663433)) (node (lf 4362543145) (lf 3350935) (lf 4362543145) (lf 4362543145))) (node (node (lf 1171471) (lf 134154714497172) (lf 130851011411976) (lf 1171471)) (node (lf 12684894365) (lf 8855486620552901755048) (lf 1343524) (lf 12684894365)) (node (lf 128105521225897) (lf 14020102025499227619388) (lf 128105521225897) (lf 128105521225897)) (node (lf 139101174472885) (lf 3244369) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 1220629) (lf 140202699579551) (lf 103363622961166) (lf 1220629)) (node (lf 18144022470681) (lf 110621361578709332567834702) (lf 9445777891021384646692) (lf 18144022470681)) (node (lf 131404458762415) (lf 3162371) (lf 131404458762415) (lf 131404458762415)) (node (lf 96718788228421268019740704) (lf 3309929) (lf 96718788228421268019740704) (lf 96718788228421268019740704)))) (node (node (node (lf 11074084997) (lf 126458200121478) (lf 139648178307096) (lf 11074084997)) (node (lf 18143619751945) (lf 958565) (lf 140747421515796) (lf 18143619751945)) (node (lf 8412526040113556504708) (lf 140753663541480) (lf 140753058660456) (lf 8412526040113556504708)) (node (lf 1482805) (lf 3440927) (lf 1482805) (lf 1482805))) (node (node (lf 13355835527) (lf 22549364814) (lf 78074452492296) (lf 13355835527)) (node (lf 102265051635858) (lf 128108608413863) (lf 108862389141536) (lf 102265051635858)) (node (lf 92919941079177) (lf 141303956185273) (lf 92919941079177) (lf 92919941079177)) (node (lf 16711622837) (lf 3227973) (lf 16711622837) (lf 16711622837))) (node (node (lf 1216014783430770703) (lf 122060220809366) (lf 8191246156226359771144) (lf 1216014783430770703)) (node (lf 88521357615255) (lf 909419) (lf 140748495257636) (lf 88521357615255)) (node (lf 3288703013) (lf 141304358887647) (lf 3288703013) (lf 3288703013)) (node (lf 9298023808193998979228) (lf 3391829) (lf 9298023808193998979228) (lf 9298023808193998979228))) (node (node (lf 117110136316053) (lf 8657838175) (lf 130851414065166) (lf 117110136316053)) (node (lf 53328528777241) (lf 140203773452463) (lf 122058407919676) (lf 53328528777241)) (node (lf 1071961176664227982) (lf 3383707) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 106115557171377) (lf 3309935) (lf 106115557171377) (lf 106115557171377)))) (node (node (node (lf 1543577607) (lf 127556839325832) (lf 131952938975276) (lf 1543577607)) (node (lf 101715094446217) (lf 134155989721314) (lf 87971265249306) (lf 101715094446217)) (node (lf 6912548903) (lf 2056419) (lf 140750105870396) (lf 6912548903)) (node (lf 103916265447573) (lf 3506473) (lf 103916265447573) (lf 103916265447573))) (node (node (lf 145138219417609) (lf 5839167571) (lf 90169080578056) (lf 145138219417609)) (node (lf 1946378261) (lf 57731273498665) (lf 130852622024736) (lf 1946378261)) (node (lf 128104447402121) (lf 8389615675) (lf 128104447402121) (lf 128104447402121)) (node (lf 137451705696443) (lf 3211591) (lf 137451705696443) (lf 137451705696443))) (node (node (lf 11678236815) (lf 6376087579) (lf 140746616209416) (lf 11678236815)) (node (lf 122606352326799) (lf 8389533797) (lf 108862657576996) (lf 122606352326799)) (node (lf 499757) (lf 1153061708313116862) (lf 499757) (lf 499757)) (node (lf 12819325103) (lf 3473751) (lf 12819325103) (lf 12819325103))) (node (node (lf 7822230220957683957892) (lf 17248821471) (lf 108861181181966) (lf 7822230220957683957892)) (node (lf 123708011454623) (lf 7584211049) (lf 122059079008326) (lf 123708011454623)) (node (lf 62125695688745) (lf 3326217) (lf 62125695688745) (lf 62125695688745)) (node (lf 106115288670369) (lf 3506547) (lf 106115288670369) (lf 106115288670369))))) (node (node (node (node (lf 1106053) (lf 2654308) (lf 3219847) (lf 1106053)) (node (lf 10671562903) (lf 15504023779) (lf 84672327663636) (lf 10671562903)) (node (lf 15235063971) (lf 925801) (lf 1900648) (lf 15235063971)) (node (lf 132504104607917) (lf 3326221) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 4765048839) (lf 647239) (lf 15034024032) (lf 4765048839)) (node (lf 828750302635262088) (lf 61029942616135) (lf 140747824168986) (lf 828750302635262088)) (node (lf 15503581351) (lf 16712114357) (lf 9445804931310846591046) (lf 15503581351)) (node (lf 1515671) (lf 3359031) (lf 1515671) (lf 1515671))) (node (node (lf 2195484) (lf 1531287650685304852) (lf 1114120) (lf 2195484)) (node (lf 103914386186389) (lf 132506789388489) (lf 140748226822176) (lf 103914386186389)) (node (lf 128105521160357) (lf 17114816699) (lf 128105521160357) (lf 128105521160357)) (node (lf 68723839311901) (lf 3342667) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 10134659219) (lf 53332690034719) (lf 90169483231246) (lf 10134659219)) (node (lf 122608365592719) (lf 1639378441600843820) (lf 130852890460196) (lf 122608365592719)) (node (lf 97318524477583) (lf 9482770506746634698944) (lf 97318524477583) (lf 97318524477583)) (node (lf 35738356260913) (lf 3359079) (lf 35738356260913) (lf 35738356260913)))) (node (node (node (lf 1335443) (lf 1468229558850871302) (lf 3383707) (lf 1335443)) (node (lf 14429708439) (lf 1876069) (lf 1212436) (lf 14429708439)) (node (lf 8412526040113757855906) (lf 132507192074417) (lf 130856782774366) (lf 8412526040113757855906)) (node (lf 1080969475564880044) (lf 3358995) (lf 1080969475564880044) (lf 1080969475564880044))) (node (node (lf 13355786375) (lf 7449731143) (lf 138555109113976) (lf 13355786375)) (node (lf 10404369013426366930962) (lf 131407277777123) (lf 90170691190816) (lf 10404369013426366930962)) (node (lf 89464347826477860678582308) (lf 16443416757) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 3825541145) (lf 3440961) (lf 3825541145) (lf 3825541145))) (node (node (lf 1215997190170861574) (lf 1540282755446358038) (lf 140746616209416) (lf 1215997190170861574)) (node (lf 12684861589) (lf 9150634525732254580904) (lf 122056797306916) (lf 12684861589)) (node (lf 128104984289417) (lf 17249050813) (lf 128104984289417) (lf 128104984289417)) (node (lf 9298023808194401697964) (lf 3293521) (lf 9298023808194401697964) (lf 9298023808194401697964))) (node (node (lf 46731190542357) (lf 123160269340830) (lf 1163278) (lf 46731190542357)) (node (lf 53328528793629) (lf 110620845065368920025317422) (lf 1441840) (lf 53328528793629)) (node (lf 131403519221903) (lf 3252619) (lf 131403519221903) (lf 131403519221903)) (node (lf 106115691323553) (lf 3244397) (lf 106115691323553) (lf 106115691323553)))) (node (node (node (lf 11074183301) (lf 128106595147913) (lf 139648446742556) (lf 11074183301)) (node (lf 31338296188937) (lf 827429) (lf 8560136008302017871892) (lf 31338296188937)) (node (lf 8412526040113757855876) (lf 1666398940121808978) (lf 140753461313646) (lf 8412526040113757855876)) (node (lf 11363716799950966136868) (lf 3375401) (lf 11363716799950966136868) (lf 11363716799950966136868))) (node (node (lf 1122313) (lf 22549495886) (lf 81372987424776) (lf 1122313)) (node (lf 1286173) (lf 1071984270166999206) (lf 1310752) (lf 1286173)) (node (lf 128104447402149) (lf 140754200461496) (lf 128104447402149) (lf 128104447402149)) (node (lf 12416524441) (lf 3293509) (lf 12416524441) (lf 12416524441))) (node (node (lf 95668115988614) (lf 118211594469526) (lf 122054918258696) (lf 95668115988614)) (node (lf 88521357615247) (lf 8255299691) (lf 103365099356196) (lf 88521357615247)) (node (lf 4094042157) (lf 140204578824415) (lf 4094042157) (lf 4094042157)) (node (lf 8523358271) (lf 3490133) (lf 8523358271) (lf 8523358271))) (node (node (lf 6641530511650192507012) (lf 6510338081) (lf 140747018862606) (lf 6641530511650192507012)) (node (lf 53330676293661) (lf 139654084813030) (lf 127555966140476) (lf 53330676293661)) (node (lf 1450033) (lf 3178761) (lf 1450033) (lf 1450033)) (node (lf 106115557105825) (lf 3482023) (lf 106115557105825) (lf 106115557105825)))) (node (node (node (lf 2617319431) (lf 15570903176) (lf 138550008840236) (lf 2617319431)) (node (lf 101715631349897) (lf 127558718603428) (lf 90170288537626) (lf 101715631349897)) (node (lf 6912598055) (lf 2056403) (lf 122059079008326) (lf 6912598055)) (node (lf 101716973625493) (lf 3408175) (lf 101716973625493) (lf 101716973625493))) (node (node (lf 110512261111941) (lf 6107603027) (lf 90169080578056) (lf 110512261111941)) (node (lf 2214830101) (lf 62129454243881) (lf 140748226822176) (lf 2214830101)) (node (lf 101716705222821) (lf 8523833435) (lf 101716705222821) (lf 101716705222821)) (node (lf 137451705688218) (lf 3227975) (lf 137451705688218) (lf 137451705688218))) (node (node (lf 95668115988614) (lf 12765696389844703002650) (lf 8781695088973470040072) (lf 95668115988614)) (node (lf 87421577519247) (lf 7584129069) (lf 8560181053094384680996) (lf 87421577519247)) (node (lf 103915728511141) (lf 1148555359906676926) (lf 103915728511141) (lf 103915728511141)) (node (lf 12819325087) (lf 3391835) (lf 12819325087) (lf 12819325087))) (node (node (lf 7822230220957885309060) (lf 15101321377) (lf 127552879132686) (lf 7822230220957885309060)) (node (lf 1008911880453079196) (lf 8657969263) (lf 127556637229126) (lf 1008911880453079196)) (node (lf 62125695672361) (lf 3178765) (lf 62125695672361) (lf 62125695672361)) (node (lf 141300197695665) (lf 3252619) (lf 141300197695665) (lf 141300197695665))))) (node (node (node (node (lf 1204357) (lf 1630279) (lf 3375485) (lf 1204357)) (node (lf 14429659287) (lf 15369789603) (lf 87970862596116) (lf 14429659287)) (node (lf 1351717) (lf 1056881) (lf 1949806) (lf 1351717)) (node (lf 864788446912544936) (lf 3162383) (lf 864788446912544936) (lf 864788446912544936))) (node (node (lf 9597689991) (lf 778319) (lf 16107765872) (lf 9597689991)) (node (lf 50029859676187) (lf 61029808136231) (lf 108861986488346) (lf 50029859676187)) (node (lf 8486285992611741450374) (lf 16980549861) (lf 130856782774366) (lf 8486285992611741450374)) (node (lf 104465954029718) (lf 3424567) (lf 104465954029718) (lf 104465954029718))) (node (node (lf 2195500) (lf 14295916693) (lf 122054918258696) (lf 2195500)) (node (lf 10537361557) (lf 136905372803273) (lf 103365099356196) (lf 10537361557)) (node (lf 128104447385737) (lf 2072701) (lf 128104447385737) (lf 128104447385737)) (node (lf 95509714830349899919622172) (lf 3178833) (lf 95509714830349899919622172) (lf 95509714830349899919622172))) (node (node (lf 10403094675) (lf 53332690001951) (lf 90169483231246) (lf 10403094675)) (node (lf 8191210140627843104918) (lf 1639378441600794668) (lf 140748495257636) (lf 8191210140627843104918)) (node (lf 131403519221927) (lf 9482770504547611443392) (lf 131403519221927) (lf 131403519221927)) (node (lf 35738356162593) (lf 3408231) (lf 35738356162593) (lf 35738356162593)))) (node (node (node (lf 89070240841860) (lf 117661167575174) (lf 3408255) (lf 89070240841860)) (node (lf 1253401) (lf 827491) (lf 122055723565076) (lf 1253401)) (node (lf 8412490009117514285188) (lf 141303419363505) (lf 140752387571806) (lf 8412490009117514285188)) (node (lf 1080969475564880040) (lf 3227925) (lf 1080969475564880040) (lf 1080969475564880040))) (node (node (lf 10134610055) (lf 5302181903) (lf 8855301948771138011194) (lf 10134610055)) (node (lf 102815008792731) (lf 131407277777095) (lf 9445471644047699640352) (lf 102815008792731)) (node (lf 89464347826477860678582280) (lf 1693419988130267192) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8120639529) (lf 3178821) (lf 8120639529) (lf 8120639529))) (node (node (lf 1216014782356905990) (lf 122609976631495) (lf 8560136001704948105224) (lf 1216014782356905990)) (node (lf 1302559) (lf 9150666052579047833768) (lf 127554355527716) (lf 1302559)) (node (lf 128105521160329) (lf 70927023726687) (lf 128105521160329) (lf 128105521160329)) (node (lf 9298023808194401632412) (lf 3342673) (lf 9298023808194401632412) (lf 9298023808194401632412))) (node (node (lf 10182836931263069331474) (lf 139653010940062) (lf 122055320911886) (lf 10182836931263069331474)) (node (lf 53328528793625) (lf 110621361578709332567638062) (lf 108864268189756) (lf 53328528793625)) (node (lf 131403384938639) (lf 3318163) (lf 131403384938639) (lf 131403384938639)) (node (lf 141300197744817) (lf 3309933) (lf 141300197744817) (lf 141300197744817)))) (node (node (node (lf 1105927) (lf 15570903238) (lf 138549740404776) (lf 1105927)) (node (lf 84122774184073) (lf 128108474425509) (lf 108861583835156) (lf 84122774184073)) (node (lf 2751782947) (lf 2056437) (lf 108864268189756) (lf 2751782947)) (node (lf 11363716797751741415444) (lf 3424553) (lf 11363716797751741415444) (lf 11363716797751741415444))) (node (node (lf 145137145552902) (lf 184725470445646) (lf 84671522357256) (lf 145137145552902)) (node (lf 18143888236565) (lf 1071983720075411622) (lf 122056528871456) (lf 18143888236565)) (node (lf 97318121824393) (lf 136905574121656) (lf 97318121824393) (lf 97318121824393)) (node (lf 16711622809) (lf 3342661) (lf 16711622809) (lf 16711622809))) (node (node (lf 10604372102) (lf 6376087635) (lf 127552476479496) (lf 10604372102)) (node (lf 88521357582479) (lf 7584178277) (lf 8560136017098110894116) (lf 88521357582479)) (node (lf 401453) (lf 1153061709118554302) (lf 401453) (lf 401453)) (node (lf 4228243487) (lf 3539285) (lf 4228243487) (lf 4228243487))) (node (node (lf 7822122132367603810436) (lf 8657838113) (lf 103363622961166) (lf 7822122132367603810436)) (node (lf 53330676293657) (lf 1144046262788341934) (lf 130854501072956) (lf 53330676293657)) (node (lf 26941189365801) (lf 3211529) (lf 26941189365801) (lf 26941189365801)) (node (lf 141300197728433) (lf 3359091) (lf 141300197728433) (lf 141300197728433)))) (node (node (node (lf 4764803079) (lf 745551) (lf 139649520484396) (lf 4764803079)) (node (lf 720660063086346376) (lf 134155989721252) (lf 103364428267546) (lf 720660063086346376)) (node (lf 15503532199) (lf 137455329886418) (lf 130855172161606) (lf 15503532199)) (node (lf 103915996881045) (lf 3309873) (lf 103915996881045) (lf 103915996881045))) (node (node (lf 756688309476966532) (lf 14295916691) (lf 8560027915313891016712) (lf 756688309476966532)) (node (lf 4093911069) (lf 13282160193960349040680) (lf 108862389141536) (lf 4093911069)) (node (lf 97318121808009) (lf 8255135803) (lf 97318121808009) (lf 97318121808009)) (node (lf 1548349) (lf 3293511) (lf 1548349) (lf 1548349))) (node (node (lf 1812111379) (lf 2072801) (lf 81373390077966) (lf 1812111379)) (node (lf 105014032031887) (lf 8389435437) (lf 9445624768634053771300) (lf 105014032031887)) (node (lf 12617908397) (lf 2105473) (lf 12617908397) (lf 12617908397)) (node (lf 17114325179) (lf 3318163) (lf 17114325179) (lf 17114325179))) (node (node (lf 2080579607) (lf 141302345490593) (lf 130851414065166) (lf 2080579607)) (node (lf 1008911880453079192) (lf 925807) (lf 130855172161606) (lf 1008911880453079192)) (node (lf 11216124826914795126824) (lf 3195149) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 141300197695649) (lf 3449251) (lf 141300197695649) (lf 141300197695649))))))
set_option maxRecDepth 524288 in
private def p11325 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x7ac096431d863a0d5a191c323066d042e00981990286042a159c17f0356060214ec2b3024d006e00d829c877f00b4021434f869e10aa002c00507d508b611683bf041915fe11580190aa308d42a8803883970cb42a8853a81a707d40e5406980d2034c058457d833e042a2bdc1330206042a155c13f032108de113823685070a0c155433587920f1c1e5832907720cbc19a82048af308a411a45778ad2150a106c01f0419052e0ab82e48107020c0a5429d803a0a7211dc08304750c0e1148303046915d600681108ac708bc2b14573845608ca03cc0cd00f111a614a829108d115c60ad84f48adf032c0e7456d881600da207c22b00a10f06065834d04c10d461bf83c9046902260118558801f0224007404d8032013219cc33906a20d2c1e0840e8ad708ac11a4569872608d2125c24b0405159e00c80388393005403a41c7852210c20d4c2d304520daa0cbc1c9038e06a40cb4565804608322b1c023041515860b2852c88f700641f6804f007200dc0eb807f02ee11ea144c09b033601d2090c00f0242069a0f5c28903d5157e0db80a28abb05c406c805a8a6b0854016853480b300cc02c435186720d422adc221079608d22acc22b046a0e2c028437787020dfc1d3853d06ee08121ddc159008d0c06114830104690dde00f8377077600dc01c820d035a09321e7c0db01fd02ee18680ba87170e2c1e7455186f60f3a19ac55104190af61128555066a0af21dec3bd07950af600f83770776083415e853a8aaf0b8c29580468aab0cb41b9c373008d154e1f8816d072e07ec09e81868aa30aec29d432b865608122a7c3d901c6015a2a6c023045e013a1eec02d04220f74107414f804e0f6409b809b07ed04ee09d814e8a970dfc1cc43d980ae0f6402c454982de05c40d34547804e0ffa29bc0e30a4703940d343d983c2148a1aec013004e14da063c0c700ce02ca15bc0bd06ba0c9206fc0df056d0c5612283d50629093608d81a5070d08ee11d824d048a06bc1ec4545803200da29fc29107630db40224325812600da0d9c3250365051e009814686cf036c1d8433586fe011a0d9c1b3066901f6006810e80f301f4003807881770fc40b682cf01b2035c1cb813903f6063a02fc0bb00bd0d761fc804486830da41b3834106b914ce02b802f034d14b604e852c881b0d4c17a4147828e00fa205c539040910260a08190851704141454405829a063a201c201061e063a1dfc2ed07e60efa1ffc013027e00fa1fec16d00b10fee00c804e855b055c023428b852e0ab414543f182da016a1f6c01900a1077e019805c83770d140ef81ba826f04dc0a481a687c700cc02b43df80320df4297805087bb009c2a243db844a0ffa196c225046901ce1968072875708941ed438b87560e2a111c40504450f561f183d48787102c1f6425d881609721e0c40b0811018e206806287530f7c1d443bd87fa0ef21b5c40306d5000e2018002871b100c1f8431587f60c5212ec3dd04b9088e1e1822286d70f041114063871a018a001c36b00050906117853281170904045453986520dda291c165034d0fce1ef83f284db09f4136447b8232068a200c15900570a542a04029805200aa0f6c1ed02d6063a015c02b034d0bbe16982ee834700e401b81ad034506960d2812c86f70eac1bd43ff846a0f241bf8044828b05642634115828a069a086c15f00130454004810c859f00c40b78058856f03740d3414f829e069a142c2d1059e0a1415b43f986ee0dfe202837e87ef009c008803e83d307a40c043f5844a13e21f7c333034d0fb61fc831487d7002c08743e9852215021f2c16103010c6629f829106310e3e1fe838e83e307c40d3833306d10f6e11482270a450d0e1a181ba87a7087c02f43c5804e0162198c0e106610e161d58384875b09fc1d6427b86a609ec13743b3845611ea1d8c02700ad0cc603380b085cb088417242bf857e08120e5c0cb02010346198831e815b0d840c04081815602b404081cb01a10eb61a9826e85eb0c2c15782f4874b00cc1d1c0db00ad0b96172804683ff05740c341f183e207fc0d342e58a560b921cfc3df073d09b606d826c873302f4022439781ae03640d34387823614a2129c3df07dd022e045825286eb0e1c2018374872b0f14111439386520f221bcc04704660dce1c283ab079d0dc6023838100720cbe1fe837880bf017c054424b8496011a195c389065310141d8431987660812125c38507560eda0d1c12d034614e41ca41cb8346092c1c941b186e20e8a0d7c40b07a506860e581b106520682097c1af025e0cbc1cc83f508010ad61ed83f507d10a7e1b983f706290a761b983a503450a261d683ff072d06961f2840d0729049e08181268247048c14482b4814b0a7418c829e813f02940d2809e83fb0cac14d41ef83fa07bc0d342bf876a0afc1b7c36f07d50ece1f683a787fa0eca125c3ff074d01ce039824a866f06dc19b4359811a09ac0f18253063a0d622a2c05700b2010c020808d03c206d408f4543852208122a0c04706db0e041b683b3040914fe14882e28a7b0a54102453b803e00e21dcc403077114e620683a48a6f04fc0214535855e0842299c02300a114c60a380428a5f100c1c3452d8132069a1c8c403072114ae1f783df07050f861f183e0829708ec126411f823e069a09cc14b0272069a294c2830551) (ReplayFast.packedGroup 6 0x5440c8404d88da013407180f1810e141a071c201062210140b081410026030c07140e58a5a0402071c22b008e0de408f854106fa0b5c297836b00a60904067826501a309ec27d404d809a1112066c34303760d92064c21908a20b2c150822e818708541df40b7813e11ca056c15d032102ae0ac846480d31004233404d809a0c441008069015300640a8808f02c20624094857f00720b74205408f803208ac2ac83ed05ba0caa034c04d02b605640a8808f08ca0a041888201028211ac0c480cb069a15bc0b3816b06ca0d140de806903e1023e026815b011d028e204822905fe0492047c47308120f24194820304860e1c235404d88da08041888281008e0df42978381065e006401b808f007204a407f818f019e0584026401b803613b204fc2ff07b1022e17f82290ad1021e17f811a80e30124146836c80c3009c0a1801306ce022a00dc061003601c41848157055a054c08f855507060dfc26d822702960e7c1e4803309c208e40ce80db075a058405684e68103009c29840618416006c030807182ae0c24074804b008e047c125855507060df41bf821f0452089c121839f07220f2428f85270472052c019836704e20d1c0ce845902c2084c1308181056605fc28c80b5018607040f2812b010212a2030c30902ae047c2aa822700c20fd401981e90a06036c0b881df02de0342030c3670a6a147200dc30902ae047c0a582ad06fe0f2411c8227060615541c1839f0416006c25f84c1098600cc29a81e907c60164135816105ea06041b084c480370c240ab811f0296092c156837f079208e41138541051e0a4c181855502a60df41c88383073e082c13b80610036138426d840d09cd01861a382710486087c293851f04c2039405a8071095202dc05480ab00c20cec18a407181c203240ef82370a31006e156837f07920c2411c827702ae047c0a5854105260a341818381074e0e0c1cf820b003600cc29a81e907c60164046816102fe06040aa812903ce03d407b833900e20bc409b8087082101c62098415083e027c03880a3019a057a00dc20b00360ab41bf83c9061208e413b81570aaa0e041d3813b092e038c290401b855a0dfc1e48309047209dc0ab811f0a820a4c2aa815307020e3c197837d07220e0c1cf806b01e214d404f805902c20acc0c0815503ce03dc00d84110616116a078c13b0a4209ec06780e1016e129a072c0cf01e20f940ef40e3802a0814146827b01c6039408a83dd00160432105c2ad07020e9c2a18504832704a40c9800883470a4417d81a2803702f400d82b684130b5412c836a826708a40994025860a0bfc2a0804704960de4149828f05ae0df41b583b9047a096413183c3041608241f3802505510426200822507b6159419684070526042416c83c9078e0f2c101822307720cbc126c23d00d9046e114811e82130ebc1db83b906f60a9429d83d3035a0424126406d83960a941e981ad023601b4096824507aa0e6a127c22506ed084e0658260841f0a44180420d860a0c620d2c27704710346157828b04fa0944127826f06aa0bc418f829901a1067606d805c826f0bc417982c882670b4c17640778a5a01da092c13705dd03460d3811501a20b2206cc21701f20f8a045c05907c603641cb8121024a022c1094041804e050c0098041007e0f8c09983968287004c04e8142833714b40a3410d83360674066810c812b0f24194820507960cbc1e383b9003e08341e980390576046c04a81a483d3083c10982af043906d6113840683531334268849d044e07a20cac447066210da0a9c30902a5006e000819500360e82066c0cd033e080c1028243051a06a403d81b50ae908de0b081548337152402e82b10a4501060208147042d04ee11b8235044a147203bc13b007d019610b84268023004404b806500ed01e604d819b00f10f760878111033e057a0f4c2d300dd05560aa81e882a714f414a8153074e156c2ab43d985a6155a0d4c19f00f105c6072817103bd04d60d483c6822b04d408a42b18562049a1c6c0090342064203ec00700f904f609e819d00110dce0fa81d2842300cc1f180d707b1053e0b480d900a905260fa82010a35048e112822708a5047e1b98234807b003c02c816907ee053a007c05902d20f8c0138149001e00f4108820f011a047a007c149029a01640b4816507c6099c01383dd071a084c091800e8087009c008821700850cd6112801f066914e62bb83ea864b089c037c25b06d500060498325000201ba13ac13d0af50726013854e822700540048113025200340e4807b011e090c01d85390405037602b80dd07b1050e0a1803e80cf019c00a819f00f508de13a823680b7036c02d457b83320022299c3970a650e3604681a6815f073405781d2826f0e341e3400f804e04dc01e800e87ef025c1fb45658aee0cb22afc19f00110a260088288828b056c0a243c1802615ea117c22f0ac90e1e14083c0810f021c2af42bb85760e1a2bec1f5032114c600985308aef0e4c1024301840a0e4c180454b85a60b74176435780260d5a215c0150af9101e182857687a7007c01b42a5844a0832060c0c10161068e15282be816f02dc1e9407f80fe068a1f5c22707d50d2e14f84070695102611482ff04690fae13a823284cf009c1fe408384ce020a1abc13f021d0cde188840883d7152c1e441ab8356)) (q (ReplayFast.packedGroup 6 0x5440ac815b0146086c16980a501ae0a4417d8205099a10c41da83af0626094c1b7820906d608040618257030e04a415f82c105460c841a540d789ae10fc26e84eb03f20bfc08681ca814705240c6818705f20c4409481410882072c26f4099800a00840ba81610132035c10d820f05a6056c0ac80e909ea112428984fd03f20bfc05181cb045a108c15381d50355035e1d283e301aa083c28580db09410266002815b029200840a8809901ae05040c883110a11035e0ac84d3099210ec1888225003e0bfc05b81290aa102660ad814902a20e941f180d5013205040c883110a1e036c252409982b2133406d849c80cb14b42a340618aba0b3c0b68151031a07ec29940418992068c2674035874a01640b68511036a1432002c307000a0d7c010804100ca00d4133831300c2085c1ae80a5023610c2030c02104ce0d9c183800507c6035c030811b040a155c1d382210796049201ac021000a019401a8041060e11640b6805900b6048c08f4035860e00d408f8143043a0b940238419030a0dfc21183c906c208e2032c021000a0104183835f02a2056404c803504ce0c4c06c80648133087404c844b059e154c21d409986be050c189816d07e20ff402c805b002e02641398227084a154407d810d8252061a04cc50b09f60cd4196404186be0014174831305a60c1c010814302960434106845706ba010410b809900c104360a5835f000a0ba4189802102a2043406cc35d05560364020410d86be00141748313060e04320a5c005060e0d7c17483130286021c032c02102b202dc0a5800f00c9052e052843f043a071a0a1c035021904ee0ae8274826f0a3403f413582b21342095c129039502de0a880b70321001601080bb000904960928526824f049c296408b829e1582002c00501e101de0fa81fe805f089c08f402b80561342002c02102a204040a0800502da0c340c5400580420544080814102b6001402080130132009c0a784f103ea01dc0b28186800b141c08082fd0282056c0a8835f0042022c01783ab000a15a4102412584e608c2002c15102b60504045802106be00bc1d5821905fa0a3400480050366053c166835b05420d3c28e8455046a0ef4152402f84fa00ba045c021024a0a340458204824b0024108819909e1036e12d8028805f0e8c13680db00b600bc12a826f02d20c7208dc295052213a2080c1590995008623680ff0042141207fc291040a0e9c1e580cd860a15aa065c3070ad5030e16982fb05c102de0fa8144814f02d429f4089819a01a2029c2950522133a028c271020101361718221046100a609a840880470c1c09b4021809a11b401480b7029a056c0ac8151057213540fa857d030e0be41868161045615ac028855907920f34010802306fe0ca41f98045040a080c16c8223047a029c272854b05de0a0c1f3833d04d20972014c02901fd0146115856b0716014a014c0290a120504026815108da056c02882f901fa004c061808901960a3410283a7079615aa07ec15b09e101460a0801301860142044c141061a0146028818b09de05841838088819705740fa818701960d5c081817303c2076c07e825f039d0456183807281ff013407f846d016f056421d815b016e04a42bf82f9060e052405440ff809a11b40a080b70889034e03f8442816f08ac0ac81510572023c0b080ad8276062a055c07f08d50136014804d015601cc200830709cd02ae0268068813b011c1fc854480ff05742af405183ea02b2026c029009a01cc1838508809b013417c830d023611fa026c02900a20504014819102ba0132028c1f5009b120423b8307023e0d241724029809a00a406680fe8053014417c807f005201cc09f820102a2061c0b0822b0ad60f241e3837f0a5e011402980b5019e0a0407e40738456047a014c0ab02a2056c03f813f0402061c009846b04020a0406980cb070e0d3404c809d01fa0dcc03981e1047e00a409040ab80a20c3c0928291016d014602680510156033611584070802138a055c051015601440268469040a0edc1c28049016a0e9c1e583b504a608042388305041a0b9c1108347046209c408a810080a301fc0268201027e0aac0c78151019a058409f804704560df420380870a5e144402881ed02ce005c29683fe819b080403f813f055605740a8804d0256027c10283b5076e0e9c1298385079601242388305041a0b9c110823108d611cc13881c3038a07b4066842e825701341488470822b04541304125809a11f208ac32306d101fe026820101fe08ac203807f022a05640a1843e822b03fc02681750802045203fc0ff009a041c092807f02b608ac20382010286117422782ff0ad60f24194812b0405050e1158407015204ee17c81378ad60f1c1e5852f065e11ea03fc04d01fe0494083822b080e05d40238381065e0df4297822b010e01fc22e41258456101c100830f024a02a42244125820e05d408ac04707020cbc1be852f0456101c224807f80320fb402780390232075c00c804f00fe00da07fc04d022a0a040268201061e03fc1db8385008e056c238846b080e0d34113836506a611ba08ac11502b604942a1820308f204ae121838681ff013407f4125811611ca08ac3e9010e120a086c21d084d03fe2a1847c81ef0d341b2404d809a03d620084ca81c70b4c17f82e2809b05041888201009a) (ReplayFast.packedGroup 6 0xcc4251402380461442018c46b08e20a441828543080e14fc1da83a7044202d405e82530796117c1708025033e0d1c23a81f703a500be148853f060202f424c40298972118c148816d060212ea010c003004200a420084cf091202f429f40298112008420084cf052214fc29c80b501721334198849c803b091c124829703720c7a004c3110039000e0018444800f08a417f83510731000e00382b902ea000c0438047049e0024017803102da00d4014805d002e0adc24b4029800e000c2a0828d02ea0ae40438047049e00241bf83c9005e009420084db028200c40b6830d0052050410c803305a100d600180070802021c0ba82b9008e093c004802f09b60504018830d02da150414680150052011c1bf83c907d6009410c82d100660174005811101a206ca019c04706fe0f241f585210a3a0ccc29b4031808e05d415c8087049e147a017c0090006011c0ba82b9010e093c00284be805300c41584009800615041468007006600240a08029053a077c078830d055e07a417b82c9011a078c1f783588053021c0b685068013000c023837f079200241f580070066021c200802903be139418682af03d20bdc13584e0805305b42724009800e00cc0018541051a100400284ad0282002414e81df00520c3415781e905ee0b2404681e304d60d64073833301bd00a6043800509850026043800502da12ea001c007057205d40a8815b00120504001802f006e00a400f84ff09de0c340c481f70a02009401a83c8806f056c0ba816d0052007c27f402982ea102401483c909de00d61bf83290732081409b848a805f05040ad8151057200140ba802f006a12c425984bb061a06240fb84bd060e042201ac00502ea12cc014c40907920dfc02280290652080c11e820505260f2c19783c707720bfc200806c805f1004002817502da12cc25d82ff005210241ed856507920f1c1e5829306520ee4197824d0405000e004814102a2001c019802b005e0a740ef8003061a0abc0c481e905ee0d6404681ee805f05b4001c507040e012c15c8175000500ae00284b480131004003804b057200140ba800902da12ac01184d08013001c02582b902ea002401080230056007e2008225003e025412781090466011416e80f30ad900ae20084c88047100417f802908120f241e383cb06fe0ca41dc832f008a08141018293047a01b4001400982b6100426380070066077c0a88009061a0abc0f482f7011a078c1ac8139003b07dc0c4400982ea0ae4003804b040e0084001840109a1000e014840907920f341e383cb06fe0ca41f9832f008a0e64102820301720a4c11e8003003a00240d78244800700e401b8091048a0f440d780630012045c001402188020014255400985fe08a416983e7073a0a0c09982eb03b2058a003c0210046100401780070a82011c039828d06fa0be41dc843d0282063c0648541051a01cc17c8401010e10f40a0811508b600ac22c400788020ae40ba8151087605040c5818705f215ac1e48329040a0a3414982df000e00240d084210852105c1638119025e10b2017c43300470ae40ba840108da08ac00c800f0046150404e804700e604541bc8371035a0df41c282d7023204b429783950736013c1f0826501de09e2011c15108da08ac20080210572008c0a080ac8047056c236840100460c4405481f7098d008e20082b9000a008c01780cb09a500be11583c9078e0f2c1bf852f065e01141fd80eb0a89008e1158023095d00ae15782f706c60b22012c30703490086222816108da003e115808f07be011a003c15b01a500160108025078a00840128027029e05940328021000e003c002802504ce00ac017820102ca009c0a78087023608141da83b7074e094c1c283cb0a22012418280b5009a09c4072400f80560084012826702b202dc09a8129001e0102003c00500420094133802b005e08040b28027029e0be40c18007010e046c1028557076e0e9c110838507960124118852d016a0142003c367004e05640a284cf0a8614b41d7803f0352001c06a80c0805f145401780a50a2500be0ac84d2805700840128027029e05340158055006a00bc040814701f210141618126806b08041888404805f0014010802504ce0534015802f02a2056c0a4818680570094010802b004e022c0a3402b800a0084012836704ce059401a802b005e0804013814f01460a041a0402b829a009c0a7815102b602dc0158149066d00d60108165004a009c0a78267000a0c44015819b005f134c03b8514805705640cd84d2804b00ac010802507fa005c0b6802f061e100c030812906e20fa4224402f80560084012816d00b20014017844d0a020af4289402f859e05440ac855309a500ae01080bb004b026401a8099000a0094015814101861452012c06f0042016c01580050132145404f83ab0a1a13fc012802e80df00841f180d5074a026402d850d0946089c0178541008e0b5c037837c8057016c04c802a81870804188818e814b0b4c14882fb0aad028e1998532813f0c44100814102d2059413f83cf0a6608640db82848133016c0434077852a027a02dc05b02a2001409a851504020cdc01ac5110a860e9c1e58021060a0cb401a84fe80b70084002815102b2056c04c80590146016c107815b09ea112427e807705fe04aa02dc0210132016402d83ab000a))) (q (q (ReplayFast.packedGroup 5 0x540ae800b001e000c09f800d00390056001854100a6003e0158001029a002c13380030802011c2a0808706fe0a341e48025002a0d740ae807f042a005c007852505f2155200ac26709c900360ae801500fe02d4038400b805611b4001804706fe0f241f58073022a15cc04382f904e2140c283850906a607dc07b40038002000c0a8800b001a04fc00f800506ba085c2a383e300b202140b480a1021606640f98275050e0a6c18b8327015e06f40e6401f807a010a006c00102a2000c0058005096a003400b801f040a0ec41d380bd07960094249401f80020544001800b000a003400ec547004e0a3413a80a1010a015a00bc1f7066d00362a3813f06ba01fc0cf83f701360b141e081a702d2062a005c1590002000c13384d1000a12ac01382ff0af20f241bf83290732011410184890172090c24e807901b9000e006800b00060a4410283b7070a0e6407f845e801b000c00280ff08c5002e000800b027e000c15c8151014e0052005c003052208141d383cb019a01a2001c003001300ac2368017017a1232001c001020204fc0a8807f051a002c1d88003016a0052001c001027e0544215807f051a08141d383cb001a067c1e08013037e0ec405a80b900ea0a24001809702a215ac06582ff0a12141c004816b034d002e0008101027e01fc1468205074e0f2c0a8842b001600340cf8013000a12e423180170ad6032c05a82ff097a01d414484bb0012025c0b58120802f01141d8837f05ba0f242b5400f851a106c1c682db0839000e0a0846b08c202ac063801d00cd00060018001000a11241488543076e0e9c1c283cb019a10e429c83990a7e02d405c8433032a10d2000c0030002001e1f485048003000c0a8815b0042001c00780290062000400f8291060a150c29f8539076e0e9c05a80b906f60f2c11c80f30ada00ec00b812900ba008c24280e1091d008e00a84f30662127a00ac015033e01fc215800d020a07f403d401f82a2056c0078001005200c40ba802309220ba4019801f03be13f2000c0bd01260e641d88381051a0cbc1c7803b03260002019c15102b600a40188033076214e405a80b90a160cc425040338ae2067c0a8828d05b204ec03f8113026202d40628537008a1284285832506f9008e2888023081207ac24840298456101c282400f800a12e42588291060a150c203853f060215941da83af074e087c110822b044e02d425d84b304a60e441e58463096e077c0b882e10472033c070834704e2126c130805f090e067c08981d103fa0c6c0de4007800a05d40b0800f005200c40b68023005e124400385108047008c148853f060214e405a80b90a1a) (ReplayFast.packedGroup 4 0x60048003000205640ad8005001a099c007813f0016007c1db802f070a0e6424a400f89ae083c26c400d82b60024001800d0726002a006c15b0ae20334235400b8a8613d2004c0090002099c00180fd01e10026004800b08da1504023837d06fe0f2415c82e9049614bc1dc8573001a000429a84f8801b08bc2b1854d0482047429482b50105002e07880098012002c00080f5000600ac023808706fe0f241f5800d04ce151c04d81c90a4d0036023837d07060ea42a0828f0526092c0358107001a02fc0088225001e1552008c06b020e004c29a83b30021004e0438107002208ac23f40118a82011c05f837d07060ea414782930496047c007c2d705b60dac11e824507a20f5c0d88197067e0a7a006c04706fe0f241be83b90a5e150414980870496003c112855504660b5c1b5800d08ed003e28c85350a2d00362a6856304ca08ea005c15b0002000c00883c90812002c13384f68017002c00883c90712056c07a8001029a000c00683b1001e14d423584ef0ae603b42a6400f80220f240ad8003001d0046005800101ea004c0a6815102b6000c1bf8329008a081410180b501720a34121813d021e01f40088103093e069c05981dd0161003e2048518801b056c14682dd0ad602aa005c15b000b000c00284b08007000c2a080050002)) (q (ReplayFast.packedGroup 2 0xf1c0bb8002801b05e40be800d07d9000600084ec801f003c27c4009842a0022005c04706e2047c1be817b0015003e00084ed044a055c0074011803611b2007c309023d00361ba856680170064297840e800b0a540024009805a14c2003c001003500160ac83bb0a56038a001c52f07d900060008009000d) (q (ReplayFast.packedGroup 1 0x8ac00584070006003c00485048017000c00780290a6a132c002850680071114000800d003208ac001800a801b00040ba8010800708ac006856b0afe) (ReplayFast.packedGroup 0 0x30016001c000800f0a6a002423f800508cd000610580008017)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11325 : (runProg 5 (evenMask 217) (s11325,get4 s11325 0) p11325).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h46 h72 h85 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have u110 := (R (R (R (R (R Z7612 u21 21) u44 44) u46 46) u85 85) u108 108)
  have u104 := (R u110 (R u102 (R u101 Z1933 101) 102) 110)
  have u98 := (R u110 (R u102 (R u101 Z1936 101) 102) 110)
  have u118 := (R u110 (R u102 (R u101 Z1939 101) 102) 110)
  have u70 := (R u110 (R u102 (R u101 Z1940 101) 102) 110)
  have u6 := (R (R (R (R (R Z6964 u21 21) u44 44) u70 70) u85 85) u108 108)
  have u34 := (R (R (R (R (R Z7590 u21 21) u44 44) u85 85) u98 98) u108 108)
  have u40 := (R (R (R (R (R Z7605 u21 21) u44 44) u85 85) u104 104) u108 108)
  have u54 := (R (R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108) u118 118)
  have u2 := (R u34 (R u6 (R u1 Z42 1) 6) 34)
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s11325 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1652,Z3862,(R u1 Z9 1)⟩,⟨(R u27 Z524 27),(R u110 Z2477 110),(R (R Z7157 u44 44) u108 108),(R u27 Z524 27)⟩,⟨(R Z829 u72 72),(R u40 Z2865 40),(R (R Z7604 u21 21) u85 85),(R Z829 u72 72)⟩,⟨(R Z1225 u8 8),Z3375,(R Z1225 u8 8),(R Z1225 u8 8)⟩⟩,⟨⟨(R u1 Z100 1),(R u37 Z1880 37),(R (R Z4824 u8 8) u72 72),(R u1 Z100 1)⟩,⟨(R Z614 u108 108),Z2594,(R (R Z7328 u21 21) u85 85),(R Z614 u108 108)⟩,⟨(R u91 Z973 91),(R u57 Z2947 57),(R (R Z7781 u44 44) u108 108),(R u91 Z973 91)⟩,⟨(R Z1356 u89 89),Z3563,(R Z1356 u89 89),(R Z1356 u89 89)⟩⟩,⟨⟨(R Z189 u72 72),(R u121 Z2106 121),Z6805,(R Z189 u72 72)⟩,⟨Z700,(R Z2673 u36 36),(R (R Z7469 u44 44) u108 108),Z700⟩,⟨Z1028,(R u121 Z3132 121),Z1028,Z1028⟩,⟨Z1504,Z3661,Z1504,Z1504⟩⟩,⟨⟨(R u1 Z424 1),(R u110 (R Z2378 u109 109) 110),(R (R Z7055 u21 21) u85 85),(R u1 Z424 1)⟩,⟨Z765,(R u54 (R Z2774 u38 38) 54),(R (R Z7547 u44 44) u108 108),Z765⟩,⟨Z1148,Z3280,Z1148,Z1148⟩,⟨(R u91 Z1596 91),Z3762,(R u91 Z1596 91),(R u91 Z1596 91)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z1786 u33 33) u36 36),Z3874,(R u65 Z22 65)⟩,⟨(R u91 Z550 91),(R u121 Z2529 121),(R (R Z7202 u21 21) u85 85),(R u91 Z550 91)⟩,⟨Z896,(R u54 (R u40 Z2875 40) 54),(R (R (R (R Z7617 u21 21) u44 44) u85 85) u108 108),Z896⟩,⟨Z1249,Z3384,Z1249,Z1249⟩⟩,⟨⟨(R u65 Z116 65),(R u40 (R u37 Z1961 37) 40),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u65 Z116 65)⟩,⟨(R Z640 u5 5),(R Z2616 u59 59),(R (R Z7381 u44 44) u108 108),(R Z640 u5 5)⟩,⟨Z989,(R u121 Z2979 121),Z989,Z989⟩,⟨(R u27 Z1395 27),Z3603,(R u27 Z1395 27),(R u27 Z1395 27)⟩⟩,⟨⟨(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38),(R u110 Z2162 110),(R (R Z6814 u21 21) u85 85),(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38)⟩,⟨(R u110 Z707 110),Z2695,(R (R Z7492 u21 21) u85 85),(R u110 Z707 110)⟩,⟨Z1032,(R u54 Z3173 54),Z1032,Z1032⟩,⟨Z1525,Z3690,Z1525,Z1525⟩⟩,⟨⟨(R u65 Z443 65),Z2398,Z7091,(R u65 Z443 65)⟩,⟨Z777,Z2806,Z7562,Z777⟩,⟨Z1182,Z3316,Z1182,Z1182⟩,⟨Z1620,Z3789,Z1620,Z1620⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1814 u97 97) u103 103),(R (R Z4747 u8 8) u72 72),(R u65 Z63 65)⟩,⟨Z570,(R u54 (R u34 Z2553 34) 54),(R (R Z7223 u21 21) u85 85),Z570⟩,⟨Z933,Z2903,(R (R Z7628 u21 21) u85 85),Z933⟩,⟨(R Z1253 u72 72),Z3441,(R Z1253 u72 72),(R Z1253 u72 72)⟩⟩,⟨⟨(R u65 Z126 65),(R u40 (R (R Z2032 u36 36) u38 38) 40),(R Z5775 u36 36),(R u65 Z126 65)⟩,⟨(R (R Z666 u69 69) u109 109),Z2627,(R (R Z7412 u21 21) u85 85),(R (R Z666 u69 69) u109 109)⟩,⟨Z1016,Z3093,Z1016,Z1016⟩,⟨(R u91 Z1421 91),Z3633,(R u91 Z1421 91),(R u91 Z1421 91)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z2214,(R (R Z6849 u44 44) u108 108),(R (R Z323 u5 5) u8 8)⟩,⟨Z749,Z2699,(R (R Z7499 u21 21) u85 85),Z749⟩,⟨Z1095,(R Z3233 u59 59),Z1095,Z1095⟩,⟨Z1551,Z3707,Z1551,Z1551⟩⟩,⟨⟨Z496,Z2435,(R (R Z7103 u21 21) u85 85),Z496⟩,⟨Z787,Z2841,(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),Z787⟩,⟨Z1194,Z3339,Z1194,Z1194⟩,⟨Z1642,Z3818,Z1642,Z1642⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u1 Z89 1)⟩,⟨Z596,Z2582,(R (R Z7276 u44 44) u108 108),Z596⟩,⟨(R u27 Z941 27),(R u121 Z2932 121),(R (R Z7716 u44 44) u108 108),(R u27 Z941 27)⟩,⟨Z1344,Z3512,Z1344,Z1344⟩⟩,⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),(R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40),(R (R Z6780 u21 21) u85 85),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨(R u6 Z673 6),Z2647,(R (R Z7419 u21 21) u85 85),(R u6 Z673 6)⟩,⟨Z1022,(R u57 Z3106 57),Z1022,Z1022⟩,⟨Z1483,Z3642,Z1483,Z1483⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),(R u37 Z2290 37),(R (R Z6867 u44 44) u108 108),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z758,(R u54 Z2760 54),Z7520,Z758⟩,⟨(R u54 (R u6 Z1114 6) 54),(R Z3260 u123 123),(R u54 (R u6 Z1114 6) 54),(R u54 (R u6 Z1114 6) 54)⟩,⟨(R u27 Z1571 27),Z3718,(R u27 Z1571 27),(R u27 Z1571 27)⟩⟩,⟨⟨Z508,(R (R Z2458 u44 44) u46 46),Z7124,Z508⟩,⟨Z809,Z2859,(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108),Z809⟩,⟨Z1205,Z3353,Z1205,Z1205⟩,⟨Z1648,Z3835,Z1648,Z1648⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),Z3866,(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33)⟩,⟨(R u27 Z531 27),(R u57 Z2490 57),Z7168,(R u27 Z531 27)⟩,⟨(R u65 Z859 65),(R u40 Z2869 40),(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108),(R u65 Z859 65)⟩,⟨Z1234,Z3378,Z1234,Z1234⟩⟩,⟨⟨(R u1 Z101 1),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u1 Z101 1)⟩,⟨(R Z616 u108 108),Z2595,(R (R Z7330 u21 21) u85 85),(R Z616 u108 108)⟩,⟨(R u91 Z977 91),(R u121 Z2975 121),Z7789,(R u91 Z977 91)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z3570,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩⟩,⟨⟨(R Z190 u72 72),Z2117,(R (R Z6807 u21 21) u85 85),(R Z190 u72 72)⟩,⟨(R u110 Z701 110),Z2679,(R (R Z7472 u44 44) u108 108),(R u110 Z701 110)⟩,⟨Z1029,(R u121 Z3138 121),Z1029,Z1029⟩,⟨Z1510,Z3663,Z1510,Z1510⟩⟩,⟨⟨(R Z429 u25 25),Z2383,(R (R Z7069 u21 21) u85 85),(R Z429 u25 25)⟩,⟨Z768,(R u54 (R Z2776 u38 38) 54),(R (R Z7548 u44 44) u108 108),Z768⟩,⟨(R Z1169 u21 21),Z3297,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u91 Z1598 91),Z3763,(R u91 Z1598 91),(R u91 Z1598 91)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1787 u33 33) u36 36),Z3875,(R u65 Z26 65)⟩,⟨(R u91 Z554 91),(R (R Z2537 u97 97) u117 117),(R (R Z7218 u21 21) u85 85),(R u91 Z554 91)⟩,⟨Z930,Z2890,(R (R Z7623 u21 21) u85 85),Z930⟩,⟨(R Z1250 u72 72),Z3390,(R Z1250 u72 72),(R Z1250 u72 72)⟩⟩,⟨⟨(R u65 Z117 65),(R u40 (R u37 Z1962 37) 40),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u65 Z117 65)⟩,⟨(R Z642 u5 5),(R Z2618 u59 59),(R (R Z7398 u21 21) u85 85),(R Z642 u5 5)⟩,⟨Z995,(R u121 Z2980 121),Z995,Z995⟩,⟨(R u27 Z1399 27),Z3613,(R u27 Z1399 27),(R u27 Z1399 27)⟩⟩,⟨⟨Z300,(R (R Z2167 u98 98) u108 108),(R (R Z6816 u21 21) u85 85),Z300⟩,⟨(R u110 Z713 110),Z2696,(R (R (R (R Z7494 u21 21) u44 44) u85 85) u108 108),(R u110 Z713 110)⟩,⟨Z1033,(R Z3181 u46 46),Z1033,Z1033⟩,⟨Z1539,Z3691,Z1539,Z1539⟩⟩,⟨⟨Z459,Z2427,(R (R Z7096 u21 21) u85 85),Z459⟩,⟨Z778,Z2827,Z7563,Z778⟩,⟨Z1183,Z3317,Z1183,Z1183⟩,⟨Z1631,Z3799,Z1631,Z1631⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1817 u97 97) u103 103),(R (R Z4750 u8 8) u72 72),(R u65 Z64 65)⟩,⟨Z576,(R u54 (R u34 Z2558 34) 54),(R (R Z7226 u21 21) u85 85),Z576⟩,⟨Z934,(R (R Z2906 u104 104) u118 118),(R (R Z7629 u21 21) u85 85),Z934⟩,⟨Z1307,Z3463,Z1307,Z1307⟩⟩,⟨⟨(R u65 Z127 65),(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40),(R (R Z6735 u21 21) u85 85),(R u65 Z127 65)⟩,⟨(R (R Z669 u69 69) u109 109),Z2630,(R (R Z7414 u21 21) u85 85),(R (R Z669 u69 69) u109 109)⟩,⟨Z1018,Z3096,Z1018,Z1018⟩,⟨(R u91 Z1424 91),Z3635,(R u91 Z1424 91),(R u91 Z1424 91)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z2219 u108 108) u123 123),Z6851,(R (R Z324 u5 5) u8 8)⟩,⟨Z751,(R u54 (R u37 Z2703 37) 54),(R (R Z7500 u21 21) u85 85),Z751⟩,⟨(R u54 Z1108 54),Z3245,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨Z1552,Z3708,Z1552,Z1552⟩⟩,⟨⟨Z501,(R u40 Z2443 40),(R (R Z7105 u21 21) u85 85),Z501⟩,⟨Z790,Z2850,(R (R Z7583 u21 21) u85 85),Z790⟩,⟨(R Z1200 u85 85),Z3341,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z1643,Z3824,Z1643,Z1643⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z1867 u98 98) u104 104),(R (R Z4809 u8 8) u72 72),(R u1 Z90 1)⟩,⟨Z605,(R (R Z2588 u98 98) u118 118),(R (R Z7294 u21 21) u85 85),Z605⟩,⟨(R u27 Z945 27),(R u121 Z2939 121),(R (R Z7717 u44 44) u108 108),(R u27 Z945 27)⟩,⟨Z1345,Z3514,Z1345,Z1345⟩⟩,⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),(R u57 Z2067 57),(R (R Z6793 u21 21) u85 85),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨(R u6 Z676 6),Z2651,(R (R Z7421 u21 21) u85 85),(R u6 Z676 6)⟩,⟨Z1025,(R u57 Z3112 57),Z1025,Z1025⟩,⟨(R (R Z1495 u85 85) u89 89),Z3644,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R u37 Z2291 37),(R (R Z6868 u44 44) u108 108),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z759,(R u54 Z2764 54),(R (R Z7532 u44 44) u108 108),Z759⟩,⟨(R u54 (R u6 Z1115 6) 54),(R Z3262 u123 123),(R u54 (R u6 Z1115 6) 54),(R u54 (R u6 Z1115 6) 54)⟩,⟨(R u91 Z1590 91),Z3721,(R u91 Z1590 91),(R u91 Z1590 91)⟩⟩,⟨⟨Z510,(R u110 Z2464 110),(R (R Z7138 u44 44) u108 108),Z510⟩,⟨Z813,(R u54 Z2860 54),(R (R Z7600 u21 21) u85 85),Z813⟩,⟨Z1208,Z3359,Z1208,Z1208⟩,⟨Z1649,Z3840,Z1649,Z1649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),Z3868,(R u65 Z19 65)⟩,⟨(R u91 Z544 91),(R u121 Z2516 121),(R (R Z7175 u21 21) u85 85),(R u91 Z544 91)⟩,⟨(R u65 Z866 65),(R u54 (R u40 Z2871 40) 54),(R (R (R (R Z7614 u21 21) u44 44) u85 85) u108 108),(R u65 Z866 65)⟩,⟨Z1242,Z3380,Z1242,Z1242⟩⟩,⟨⟨(R u1 Z104 1),(R u40 (R u37 Z1959 37) 40),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u1 Z104 1)⟩,⟨(R Z617 u108 108),Z2600,(R (R Z7331 u21 21) u85 85),(R Z617 u108 108)⟩,⟨(R u91 Z980 91),(R u121 Z2976 121),Z7796,(R u91 Z980 91)⟩,⟨(R u91 Z1381 91),Z3572,(R u91 Z1381 91),(R u91 Z1381 91)⟩⟩,⟨⟨(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),(R (R Z2140 u44 44) u46 46),(R (R (R (R Z6811 u21 21) u44 44) u85 85) u108 108),(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38)⟩,⟨Z703,Z2685,(R (R Z7473 u44 44) u108 108),Z703⟩,⟨Z1030,(R u121 Z3144 121),Z1030,Z1030⟩,⟨Z1516,Z3670,Z1516,Z1516⟩⟩,⟨⟨(R u65 Z434 65),Z2386,(R (R Z7082 u21 21) u85 85),(R u65 Z434 65)⟩,⟨Z770,(R u54 (R Z2777 u38 38) 54),(R (R Z7550 u44 44) u108 108),Z770⟩,⟨Z1180,Z3314,Z1180,Z1180⟩,⟨Z1608,Z3784,Z1608,Z1608⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1788 u33 33) u36 36),Z3881,(R u65 Z31 65)⟩,⟨(R u91 Z557 91),Z2541,(R (R (R (R Z7220 u21 21) u44 44) u85 85) u108 108),(R u91 Z557 91)⟩,⟨Z931,Z2892,(R (R Z7625 u21 21) u85 85),Z931⟩,⟨(R Z1251 u72 72),Z3401,(R Z1251 u72 72),(R Z1251 u72 72)⟩⟩,⟨⟨(R u65 Z118 65),(R u37 Z1970 37),(R (R Z4901 u8 8) u72 72),(R u65 Z118 65)⟩,⟨(R Z643 u5 5),Z2621,(R (R Z7404 u44 44) u108 108),(R Z643 u5 5)⟩,⟨Z1011,(R u121 Z2982 121),Z1011,Z1011⟩,⟨(R u27 Z1402 27),Z3616,(R u27 Z1402 27),(R u27 Z1402 27)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z2193 u44 44) u59 59),(R (R Z6817 u21 21) u85 85),(R (R Z321 u5 5) u8 8)⟩,⟨(R u110 Z716 110),Z2697,(R (R Z7496 u21 21) u85 85),(R u110 Z716 110)⟩,⟨Z1034,(R u110 Z3200 110),Z1034,Z1034⟩,⟨Z1548,Z3694,Z1548,Z1548⟩⟩,⟨⟨Z472,(R (R Z2430 u103 103) u109 109),(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),Z472⟩,⟨Z781,Z2829,(R (R (R (R Z7571 u21 21) u44 44) u85 85) u108 108),Z781⟩,⟨Z1184,Z3322,Z1184,Z1184⟩,⟨Z1640,Z3813,Z1640,Z1640⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1854,(R (R Z4767 u8 8) u72 72),(R u65 Z69 65)⟩,⟨Z582,(R u54 (R u34 Z2560 34) 54),Z7244,Z582⟩,⟨Z935,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7632 u21 21) u85 85),Z935⟩,⟨(R Z1329 u25 25),Z3508,(R Z1329 u25 25),(R Z1329 u25 25)⟩⟩,⟨⟨Z141,(R u40 (R (R (R Z2034 u8 8) u36 36) u38 38) 40),(R (R Z6751 u21 21) u85 85),Z141⟩,⟨Z671,(R Z2642 u123 123),(R (R (R (R Z7416 u21 21) u44 44) u85 85) u108 108),Z671⟩,⟨Z1019,(R (R Z3101 u108 108) u123 123),Z1019,Z1019⟩,⟨(R u91 Z1428 91),Z3639,(R u91 Z1428 91),(R u91 Z1428 91)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z2220 u108 108) u123 123),(R (R Z6864 u44 44) u108 108),(R (R Z347 u69 69) u72 72)⟩,⟨Z752,(R u37 Z2714 37),(R (R Z7515 u44 44) u108 108),Z752⟩,⟨(R u54 Z1110 54),Z3251,(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨(R u27 Z1560 27),Z3713,(R u27 Z1560 27),(R u27 Z1560 27)⟩⟩,⟨⟨Z506,(R u40 Z2444 40),(R (R Z7106 u21 21) u85 85),Z506⟩,⟨Z793,(R (R Z2853 u103 103) u117 117),(R (R Z7584 u21 21) u85 85),Z793⟩,⟨Z1201,Z3351,Z1201,Z1201⟩,⟨Z1646,Z3830,Z1646,Z1646⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R Z4811 u8 8) u72 72),(R u1 Z91 1)⟩,⟨Z608,(R (R Z2590 u98 98) u118 118),(R (R Z7307 u21 21) u85 85),Z608⟩,⟨(R u27 Z954 27),(R u121 Z2940 121),(R (R Z7777 u44 44) u108 108),(R u27 Z954 27)⟩,⟨Z1347,Z3538,Z1347,Z1347⟩⟩,⟨⟨Z183,(R u57 Z2070 57),(R (R Z6799 u44 44) u108 108),Z183⟩,⟨(R u6 Z682 6),Z2654,(R (R Z7422 u21 21) u85 85),(R u6 Z682 6)⟩,⟨Z1026,(R u57 Z3117 57),Z1026,Z1026⟩,⟨(R (R Z1499 u85 85) u89 89),Z3645,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R Z2299 u46 46),Z6879,(R (R Z352 u69 69) u103 103)⟩,⟨Z761,(R u54 Z2766 54),Z7535,Z761⟩,⟨Z1132,(R Z3263 u123 123),Z1132,Z1132⟩,⟨(R u91 Z1591 91),Z3735,(R u91 Z1591 91),(R u91 Z1591 91)⟩⟩,⟨⟨Z511,(R u110 Z2465 110),(R (R Z7154 u44 44) u108 108),Z511⟩,⟨(R Z827 u72 72),(R u54 Z2861 54),(R (R Z7601 u21 21) u85 85),(R Z827 u72 72)⟩,⟨Z1214,Z3372,Z1214,Z1214⟩,⟨Z1650,Z3854,Z1650,Z1650⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1765,Z3873,(R u65 Z21 65)⟩,⟨(R u91 Z548 91),(R u121 Z2523 121),(R (R Z7189 u21 21) u85 85),(R u91 Z548 91)⟩,⟨Z883,(R u54 (R u40 Z2873 40) 54),(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),Z883⟩,⟨(R Z1248 u72 72),Z3382,(R Z1248 u72 72),(R Z1248 u72 72)⟩⟩,⟨⟨(R u65 Z115 65),(R u40 (R u37 Z1960 37) 40),(R (R (R Z4864 u8 8) u36 36) u72 72),(R u65 Z115 65)⟩,⟨Z622,Z2613,(R (R Z7363 u44 44) u108 108),Z622⟩,⟨Z985,(R u121 Z2977 121),(R (R Z7825 u44 44) u108 108),Z985⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z3575,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩⟩,⟨⟨(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38),(R u110 Z2150 110),(R (R Z6813 u21 21) u85 85),(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38)⟩,⟨(R u110 Z704 110),Z2690,(R (R Z7490 u21 21) u85 85),(R u110 Z704 110)⟩,⟨Z1031,Z3158,Z1031,Z1031⟩,⟨Z1524,Z3689,Z1524,Z1524⟩⟩,⟨⟨(R u65 Z437 65),Z2389,(R (R Z7088 u44 44) u108 108),(R u65 Z437 65)⟩,⟨Z773,(R u54 (R Z2779 u38 38) 54),(R (R Z7551 u44 44) u108 108),Z773⟩,⟨Z1181,Z3315,Z1181,Z1181⟩,⟨Z1614,Z3786,Z1614,Z1614⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z1813 u97 97) u103 103),Z3882,(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z565,(R u54 (R u34 Z2547 34) 54),(R (R Z7222 u21 21) u85 85),Z565⟩,⟨Z932,Z2894,(R (R Z7626 u21 21) u85 85),Z932⟩,⟨(R Z1252 u72 72),Z3415,(R Z1252 u72 72),(R Z1252 u72 72)⟩⟩,⟨⟨(R u65 Z125 65),(R u37 Z1971 37),Z5659,(R u65 Z125 65)⟩,⟨Z647,Z2626,Z7410,Z647⟩,⟨Z1014,(R (R Z3076 u44 44) u59 59),Z1014,Z1014⟩,⟨(R u27 Z1403 27),Z3632,(R u27 Z1403 27),(R u27 Z1403 27)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z2207,Z6835,(R (R Z322 u5 5) u8 8)⟩,⟨Z724,Z2698,(R (R Z7497 u21 21) u85 85),Z724⟩,⟨Z1035,Z3219,Z1035,Z1035⟩,⟨Z1550,Z3696,Z1550,Z1550⟩⟩,⟨⟨(R Z480 u2 2),(R (R Z2432 u103 103) u109 109),(R (R Z7102 u21 21) u85 85),(R Z480 u2 2)⟩,⟨Z784,Z2830,(R (R Z7579 u21 21) u85 85),Z784⟩,⟨Z1193,Z3326,Z1193,Z1193⟩,⟨Z1641,Z3816,Z1641,Z1641⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R Z4797 u8 8) u72 72),Z88⟩,⟨Z593,Z2571,(R (R Z7258 u44 44) u108 108),Z593⟩,⟨(R u27 Z938 27),(R u121 Z2931 121),(R (R Z7698 u44 44) u108 108),(R u27 Z938 27)⟩,⟨(R Z1331 u25 25),Z3510,(R Z1331 u25 25),(R Z1331 u25 25)⟩⟩,⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),(R u40 (R (R Z2035 u8 8) u38 38) 40),(R (R Z6766 u21 21) u85 85),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨Z672,(R Z2646 u123 123),(R (R Z7418 u21 21) u85 85),Z672⟩,⟨Z1021,(R (R Z3102 u108 108) u123 123),Z1021,Z1021⟩,⟨(R u91 Z1430 91),Z3641,(R u91 Z1430 91),(R u91 Z1430 91)⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),(R u37 Z2287 37),(R (R Z6865 u44 44) u108 108),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z755,(R u54 Z2754 54),Z7518,Z755⟩,⟨(R u54 (R u6 Z1111 6) 54),(R Z3259 u123 123),(R u54 (R u6 Z1111 6) 54),(R u54 (R u6 Z1111 6) 54)⟩,⟨(R u27 Z1570 27),Z3715,(R u27 Z1570 27),(R u27 Z1570 27)⟩⟩,⟨⟨Z507,(R u40 Z2455 40),(R (R Z7121 u44 44) u108 108),Z507⟩,⟨Z796,(R Z2857 u103 103),(R (R Z7586 u21 21) u85 85),Z796⟩,⟨Z1202,Z3352,Z1202,Z1202⟩,⟨Z1647,Z3833,Z1647,Z1647⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u37 Z1879 37),(R (R Z4812 u8 8) u72 72),(R u1 Z92 1)⟩,⟨(R Z613 u108 108),(R (R Z2593 u98 98) u118 118),(R (R Z7321 u21 21) u85 85),(R Z613 u108 108)⟩,⟨(R u91 Z971 91),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7780 u44 44) u108 108),(R u91 Z971 91)⟩,⟨Z1350,Z3550,Z1350,Z1350⟩⟩,⟨⟨(R Z188 u72 72),(R u121 Z2100 121),Z6802,(R Z188 u72 72)⟩,⟨(R u6 Z685 6),(R Z2670 u36 36),(R (R Z7454 u44 44) u108 108),(R u6 Z685 6)⟩,⟨Z1027,(R u57 Z3124 57),Z1027,Z1027⟩,⟨Z1500,Z3649,Z1500,Z1500⟩⟩,⟨⟨(R u1 Z411 1),(R u110 (R u102 Z2369 102) 110),(R (R Z7040 u21 21) u85 85),(R u1 Z411 1)⟩,⟨Z764,(R u54 Z2771 54),Z7538,Z764⟩,⟨(R (R (R Z1145 u70 70) u85 85) u118 118),Z3264,(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,⟨(R u91 Z1592 91),Z3756,(R u91 Z1592 91),(R u91 Z1592 91)⟩⟩,⟨⟨(R u27 Z518 27),Z2471,(R (R Z7156 u44 44) u108 108),(R u27 Z518 27)⟩,⟨(R Z828 u72 72),(R u54 (R u40 Z2862 40) 54),(R (R Z7603 u21 21) u85 85),(R Z828 u72 72)⟩,⟨(R Z1224 u8 8),Z3373,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z1651,Z3861,Z1651,Z1651⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11325 ok11325)
