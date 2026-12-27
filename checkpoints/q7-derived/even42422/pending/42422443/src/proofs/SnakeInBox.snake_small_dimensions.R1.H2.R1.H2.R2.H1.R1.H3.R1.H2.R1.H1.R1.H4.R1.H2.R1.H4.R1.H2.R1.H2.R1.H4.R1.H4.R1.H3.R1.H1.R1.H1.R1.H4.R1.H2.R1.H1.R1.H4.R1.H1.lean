import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s30623 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408175) (lf 57349) (lf 57349)) (node (lf 8412526040113556504708) (lf 8264916056523206393896) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9445602264933327044768) (lf 8190993956846249820172) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1108016365720617126)) (node (node (lf 96216999387271) (lf 3408249) (lf 96216999387271) (lf 96216999387271)) (node (lf 12819243183) (lf 9372063005305799114848) (lf 12819243183) (lf 12819243183)) (node (lf 14832738445) (lf 8191246159524894654478) (lf 14832738445) (lf 14832738445)) (lf 909421)) (node (node (lf 981871590655615122) (lf 1144024269602144328) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1466535) (lf 108863664291910) (lf 1466535) (lf 1466535)) (node (lf 14295834777) (lf 882795692287361060) (lf 14295834777) (lf 14295834777)) (lf 17249018041)) (node (node (lf 105014032031887) (lf 954868683783176256) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100906021045) (lf 129753110380576) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202699612319) (lf 8707863122861712195676) (lf 140202699612319) (lf 140202699612319)) (lf 8658083965))) (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 96768366002340) (lf 9150620980841263448104) (lf 96768366002340) (lf 96768366002340)) (node (lf 125908377247941) (lf 738667310071709708) (lf 125908377247941) (lf 125908377247941)) (lf 7315742819)) (node (node (lf 96767761850508) (lf 136352529252472) (lf 96767761850508) (lf 96767761850508)) (node (lf 1450033) (lf 16577495108) (lf 1450033) (lf 1450033)) (node (lf 13893165199) (lf 8707601877799440515098) (lf 13893165199) (lf 13893165199)) (lf 663601)) (node (node (lf 4093911069) (lf 1135043458626453624) (lf 4093911069) (lf 4093911069)) (node (lf 3825541145) (lf 1153057310265835630) (lf 3825541145) (lf 3825541145)) (node (lf 14967087323) (lf 8707746005082144538672) (lf 14967087323) (lf 14967087323)) (lf 9372081034554964132026)) (node (node (lf 88521357631633) (lf 1144037460319125600) (lf 88521357631633) (lf 88521357631633)) (node (lf 9298023808193998979228) (lf 11811815472) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 53332555735073) (lf 141304358969569))) (node (node (node (lf 1105927) (lf 3178833) (lf 1105927) (lf 1105927)) (node (lf 33538393350157) (lf 9297996781644673400884) (lf 33538393350157) (lf 33538393350157)) (node (lf 127008023109831) (lf 8191246158425383026700) (lf 127008023109831) (lf 127008023109831)) (lf 68726792478765)) (node (node (lf 2080579607) (lf 1134993975838007326) (lf 2080579607) (lf 2080579607)) (node (lf 106114751733905) (lf 806229005090111500) (lf 106114751733905) (lf 106114751733905)) (node (lf 6241820755) (lf 1062934181703188506) (lf 6241820755) (lf 6241820755)) (lf 2056403)) (node (node (lf 121506840682637) (lf 756691608480841758) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819341499) (lf 87970459942926) (lf 12819341499) (lf 12819341499)) (node (lf 12839492372788973043740) (lf 8781641074365243818044) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304224719085)) (node (node (lf 8264866511433774596240) (lf 7084306414808068325404) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 17114325167) (lf 120959433146436) (lf 17114325167) (lf 17114325167)) (lf 15772459235) (lf 3252619))) (node (node (node (lf 1206988891270258698) (lf 3277151) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 15906218125) (lf 9298167925027583557696) (lf 15906218125) (lf 15906218125)) (node (lf 12175328519692063621130) (lf 7231862345302922264590) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 7449960495)) (node (node (lf 12416458905) (lf 1135014320561684532) (lf 12416458905) (lf 12416458905)) (node (lf 4094074917) (lf 98417028759584) (lf 4094074917) (lf 4094074917)) (node (lf 14967038163) (lf 882793493264105504) (lf 14967038163) (lf 14967038163)) (lf 16443547861)) (node (node (lf 17044242358287) (lf 1134999474738790440) (lf 17044242358287) (lf 17044242358287)) (node (lf 35738221977629) (lf 107762474844186) (lf 35738221977629) (lf 35738221977629)) (node (lf 9298167940976811278492) (lf 9445732872617296904260) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 70927023726687)) (node (node (lf 88255274378863047984037892) (lf 9298023790048298139676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197744817) (lf 122060555403356) (lf 141300197744817) (lf 141300197744817)) (lf 1099008066820260036) (lf 3227925)))) (node (node (node (node (lf 286727) (lf 3424565) (lf 286727) (lf 286727)) (node (lf 11745435815) (lf 8486313014205142695976) (lf 11745435815) (lf 11745435815)) (node (lf 1614019) (lf 6936669403027247153164) (lf 1614019) (lf 1614019)) (lf 843849)) (node (node (lf 927828394321764486) (lf 3391869) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 131403519221927) (lf 16577036300) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436465223) (lf 1062927584633421838) (lf 5436465223) (lf 5436465223)) (lf 1056879)) (node (node (lf 1286173) (lf 1144031966183538774) (lf 1286173) (lf 1286173)) (node (lf 2023615) (lf 999907980940656710) (lf 2023615) (lf 2023615)) (node (lf 16711950489) (lf 8707755005684329529380) (lf 16711950489) (lf 16711950489)) (lf 8389615723)) (node (node (lf 8191210140627843104918) (lf 1144019868133081152) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557138589) (lf 103365099356196) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371954918371161194654) (lf 9445804943405474496604) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 8658083937))) (node (node (node (lf 873787397950718084) (lf 3260741) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11745468579) (lf 7379508371979579588652) (lf 11745468579) (lf 11745468579)) (node (lf 8412634141899923931268) (lf 792710505600253964) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15906726115)) (node (node (lf 14161240211) (lf 878307490654584856) (lf 14161240211) (lf 14161240211)) (node (lf 35737416605737) (lf 974928) (lf 35737416605737) (lf 35737416605737)) (node (lf 1071978770998018190) (lf 8707655920994969059354) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 1007699)) (node (node (lf 51131384602653) (lf 711654512695427100) (lf 51131384602653) (lf 51131384602653)) (node (lf 12416622745) (lf 90169349013516) (lf 12416622745) (lf 12416622745)) (node (lf 14967070931) (lf 8191246178216592326704) (lf 14967070931) (lf 14967070931)) (lf 70926889492573)) (node (node (lf 123708011454623) (lf 1144050654458658936) (lf 123708011454623) (lf 123708011454623)) (node (lf 8523358271) (lf 130853695766576) (lf 8523358271) (lf 8523358271)) (lf 15101321437) (lf 141304224751809))) (node (node (node (lf 10134610055) (lf 3342673) (lf 10134610055) (lf 10134610055)) (node (lf 59926403915789) (lf 9298023803242437673012) (lf 59926403915789) (lf 59926403915789)) (node (lf 8486466154191170060422) (lf 1062926485121794060) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 139104127590605)) (node (node (lf 10268893319) (lf 1035935127954047016) (lf 10268893319) (lf 10268893319)) (node (lf 864788446912544912) (lf 999897532962947084) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916741) (lf 8781641055673546145818) (lf 14295916741) (lf 14295916741)) (lf 1728691)) (node (node (lf 990879889489084556) (lf 1008893187614048286) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12819325083) (lf 107761669537806) (lf 12819325083) (lf 12819325083)) (node (lf 139103053766869) (lf 8781541999571487998020) (lf 139103053766869) (lf 139103053766869)) (lf 141304224653501)) (node (node (lf 8265006124671490523280) (lf 8486258964412544385052) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 35738221944865) (lf 140750642741316) (lf 35738221944865) (lf 35738221944865)) (lf 1876069) (lf 3195149))) (node (node (node (lf 112710479126669) (lf 3391851) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915728511117) (lf 9372081002112122585152) (lf 103915728511117) (lf 103915728511117)) (node (lf 1925325) (lf 8781388847497343172622) (lf 1925325) (lf 1925325)) (lf 69826438324271)) (node (node (lf 85231410240267290920763402) (lf 900827140743299136) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9002857885867424759972) (lf 1112497971423395888) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430036119) (lf 891800692518862880) (lf 14430036119) (lf 14430036119)) (lf 991351)) (node (node (lf 52231030431759) (lf 864785696119324716) (lf 52231030431759) (lf 52231030431759)) (node (lf 68723839311901) (lf 122056126218266) (lf 68723839311901) (lf 68723839311901)) (node (lf 69825498701911) (lf 1062958370958999622) (lf 69825498701911) (lf 69825498701911)) (lf 141304358887647)) (node (node (lf 125906229436579) (lf 9150611967044938924060) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197728441) (lf 129757271130206) (lf 141300197728441) (lf 141300197728441)) (lf 9003074083391570215076) (lf 3195163)))) (node (node (node (node (lf 548899) (lf 3440955) (lf 548899) (lf 548899)) (node (lf 15503581351) (lf 8412616109902717845544) (lf 15503581351) (lf 15503581351)) (node (lf 1613893) (lf 8117261023746805940236) (lf 1613893) (lf 1613893)) (lf 827465)) (node (node (lf 88520417992845) (lf 3441023) (lf 88520417992845) (lf 88520417992845)) (node (lf 11745419407) (lf 16577200160) (lf 11745419407) (lf 11745419407)) (node (lf 6375989319) (lf 9445795893325266255886) (lf 6375989319) (lf 6375989319)) (lf 7449747505)) (node (node (lf 51129505521691) (lf 1144037463741677664) (lf 51129505521691) (lf 51129505521691)) (node (lf 9076653869361316282518) (lf 1153057307581481030) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1117015867253227672) (lf 1153011673150914596) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 17114833147)) (node (node (lf 1318945) (lf 1117002668415320136) (lf 1318945) (lf 1318945)) (node (lf 103915996946589) (lf 120957285662756) (lf 103915996946589) (lf 103915996946589)) (lf 1843297) (lf 8658067553))) (node (node (node (lf 4630618117) (lf 3211591) (lf 4630618117) (lf 4630618117)) (node (lf 102266259734690) (lf 9297996777246626889772) (lf 102266259734690) (lf 102266259734690)) (node (lf 98530627489893313900199942) (lf 8117414146134136815628) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16846282987)) (node (node (lf 5704687641) (lf 1135014318682636312) (lf 5704687641) (lf 5704687641)) (node (lf 11215908654132681343016) (lf 15839158380) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6107619411) (lf 882790194729222170) (lf 6107619411) (lf 6107619411)) (lf 2007267)) (node (node (lf 51131384569869) (lf 810733704497758236) (lf 51131384569869) (lf 51131384569869)) (node (lf 16711688377) (lf 108861046964236) (lf 16711688377) (lf 16711688377)) (node (lf 16846119067) (lf 1071953475720052784) (lf 16846119067) (lf 16846119067)) (lf 114852675792889672121417788)) (node (node (lf 106113677893777) (lf 9150341748868272947224) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953575611) (lf 12617121852) (lf 12953575611) (lf 12953575611)) (lf 15101321377) (lf 1157564759124410560))) (node (node (node (lf 13356032135) (lf 3473751) (lf 13356032135) (lf 13356032135)) (node (lf 12685025453) (lf 9150620987438333214772) (lf 12685025453) (lf 12685025453)) (node (lf 4899528773) (lf 8781641047976964751372) (lf 4899528773) (lf 4899528773)) (lf 1135037413930598604)) (node (node (lf 10671546503) (lf 864785690951942188) (lf 10671546503) (lf 10671546503)) (node (lf 483379) (lf 882783600276701198) (lf 483379) (lf 483379)) (node (lf 134705007206597) (lf 738678305187987488) (lf 134705007206597) (lf 134705007206597)) (lf 8389566549)) (node (node (lf 990895282853224588) (lf 783718703803252776) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 35738222026805) (lf 122055320911886) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103322218701) (lf 1062957271447371844) (lf 139103322218701) (lf 139103322218701)) (lf 139104664395965)) (node (node (lf 11208532131) (lf 8486285986010308657180) (lf 11208532131) (lf 11208532131)) (node (lf 96718788228421268288241712) (lf 129755660517446) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 59930162274341) (lf 3326221))) (node (node (node (lf 918828892453732493) (lf 3342701) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 130304812884133) (lf 9371900862525073948744) (lf 130304812884133) (lf 130304812884133)) (node (lf 1794243) (lf 792711605111881742) (lf 1794243) (lf 1794243)) (lf 140203773452463)) (node (node (lf 85232590957989897410068490) (lf 1116999922857476160) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 516153) (lf 1062952878165819452) (lf 516153) (lf 516153)) (node (lf 16711868629) (lf 1062937480238071840) (lf 16711868629) (lf 16711868629)) (lf 2040055)) (node (node (lf 122606352326811) (lf 1116987275252531244) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570745373) (lf 90170691190816) (lf 68723570745373) (lf 68723570745373)) (node (lf 105785658228184424664186958) (lf 9445795924111591833670) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 140203773386943)) (node (node (lf 125906229469349) (lf 9372080982320913285148) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115288670369) (lf 140753327095916) (lf 106115288670369) (lf 106115288670369)) (lf 7449927751) (lf 3178785)))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 1335429) (lf 1335429)) (node (lf 97318121824421) (lf 9150548923247225389096) (lf 97318121824421) (lf 97318121824421)) (node (lf 11953940559313576148996) (lf 720652911562194956) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 991273)) (node (node (lf 87970662170764) (lf 107215269789760) (lf 87970662170764) (lf 87970662170764)) (node (lf 16040452239) (lf 12616958003) (lf 16040452239) (lf 16040452239)) (node (lf 6375989263) (lf 720660608143589402) (lf 6375989263) (lf 6375989263)) (lf 8657936465)) (node (node (lf 33537051025421) (lf 1144039662764933220) (lf 33537051025421) (lf 33537051025421)) (node (lf 8120639541) (lf 130853897093200) (lf 8120639541) (lf 8120639541)) (node (lf 1794139) (lf 8707709976285125509168) (lf 1794139) (lf 1794139)) (lf 17114816747)) (node (node (lf 53330676293657) (lf 1117010364996714582) (lf 53330676293657) (lf 53330676293657)) (node (lf 9298023808194401697964) (lf 140748495257636) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 70925010329681) (lf 8657838145))) (node (node (node (lf 11074117765) (lf 3195211) (lf 11074117765) (lf 11074117765)) (node (lf 128655344124066) (lf 9150611975841031946284) (lf 128655344124066) (lf 128655344124066)) (node (lf 127007486189767) (lf 8781532961585907662860) (lf 127007486189767) (lf 127007486189767)) (lf 1941613)) (node (node (lf 10182981059645553180690) (lf 900827138327379996) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 97318524493969) (lf 17181335680) (lf 97318524493969) (lf 97318524493969)) (node (lf 14430134419) (lf 8707755000186771390490) (lf 14430134419) (lf 14430134419)) (lf 2023651)) (node (node (lf 103914386186381) (lf 1008892088102420508) (lf 103914386186381) (lf 103914386186381)) (node (lf 9150449853405299277976) (lf 129751768203276) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 12839492374438441861204) (lf 8707863098672456384560) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304224768189)) (node (node (lf 123705863905425) (lf 6641539521041959993372) (lf 123705863905425) (lf 123705863905425)) (node (lf 12819325103) (lf 130854501072956) (lf 12819325103) (lf 12819325103)) (lf 141302345474209) (lf 1157563659344150720))) (node (node (node (lf 221195) (lf 3277149) (lf 221195) (lf 221195)) (node (lf 11611185293) (lf 7822320312737077985344) (lf 11611185293) (lf 11611185293)) (node (lf 13490503876) (lf 8781713105571002810380) (lf 13490503876) (lf 13490503876)) (lf 9298226494919463764140)) (node (node (lf 1253401) (lf 878307492533633076) (lf 1253401) (lf 1253401)) (node (lf 1532083) (lf 891811142845382682) (lf 1532083) (lf 1532083)) (node (lf 12618104422856248672326) (lf 8191147090228696973344) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 16712114357)) (node (node (lf 18144022421519) (lf 1008898685172187176) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570860085) (lf 87971265249306) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103053652125) (lf 8707854102468317904964) (lf 139103053652125) (lf 139103053652125)) (lf 9445872513899808129212)) (node (node (lf 1859747) (lf 8486313007608072929308) (lf 1859747) (lf 1859747)) (node (lf 96718788228420168508112928) (lf 14898937936) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 134706081079493) (lf 3260687))) (node (node (node (lf 9961593105863866925062) (lf 3424627) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1433647) (lf 9371954905720602493000) (lf 1433647) (lf 1433647)) (node (lf 14832738501) (lf 7305793436785970806798) (lf 14832738501) (lf 14832738501)) (lf 1076488969238724782)) (node (node (lf 120409073885339) (lf 1026930679290298440) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515687) (lf 1112510067393658948) (lf 1515687) (lf 1515687)) (node (lf 16711868569) (lf 9445732852826087604256) (lf 16711868569) (lf 16711868569)) (lf 13872528070710259515448)) (node (node (lf 122606352326799) (lf 1008905282241953844) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557187765) (lf 108862389141536) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202833862871) (lf 1062971565098647632) (lf 140202833862871) (lf 140202833862871)) (lf 9445881518900173848766)) (node (node (lf 6641602578041397330052) (lf 9298185920734395400222) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7121298999747529801888) (lf 6936615359831718608908) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 131407143297191) (lf 3195173))))) (node (node (node (node (node (lf 155653) (lf 3440943) (lf 155653) (lf 155653)) (node (lf 8412526040113757855876) (lf 7895990182247599030312) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 9445602263833815416992) (lf 8707502790911056789516) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 9076870067985174806694)) (node (node (lf 96217938927759) (lf 3449251) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879702671) (lf 9372081032898448162936) (lf 11879702671) (lf 11879702671)) (node (lf 15906480269) (lf 8707754993589701623822) (lf 15906480269) (lf 15906480269)) (lf 8657952877)) (node (node (lf 981886983952629915) (lf 1008922877850550356) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1466519) (lf 108859637760070) (lf 1466519) (lf 1466519)) (node (lf 16711852185) (lf 8191237164420267802660) (lf 16711852185) (lf 16711852185)) (lf 1153058410315284664)) (node (node (lf 122606218076303) (lf 1008911879311720512) (lf 122606218076303) (lf 122606218076303)) (node (lf 103916399599773) (lf 130852622024736) (lf 103916399599773) (lf 103916399599773)) (node (lf 140202699579551) (lf 8781650099156684619868) (lf 140202699579551) (lf 140202699579551)) (lf 70927023841377))) (node (node (node (lf 1335443) (lf 3178821) (lf 1335443) (lf 1335443)) (node (lf 101166412513444) (lf 9372062974519473537064) (lf 101166412513444) (lf 101166412513444)) (node (lf 125908377182341) (lf 6936768482219049484300) (lf 125908377182341) (lf 125908377182341)) (lf 8255283307)) (node (node (lf 221203) (lf 138551552508028) (lf 221203) (lf 221203)) (node (lf 3288719405) (lf 16577511494) (lf 3288719405) (lf 3288719405)) (node (lf 16040845519) (lf 7231916395095520575514) (lf 16040845519) (lf 16040845519)) (lf 8657707057)) (node (node (lf 6241394717) (lf 1144050657881211000) (lf 6241394717) (lf 6241394717)) (node (lf 8120639513) (lf 78074720927756) (lf 8120639513) (lf 8120639513)) (node (lf 14832853203) (lf 8781532981377116962864) (lf 14832853203) (lf 14832853203)) (lf 2072701)) (node (node (lf 106113677910173) (lf 1117018061578109028) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362592315) (lf 120958090969136) (lf 4362592315) (lf 4362592315)) (lf 70925010313249) (lf 141304358969537))) (node (node (node (lf 1543626759) (lf 3211601) (lf 1543626759) (lf 1543626759)) (node (lf 59926672416781) (lf 7896071253637961613364) (lf 59926672416781) (lf 59926672416781)) (node (lf 8486466157489772093634) (lf 8707754992490189996044) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 8389500973)) (node (node (lf 5838725143) (lf 1144021518340046878) (lf 5838725143) (lf 5838725143)) (node (lf 7084346957107568115856) (lf 1112497969007476748) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 6241820741) (lf 1071941381092147226) (lf 6241820741) (lf 6241820741)) (lf 2056371)) (node (node (lf 121508719763613) (lf 774706006990356510) (lf 121508719763613) (lf 121508719763613)) (node (lf 12685107355) (lf 90169483231246) (lf 12685107355) (lf 12685107355)) (node (lf 12839492374438441811996) (lf 891820483728162884) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304224719069)) (node (node (lf 8265006124671624773784) (lf 7379454319987958022172) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114325151) (lf 122058944790596) (lf 17114325151) (lf 17114325151)) (lf 15772475619) (lf 3260675))) (node (node (node (lf 9887652997285959254020) (lf 3318163) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 103915728511141) (lf 9371954901322555981888) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695949) (lf 738668409583337486) (lf 1695949) (lf 1695949)) (lf 8523735143)) (node (node (lf 101165808427158) (lf 1144021519816441908) (lf 101165808427158) (lf 101165808427158)) (node (lf 93091568025198314593337380) (lf 135800424103968) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134471) (lf 8117450185926272122912) (lf 14430134471) (lf 14430134471)) (lf 16443547829)) (node (node (lf 34636696870927) (lf 1144006673993547816) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723839311925) (lf 108861986488346) (lf 68723839311925) (lf 68723839311925)) (node (lf 9298154428528259072156) (lf 8781713136357328388164) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 69826438225983)) (node (node (lf 88255274414894044026257412) (lf 9371810766343270563868) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197744801) (lf 129757136912476) (lf 141300197744801) (lf 141300197744801)) (lf 1099008066820260004) (lf 3277077)))) (node (node (node (node (lf 548871) (lf 3359031) (lf 548871) (lf 548871)) (node (lf 15503532199) (lf 9150395800859894513704) (lf 15503532199) (lf 15503532199)) (node (lf 1630403) (lf 7231817308207136849932) (lf 1630403) (lf 1630403)) (lf 843817)) (node (node (lf 927837190414786694) (lf 3416479) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 105015240155279) (lf 16577052686) (lf 105015240155279) (lf 105015240155279)) (node (lf 6376005711) (lf 1152999578523009038) (lf 6376005711) (lf 6376005711)) (lf 909393)) (node (node (lf 2214830107) (lf 1026943873429831776) (lf 2214830107) (lf 2214830107)) (node (lf 1368215) (lf 1112511167039520838) (lf 1368215) (lf 1368215)) (node (lf 16711753881) (lf 990882084149657636) (lf 16711753881) (lf 16711753881)) (lf 8389615675)) (node (node (lf 8191210140627843104910) (lf 1008916277358231624) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139101174472885) (lf 107763145932836) (lf 139101174472885) (lf 139101174472885)) (lf 9371954918371161129118) (lf 8658083905))) (node (node (node (lf 1089541) (lf 3293509) (lf 1089541) (lf 1089541)) (node (lf 12550791341) (lf 8486313016404165951532) (lf 12550791341) (lf 12550791341)) (node (lf 8412670172895966150788) (lf 8117360102938608271372) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16846266603)) (node (node (lf 945853788618670227) (lf 900827138058944536) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 3288703017) (lf 2023504) (lf 3288703017) (lf 3288703017)) (node (lf 1513262256791076936) (lf 7305757414586021543962) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 111830139851395718072385586)) (node (node (lf 4093878285) (lf 756690508969213980) (lf 4093878285) (lf 4093878285)) (node (lf 16711622837) (lf 96766418878476) (lf 16711622837) (lf 16711622837)) (node (lf 16846151899) (lf 990888681219424304) (lf 16846151899) (lf 16846151899)) (lf 70926889492541)) (node (node (lf 88521223381137) (lf 6346382606463792283672) (lf 88521223381137) (lf 88521223381137)) (node (lf 4228341791) (lf 140749300564016) (lf 4228341791) (lf 4228341791)) (lf 141302345490653) (lf 141304224555201))) (node (node (node (lf 11208351879) (lf 3359063) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723149) (lf 7822320306140008218676) (lf 59927477723149) (lf 59927477723149)) (node (lf 8486466157489704943750) (lf 1071933684510752780) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 139104127590573)) (node (node (lf 14429659287) (lf 1116999921246863400) (lf 14429659287) (lf 14429659287)) (node (lf 864788446912512144) (lf 1112519959240359948) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14832804037) (lf 9445723842328297963546) (lf 14832804037) (lf 14832804037)) (lf 9224480056518695862450)) (node (node (lf 990895282853224602) (lf 1134993977180651550) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 16845856923) (lf 108861181181966) (lf 16845856923) (lf 16845856923)) (node (lf 121510733455517) (lf 9445624786226239815748) (lf 121510733455517) (lf 121510733455517)) (lf 141304224522429)) (node (node (lf 1335331) (lf 9150341751067296202780) (lf 1335331) (lf 1335331)) (node (lf 70922862567473) (lf 13288210502) (lf 70922862567473) (lf 70922862567473)) (lf 7315693637) (lf 3244301))) (node (node (node (lf 774704907479523460) (lf 3441003) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 130304812916909) (lf 8265096218100487585864) (lf 130304812916909) (lf 130304812916909)) (node (lf 1695939) (lf 9445471634152094990350) (lf 1695939) (lf 1695939)) (lf 140203773485287)) (node (node (lf 85232590831888008332066826) (lf 954870336271843392) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1098981675520925874) (lf 98418102501424) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 122609976631495) (lf 9445624766435030515744) (lf 122609976631495) (lf 122609976631495)) (lf 1040503)) (node (node (lf 88521357615255) (lf 900814493138354220) (lf 88521357615255) (lf 88521357615255)) (node (lf 33538661785629) (lf 129752707727386) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332690001951) (lf 1153030364848586822) (lf 53332690001951) (lf 53332690001951)) (lf 141304358887615)) (node (node (lf 99517413531813) (lf 9298185919634883772444) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115557105825) (lf 130856782774366) (lf 106115557105825) (lf 106115557105825)) (lf 1099008066820014244) (lf 3244315)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503515783) (lf 8486403086197690269736) (lf 15503515783) (lf 15503515783)) (node (lf 55531042054213) (lf 9445426597056309575692) (lf 55531042054213) (lf 55531042054213)) (lf 827433)) (node (node (lf 97316511015053) (lf 3539327) (lf 97316511015053) (lf 97316511015053)) (node (lf 16040452263) (lf 16577232932) (lf 16040452263) (lf 16040452263)) (node (lf 7449731143) (lf 9445804900524521013262) (lf 7449731143) (lf 7449731143)) (lf 1056877)) (node (node (lf 1946378253) (lf 1035953271707844708) (lf 1946378253) (lf 1946378253)) (node (lf 1515577) (lf 120958292295760) (lf 1515577) (lf 1515577)) (node (lf 1117010369560772760) (lf 8707854084876131860516) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 16980599019)) (node (node (lf 35736342749209) (lf 1135017066924834888) (lf 35736342749209) (lf 35736342749209)) (node (lf 139100905971869) (lf 122056797306916) (lf 139100905971869) (lf 139100905971869)) (lf 53332690051153) (lf 8658067521))) (node (node (node (lf 303109) (lf 3227975) (lf 303109) (lf 303109)) (node (lf 128654538801314) (lf 9298023798844391161900) (lf 128654538801314) (lf 128654538801314)) (node (lf 98531217785703672605851654) (lf 7305793435686459179020) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1958123)) (node (node (lf 5704687645) (lf 1144021517937393688) (lf 5704687645) (lf 5704687645)) (node (lf 106114751783085) (lf 16577822828) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430150867) (lf 8707745992987516633114) (lf 14430150867) (lf 14430150867)) (lf 2007251)) (node (node (lf 88521223397517) (lf 864776900026302492) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416524441) (lf 9395896332) (lf 12416524441) (lf 12416524441)) (node (lf 9224371956933029675162) (lf 8191345257408394657840) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 114852675792886373586534460)) (node (node (lf 123705863938193) (lf 8265042148516679974936) (lf 123705863938193) (lf 123705863938193)) (node (lf 12953575599) (lf 120958896275516) (lf 12953575599) (lf 12953575599)) (lf 141302345490593) (lf 9482770506747171569856))) (node (node (node (lf 891803995751956615) (lf 3178845) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 11879686285) (lf 9298276004821570879540) (lf 11879686285) (lf 11879686285)) (node (lf 5436416071) (lf 9445723834631716569100) (lf 5436416071) (lf 5436416071)) (lf 1135037413930598572)) (node (node (lf 14429708439) (lf 900827139401121836) (lf 14429708439) (lf 14429708439)) (node (lf 417827) (lf 98415820800014) (lf 417827) (lf 417827)) (node (lf 1098999269653364932) (lf 7231916398394055458848) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16980582645)) (node (node (lf 1302559) (lf 810740301567524904) (lf 1302559) (lf 1302559)) (node (lf 35738222026797) (lf 129751902421006) (lf 35738222026797) (lf 35738222026797)) (node (lf 123709890863261) (lf 1071964470836330564) (lf 123709890863261) (lf 123709890863261)) (lf 139104127525053)) (node (node (lf 1351843) (lf 7084360458003596869660) (lf 1351843) (lf 1351843)) (node (lf 96718788228421268288241696) (lf 130855172161606) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 130307497681093) (lf 3162383))) (node (node (node (lf 918828892453707908) (lf 3285391) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 130303739076749) (lf 8412724213885960978504) (lf 130303739076749) (lf 130303739076749)) (node (lf 1925315) (lf 8191147080333092323342) (lf 1925315) (lf 1925315)) (lf 140203773255855)) (node (node (lf 102815008792731) (lf 1135014321366990912) (lf 102815008792731) (lf 102815008792731)) (node (lf 93696104730989123072213014) (lf 1112497972765573188) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15101255881) (lf 1071944679627030560) (lf 15101255881) (lf 15101255881)) (lf 2089207)) (node (node (lf 88521357582479) (lf 1135001673762045996) (lf 88521357582479) (lf 88521357582479)) (node (lf 95507501207548606221221916) (lf 96767761055776) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 105784551419033653416149022) (lf 999920069864292432) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 9445881521099734106334)) (node (node (lf 125905424130181) (lf 6641602572536254922782) (lf 125905424130181) (lf 125905424130181)) (node (lf 141300197695665) (lf 140753461313646) (lf 141300197695665) (lf 141300197695665)) (lf 6912794663) (lf 3211553)))) (node (node (node (node (lf 1597573) (lf 3375425) (lf 1597573) (lf 1597573)) (node (lf 101716705222821) (lf 9150593959243499175976) (lf 101716705222821) (lf 101716705222821)) (node (lf 97926681115941660810297348) (lf 8117288045344570212364) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 598057)) (node (node (lf 96766755192972) (lf 109964250185800) (lf 96766755192972) (lf 96766755192972)) (node (lf 131403384938639) (lf 12617932860) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449731087) (lf 8117288053041151606810) (lf 7449731087) (lf 7449731087)) (lf 7315529777)) (node (node (lf 51129237069837) (lf 1117019164512288870) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362543145) (lf 140749501890640) (lf 4362543145) (lf 4362543145)) (node (lf 6376104027) (lf 7305793455477668479024) (lf 6376104027) (lf 6376104027)) (lf 17114816731)) (node (node (lf 10625756950164884652056) (lf 1144031962760986710) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9298023808194401697948) (lf 103365904662576) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 53332689952801) (lf 141304359002361))) (node (node (node (lf 13221601413) (lf 3244363) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 7084387492795500675124) (lf 1417261) (lf 1417261)) (node (lf 113812943986823) (lf 9445615748240659480588) (lf 113812943986823) (lf 113812943986823)) (lf 8389501035)) (node (node (lf 10182981059645553131524) (lf 954870333855924252) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 106114751783057) (lf 17180917879) (lf 106114751783057) (lf 106114751783057)) (node (lf 14698569875) (lf 9445624763136495632410) (lf 14698569875) (lf 14698569875)) (lf 2023635)) (node (node (lf 121506572230797) (lf 1026906486611935260) (lf 121506572230797) (lf 121506572230797)) (node (lf 1531963) (lf 130851279847436) (lf 1531963) (lf 1531963)) (node (lf 12839366271999406669852) (lf 8781713125362212110384) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 139105067180253)) (node (node (lf 123708011454617) (lf 6862900449926877265948) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819325087) (lf 140750105870396) (lf 12819325087) (lf 12819325087)) (lf 17248821409) (lf 3162371))) (node (node (node (lf 1155085) (lf 3342685) (lf 1155085) (lf 1155085)) (node (lf 15906218149) (lf 8265042170506912530496) (lf 15906218149) (lf 15906218149)) (node (lf 745551) (lf 9445804899425009385484) (lf 745551) (lf 745551)) (lf 1135037413527748780)) (node (node (lf 3825475609) (lf 900827139937992756) (lf 3825475609) (lf 3825475609)) (node (lf 1466531) (lf 98416626106394) (lf 1466531) (lf 1466531)) (node (lf 12618104422856248672278) (lf 8707655924293503942688) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16980549861)) (node (node (lf 34636831121423) (lf 1026913083681701928) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723570860077) (lf 90170288537626) (lf 68723570860077) (lf 68723570860077)) (node (lf 9298167940976811344076) (lf 8781641078763290329156) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 9335178535360133824700)) (node (node (lf 1351717) (lf 9150395794262824747036) (lf 1351717) (lf 1351717)) (node (lf 106115691421873) (lf 15838576720) (lf 106115691421873) (lf 106115691421873)) (lf 134706081079461) (lf 3326223))) (node (node (node (lf 9961593105864873598986) (lf 3539315) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 61026184060943) (lf 9150611991234194735176) (lf 61026184060943) (lf 61026184060943)) (node (lf 15906480325) (lf 882783597659455502) (lf 15906480325) (lf 15906480325)) (lf 1144045712696787118)) (node (node (lf 120407194820755) (lf 1035937878545055816) (lf 120407194820755) (lf 120407194820755)) (node (lf 1515671) (lf 1112511166905303108) (lf 1515671) (lf 1515671)) (node (lf 15101239497) (lf 9445795903220870905888) (lf 15101239497) (lf 15101239497)) (lf 17249018101)) (node (node (lf 122608365609119) (lf 1026919680751468596) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557187741) (lf 10738073632) (lf 106115557187741) (lf 106115557187741)) (node (lf 123710025097375) (lf 1153043558988234832) (lf 123710025097375) (lf 123710025097375)) (lf 9408965512754617893054)) (node (node (lf 8412526040113757855906) (lf 6641602578033813061672) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9445602264933595545776) (lf 7231763265011608305676) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1108016365720846534) (lf 3227941))))) (node (node (node (node (node (lf 286725) (lf 3457327) (lf 286725) (lf 286725)) (node (lf 2751782947) (lf 8264925063722461151272) (lf 2751782947) (lf 2751782947)) (node (lf 565315) (lf 5903651734897633214476) (lf 565315) (lf 565315)) (lf 843877)) (node (node (lf 113811198713999) (lf 3187075) (lf 113811198713999) (lf 113811198713999)) (node (lf 16040468655) (lf 9395658764) (lf 16040468655) (lf 16040468655)) (node (lf 1062970472097415308) (lf 9445624756539425865742) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 7449976913)) (node (node (lf 981886983818403986) (lf 1135023667417153620) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564839) (lf 135802974240838) (lf 1564839) (lf 1564839)) (node (lf 16711950537) (lf 8707745998485074772004) (lf 16711950537) (lf 16711950537)) (lf 2056315)) (node (node (lf 7010483411371519295630) (lf 1116998270368809024) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139100906021021) (lf 140748226822176) (lf 139100906021021) (lf 139100906021021)) (node (lf 9371954918371161194702) (lf 9445732885811436437596) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 8658083961))) (node (node (node (lf 1597587) (lf 3195205) (lf 1597587) (lf 1597587)) (node (lf 101166882300070) (lf 6862999537914772619308) (lf 101166882300070) (lf 101166882300070)) (node (lf 8412670172896167502018) (lf 7231916387398939181068) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 13355992209000642732130)) (node (node (lf 10403111059) (lf 878287699444989976) (lf 10403111059) (lf 10403111059)) (node (lf 3288719401) (lf 655411) (lf 3288719401) (lf 3288719401)) (node (lf 14966972559) (lf 792718202181648410) (lf 14966972559) (lf 14966972559)) (lf 1007733)) (node (node (lf 33537319477261) (lf 702645114417414168) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953526453) (lf 84671790792716) (lf 12953526453) (lf 12953526453)) (node (lf 16846135515) (lf 891809488611885104) (lf 16846135515) (lf 16846135515)) (lf 68727732019293)) (node (node (lf 106113677910161) (lf 1135032460087623780) (lf 106113677910161) (lf 106113677910161)) (node (lf 4362592303) (lf 122057602613296) (lf 4362592303) (lf 4362592303)) (lf 70925010214945) (lf 141304358772929))) (node (node (node (lf 2617368583) (lf 3244369) (lf 2617368583) (lf 2617368583)) (node (lf 33538124849165) (lf 8265006135112823734324) (lf 33538124849165) (lf 33538124849165)) (node (lf 7896134315035445444742) (lf 990868890010124300) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 13429788191944845590572)) (node (node (lf 10268893331) (lf 900827139132686376) (lf 10268893331) (lf 10268893331)) (node (lf 864788446912544936) (lf 98415686582284) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 7852499029) (lf 1153006175592775706) (lf 7852499029) (lf 7852499029)) (lf 1859795)) (node (node (lf 121508719730829) (lf 810734804009386014) (lf 121508719730829) (lf 121508719730829)) (node (lf 16845873339) (lf 96766553096206) (lf 16845873339) (lf 16845873339)) (node (lf 139103322218715) (lf 8117459212916736180292) (lf 139103322218715) (lf 139103322218715)) (lf 141304224719037)) (node (node (lf 8265006124671624773776) (lf 8264898035527627112476) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1581121) (lf 129755526299716) (lf 1581121) (lf 1581121)) (lf 15504007331) (lf 3547567))) (node (node (node (lf 95117487743109) (lf 3342687) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390243469) (lf 9298276011418640646208) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679555) (lf 8191093037137563779086) (lf 1679555) (lf 1679555)) (lf 7449927727)) (node (node (lf 1269787) (lf 900827140340645946) (lf 1269787) (lf 1269787)) (node (lf 103916265447589) (lf 882803945067020336) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967038151) (lf 8191237162221244547104) (lf 14967038151) (lf 14967038151)) (lf 16443416757)) (node (node (lf 52228882915343) (lf 783720902826508332) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738221912093) (lf 10335420442) (lf 35738221912093) (lf 35738221912093)) (node (lf 9298167940976408625308) (lf 9445795923012080205892) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 115457138711704186634747966)) (node (node (lf 88255274414894044227608580) (lf 8486403079600620503068) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 106115557171377) (lf 130856648556636) (lf 106115557171377) (lf 106115557171377)) (lf 1062975421309026468) (lf 3424537)))) (node (node (node (node (lf 286739) (lf 3424567) (lf 286739) (lf 286739)) (node (lf 11745419427) (lf 7822320299542938452008) (lf 11745419427) (lf 11745419427)) (node (lf 1728707) (lf 7305604284502109274124) (lf 1728707) (lf 1728707)) (lf 6912811049)) (node (node (lf 927837191354318991) (lf 3359103) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 131404458762415) (lf 12013748250) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449747535) (lf 8707863079980758712334) (lf 7449747535) (lf 7449747535)) (lf 909361)) (node (node (lf 18143888236557) (lf 1117015865977405536) (lf 18143888236557) (lf 18143888236557)) (node (lf 2023591) (lf 1062958375723958342) (lf 2023591) (lf 2023591)) (node (lf 1117015867253227720) (lf 999889283538616356) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 8523833451)) (node (node (lf 8191210140627843072142) (lf 1026930675867746376) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115557073053) (lf 108862657576996) (lf 106115557073053) (lf 106115557073053)) (lf 9371954918370892693662) (lf 8658067577))) (node (node (node (lf 106501) (lf 3342661) (lf 106501) (lf 106501)) (node (lf 12550774947) (lf 9297969755648862617644) (lf 12550774947) (lf 12550774947)) (node (lf 1630279) (lf 8191147079233580695564) (lf 1630279) (lf 1630279)) (lf 1941739)) (node (node (lf 3557007385) (lf 954870333587488792) (lf 3557007385) (lf 3557007385)) (node (lf 4362477613) (lf 16577691740) (lf 4362477613) (lf 4362477613)) (node (lf 1728595) (lf 8117414153830718210074) (lf 1728595) (lf 1728595)) (lf 2023669)) (node (node (lf 6241361933) (lf 774704907478728732) (lf 6241361933) (lf 6241361933)) (node (lf 12953526441) (lf 103363488743436) (lf 12953526441) (lf 12953526441)) (node (lf 14967070875) (lf 999895880608383024) (lf 14967070875) (lf 14967070875)) (lf 70926889361469)) (node (node (lf 106113677893785) (lf 6641530511643681980440) (lf 106113677893785) (lf 106113677893785)) (node (lf 4228243487) (lf 107764756545596) (lf 4228243487) (lf 4228243487)) (lf 123710025212065) (lf 141303956119745))) (node (node (node (lf 13355835527) (lf 3408215) (lf 13355835527) (lf 13355835527)) (node (lf 11068532865974057410596) (lf 8265042163909842763828) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1646665) (lf 1152998479011381260) (lf 1646665) (lf 1646665)) (lf 130307497500845)) (node (node (lf 10671546515) (lf 1135014319756378152) (lf 10671546515) (lf 10671546515)) (node (lf 864788446778294416) (lf 806241099852414990) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 16443482325) (lf 9445732849527552720922) (lf 16443482325) (lf 16443482325)) (lf 8389599349)) (node (node (lf 8117414157133615939724) (lf 1144001176435408926) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9224227824150620029082) (lf 9530114062) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053766813) (lf 990899676335702084) (lf 139103053766813) (lf 139103053766813)) (lf 139104664527069)) (node (node (lf 2617548835) (lf 6641602571436743295004) (lf 2617548835) (lf 2617548835)) (node (lf 70922862567457) (lf 120959567364166) (lf 70922862567457) (lf 70922862567457)) (lf 7315693605) (lf 3260685))) (node (node (node (lf 918820095555379332) (lf 3178861) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 130304007577741) (lf 8486457146985404858440) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794255) (lf 7231916388498450808846) (lf 1794255) (lf 1794255)) (lf 131407411994799)) (node (node (lf 85232590957989897477251082) (lf 1008913531800387648) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1098979476296319140) (lf 135801497845808) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 118211661586583) (lf 990879885126402080) (lf 118211661586583) (lf 118211661586583)) (lf 974951)) (node (node (lf 88521357615247) (lf 1008900884195442732) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570810925) (lf 130852219371546) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825498701855) (lf 9445723866517553774662) (lf 69825498701855) (lf 69825498701855)) (lf 140204578824415)) (node (node (lf 95119098552453) (lf 9150620974244193681436) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197728433) (lf 140752387571806) (lf 141300197728433) (lf 141300197728433)) (lf 1892455) (lf 3277083)))) (node (node (node (node (lf 1106053) (lf 3195197) (lf 1106053) (lf 1106053)) (node (lf 1384489) (lf 9150485872852442087464) (lf 1384489) (lf 1384489)) (node (lf 11953940565910847266882) (lf 6493974566855176880140) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 8120999977)) (node (node (lf 97317584773263) (lf 107212853870620) (lf 97317584773263) (lf 97317584773263)) (node (lf 12819226767) (lf 12013928496) (lf 12819226767) (lf 12819226767)) (node (lf 5302181903) (lf 6936696432321592819738) (lf 5302181903) (lf 5302181903)) (lf 893009)) (node (node (lf 4093878299) (lf 1117018065000661092) (lf 4093878299) (lf 4093878299)) (node (lf 4362543157) (lf 129754385449040) (lf 4362543157) (lf 4362543157)) (node (lf 1117015867253129368) (lf 8707863092075386617892) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 16980599003)) (node (node (lf 53328528793625) (lf 1144024266179592264) (lf 53328528793625) (lf 53328528793625)) (node (lf 139100905906333) (lf 129753378816036) (lf 139100905906333) (lf 139100905906333)) (lf 70925010329693) (lf 8658034785))) (node (node (node (lf 565253) (lf 3342663) (lf 565253) (lf 565253)) (node (lf 128655344124076) (lf 7822320301741961707564) (lf 128655344124076) (lf 128655344124076)) (node (lf 98531217821735768159698950) (lf 882782498147827724) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1925347)) (node (node (lf 10182836931263069306884) (lf 878300893853155356) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 97318524526737) (lf 16577839214) (lf 97318524526737) (lf 97318524526737)) (node (lf 14698586323) (lf 891797393983979546) (lf 14698586323) (lf 14698586323)) (lf 2007219)) (node (node (lf 103914654638235) (lf 900805697045331996) (lf 103914654638235) (lf 103914654638235)) (node (lf 16711622825) (lf 120955675049996) (lf 16711622825) (lf 16711622825)) (node (lf 1810525) (lf 8707854091473201627184) (lf 1810525) (lf 1810525)) (lf 141304224768237)) (node (node (lf 123708011454621) (lf 9150620972045170425880) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953575583) (lf 122058407919676) (lf 12953575583) (lf 12953575583)) (lf 17248821469) (lf 1157564759124213952))) (node (node (node (lf 106507) (lf 3195229) (lf 106507) (lf 106507)) (node (lf 15906250925) (lf 8265006138411358617658) (lf 15906250925) (lf 15906250925)) (node (lf 5436416069) (lf 8781650055176219508748) (lf 5436416069) (lf 5436416069)) (lf 1067481769849749676)) (node (node (lf 14429642887) (lf 1135001672419401772) (lf 14429642887) (lf 14429642887)) (node (lf 417811) (lf 1062947927880466446) (lf 417811) (lf 417811)) (node (lf 1761367) (lf 792721500716531744) (lf 1761367) (lf 1761367)) (lf 16712114405)) (node (node (lf 18144022454287) (lf 864783497096069160) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723839311931) (lf 130851414065166) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218653) (lf 1153029265336959044) (lf 139103322218653) (lf 139103322218653)) (lf 9445872513900345131196)) (node (node (lf 15235063971) (lf 7379508363183486566428) (lf 15235063971) (lf 15235063971)) (node (lf 96718788228421268288176160) (lf 140750776959046) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 130307497681061) (lf 3211535))) (node (node (node (lf 1171471) (lf 3482023) (lf 1171471) (lf 1171471)) (node (lf 130304812884109) (lf 8486511190180933402696) (lf 130304812884109) (lf 130304812884109)) (node (lf 1925339) (lf 8707655914397899292686) (lf 1925339) (lf 1925339)) (lf 1144045712696983758)) (node (node (lf 120407194837147) (lf 954873085252239432) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515699) (lf 107757508788275) (lf 1515699) (lf 1515699)) (node (lf 16711950551) (lf 1153009474127659040) (lf 16711950551) (lf 16711950551)) (lf 2023655)) (node (node (lf 122606352326807) (lf 864790094165835828) (lf 122606352326807) (lf 122606352326807)) (node (lf 95509714830349899919622172) (lf 103364830920736) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 105785658228184424664121374) (lf 1062970465587003472) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 9445881521099734106302)) (node (node (lf 125905692565637) (lf 8264916051025648255006) (lf 125905692565637) (lf 125905692565637)) (node (lf 141300197695649) (lf 6051171644292049518604) (lf 141300197695649) (lf 141300197695649)) (lf 131407143526599) (lf 3277089)))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 1204359) (lf 1204359)) (node (lf 828759099802173604) (lf 9371954888128416448552) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 11953940565910645915652) (lf 8191075021639542636556) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1925227)) (node (node (lf 792721505079378060) (lf 116561319952468) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 131404458745999) (lf 12617441340) (lf 131404458745999) (lf 131404458745999)) (node (lf 14966972615) (lf 738675006653104154) (lf 14966972615) (lf 14966972615)) (lf 1056849)) (node (node (lf 51131384569883) (lf 1135033563021803622) (lf 51131384569883) (lf 51131384569883)) (node (lf 4362543129) (lf 140754065293392) (lf 4362543129) (lf 4362543129)) (node (lf 6241869851) (lf 882802289357127728) (lf 6241869851) (lf 6241869851)) (lf 17114816699)) (node (node (lf 10625756967207516225564) (lf 1117015862554853472) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9298023808194401632412) (lf 107763951239216) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 70925010329633) (lf 141304359002337))) (node (node (node (lf 13221798021) (lf 3260747) (lf 13221798021) (lf 13221798021)) (node (lf 33538393350181) (lf 8264979113515059462196) (lf 33538393350181) (lf 33538393350181)) (node (lf 127008023060679) (lf 891789697402585100) (lf 127008023060679) (lf 127008023060679)) (lf 7315742765)) (node (node (lf 10182981059645553180676) (lf 1008913529384468508) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 97318390276241) (lf 17181892736) (lf 97318390276241) (lf 97318390276241)) (node (lf 8043744303020015894674) (lf 990876586591518746) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2023603)) (node (node (lf 121508719730843) (lf 1116978479159509020) (lf 121508719730843) (lf 121508719730843)) (node (lf 11585104751533025091634) (lf 140746884644876) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 105181121531399715726983196) (lf 7305793462074738245692) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 139105067180221)) (node (node (lf 123708011454609) (lf 9297870667660967264284) (lf 123708011454609) (lf 123708011454609)) (node (lf 17114325179) (lf 108864805060676) (lf 17114325179) (lf 17114325179)) (lf 1153045214564941984) (lf 3195139))) (node (node (node (lf 1206980094170578948) (lf 3162463) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12684992653) (lf 8412724209487914467392) (lf 12684992653) (lf 12684992653)) (node (lf 647179) (lf 6493974567954688507918) (lf 647179) (lf 647179)) (lf 1957999)) (node (node (lf 1261038684137005078) (lf 954870335466537012) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1466515) (lf 135800021450778) (lf 1466515) (lf 1466515)) (node (lf 12618104419007622332438) (lf 8781442900588476366880) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16980549845)) (node (node (lf 52229017165839) (lf 1035920282936459304) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723570860061) (lf 96767358402586) (lf 68723570860061) (lf 68723570860061)) (node (lf 8265136760400524181660) (lf 9445723865418042146884) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 9445872510601273245884)) (node (node (lf 88253503491431971867082756) (lf 9371756723147742019612) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115691421857) (lf 15972810832) (lf 106115691421857) (lf 106115691421857)) (lf 130307497435301) (lf 3178773))) (node (node (node (lf 81605370723245044522893318) (lf 3252619) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11142328850567662002214) (lf 9150620998433449492552) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 13758931085) (lf 8707745986390446866446) (lf 13758931085) (lf 13758931085)) (lf 1144045712428351662)) (node (node (lf 120409073901723) (lf 1117002671837872200) (lf 120409073901723) (lf 120409073901723)) (node (lf 2023609) (lf 1112519962998456388) (lf 2023609) (lf 2023609)) (node (lf 16711950549) (lf 7305703376888051138596) (lf 16711950549) (lf 16711950549)) (lf 141303956283577)) (node (node (lf 87421577519247) (lf 1135006071808557108) (lf 87421577519247) (lf 87421577519247)) (node (lf 139101174472891) (lf 120957017227296) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202833862815) (lf 1153051255569743952) (lf 140202833862815) (lf 140202833862815)) (lf 2105473)) (node (node (lf 8412490009117514285188) (lf 7379472340983537303592) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9445602264933595545760) (lf 7305550241306580729868) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1108016365720846502) (lf 3309861))))) (node (node (node (node (node (lf 155655) (lf 3309873) (lf 155655) (lf 155655)) (node (lf 6912598055) (lf 7379508369780556333096) (lf 6912598055) (lf 6912598055)) (node (lf 581699) (lf 6493947545257412608012) (lf 581699) (lf 581699)) (lf 991335)) (node (node (lf 783713206245908614) (lf 3219847) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 97318524477583) (lf 9396215820) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695823) (lf 990869989521752078) (lf 1695823) (lf 1695823)) (lf 7449976881)) (node (node (lf 981886983952621714) (lf 1144030866671910996) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1564823) (lf 1112510067527876678) (lf 1564823) (lf 1564823)) (node (lf 15101141145) (lf 891802891542118436) (lf 15101141145) (lf 15101141145)) (lf 8523849851)) (node (node (lf 8191075032088930599054) (lf 1135012668878323776) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115557138605) (lf 96768029491236) (lf 106115557138605) (lf 106115557138605)) (node (lf 8265145767599913156766) (lf 8781713149551467921500) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70927023808577))) (node (node (node (lf 1597603) (lf 3227973) (lf 1597603) (lf 1597603)) (node (lf 101166882300068) (lf 7084360466799689891884) (lf 101166882300068) (lf 101166882300068)) (node (lf 7822338331541218279556) (lf 7305703363693911605260) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040960235)) (node (node (lf 14161207443) (lf 878300893584719896) (lf 14161207443) (lf 14161207443)) (node (lf 4362477615) (lf 1466448) (lf 4362477615) (lf 4362477615)) (node (lf 16040714383) (lf 8117360110635189665818) (lf 16040714383) (lf 16040714383)) (lf 958547)) (node (node (lf 51129505521677) (lf 864774701003046936) (lf 51129505521677) (lf 51129505521677)) (node (lf 12416622761) (lf 87970325725196) (lf 12416622761) (lf 12416622761)) (node (lf 14832853147) (lf 8117459201921619902512) (lf 14832853147) (lf 14832853147)) (lf 68727731888189)) (node (node (lf 123705863954577) (lf 1135043455203901560) (lf 123705863954577) (lf 123705863954577)) (node (lf 4362592287) (lf 129754184122416) (lf 4362592287) (lf 4362592287)) (lf 12987084341976450596896) (lf 141304224751841))) (node (node (node (lf 4764852231) (lf 3260753) (lf 4764852231) (lf 4764852231)) (node (lf 59927477723173) (lf 8486367063997741006900) (lf 59927477723173) (lf 59927477723173)) (node (lf 8486430125394151096454) (lf 999876089399083020) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 139104127639781)) (node (node (lf 10671562903) (lf 1026927928699289640) (lf 10671562903) (lf 10671562903)) (node (lf 797232803100295312) (lf 135799081926668) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14832804051) (lf 8707854079378573721626) (lf 14832804051) (lf 14832804051)) (lf 1859763)) (node (node (lf 846764701413228684) (lf 963857191340261406) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 138001394393243) (lf 103363622961166) (lf 138001394393243) (lf 138001394393243)) (node (lf 123709890977949) (lf 8191246189211708604484) (lf 123709890977949) (lf 123709890977949)) (lf 141304224653533)) (node (node (lf 8265006124671624741008) (lf 8412471988117571960860) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35738222010401) (lf 130855037943876) (lf 35738222010401) (lf 35738222010401)) (lf 8634112179769926238370) (lf 3178765))) (node (node (node (lf 95118293082253) (lf 3440993) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577765) (lf 9372062987713613070400) (lf 130304007577765) (lf 130304007577765)) (node (lf 1794253) (lf 8707601871202370748430) (lf 1794253) (lf 1794253)) (lf 8523735087)) (node (node (lf 32437673631771) (lf 1144021520219095098) (lf 32437673631771) (lf 32437673631771)) (node (lf 846777897163571364) (lf 1112496871911751728) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14967038103) (lf 8781532972581023940640) (lf 14967038103) (lf 14967038103)) (lf 9298276040562678857908)) (node (node (lf 52228882882575) (lf 810742500590780460) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723839311917) (lf 120956614574106) (lf 68723839311917) (lf 68723839311917)) (node (lf 1826911) (lf 999907975236288582) (lf 1826911) (lf 1826911)) (lf 141304358985967)) (node (node (lf 125905424130211) (lf 9150485866255372320796) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115557171361) (lf 140752253354076) (lf 106115557171361) (lf 106115557171361)) (lf 1099004218327990436) (lf 3162395)))) (node (node (node (node (lf 548883) (lf 3359035) (lf 548883) (lf 548883)) (node (lf 15503515811) (lf 8265042157312772997160) (lf 15503515811) (lf 15503515811)) (node (lf 1859779) (lf 693631313797922828) (lf 1859779) (lf 1859779)) (lf 991333)) (node (node (lf 927837191354310790) (lf 3383707) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 131403519221903) (lf 16577151002) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436465167) (lf 8781650056275731136526) (lf 5436465167) (lf 5436465167)) (lf 8657952849)) (node (node (lf 33537319477275) (lf 1135030264486920288) (lf 33537319477275) (lf 33537319477275)) (node (lf 2023575) (lf 1153030368271532102) (lf 2023575) (lf 2023575)) (node (lf 1008923978503880856) (lf 1062939679261327396) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 8523833403)) (node (node (lf 8191210140077751713934) (lf 1035937875122503752) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139101174472861) (lf 11006509092) (lf 139101174472861) (lf 139101174472861)) (lf 9371950412022486253726) (lf 70926889590849))) (node (node (node (lf 2483134469) (lf 3162439) (lf 2483134469) (lf 2483134469)) (node (lf 15772115117) (lf 7084387488397454164012) (lf 15772115117) (lf 15772115117)) (node (lf 98531217821735768226848834) (lf 7305757406889440149516) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 16040943843)) (node (node (lf 5704491033) (lf 1008913529116033048) (lf 5704491033) (lf 5704491033)) (node (lf 4362477609) (lf 14899634270) (lf 4362477609) (lf 4362477609)) (node (lf 5839167571) (lf 7305793443383040573466) (lf 5839167571) (lf 5839167571)) (lf 2056437)) (node (node (lf 6241624093) (lf 783712106733486108) (lf 6241624093) (lf 6241624093)) (node (lf 12953526425) (lf 107761535320076) (lf 12953526425) (lf 12953526425)) (node (lf 14698569883) (lf 1062946276331094064) (lf 14698569883) (lf 14698569883)) (lf 68726792364093)) (node (node (lf 123705863938201) (lf 8486258962213521129496) (lf 123705863938201) (lf 123705863938201)) (node (lf 8523341871) (lf 108864268189756) (lf 8523341871) (lf 8523341871)) (lf 17248821471) (lf 1157564759124410592))) (node (node (node (lf 13355901063) (lf 3424599) (lf 13355901063) (lf 13355901063)) (node (lf 11879686309) (lf 9298167918430513791028) (lf 11879686309) (lf 11879686309)) (node (lf 44535120453701) (lf 8191345237617185357836) (lf 44535120453701) (lf 44535120453701)) (lf 139104127393965)) (node (node (lf 14429642899) (lf 810742495423397932) (lf 14429642899) (lf 14429642899)) (node (lf 434227) (lf 882803942785318926) (lf 434227) (lf 434227)) (node (lf 16443416773) (lf 9445795899922336022554) (lf 16443416773) (lf 16443416773)) (lf 8121131061)) (node (node (lf 990895282651873420) (lf 774711504548495400) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548349) (lf 120955809267726) (lf 1548349) (lf 1548349)) (node (lf 139103322218709) (lf 999906875724660804) (lf 139103322218709) (lf 139103322218709)) (lf 139104664527037)) (node (node (lf 6644080675) (lf 7084324429206577840156) (lf 6644080675) (lf 6644080675)) (node (lf 70922862469153) (lf 122059079008326) (lf 70922862469153) (lf 70922862469153)) (lf 6778560549) (lf 3293453))) (node (node (node (lf 918828891648401540) (lf 3309933) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915460010125) (lf 9150539933640156676168) (lf 103915460010125) (lf 103915460010125)) (node (lf 1925327) (lf 7305703364793423233038) (lf 1925327) (lf 1925327)) (lf 140203773452495)) (node (node (lf 85232590957988797898440714) (lf 1035935129564659776) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1098981675319574692) (lf 999897535378866224) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9076798001593970114710) (lf 999887084515360800) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 974935)) (node (node (lf 105014166282395) (lf 1026915282704957484) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570810909) (lf 140747824168986) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825364418591) (lf 8707863110767084290118) (lf 69825364418591) (lf 69825364418591)) (lf 140204578824383)) (node (node (lf 125905692598437) (lf 9371981903129110954012) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197728417) (lf 130857722298476) (lf 141300197728417) (lf 141300197728417)) (lf 6913024071) (lf 3326235)))) (node (node (node (node (lf 1204357) (lf 3309885) (lf 1204357) (lf 1204357)) (node (lf 3288670245) (lf 9298059825442386935848) (lf 3288670245) (lf 3288670245)) (node (lf 11953868501719538221060) (lf 6936696424625011425292) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 991305)) (node (node (lf 97317584773261) (lf 107214464483380) (lf 97317584773261) (lf 97317584773261)) (node (lf 16040583343) (lf 16577331248) (lf 16040583343) (lf 16040583343)) (node (lf 7449862223) (lf 7231844337501482516506) (lf 7449862223) (lf 7449862223)) (lf 892977)) (node (node (lf 6241361947) (lf 1135032463510175844) (lf 6241361947) (lf 6241361947)) (node (lf 3825639449) (lf 135805524607056) (lf 3825639449) (lf 3825639449)) (node (lf 1117015867118911640) (lf 9445795905419894161444) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 16980598971)) (node (node (lf 53330676293663) (lf 1008923973939626070) (lf 53330676293663) (lf 53330676293663)) (node (lf 7084401006900703232156) (lf 130852890460196) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 53332690051105) (lf 8658034753))) (node (node (node (lf 4630814725) (lf 3162443) (lf 4630814725) (lf 4630814725)) (node (lf 128655344107682) (lf 8265042159511796252716) (lf 128655344107682) (lf 128655344107682)) (node (lf 118211393167559) (lf 8117450174931155845132) (lf 118211393167559) (lf 118211393167559)) (lf 2056427)) (node (node (lf 10182981046451145162756) (lf 878307490923020316) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 106114751783081) (lf 17180917811) (lf 106114751783081) (lf 106114751783081)) (node (lf 14698602707) (lf 8191246166121964421146) (lf 14698602707) (lf 14698602707)) (lf 2056439)) (node (node (lf 121506840682651) (lf 954848892573876252) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711622809) (lf 122055186694156) (lf 16711622809) (lf 16711622809)) (node (lf 68725987057749) (lf 8781641067768174051376) (lf 68725987057749) (lf 68725987057749)) (lf 141304224768221)) (node (node (lf 106113677861009) (lf 6346391615862070296604) (lf 106113677861009) (lf 106113677861009)) (node (lf 17114341567) (lf 129754989428796) (lf 17114341567) (lf 17114341567)) (lf 15101304993) (lf 1157564758855778496))) (node (node (node (lf 122891) (lf 3244381) (lf 122891) (lf 122891)) (node (lf 12684992677) (lf 9298023806540972556346) (lf 12684992677) (lf 12684992677)) (node (lf 13490512069) (lf 9445732841830971326476) (lf 13490512069) (lf 13490512069)) (lf 1135037413930401964)) (node (node (lf 7895918115861830975622) (lf 900827139535339566) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1482931) (lf 806241100657721370) (lf 1482931) (lf 1482931)) (node (lf 52232641470535) (lf 8117360113933724549152) (lf 52232641470535) (lf 52232641470535)) (lf 16712114389)) (node (node (lf 52229017165851) (lf 900812294115098664) (lf 52229017165851) (lf 52229017165851)) (node (lf 33539064504365) (lf 140747018862606) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103053717661) (lf 8191345268403510935620) (lf 139103053717661) (lf 139103053717661)) (lf 9445872513900345000124)) (node (node (lf 1368227) (lf 8264952078723155656732) (lf 1368227) (lf 1368227)) (node (lf 96718788228421268019740704) (lf 14764703824) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 125909316706469) (lf 3244303))) (node (node (node (lf 9961593097067773902854) (lf 3391859) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 8707709976289488437388) (lf 9150593976835685220424) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1053962173398220994) (lf 7231970431693979353102) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 1144045712696983726)) (node (node (lf 102814874558611) (lf 1008916280780783688) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564857) (lf 107764152664132) (lf 1564857) (lf 1564857)) (node (lf 16711868617) (lf 9445723845626832846880) (lf 16711868617) (lf 16711868617)) (lf 2023639)) (node (node (lf 105014166282383) (lf 900818891184865332) (lf 105014166282383) (lf 105014166282383)) (node (lf 95509714830349899516968988) (lf 107762877497376) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 123710025195735) (lf 1153042459476590672) (lf 123710025195735) (lf 123710025195735)) (lf 9445881521099733975230)) (node (node (lf 125906229436549) (lf 8412490003615593103390) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197630113) (lf 6493893502061884063756) (lf 141300197630113) (lf 141300197630113)) (lf 131407143526567) (lf 3326241)))) (node (node (node (node (lf 1335431) (lf 3522881) (lf 1335431) (lf 1335431)) (node (lf 828759099802173604) (lf 9150611973642008690728) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 125907571875973) (lf 6493992581253686394892) (lf 125907571875973) (lf 125907571875973)) (lf 7449976939)) (node (node (lf 96767761850510) (lf 125357412974692) (lf 96767761850510) (lf 96767761850510)) (node (lf 8781505959783715618958) (lf 16577429564) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040714439) (lf 8117306067439661121562) (lf 16040714439) (lf 16040714439)) (lf 1056817)) (node (node (lf 2214830093) (lf 1144040762276560998) (lf 2214830093) (lf 2214830093)) (node (lf 8120705081) (lf 1062971569863491678) (lf 8120705081) (lf 8120705081)) (node (lf 6376087579) (lf 8191237171017337569328) (lf 6376087579) (lf 6376087579)) (lf 16846119099)) (node (node (lf 10625756967207516209176) (lf 1135030261064368224) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 9298010295745849426076) (lf 108863462883376) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 70925010313297) (lf 141304359002305))) (node (node (node (lf 107763146522757) (lf 3342667) (lf 107763146522757) (lf 107763146522757)) (node (lf 26941055082509) (lf 8486340042399976734772) (lf 26941055082509) (lf 26941055082509)) (node (lf 127007083520135) (lf 8117459182130410602508) (lf 127007083520135) (lf 127007083520135)) (lf 68726792478821)) (node (node (lf 1237015) (lf 900827138461597726) (lf 1237015) (lf 1237015)) (node (lf 106114751766673) (lf 806222408020246540) (lf 106114751766673) (lf 106114751766673)) (node (lf 1744981) (lf 999883785980477466) (lf 1744981) (lf 1744981)) (lf 2056419)) (node (node (lf 103914654638221) (lf 1134992877669023772) (lf 103914654638221) (lf 103914654638221)) (node (lf 94905178124558541550665754) (lf 84671925010446) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492374438441861148) (lf 8117459208518689669180) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 139105067049149)) (node (node (lf 7084274890716363292816) (lf 6641584557038233780252) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12819226783) (lf 13153992772) (lf 12819226783) (lf 12819226783)) (lf 15504023779) (lf 3227907))) (node (node (node (lf 1206988890263601156) (lf 3211615) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 15906349229) (lf 9150593972437638709312) (lf 15906349229) (lf 15906349229)) (node (lf 876635) (lf 6493992582353198022670) (lf 876635) (lf 876635)) (lf 8523735147)) (node (node (lf 10805780631) (lf 1008913530995081268) (lf 10805780631) (lf 10805780631)) (node (lf 1482805) (lf 1062947928685772826) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248573974) (lf 8117414157129253093408) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16980549813)) (node (node (lf 52231030448159) (lf 1116985076229275688) (lf 52231030448159) (lf 52231030448159)) (node (lf 35738221977645) (lf 103364428267546) (lf 35738221977645) (lf 35738221977645)) (node (lf 9298167940976811344028) (lf 8707863109667572662340) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 2089087)) (node (node (lf 88255274414894044227608610) (lf 9150449837458353291292) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115691323553) (lf 17180917840) (lf 106115691323553) (lf 106115691323553)) (lf 134705543946405) (lf 3195157))) (node (node (node (lf 87420906365063) (lf 3375481) (lf 87420906365063) (lf 87420906365063)) (node (lf 11879702695) (lf 9298276029010826690656) (lf 11879702695) (lf 11879702695)) (node (lf 15906611405) (lf 891790796914212878) (lf 15906611405) (lf 15906611405)) (lf 9372022478413690945710)) (node (node (lf 837756402579759250) (lf 1135017070347386952) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564851) (lf 108857020432435) (lf 1564851) (lf 1564851)) (node (lf 16711852233) (lf 792723699739787300) (lf 16711852233) (lf 16711852233)) (lf 16712114361)) (node (node (lf 122606218076311) (lf 900825488254632000) (lf 122606218076311) (lf 122606218076311)) (node (lf 103916399665309) (lf 122056528871456) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202699612375) (lf 1153052355081388112) (lf 140202699612375) (lf 140202699612375)) (lf 70927023841401)) (node (node (lf 8412526037914533249156) (lf 7895981175048344272936) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9445602264933595480224) (lf 639588118269378572) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1108012517094375590) (lf 3440941))))))
set_option maxRecDepth 524288 in
private def p30623 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f8405b4f0f88f23c3620484cb08553c2e127828303a608c46ec846f0c6e0d340464f09894e0a3c33c4e55894e395277fc09709023bfa783c031049217443e04f058e2e08da781c3df051a0b2a780c0970902050477fc25300e1374e23c80971ba53bf6179880d1106200c13e4efb894614842d685869df311e46e94ef7826e1d7277ac6db0ea93bce2048479099600f42134ef18c660a1411942038e5e14fa0fdc203003207ea777c04b0536022a0bec17d06213bb629186ca9d7b1a5c6bc4c999932049475e4c999832046464c4eeb8d2e35f2774cd991d451fa644387e89dcf09647354e918c6a3a4264acc95182e30240888c30992b325408681271959325666f811b19291f2644387c89dcb103423b4ee3881200f42144d9985b2366242cc85910e620a2770c71b0eed3b7e07083109dbb0a54188434d85b20eec1a64c05980a0494087812918213b6e14c8d96980b3b6c098811d18093b6e60d811919353b6639789869daf1afc31885ff0cfd3b562d1853e9da70b641a647e78fce02dc44287dc9da309646e14ecf84b23b360e982369d9718cc11a4ec9825604bc6224ebf802a3afa763c4b30d953b1638087b29d8700740834ec1803e07f275fc01f03f13a6614c86331d313af60878c0e9d7700c42e587c09d73215442147df910e1f7a75bc30707f13ad61e187769d670cec1b94eb190fa1f82757c7e7110a208a427c883109d3ab60e981fe9d57103c31a84769d5318d43654ea78fce22143f84ea5866e0c42751c2991ce939be3b48e6e9c5b14847164ea18b6a15823fbc8190fed3a7e23b8e9d8c6218bc3654e9b8792067274cc239003e023a74bc1711cc53a5619d82369d2714b40814e9183b208e23a2c5b30e893a3e35886bf0eb53a363b4867a9cef00e473b4e8b88ee3a2620786ca9d0f09646ec4e8583a607e270ec1331c3a01b240ac88710290cbe19783f89d07165429f4e819c8e071a70ec4670201117622e845b1c3939fe00f8e649cfb005c0824e718072074c73847d190321f4273dc4cb0ab939e600f808a9cef096403947f590e61fd2728c6330472394411a4855910e215273ac6330cf539ce31984769ce309640fc4e6f8b5e162a736c0a1011939ae14c86331bb139a636e87549ccf04a429f4e658c6608e2731c52d020139862408091028201b272fc6f70de6163a72ec46708c6396e37b86f30b09396618086c70bf9395e04a8e55851e022a721c1791c85394e0868e370146385a3f6c8730fd939460e982769c9f074c11c4e4d89ca16123a2c7690b151ce639c87450d95392e38085149c93074c0fe4e4787c60fd41884e4585ba0b6c0144e438532023a720c7010f7138fe14c808a900f218c4034e3d9092216c255845b0a75384e0188e129c77005c71cc48300e536de23f8db69c6f0154016811f00b938d60b98177062121be431886e8b1b11f403945898b1a11b42c44de98de60ef46f447778de61dda719c335044938c616b832905d538be17d82f7031d38b62d68560907f20fc2304e2b904a210a714c0311c4f017c712c4ab1c471f4440c8848867f0b44073833e9c430bec17b8184911f206c446c88f11191c0e37883350e05387e28f816501d5387605180ea9c37384402f4e198faa209644388249c2f03ac70acda30f8d384e02e84171c231f4440c882c9c1f0c2c0c24e0d906621f43eb4e0b90ba2214420480991062022407c88f101d382610585fe9c0f1bc43814de78de2379a702c4e50b0d380e26386ca9c031bc419a8de69bff0f0433c4dfd8dbe0bb26fdc12f18211dce37987110ee5325e08b8c969bf30b5c1c583250dbe0baa6f5c6f51bd537de36d875685df0b5c1774df585ae0c94175418b878606120c3c187060e062a6f9c117180937c63e488870fe5207e36f87568f8b1f1440f47e591061f926f7c6f10daa37ac17c87029bdb1bc436c832b0e0537ae2df85fe9bd31c743bb4de78da61c0a6f2c6c30621378e38886ca9bc30b64379871d0d950ba616b82e885db0b5c1764ddf8e160cf6168833c9097223c4254ddd8e221dd26edc62d1bb3074c1194dd7816e20a43f1c8730fc51d76293810085cf0b5c17347598eba1abc3ac4dd58db61d6c405c6bf0bc50f5e36e875a874b0e941eb85eb85e6202c40d45e58dea083c2e285fc8807179435885ea87ff100c17b83fe9ba705046e8c03b00d9373e37085e09b9b0ccc1124dcb87e60f841884dc989ca11126e3c273090600e4037482790fa209a6e2c32d044a0c141fd44df8dde137a6cac03b1b29111e20584469b8700ec23e806e90eb0cb419981c6900b0994037422790ea2012110c22105f2089a6e0c2110b7e17f26dfc2850cf11f0602f87cb0f82209c20c4dbd8f9a36ee43988589b7310142e88037083136de31684769b6b189c23b4db383b21b2a6d8c82b0ffb218c3fe4daf8a521b2a6d6c27b00f136ae29684769b3b00bc6ce805f80aa017a03cc05700f136a6141808a90ef0cbc200484d8d5621344458876905f2214417480b911e202a6d3c04700f136963e387d3910a1f4a6d1c8850fcd36863f488870fa9367e43788630f9d36760f087fb8f9621f43fd44af895e136a6cdc6f504160c426ccc3bd0e3a0d326cbc4a7011d079e0f381f30051365623e84289b271bcc3388d918422180a6c7c4ef0196145a6c6c04f0895362e18a835107a1) (ReplayFast.packedGroup 6 0x369402e50358c4e36aa819c5dd1f6d40c601885cb200f401c02e4e0d85c6383403b502f8c6636aa816c233046e08241dc829ea04b120c812502b807609842c65029846600640395027890609cc01c8072a04b098403950238906025c1368070a043384478f501f9d621faa80ec23f00bd406e0ec85c6a03305944355017a00a369a80ac27f0465404e24c816500f5404638b834c9c7f129c71f500f8b72158272bc4a71cad403624985f1085d402e018823f0b9e402602f90079c221062802c7d50f92017a801c62b200318a43654fff88fe19527fec11300b93fee32b84771ff31c8c7fbc5190a813fd637182ee9fe709547784ff18146044c37c4fef83b2179a0fec1f903fa176c1754fed8e8e195a7f5c2e304f217b433c4fe98fa220fa7f3c62b0c523dc27f2ceed0d9618ac23b4fe3853208e27f0c7c91fbf04b402e4fdd8b9210627edc40908f611da7b0c4931ec13f666f586789faf138c25e4fd58a620d2c0824fd384aa1952771c47b1dc53ece24c8fb29fa3008c0fe4fcf8c4e3c4a771c5dd1dc53d6e3e98f5b1b4d3f361718e0d1b4d3f2e29285271da53f2613c8fc78c5a09541194fc581c207227ddc47f0bb617547dd4fc382da023a7e0c52f0d953efe14c8dda9f7b11fc3288ee58e9a1cec7768ee50d953eee77685610aba1cec7014fb982263cca7dbc62704ce19527dac12d098621f27d9c16500ed3ec612d86549f5f00f42ee8f0e903309840374625903218927d6c4511f453dd612d8f749f571f240314fa98e821b2a7d3c47f1f4b1d1c3284fa38b9e10627d0c4c3082d3e7e3ea87c900c13e7604b8f9b84da370a7ccc5bb0f713e5e39186509f2b1f1c0314f93807a17742154f918f721edc388877a9f1f022c0d0808e9f1b0ef438e877a9d47124c7514f7d9efa10627c5c5bf0bf93e263cd87569f0f118c23786549f0b022402483109f071c8c2a04f818c4e19527bfc7ed08c13df62e486549ef70a0c6ed4f798a3e20fc3f780ea9eef08ec7bac03d0bba18b40e98f57040207f47b9c32705d53dc626484cf0d953dbe28e80ee9edb146c29d4f6b9da61abc35f87171ed3179c32c4f67905a3d963e8805c9ec3173c2288f609ec713a406b4f61883217c4411882f05c53d7e38b83df07ee3b4c09b87569ebb177432a4f5b84f2376a7acc3b91da536ce07c852f0a6236cc11b4f5788f6176432c86dd08553d5636e87569e7f3cfc7a74f53807209940354f518ed216127a7c0a3022e03aa7a6c71f06993d2e1888f49819a03440144f478fda1f6403b4f458faa01da7a1c6e109a53d0604b82531e7a0064035463f898600d43f58da3104e214c78f863f0a813cfe7578f1e9e7b094c7784dab894636aa79dc6e10bc53ce601981e50176172479bc4bf08553cd627284429d2b028c28e80570f7e09e403c87d50fd21ef476b81cb1d291efe119823503960cec3df87eb01dd3cce05180ea9e63025c7964f2f84a601aa6e8c47d1ba13cb61298dc29e5716c42c34f298cfe1624219c5ed09aa10ca793c51d01d93c961fb82ca9e4717d42e345df803208ca2ebc5d70bbe1b2a790c52d0e893c7e261841c9e3b1b542df85e29e371da43da4f15825a0182783c2f311213b5e28e8ebb814603ba751c5f105c50cf635588130679394e24f84449c3f025414784a70119384e23782329c0b12840268e3e9b931284026808e9b1f09ec6d34d8b82ca1be4445c00700ed2226250804d0111221624e8884910f129c74c48858a423812441c6b71dad21f602a8e1290f7016472947c180621f0243cc6f71b1d21ae0168e1690d3101475d4863849e3c6a3b2c4051e0d1d1625187448df3016470f46eb893a372220bc405082d106e202841a883b101420e4415880a105220cc4050831136637784d889b71bbc26d44af8dde12ba374c6e90df1137637784dc886b1bac3b24433880e10d2078c05901e103a602c80e881df016407740ed80b203b2217c407085d0b8e203843281d70164075407b80ae01ea167c2cf05c501f602b807c80ef015c03b4431880e10c241dc3a31b15017602a805c80c30154030406380aa018a410c4a71d45204e41088129033220c41d42f391060bca3f7c8190fdd1f6e40c87da901b221c40647bd910e1ef23fcc8870ff120e6445883890bb222c444481790c6205a3dfc87d0f7d20ce43e88328f8722143e147bb910a1eea41ec88510b91aae43d86aa907721e4355462590d6189241cc8690c49118641e8460906f20ec230480d907211823e1c83708c10bce40682f280271f0c00947bd8f7a004a3dfc7bf00251eee3dd80129b4f125402b8da69c131bd47044ddd8de637726e0c6f51b81112e205844a8887102c2214d8d881636323bdc6f30ef51dd63798774897b103425e44278812109a3bcc6f30ef102ae16e80aa85d70b5c17545ff8dea17fa6c8c6f51b21180e37a86028bf71bd42fd45fd8dea17f2300c6f50c0111262058448888b102c22245c7881e171a212c409084910ae204842a8853102421444ef8dee13ba777c4091e2939662538eee8d7b1af472c4ddb84b6376a6cac4091b293c6e04a828302da02342378dd89e330254439c04d094236a2430c87310c1385e02a81130146385c0314f17849e376278ac03d08f213442ef842a9cf716dc73d4f13893e11da776c5251dd939ee23c8e7a9e23127470247e190fa)) (q (ReplayFast.packedGroup 6 0x2b545788b1f02ca04544dd4c898dea300c13c8cb9137b149c29089bd19521a8466049bd814626f48a58115191a31d43508c88a29734648a4c6a1176126f669c86a11af126ee4de89b906b226ea6b7c115191932e62938d6f1972451e34a869718e135be34a8697194932e62908caf0d2a2ec2657c0a3022a323434a86971a5932368098c839b421be2601ce651d220b6c7764b0d8ce21eba584c1c30a4e14941f790f307ee070423a846d0e8e15243a187a90f3e19d433d82791806144256ccda716123fc456c4a7b95aa369c58640dd88e2008c00f801901ae037250fc6170c36184450f4a119422184c30c8a7a942328543078a1098f31a845ff4c43802e005406b4c038dea17b429185270a4211d423884d5228e0c0c06a80cf1dda07642fa8237005221e411d802b00ca113413b803d18f2300c61386971885300e6018da7092a1f5c419842e98072fdc34b8c0298f345243e9882f18f221a4641842f1b4e12446464c839ade32e48098c8298f3368c8a58caf1a8e3fc463c514b8fa6369c5a451498f8e017a8a3c4ef087a145a8a2c6f70a4e1484069818f1e9a0bfc1df8e911dd93986292852708ce11c423682991e163a647a68e511cca00647304e99838643cc74c51438c3e12343e1514182a6161a89fc04d0dd544f644580eaa277046c28e80eaa27304b47ef91379b7a14ea89ad10d089e44ce42188251f4144c628d848b101944be2788444a25b1f2c3e488271086105c25584bf0b22157a2b2c04705c5157e2af84670ac9442e3e487d322160172895c031219144a66dd8542a24f1d842ba5125828a09a40385123802e01b2890c333044510c60238430a23f14b40b88586a23b3b5c05d83590a81446e39785409e9f14747a7511984c2445e3168236a22b21642a051138fde216a888c417221f216429d510d889e42da885c00100ed442623484670686441e0829105804608da7efc02d1fbd440e08d910180620172117c015003a149c09d8477020a08bc039465b86860412329c65308d2196a106c2110bf903760148e45041a0c42060c0c1032a0372389c7130e2a11da87fc3af086943f600a801f040143ee14e8177011943e622784aaa1ef102423c8476a1eb12040a0855c9e2f18cc78b50f387623b4a878c1b507120ff2877c04d0942022a383c70708690f4e36f87171da60bdc1dc8ddb05d10e9e1d383d2a1db0e4c71850eb8c4e195a874c7110eed439e00a84469d07146c74150e1812e01c286cc5211fc3128c23b47458e8a2e6a54dceed0e76156a3a2cbaf08b211345d890d921ce2ecc24484090e8a2cb401d858d1b86025c0498b75168e42dc023884102961f4c417903f1d462ed48178bb88e8b2a6c54f8695176e43845c4802f0e8a3f8442147458c5a122454d8a9f081242dc2558b750d161a742c986570caa2ee45dd8bb5050a1cd481790930e8a0d3411a50d997624364873c25521cb1a545db50d997621a545db862d0d3a436432b50e3805e092402f50e1807a42c2785c2830c66129c72b8e1f08ee007c0b68f4d1cc9218e4318f0aa1bf093c0e984750a4e14946ec823705023b4a86ec26500e542a609390a9216d436e1e1877aa1b31d1c5dd50b38b6a42ca86bc61d0e46195a402c0391009435604a8179038d434e23a8654a1a304dc867c5270ab9372e0248dcaa19b16ac7a850cb898e133480150c9824e0172863c1412045431607080df06213d462518f50a003196c32a87132001430e2528179011143060b881c4a17f0fdc0e450bd87ee0b3285dc7db10913d160518f44a173055403b50b78b4212aa85ac4bd20e142ce3a3855aa1631774133842b1fce1952857c7cf0f8e1ff441782e30c1618140f050ad90662112855c627051e129c72c8fd90ca942a6711805ca14f12942c34d9f9b3e017a852c51d10193de60518f78a14705e470f50a1805a017a84fc49902ba01ea74fc40b1d3d42763e9908ea13714b40c650998c4e19ea7f1c6331fc520662418818a12f024c129828300de022c234801f046542562df86caa0d314ac83450938a5614a48385091806e174420e508f808e125403b508d89d21112845c57309aa111274fc49f1d3d422613d807a9b5b126c6d65087890204ec036508589863e84841c8591ed9420613d8da70fae20cc751507f8e52168c2a1507d8b86112a83dc4e50bfa112a83cc5610aba1b7438986ca8cd7148427285a9089619ac2c250778146414238ec71d077a1dd27d0c0351f4141d6136806e8bd717ac1e850738a6214bc838c5d30bb21b2a837cdbb08c141b67b6903f20d71f6c42d50698c6e11da833c13b20c541962658457084d418e12980729e8b0164203804702aa1ef47a250618b52156a82fc5c91b3941763e88062a0b71f2471b4e8b8a4211fc2d4855d0ac21334263873b20063a2a82cc6db0bc5415e2908db6a0ab125c3e1429b85360a7418850538b52157276ec2911db93db62cb8f6c902707a401446ab90261aaa828c1570a3e03aa827c5b50ab53ed62028fb4a09b13a4188504b8092012c188503388f640ca0bec18102f9412680184769d4f14740aa80eb1d4e066a7a3c51d02aa3d1c0754fcf88163f3a823c15300ed411608f9030a0870144188503f893240fa22ec15508ba01da820c0a3016d40fe0ae8076a07b138425e503b88a240c281cc047092a0554086903780ee) (ReplayFast.packedGroup 6 0x152c08485230a42146410f907121d6172437186d50bb608ec12a87b90362068c5648ad515822fdc6168c0702e62bba560c02d17ea385c560816515ae31b2560cac11a3d2fd65608ca295ab30a467f8c711a5a329401981651c2d2b260a081430212149c2908ad515921a845d8802d00c61f3c3e387fd1b462b946868ff119392b5e0fa844d0a2d2b5656b8ad517f52b5e3508bb11842311c56b8c0e95df05944a24ad782ca0b844a249b58b96115420c417398460b8460f40cd88da11d42938065028601fc2a58173045a0a142688e2f019a08dc12d823b13692b5601a8bf917fe2fd422a82e1042e10646d881e4936b15342a5814302820424290852709a209e44da8d6f18f214842938d6f0d42311c56a8c0e936b087c13c85270a4231bc65789b51a5a2b5465249b5995e148c29285270a42146473089b520e22bbc80c8ad69cc317245604caf8b92148c29285270a422b346389071158226d2637c21f18de318e2e48ac98d422ec45648c6298df087c2e4852718de1a845d88c9d159300bc17080630f9e1ff45644c6f805a087c13c88790b92148403187cf0ffa1a845d88d0d15cb0b84564c21703c92b0622a81f490f3404c64687d500063eaa268c6f70de21442066c173045a0a140328141028611b4293807f013603320fac031200d033623684750a4e14940328143028201fc0b98e2f046e08b4142827709a207d406681c70526152c291852110f2175c23390651c8921e6238846d0bc21b1c2df8e47229621e4027844b155f033c014487988b221e428a44d182e608b414280650282050c23a8e2f046e09dc11d854d09a209e4236852700fe042473081ff005600f4557901b0bea149c2908ac122a235ba560c5270a42146403187c70fa62b046d3914d091e01ec5b18165179d2b06293852122a231d44da903b18dd2abe13c81410286042477685210a4e2afc03187c70fa62b04546caaf1592404c5464ac995a611545674ac18a4e14844de8caf0d2e2b9255fcac115922b5455f4e61850a0a4c23a8e611dda0bd41124e61850a0a4c80d8e33161938be16d81d91dd913466fa82eb06561ee2116d155180505ce293852500ca050c2a68d9921e61ed203fc2991f1e007c7748e6480cb1494293846d00ca0a648aa807f1cc23a643a3821f1e9a38bc601407f80ca454c291852708e20fbc3a5825704ba07240e1855f00fe05cc8ad86e509a20e6c055803f045a00a28adc74b0abe097412b829922aa300c11691598a46149c23884cb015600fc01451578fda1f34031515588ea11b437a86f30cfd454e14c85230a4e11d42368233046a007c16d81d90116365c0d28f4d0e960e842af86e51dda378437887b284531b9417640cd8a4e14842388b09031e0c3c06880cd180608a4014514587de1d2c176839a9c5f1d0c370855e94fb0efc1dd8e6481bb133477640658a42149c06e847508e229f42af874b0e863d348a28b09031e0c0c18780d1019a3bb460181d9050a00a411b85110f520724032809a96130c241df8c0294fb03742938521099a29f40c78309077e0eec6014a7d81ba133453e84cb0392152429085271c5e11c4181830f01a2033477681d900522c248a9809b049e3bc28a9ce2f161200fa8a7c48f00f52c2623a84671cee0194176823707423d3253ec4cd0a92037429285270a4211d423883ef07c60fdc8799145031e0c0c18780d1019a3bb40ec8237005229f401d803d0846087c13b4a7d88da148429383e3031e0c3c1818eed16120c2c0d28a7c9b1b011c24a807c94fb0fdc1fa822514f92c262fa8d8c94fb116428a914b0b7e287c539ca21177e29462288bca944311542298bbc943f255c309898c942329cc3098a0e81bb2c242af84cd01b9282e6a7816518f5282650f8a10936b328c051914e9363085c5ca421f88ea119c32840dd9612070c293852507de43cc1fb83f508ce0374875825b1972300c149855f0996087a4d7c6190c1629f210fc2e908ce11d4328821f0bce16fc8a589af0c32182c4f68a51015a26d24d7c9b10c0e27244d780ad141126c64e58a0b015a26c2304c6090c2e186c5104d6f980e2fdc0518d6e9c3700c470d8416a29b32d461e8d67203231fa65cc47508da322637a86f30ce926ee23a846700e6006411b41c18232018206ec1c31912452c58485270a4a0fbc87983e307ea070423a846d0f5e19e43798279052632e406e823713763b3c8a64caf8b961a5c65751518d2e26f28a6c1c307ee453268cc405025621f2657ccaf1952028c56f4caf995e34640518d6f229e1f0620287c0a29f044c8a74d6f985a35bc611514d8136070268ccca310d2301a657cbf710d231b256fcca91a7234646b78c7493771ebc37981c30a4e14941f790f307ee0704290846d04ee01948a68d8d1c8e26ec34a8bb115a632bc56d49bb93762b7a8a6c4751c8a3bb48a685c69c8b11c418180531c8945368a6855e9c3338646d3514f9a3e3234636514d8996100a65cd14b0f5e1bcc293852507de43cc1fb85230a4211d42388cb909de0c0c06a80cf1dda076411b85c7005207d48a64cb988ea11b433c829322961ebc37985270a4a0fbc87983f70a4213a47238cb9163e26ea8a6c06504ed452e23a846d0f4619d2644c1c307de0fdc293852521e6322265ccadb15be1a6c56b4b1f8d2e2bc634a8aea95ab028c64649bb85ae))) (q (q (ReplayFast.packedGroup 6 0x94c4964507837e141c0e2501388e600a22efc2530bbd401e205913e82b3010c0ac80769fd71b647184fab81b2070a760c0151d813e3e00f85e5088d3aae2fd86010d7e3a4475583050a5a3b4a7b5c5bf0bf53d96118802302093c4e06c8591038d3bce3ea8ee98f923f7a756c13f04d201aa74dc0a502d6040274cc13f00d539be0948e9a9cc3128c7374e51823603aa722cdbd00c13896138862d1805385e2ed85d50d95384e23390d29b9f129c02685f5088d362e6e381b3204d35be1a18234886312542184cff84b63b32657c0470fa620bc7f580788bbf024c14185df00de005400c8e130115177e141846308d2177c84b4c7984a6370c241862d00de0064638c233046e0a047b54c6f890609d40384c638a3a04440754c2d8252165c611c51b040530860188416980f146c41e87d30b2e40fc0ae8041211510c641787d3008e10c403b84d52281300e0e98bfb868608da5fbc24300bd14e620b88590a71012604481c70092012c7234bf59b82109258fc53f1eca216a586c52d09d602a425e4b09812205e44444aef8816115c3754adf9c2a017256cc7490ca52b5e89b806095ab11fc85944af818612ba567c04f20852b3623e8426959304ec8674a5d8666297453dc30b0449297619980e2946321e43e34a2f8a4212742c24a25823221e250ac03b0855284e3078a5c937b211c25549af8d3a2ec249bce2500b91ece31986fb88163c4a373c10d22011b1e02684a108891ae622b84248d5b173c0fa45f782aa03a22a5c4950861107e4928931016224da1cdc48f09550c0e05186f8852f0964037422d825608a61228062843b11e4212417387861de2077c481028a01ca070c9af142a181c50940cd84ce43aa064c0a3005a455c077407f82860e72032c065146628b41a88a3080cb01945178359144d01961aa8363144900fe01f874b0e8608a403f830302e6019423a846d01921e7c65c86751dda17dc2df85f51b9a116450440c980ca00fc3a58743019a08a4070854d0a9201fc18181730a46148423681c501360a648aa86fb011e3bb42fa80c90439033629385211e9a2c241168299019908a6293847508da0a144de822c81c300fc3a1874b0a9201fc18181730a461494293852108ea11b40708ed31b320c1c18482970cfe3bb42fa821d89de116428640e1807e1d0c181817300ca08b414980e10dea19c456487b681c300fc3a1854d08ce39dc3a3807f060611d465c8eed0806406a066c0c7031d00fe03f830302e60194292852708ce1ab420f854b01c200fc73b8229019a1ecc4dd8261073606dc03680191cca0a4c10e86c701be140472386b90bd22822363c4cd083d0e6e0b987b8819b0fbc363403f82e600fc1f787b8807f038420f817300fe0c0c03285250a4e119c3d98a7b21d6096c0668cb90dc2300c717839b007e1b9a564c0df1c8d29ee0b985270a4a1ecc3568e51052601943dc841f00fe0c0c06f85011b9a391c35c8dcf1411038607080648d8f09741d0407f8996107c10f830300ca119c3a3854d0e8601fc73b803b0856178c35c81d90b7e1b9c36386fb8a4e11d42368c031b3219fa373c471018b032406280288d8f03841cd407f86061d0c3a3821f0a461494293847508ce11b403f842b0d8e32e42eb407f8e861d1c292852708ea11b400c803d00fe1bd437389bd18051b9e142829704ee3b4c11b46c78bc607642df807f8cea19e46cc807e883f05cc032855f035a1ee2181c6c70d6a0b64116828505b611d411b817308ce11b4181845709964194779821f002a00ec13b84470e8e2c32181c6c70d6a0b641168299050a0b6c23a823706020c0c0b985230a4213bc0298e45007a00ec53d827722b2033420f850c8d8f1ad416c82db08ea08dc36386e70df52b0620c8e2b09552afe018805e951b123c03c4a7b8d6a0bd416c814322891bee16c86b5045a0a140668a950d2e2ac20b9c6f10df6019419b852708ea11b406f850302e63bb410f839b1d2226f66cc867a87370a4c14b8310843f050c3a5855e82e70b5c16c817302860fbc3a5839a82e71bec36386f11c5e11d416c823700ca142c27c850302e61b9c116829906020a146e68279043e157c3a38b1f1379087e11d82d70a4e148423681090a9a050455f821f04ee3ab403080150f8e11143e98da314f62a3456c9031159d1b9e2f0825b0bcd05ce717847505b208dc11d822d05320a1413c86c708ce149c290846d1de6109421385e3002a00ac01d874704be11142af8109157e018c3e387d31b462b646318acc819b1d1c10f407f846e0a1413b40658dce1a5c293846d00ca050c03f8173019a09e437382a11379033637382a102e60334293852500ca050c0a0854d1ca21bec3d946e7819a1bec37348799b461f4c24c8d8a8dcf2b040b980cd08da11d4293852500ca050c0a0807f0a9a152c08485210dce1ab43d98e5104f21ee46b783f505ce074c11b823b168a2e9443c8b5c958305cc066846d0a4e14940328143028201fc2a681090a421b5435687b31ca209e46b78ac1176231c46968ca51a5e092c43c4ac18a42149c236852500ca050c0a0807f0a9a033436a86ad02e61ecc72882791ade0424016805d0f8e1f4c560848f00f2001c34a8ade95831b54356914718e91ece6cc90f30f651ab61fb87b882e7033435a86ad08da119c293852500ca050c0a0807f0a9a) (ReplayFast.packedGroup 6 0x4186290872320c118fe31f90d8a4b3008c10052578d2a2ce2859c4a70de61bd414c90b2a4ab14748a14f7980b23de2611c51b1845494e2d08d32a4a31a8466d524f806e3e8a926c0c70621492e12b8e6aa49300d420c5247804607e2922c0352385490e14e8dc8a437128490d524188aa1144582523f8ed22082913c455244d3cce0858f32a47b147491e50298902051412e9028a47b044429d51478902451a91dc3cf0b3a067291cc5a9090214840a2855ca46f120491ac13b0a4e158a919c61f1cf9442643786449eff055c28f85729cfb016428f8f7f20ed26ee12e8343027244244dd8e7d00e548c609184c31ed9480602c9200a45f0d0c1ce522d88aa2942915c697174148a61da83f8a44f114461e51c589024712912c0dd0aba1d4477640dd8ac203742af5223879a067264dc113023e04b464d481383ee204a7e8c0171fa136f66de80629d87060c7618d96a443102c22c889aa43f0fac1d0521d88ce11d432b521b8dea1bdc026844a99bf04b40958cdea21f130c8878fa0882f018c7088416a433147428d8b68a42f3e847578f4ea42b164c2cf8bec81a3025414791df21f6189c253867b01a20b2436183f70eed46668cc8fa0a4272e142cf8b7ca4232e0c3478b849fa718b47e94cf98b26167c67c520f8dea112a906c26b22b13f9623f8fe4a417049c7b6520988fe194423a855aa393118c8e45207894a0a3c3138e8ca387470c8b9520596ca41dc5ec52038916480628f87c2a3ff086c8ec51fd8a3a146c65f40ed8a3e055c07651fb8c5a0a0c11a51f98a7e150c22d8413095547de31682831add47d616e82d9020947ce2cd85a51b0947c63518bbaa3df12940c18089056a023a8f6c93105d224f28f5c1d31eb147a63718e309f8314c47e04f59846e3d6411951e784020f4c32c51058c5a44128f2c02301fd478e23384750cb1478622686eaa3bf12940bc808ca3bb006c01381f8a3b7129404751d985ca07ea7c2c46308de1962784c6af0d7e179a71ace351f09034614784a70c4e3c2472a867b058e0b2404680d107860cb46cd51d7908a46328eac6f701a60c428e9c39901e60e828e8c74921d1473e1968222a39b18b411b8cff1fdd472e23f8753028638b2074c11301d1468636d85e6a33f1064715ce2b231944362e487230ca52b960198ae49e8b12547a2445d821611727a3c1111e8d36ce23a8db29e7f00d479f4ea782223a9a64ac7731929394608d8e5098f3371c63c422f890208ba83dc4892219406628f90188193044c0644f61806e3d827afc3eb1ebd19ae24e907a8c7f1274335460988be18fa0e0c24b0381038630480e0807f16e401f4863812a218a878c32521e13eb601b8fac9e3f00d478f514b84be468218cc483233d0b3e18c82ce9c3b024470e4ead812e3ab22b2c4950ac9300e12b8c02843f16e410f5125890244921e9c38107a543ee25390faa07b14a481e4f2182e23c8276bc1171dad406e240914a99ff18b467f4acd80762b3250ac47d142918d631a901aa1db1b7c87651c988de195a8e3c4510831471629386fa9d47114475151c39c5610628e0c49d0816415a8dfc3b3053d46f63a991a4a37711fc3a9825f0cad46e628d8572a36f19a42ba51058686441407f51b58cce15d2705ce0b0ae946ce2ca9126a3630a1416446eb88161baa7b7c2851add0b4616a82d11edd37fe6ff86748027004c05d416f82de0f7c0e251af805a01728d6c2791add408601890211fbd456623f915890fb101443e40138fc6004a2c6c03b0b1946ae2929070a35344cc85b51a78a4241828d2c527027a158a842c1232109468e1288341050208c28d0c62d068208d28cfc27500dd467628d9138a337216c3e88fde80fb09e403e5081808e42028ccce111e29465e82d8842a32b127423b5193889e36e28c8c10108da02228c7c54508ed463624585930955462e08f81f4a2e7122c8b951898a3614fa744c40d1d11461e1218868a0ef042c83b51858c2610628c1c2730cb141060859040a30301345774491880e146c24887c2a2ff15f43bb517d8b9210928bdc527026e39ea8bcc2611b8545de28d8540937b14ec2458dbb137945d63168232980f12646034f9388f63e4a832c47920c92b262408ac89e9b03f47a651738b3612aa8b8c03b09962b328b7c4e50a1d45b624790b6a0ab146c82a516b88a63a8a441c8831da519f624e84a30bf519de33e846f0ced308e2c9914310a6308a8b4c0971b8d459e096812b176545962f3847b0bc53c5e2738586884310842f0847f09a532563bc8de9076e0e72602c2851e2d1b3e6028c94859f1b3c1675163822632f2447c88d08690e9e44783a68ff71fec0f14e518a3a394470a806085db0c9c37181f105d945862e481f4a2bb457407542f380860114179515f86560baa174c32b0db20ba2657c495195d457622d8076a2b71d2432b51598ea6195a41bc827106d38760b681331c3a01b400e84630111455e36a8702a2ab1f6c432515382ca1be46d08d8ca2a316c40e3514d824e01828a5c14521a5451e09d8072a03b00bc80e465b8a4e196a8a2c7510d9544fe27485f90621434e01c90d2a1e71b2c74e840f21b1434e1378072a19f12840268889088a054c26a857286530ca417350b38c6619fa79ac49d1e69425e2728a2ea1170d241185043808e3a8a81dc33b1d9d3ae675c853ea063)) (q (ReplayFast.packedGroup 6 0x20cc80684d523f64c1c3168345004600640ec92dd20e23d5c77684bca6472f6c990c65d1762091417085f1260e095431680190bca28ac7ab82eea61311ec22684cb2612109a96dcb8b23b71a2c2ef91daa0eb120c83a51db977e1a0496d8b7b17b62ccc5eb8127264209ac14191fb260e47dc19d801f16ca476c3f687cd2255476e0768f2717b2054c8ed532196662dec5eb812726454b6e5df868116f62f6c599932125b62ec2990c12526414c8e5d89321a62a1f2c4138faca63f09ac8fb4ed58a3a044476a43758e560dd298ec34302a13d96293813d1ec94c6e36f82ee8587093c1614f07a0064b721e3c3c71e0d4b4601692d0a63311348675313a62641da8fdc25523f54c5e08c9314a407147c0ab810d00aa125c56f805d001e1f1c41e92030cbe15d298ac02f04514c4e7bf88658fde21927f6c46f08c63fb2988c03302420b8405a530f85c2078a3fdc12b05c21fec031530d88aa11446b44c598d2a3162985c68b0d023122984c019260f0a0c7e351a1881e1194239865723421952982c68b0d123132981c7e910be15d2980c5a10b263072964c1131959474e1d091d302914a3e018882525f541ee964907a81d3028c0745191a3221f2a8a2c753251d1cfe39f9144a3e716848f952fd84a208ca6f2c6b71bc94a6e095811316bd3aa6754904525364bf297fc68b17dd0dd61e68374a137426c08252fd8062017c3e58827249e2e527b0c0471ec14bd626384bc9d533aa494dd04525fa2f6a941c69d17e1485e34e8bbaa117086c10c83109d5341147548b9525061ab2754d045242e411475481f50b9e2e52754c3eb208a08ec084929b25ea2acc7544c638502422a445c1551116318a97ed0450d1630145f75217972a09145db4f139f4220a46dd87e30986485c051927b02a63c4c05b52fb88324be62e4865293ab0b844ea50f9891243e297bc33b1dae2d92971c47f0ca6487497185608af315e42254f6586863d9297acfb517c53aa603f811316d501fe2938143068601fc082873f0ea2008c0548ea9046d4bce08d88789e0b3c147ac52f1a42a2f842cc8be6a5df095432b52ed8e5a3a0a975d18d16a145be2d8916ea5d3169471452e784d62b62647c48d191d4b960eb8238a5c704248b052e182aa318a96fc28122954b763a9847f0cb14b6e316920ca5b3085416251278936147c0b29126a5af3f543bb8e74a5ab057484752d3876e19ea966c28925994b4608f8062a59f12940c180889b7f18cc6df52cd851a0c42965d16d2593388c895465b827a196a332cda70cca1592963c125024e2eca962c72306ed4b0e1428e64a08b1d2c34a904516f54b063458b82a57f16bc7a852bd8ed239d61428e74a5773bc400f8d96a5730a0c6e452b78e560f341bb51ff8a5a16bc78840c7818e038a8efc45117a9435616c82db0471430e13191fe809702548ef828b0b6205e493b90c3009612948628e3507e24352161c09510c60fac14182c29c233c547088f1ea56b05c478852b389321f0a434c26305891d2e434874b0d262f7a958c5f50c694abe142825105894a8e1288ef090d311549518868a55b1a0434a8bdca553086413f82c290d31d2c9548868a55704ac5d852a98d2a09243498d10a54f16dc943529b85ae0b641cb50098a362ed26cfc24f046d294609580629473172480447658de21bcc3db474b8d2a4a8c3b2844d0b76294420586390822100c2e583f700b62a9c5c78aab04921a045ee849f20ba1d2c24287131b3e187430b82850cf219ec2fc876b0f36431451c851704a20f5a3a5c44d15562a9c2dd83f7093e41743a5861d050a4a6c33c867b0bf21dac3cd92a5a18a145a3a5c24900621d2a89fc171026a0d0c7494d9f8b76367c5558aa70b961914340872320ba2f726cfc0311b3d417624f87b90f6a1c043b58871959e111489f84468e971c8c3a58645176221c4095905ca53f4a7c0e452a38d2a30143408bdca5432b3c375529f818e071294ec36312cd4a6e24f84cd098e3a7433d86790ece17d43655299905a1f4455f52978d162d5294ac131168d4a4e7e08106a523010437551b1847646c275ac40b0df619ec86c85251d69380e2668e029dab1ca476a44178062156c2b084bf0212105a947c527027a1582900c4c317c91d963b28b8e9f2b044c9008f94a313165c8c4528d841238ca761c52d1d85471e01885cb238d4a2e2dd87b4a237130c28d911a988705f46e44adf821a2b7c621505184221802621c10d20a1139e2738c42a5131a545d352878286157a942c11316d6040e0b68102a507047c5c05191904e493a79fc51d1e7d3a6601c8e989c3b464470e5201892e480281dd03b1dad4a062528179011d040e6018343026a11d40815113a4f6444c7a7527f9f42216493d527d89aa054c8dc5191802a005c048816d0266464293dc51d0986045c29d4e818b763a0293cc48d17d53a661378e989107366444152778dee1bcc2c45133a2664632721c4a51c8549d637885148e8749cc3a1522b879633d281dc61d207543ce30f84930f851d0e9158bda8e6f1cdc3a190f2a4e71a5493752719f42130c0919129a25220a2937c6a1174d49b62ad84f10f5d49ae2fc844aa4d311a4743526783aa171a932c4d51efd18fe205863ea4c713847a852618e86156a92ac05924a9497e2c98b7ea4bb013492dc4e50895392601c82591c91) (ReplayFast.packedGroup 6 0x1afc29950498812424c82453c1a126384a9dfc48f24da45b29dec62709463f6a9ddc63326d94ee608693b8a407166c0189202a77321e43e386e6a62b011c9db52b5825a24da8c8c5b10a5a4ad26fece9d26d92246218870d88ea32ba179c155091e028c085859b20ee21e473e92db191a1fb43f8870d075e19a43ec819b21fe40fc06d82f31121377e19381eb1bf928ce01a939f00b928b68c893148e67165c89c4369899a469a1b2c023020d0a7614e8d9686c30d841b2837106d629221b2c36114660dbc513436186ca0da41b08a2c8e631cc4352873294770b5c193831087b30eac6ef43d58f361dca178c3d905e20f521adc36d06b628ea520c35306ce0d7c52053b7a2e642ec81f53b5807609848128dc30282027a940c04d21de4a040504fc58b763f12807c47f201d4d1601e9344a34310248d052bb85324aea954c24f2551441612f910499f3168467c422f804208ba9d5c5ad275507562ea81d4a1a7120c86952f58a5e4bd26cfc1d31b3d3dbe3198f6e95c34ce45704b15952a2c5274ac1171d291efe02c87be9e53128c794507988ea41e238cc71908ed4ece2288ea8a76337c488053af82da025444453ad8a5a060c73053ab8a4243d29d4c56b17693f360238769094619ec33a82790bda3f329d3c49900ae1f4c3e1800b207d3f161fa8fc4a19f165c3e3883d219d43ce20390f2a74b095487553a387ee4a2a9d0c4551f694e7e3e387cb105e209c9cec5650c0a1062936c84324da21029cdc2610cb1171e20c88590a7d07560ea85f50b8d4e663a3921d201d26be4d78bbaa157395402690aa811b129c0464dcb9caa39646e545e38d8a178a9cbc2730ca94e562618542a72719d46ff8ee0879f0f3c5dd53918992109a9c7c4bf084931e6811813318f14e362268fb4a7170cec67f408d9c7e18cc14c801f004211dc0468f4d1cc94e260e98f04a113126c8445387808e38dc3e3882f1d453dbe1288f6e9e271ca43978bba9d9b00d4789425784ae3b329c2c13126294e0e6518d1f02ca31b2541c79715054e063c2878b0f0229929bfc3bf053d2a0e3c98a829ecf00c47b3841c9b4305947a78da1211d416e82d87d482e716743b0894902e62682905c3e7039119b63368211265941b6905812720da216c00087d121913ff612e858c9c2b00b47dc8e151ff93be60488ef8a01f1d1c8074ea18e8e3a829bec4e30a65446e097911aa6f728542c6864b0ac54de613090ea9e4b02541478f24a0a714842659052a6ef17d479d53758b7e3dc29b9c09508c14656296840b232949b63f487d311153bde3ea88310cc91cde0b88ef68b5716ac2908f510ed2138439b926ca6e32bbc00a9064a57b128c95e536f80de00647ac4f1b8b663c6a84ac5290a5611d4251876921d6195433a87412129434e13a8c098e9243aa2e2c13921a5083e10785c50bfd2a060aa908e94c7298c6048a5f0f162a02604c7890f32299a531c7970f2a1e1453146299862045c60445c78c52171a897c4ff225d4db6204847921b14dae04583bf01114da623f874721d54d9e08d805ca6cb04641208062a6c7025c89240cf8972033c05550dd807243724aac955054e254216dc3b707621c82118c2db05b2093c1185361809a12842234ab186020bd41129360952b2a545584e8d89463a32943c753250d4d8616d82d7007209cc0fc535f827e31ba9aec13723e94d6e313847f21b11ab609586aca6b30b6416e9358a68b0c0417a934526b6099c1124a95a6861a8454a535b85b60b5c2ee81fea6b304d407f535785c227ea8cec59323394d5616d82d91fc539b62538e6ca25b00c40fa805f021244b29a9c0f5029946a611d9116a223168401a91a90986116c888535184be445e16d82d9222d254e1708952a26b122489a534f80de11a4767534786020bfc16d82d9046208dc319829ea2330b6c16c91189da3027c76853398d424d1c99c534d88aa3aa2885c843221621029a5c44f1d514c3e019930ea6933744134814aa5870b6c16c92c2a68f4d0c54a509da13a1f1a9a2c2db05ae1774100534385b60b6412a9116a683041c07f852702a14cfe23f8fcea67b224442784dca6770a3c25386270cf14ce634a8ab0926f00b449b533784ea38e299ac0a31e8d47d629391f4a66711fc800874d0ca540268048bb2a66311545e1532f83064ae23f3c7e71e9d4cb62e185fca65711548224f65850609447b252f589c64bd2853c591214d4ca67bd8be2a16b17646d9834b216911862ef8460a5eb02a497a44618d1611847bd868117b54c9e0c1808e9e1f00f478750a78a5a060c8535325815240f2990c7230a85476e3428b80a16311ec8584461a642118420891daa41316d43a3847f2412432c328514588fe4512991c5c92411118623093218d162e3a984c4cb0b6a1d1c56a92092357148c8d553038e8e194a97bc28304a20d0c11852db82ae41dc28f9302a3ef18b47ed44618d16118273cc4a520ad27be1a18d6f046211bc73c49d18d0a2ce2249d1a7207a1cfa230d2db0926101c32e8aab154e2dec5998055023e1a045ed930917ae4c8413585f1050647ec983862d23ee4bdc1a28023003207642f28b6502921fb47ab8f710d96274428e903d08c23e3433489eea5ef09ac8fd91f725ed4c863408bdb26422cca984cbdb08f62dec5538aab2612132c991826b0ea646948d392050fd6)))) (q (q (q (ReplayFast.packedGroup 6 0x3d5229bc7910a6d337e0db832e84df09bc2c64c1b99be305c0978c1aa8531b542f04cdb824630aa618d42919b5305e60b811f024630c260bccdf182d45268a48b9a87130e246fa547f8f52504229bc5370e6151f6220847687af155c1eb547b8b7637b2a3cc1ad065d0e1e192838707f151de265855ea8eb2b3c22554738dae5042a38c5950b263312608c1131821412e825808ea8df02cc05788a6a8db008c732546b8d5e50429a7c325070e0fea914ce21245146d633a82110cf53d7623d8f5c94eb283c3058a74845b00bc116515588f6109a898c20f0bfe103c014465f8a36123c02b85a1236a44c4330865f00f645542ba4d0984822eda650cd0919424d3c68952758dee49d2a1ccc051f7e1d0a856c5930a36122c14784a7287215d40a9808f00820b8c856918ca8732184a1c48838c66399497e8882a8d3189c23f84a719123a247768a2e8317401c0c5524d84124932783c2711e0d519e2e492e6a8cb509c70b456189964a9a089c1132536489408f8b59021251943a98b65254e132c2b08b60a8cb2d94a31c69516d551864cf899d0f1e260a78dc3ef1e35158622a8560a44b044c0968b66a41738d4862920a898f037491284c70e7d517e31691baa8bb1bdc37a8442a35746ac8f1545b8e962eda2b0c75308fe16dc2b08475111932a634a8ca899671a54659545985f60bdc0c6545786660cd428a54558c8e192423b5453842e25529dec74904be43aa7b9d0932779392612c81d31ee63922a28d4490cad513e0508898a89b1cd43a08e88a8971e3447854498e7a1d3c744544783ae0a448ba544584c218b4253829922ea08d400f8027011e3d34a18542184c2120c31686590072409c67f81d31c920e14a10544381224d7a88ec0a30a3a130c7d088231052368c3f18dbb2239510609c82690b194cf63168c0323cd39a63898e6894730c1417b82248b8f195c32a87230b92171a51bc48100e52236018875322b2194411d8a389097099c16246a7946e29341af8a5a8d4b212c43f86e90d4a1a9c99e843490972234425843521af1aa426e50bb891e01dc85d916c901b215440690d70a7d50fe1368e38a87b146c959543b90463e824dec5930a3626f2a1cc84723191c3625188230e1a10c28bec4bf22f950de2ba82790ebe19ea7f6c2551fda36daa1ac299250150ce7828656a86318b424184768e171e8c3ba433f8e160cfa218c44f1046209c21888450b2243e2a17cdc126c150b6119823503b20d147b8542b9dae3abc78f54298d4233c2a13c637068a095aa12c6a116f5508e25b8e16a843080419386df05d53dce7b98200a3cf18b423d8cff03a6177401e91e6a83f4dac0c4541d80a217e4223541b84c245d27d3c5c91f4d5066313920c8b8719dc33d85c30bfd505e3978b1ea82b1cf436552b380ae4acaa09c92b055e24ca8c7c3b10f560df41fe45518aa2463aa08c3311c0d3d2e1df8f4aa49b0efc926515f8a561612557c6d922bd035606a8aaea81f024c4024c6f828a31baa06c65104ce179a753c0a31d4d502e30f849b107d2c6699c8b18a813146c2c98b1e962b2c5457554078ed239362d78e4ca68704340aa8928962b4b0c99c8b1926861a0458a540589fe13ec3dc5403a6722a9aa00c76125b52bc6083814884630a0c1184a69a7022a0c5344aeb95e22baa9ffc0971b852c0654a8b00a7fb024c6e153fb8b2e46e2575ca9515d54d1e9aa9346a7f304fc6e850498bb241229fbc59f0b463382964c99d133e1dfc4d049e7974604b459549cba592272c30d89e6a593186430b89c299b333649648cd6a7eb103420484650ac2134a9f9c7211d114fc61d982bb080145968b285e6a7df0edc3bb4ea3876e1e8c2004df3808e3a8a64dcc9b1be630440858c1a986f1c6c6d74c0b9816045c61b4c978246325a6f9c1231be54fb624e84589a6b1a5469a53eb82ca444a9a7c45124fd10ae08b811318a50eae23d842a867f0eac19f48b9917200a24e3c9c70c1e272a4f4c61313d14b262cb859319a92fe62418650933700e49a7494d825e2fe24a3cb67166a04645d9456f88c6119c2c5456d8ade15b44a68569128d15b62b5856d133549ae1da8188a02709fc0eb9013047137ee028849f24d518a66fd8629025a4b22314cdfb0c51326664c8bb08adf26844cb856f12914fa637886f30f5d4f9e20485e093db27b430c8607139127b64e5860b13d903fe1da80ff03094f8e2e4860f27c5426e8228bb69bf704ac08a8dfa81ff426c07f53e5804e08e29f1c8cb0c2624529f0c9910c1e26329bfc20901064dfa9efc0e11bd628229eec51f1c294f6e28d85931d9945968b28426a36b057428d848f0b421f5442f91b500f545ae023916a8c633ba44214213888611142df82130d963e2c29886310df53c3601d84811e190bce247840525b61d8417953d982ca38528a0c0570fa61f0c03b8519228136966d2903ea00b401481f53d78c5a096c67f81d30caa195c2ed85d51e0a1c5c74486cb0a5e11da9eac0191e794f4e0ae9088a7a3123c41188270fa620bc42293cfa11e152c2b584aaa79b37a433b53cb850a3b2a9e4c61912554d3e12c934e9d9b130c89c4db584120a7a517c4a71b69079608b8ecc831716a429084e50dd63c44517804f809e062a0efc62d046900160f2800503bd4f1e38f8f58a78b2e4410b8ba290171abc40553c38d8a) (ReplayFast.packedGroup 6 0x1c8c2e48bd916661a9c2868bd68d4f35343538d4e940746d46f586749403034c2e485dd005600e45008a0514051d763ae8d60940b1644391896308aa10644148dbb025a4e52501ca0101a6164401c802b0bba1c8c59b8b2f0a36130c22a85389403034c2c880cb005617742e48be11782122c22a8ac08d4f146c0968b1e8a1b04b4261851b0b8d0846261851b0b2614e2069c0d30bba18e454a86a70a1a28842818211007200ac39185c912c610644138845231a408459b49ff8b26122c95a49b38dea2842286c6470c921bec65c850c8a070f5432384410a05258e5978bc30ebb04b4a0446a781a6084401c85dd0b921a2c59d9021178d084606980cb042215a63458be4842318e40698a9501960f5401585d50bba191c2e485690dea14342ff82111bb515a633a84a3093e129c5108bc108322d3c5e693d117c11436323864928461bec38a8e1681a7034c0658bd68a07128c33a40d381960f540f98039003600542ee86470c921b6c06984d3096a12cc23b850d0a062efc2e4856909461a9a2b4c569094a2f622b4c5c90ad21bac353d021188d15a62e48f6b095216240a98f3f0a9e3ed460781710131140e28686470c921b6c2ee80d307aa07dc0f980390056192c2e4851b097e1c8c28185950ad21d245d8812f0b8e30d4333d19b0a81171e88a8f1e8ad335546268f1f025a4452281ca0f149a29e430c8a770a0651fc4d98a5b0d4e02b43c58bb10b8e1d246aa450d8c921b6c2ee80cb01a6134c36486c109660f540f98039002a1754325850d088229cca1186c7041a2f642b4861b0c2e280450d8a1d0cce28122b4c61b0c2e15a4511947f0eb6026c4b145698ad228644ff8a030ccf51fc33382a30eb634c2286c44914e5034e1ea81f703e600e400a85dd0c961c8c2e4875d09863c7c4148dbb1496445c5068a6b14e2034c305878914da29646f787490f5214345d84a598de200e42e48a351c2e1cd48108c4c9497130c53986eb16662f640969176946b005400b84e3097a11b422247738b2a2c7a3aec5dd177d152625e846d27ad143651a8a4b06be2962220c6f50036175432386490cfa11dc38985291c2d034e506861914dd032e2ee86490ee6034c0f9854901c2032c53986f50072191c31c84411f76272c54a8ac523ea044a220c01b0aae1534a3e850c819719243b980d303e6152407086f50e76006c2ea86470c961b6c88b8eed08ee380c7dd85170a1a032c22085ff05f2038c0d5818d831a255a2aece032079154688b8eec8a93034c2a487730e761d1c0f980390036006400b85d50bba191c324864b0db61bc46f382f505f20cdc7768e171c06143c23b903d09c617fc53984a90a9e3bc404d454f931e182c4ab4545897a385a0c6c6191321034e2aa801b0c8e15443a98019002e192c069857b0eba3c12069c7530032191c3258f050a92005c2db864b0c8e15142aa8dd9020a0ee4080854f0aba063406984bc8abb15542a2873b0c8e192c8fa81050202385c6ec83b9061e06322a4c7730036191c324864b0aba11dc2a891170a92175436d8a751dda2a7e378850c8abb1dcc39d81f30baa192c25384a11ed6445c2ae8e0314231bc4070455d894e12847b585dd0ee629cc252846d0e761d1c0f98039002e192407086f11bce385c17c84bd09ea15745088109153e2b2c626868b18b52b2e565869d188d2b2e344859918952a7e8b08bc317921a242cc8d52935f2eec1208baa8ee7006c2ea85dd0c8e192432586db222e1dcc61b84771dda486c22c4773802e192c32486470bba006c01c91170ee61d4c0f980190baa26bc54f85271e092a7e6a4873b0e8e1d4c23b877b08b2026421c84371a9652047018acb13da04ac54f4f5f8d122bf26a5c55d035614426a4c5b7013126be32586490c8e177488b873b0e8e1d4c0f980171fc211b46ed877b135e153c2db84f3097a385c17e8309061a0ff4166829e935f192432385dd1fc211b43bd85d51bb6083400b85c90db6192c01c91170ee6113439d87470ea607cc00c802b135e385c7018fbb097a042426a84e31ebe436c0fa8d4b0d12352286dd0db1062209420c8bc90d122f1a86dd00d0a962d527afd305167526be17e8309061a0a7c11b82cd07fa3d7c56589af025627b2565cac70d162b2a7f0c6db0c96192432385dd0036445c00a85d508ee29d4776920f08b130de25084588ee71cec2ea86db0de213fc70b8eed0d7b13dc25e42a5929e0a944b243d58c96445c1ea81f3003617542ee86470c92192c36d86bd0ee61dec2368c371bd2473261bc6f30e924f5a3bdc6fb08b11dce38886f30072005ca44877321b61dec7c687490e8e4a4ca43814f0c5227b235ec6f3186e4fb423b43d58c96445c32486bd0e221bcc0f985d50c8e1b6c1ea8e168d7b1c442ea86470c92192c36d86bd0ee21da488b8fe08d7b191c32481f30baa1b6c35e80e129131e6c6f382f71bb91af6379801b0d7a19f461b847687ab1c44a4483d50ee61deca4380e0a91300e400d942329121d243a3879b01c219bc23b852f029e522e31489caa9131c447f0830505ee17fc6f380e0a847005424f8445096e3f3a7f0d0e900361bcc3ba8c371fc129d637b87152845212e7b9847b08511d6e434884b0eb528465088deb14e9521e182876b0bf952162538299209536966d28e36a9072ca48228b94a49b0ccc92654818aae)) (q (ReplayFast.packedGroup 6 0xe0c7d08be687071194207840d0e7e46920cdcb6f033627b411d8abf0f96209c25f8c210816477a0cdca05021a0e0c11d89ed157e1f343fa86a70cfa0f4c5078be7033602844e58492833711c4232802108d6022444a889d02a60e541c8855b112e1644058819a8927281411d89ed157e1f1c6d186a708ca103c0128b1d163641dc2498d7a941f19f41e985350292130c45d4a0da4f641040ca8f4e870727b4353823b08e21194207840d08160e0c5878b11190a35ac2478a0d1ada1cfc5078e290b22105a507c40b070635ac22a89ec941b102c1c18c851ad6281411d89ed157e1f24421845522d90e0e1c1823b13da2afc3e588270d4e097c8e38c908707281411d89ed157e1f2c41387c70fa600c43539039211e054c1c1825f238e333a1c1c471070528161e9840b19d608ec4f68abf0f96209c50291c719f5281612f86a693db1a9c12f89e58812359434a8d548ccb1f4c41786649197181c30588ca8d4f1a9c5ef89b307a619f45dd812513962eac1ff83c9289d272e11d8409179201843e58827081600c48ef8419208a172403087c910861f346dd847308ca102c4e585a120f647e47cb8d7093974ce455e8473081e11ac5f88fbd17cd26ce33e8b3c92c735dc8428d7a8cfb19f45ef48c7814612540238f4691071b94177475d918e186448a467d88122f243508bab003619f483a809316ae102c5ea86a7110600d43ae48838816477c02393b708e211ac2188bec8ebb1a845d5867d04da102c8ef847308ca3df2353c3d3170919f634a8bf080df119400d806f071a01b22d9c47308d619f21e9c40b0eb6477c3ae8bab0812102c2d984590d4e0f4c1108883042e2312353c75d17561a8477543d38d4e09cc81388d3026604fc0d88bbb11d20d4c1b3835f11ca23fc1e988da8b671d745d585b30d4231323aec5b30d4e025c59e45b388162f545ef840b0b661d6c8ef803108e611ac345875d17e632bc41191848ebb102420586a70eba1d6c8ef845908e6103c23588c51c120ae433c8bf2929b00340ee47ab889e28ca3aec05b0b6601d404d86a68d871d746b545b388162f543618bab0b661eac441c6a11a211eae205875b0f56477c3618743175600c4239840f004211ac11f8bdf157a2ae43e084890b921a447138fbd17e6390c97847ab8d862eac3508c8a8d871a9c04a8b568b671a9c3618c8b012a50e42d98baa8d871a9c3ae8095180a1b0a3aec6a117551d6e2048bc88d4f102435392208d871a2c64946b988e6119413594508d4f102420591df179119f66448b208c8f10242058a73244116ce3468d7e8a93045401a911c83e700340048da30fa607ca29cc47b2091121e23c84cb0d711106293933e88730a1444143658c5a0d0c12f8365046d0f8e09a83e2886f209c42290f8870700940808383020d0f8e0b6910487ab0d0c12f910685bb05c4749421189aa1b1a106c80d108507ce0aa915c81a70b740548e1681970f8c10887350e92034c06581f30072175436d83d50a0a1eac2dd8a0102a2028404c820d13d90f561f1821101a600e400d85dd0c8e19241ea843708ee30dc04d83f7013110de1ea80d30bba11641f1864b222e084439a8039002a11b453a844b0dea385c25a85b30142152404c43d581a6192c88b82110e6a1d241ea80170c9214e21f1c64b0bba032c069844d0882445c10887350e920f540f98039002e1c8c1f182cd086e16442dd8a0102a2504c6128c2b24e2305221bc7b70cfa1d9427f84f70a890f8e22082110e92034c06583d50072006c2ee86470c921eac33e84770ef60f8c0a881a308b2127421b856d188e1a2c62a43e38baa034c323801b0c92084433e84770bba1dec21c8c37090e1ea42e4864b0196113422091170e6a1d240f980390056005c4f686291402040485e83e302a6376414f8279061a385c3538437097a12fc3618c450d163142361c94d00f61f54412875b08361a2c61a46a7966a253435387d50fae209441986c320861d6e7d08c388d873e8461946a79b1a2cc221cc4390bf519f632585dd01a6445c1088749002a19242368a7508b2112c37a93d68b6716ec3d481b70a2108363ad828f041915263d483e105760fcc28880c7209514e63b287b71c2e13fc27b8548888314e42d9803900561774391844112c62efa2d9c0cb0bba14e45e0457ba79224f229cc0d3089a17240fa80cb04221d248b345038a36165429c4211819600e401585dd0e46110410885031aaa35743ae8c3a8a0711042ee8039019600ac391869d1a9e30d46a685950d4d084622080d3089a032c01c802b0e46140c108869d188e311428d8595098614e2108cc57189a0844629450381a611342e4802b0196106441687d10882140c9788fdf17ad140e069844d0b9207d409680d3089a172401580cb0832209c422864b222e2f5c34584ab0d3a122c6c485031b0915de350850d8d3a2eaa220c0d3002a177432591170882116424e925a81a7032c0f98039003600542ea86470c92034c28685b30af60bd41808de701c219f46f584770aee11122bdc57b0e7a07cc069850d1366005c70b844101c213f481e457b807207cc06580d30a1a16cc4d9801b002e17542ee86490db61d5c36187130e2e110424e857b252629cc314814f13ca182c4e145b38e9216cc3d381511396280660d8121182d143650080d30b22032c01c802b0bba) (ReplayFast.packedGroup 6 0x44c433a47c59c121f123fdcb8117c62fa48428bc48f8b228c302860712291ba617d8a7a86470c8c3744781877233fa1bec47308ca103c204837d0daa07bc32b85e087a31f141e843a387460d541e8437d881e10241be41b98c3206e21c4c03307110de69a2837883e704340f943d58c5a0f52395c26b22b51c2e241918286b70d9c1ad46ff8f162a0a378c03108310d76138933c867f0d7419f46d984b6479a36bc3311d451ae62d488848cfb0ae49bf45e98da651fa2d9c49f2839162e961934680cf1c8c033450980322062269c2d92169124e24f8eb488431d9482e43fd892a3f321e9c02d1f290ed6228939e8763119c84a4389848a1fea03fd35d00fd0de601e90b085b711a483c426388fe4e62100c47926f503fe0919110815f1b842104073847a2b92036c40f08163822033c19b0f1a02bc0cd86ff00ce01b41db807301fe100417c832d0373103c20588cb0bfe246a07fc067114203fc057806f88e6009c03740ff80ce02bc07f82bb114103fe03380af03361bfc03683b700e61004205840f1b26246c19688ca80df0afc119406d8f1a248a033c1b909fa02bc19886f100e61bfc07f806705b60ff417f83b71d121b54282891880cf06e428281b909fa02bc37f806706f2241c4718509016222ca033c1b90b2202bc19886f100e603fc0cd840b076e3a8c1508b150d72098c036806f0272051403390f1040217a43498ca1245a173c47c426380e602bc0dc83311d461bc407f82a1162a1ae427e83890dae098a1c4c073015e0cc40dc802108d64fc404c808f28d627b2131c89f1136104c44e41b9815e51cc0cd81b90b6601cc05783310dfe226475186f1076e0ff41508b150d7211c4232855b076217a413182010daa11c4207840d004a37841c4810500da326c4d743b181fe066c3c8890b120506e628584ff033606e46f6879111bd06e60cd8791120602c445740af87a6066c0dc849307a602bc46c83d309fa23ac28480b111510c1e0b28b58815f37b4249407387a601cc0cd80af03731e4447640af87a601cc3c0807307a619f427e81b9116e23ac05788a880e719f403981b509fa06ec6f68307114e22d405788dc860f22b445d80b1114901ce33e86ff08e21034235840b00e60c1c17f83b7076a0ec445883dd1222239c461858b0db213bc471890906b24ea2059c409081a134a039c0730cfa0cc41fd8473004e1c2c11b837b08e6009c477819b0cfa26cc059470b80e619f419883fb071a4d3c4d9819b01671e4405988bc80e71cac0cd86ff11320f7c33e83310036008401280730e161de447090131bc92386238846b119b05d478b407388e601cc15993e50e57066c37f889907d603fc2048027004a102c6cc8de90e3a0a1439b8fc70e5611642d948998f222442395c8990e5a1cac5f14899976e2ec4394844f17991e060d988988cfb19f43c6819a8cfb066c1e988f1119a19f237fc19b0dfe1e02466c1bd114122c6239847106120ec49f947818f0a1e0449046ff8ebe066c37f88cd09fa23cc1bc890511c2142405888b086f30b5c1bc49058f02066a479c781120923363c08789121d0de6378847308e21b64744872106f22aba37fc3d311e6066a1e9c3d31396102c37f91571bde2334305891c8dff272c07f819b122e1bfc28288ff082613f44824919920224642098906940b10242058a7293db0f0c8bf490b8826242a059c8df0166240a456d46f11ba02b445648f38f0223ca3adc6d30eb6225a37fc7930f32243a0dcc1b91131124e249819a8daf103c20494288403009c00d86ff04010f4e1e9819a89a71b5c26945e9881e102436a85e893cb103c9f349cb8f26066a4d9c4710dae4fd24d7c7911179247e1d992d280e7009c778406d88ca006c03682bf00e5244e2be8de881ff066c07f840912251d769f1875c92271a4c34e8d50921b489460548ef86f208da40fccff0e2e207a451c91b0c1e244a07fc19b01fe102434f869d1a39225e37987111d1122561bc8cfe8f0f1024205845886fb1b542f340ff85422c54232819b06fa09548d0878701fe11ac9eb478788123d7a37fd15703f10df61be846b08e63224232840f0812102c6f6875b0f0e0be419a86ff0bfe3a2444a86750e22503244ac465081e102420691dd0bce40023c3c47308ca379c70386d50ca11d6e17a86b51c0d1cfe47e83918c3223121bec40b01fe0a8458a846b08e632241c8873f06fa280a39fc4651fa50e460cd847308ca195c24982bf07210df62398465081e11ac77287111bed03fe0cd8473081211ac39f80ff19122bf207fc40908162bcc37986f1061e1bd4238846b004a17c448d891f0efe1e1c3b0891d11de2bec1f5837d071e397c23080fe8e7f0a8458a86b88d4f3f246d345a5a7ee35342d28ce285b711cc238833105b60ff233ec67d121a1e34487467d8f221e5449045b391ee1e4447f449387a6512c47943d38f2e1e4c490439191421e34451419b88122f2433e8b3d07a600c420591df033611cc23283910caa195c2e48419105a1f4455f89af157a2ae4a24439187222fc21e9c39117e20a8458a83d30d162f7a1e9c19b2342119423585b30d724f5a1c8c40b072226cc3ad91df20890e560ae9036872319f459e863913ca102c8ef918717550e0e78291a6833719f459e89ed0816477c353819b15722af411d89ed157e1f2c4138e1b097e))) (q (q (ReplayFast.packedGroup 6 0x43e42c892e2882f21dc7da841688e74be40fa440d911e10342398876913301847ad87c6881b223c44b88990819226e069810691333014960440da4a210343508b9b1f7e04ac3d58c5c912f1d74593488f96ee1d745938b7116ea113c356488580364d6a43bc6a119a520ee3168c708f7f3c1435786bf1ed11d763df87391e5a21dc39c875d16f22d045bb883b258122066418fb2842b085400248778f7e1d745bc887722f221fa43bc88516f91efe447848110ee2de4203875d1682011c960883b16ee00ec1299063180a0a14319914702122dc49b68b5900662dfc051851f0f7d20ee440883b17012206227848104da3e0444085c92491223e447887f8d2a2e0241dc83b180a2dc241dc44f232620ec43f488f90ee2df45bc84070eba2d04247805715224ce41368483111e1634084868b17063e047b98b7f08a614da447cb7d16f21d74442cb772582113c5a08fa11103113c386887fa7a22dfa43bc75d013d21763a38baa8a2f0bbc1748329099a145a41dc44f0e1a464a40ec44f24fd14ee261853a903721e4420480f8c660ff23e2c62707f91eee396859f1d720e6a3d4c6b71eb11e9e1df8e0f053d1e867848f848f0f4f1c11b475d8bbe1ce23adc01b08fa28bc291852520e23c3239fc51b0b2614fa39cc6a116e51cc600d80391bb633fc0e99421010a0204a1880290e3e12ec70b47199caa007c951808c8e1f18b4a19470584d24f5407746cd84d203ba35ad33b041e4c1a33ecee91ded197e2c992b48c8f17b43af90ac8c0716441c345fb8ed2280a23ac4751cc114de28d84efa31a164c10644738d16301467344718a424332235d309175511967738ed0886b1a4467344178d42335a207c261142a12fc241858d0cb20424990440d8d161a8466e422b803611ec7c090eb051e129c99d8a2f1ee61c4c6f5907106160be4182852f0455080e098820288170bbc204c23d26ad0e9e39a8fa88747145c19f8514872b17949834391813224b216ac62d04710b4e16982d50f75082e1058dea871b006c7f643878e8e11fc971823b082e44b423a8fa686fb059424c811b206d0cfe3708ec6865f147443d425d84ba370a0b9c6951a7102f62b3815d02e502e605e800301710c8e02384951e8e000c81c431b80361c748178de8862b0dbc1b5897285eb006c38e935b1bd10bc60708dc114110b6600d8ee10e321dda160c02d0226018a115c189209506f60868f9f150106e624a8159211e369c0ad8efc836f479411c419b846637647f740e7824e0e52059c6f7153d02b60ae865e80df0ae4946406d841219e2033c2fb1d6d009e5b58be317024efc5a9401b8f0e006a012cbd9089e2f3a010c139266d006e502801b11d206f447b864708e611ac3cc819b00421ed448083a9004a0abc15382ad118a235c469806d037208ac6ef867511ca236c33e870f0eb60c5445f8435032e0e9a012c1bd11ee006c4748799033600843da87b70da624041d48765081e103458a944d0e721b2c382871711ca20ec46d802511f2009c178875b00cd009e0cc8feb1155009636989e48043006c0de88f711d21e640cd847308ca103c206802111fe1ee401280270c7219441be86d5118a378418d88e506aa0e8c40e885d0a6e1cc447a85350165009e00d81bd11ee23a43cc819b00421ee42078409285223e401380678c262312013c06d0c0a23ea012c021003606f447b88e90f32066c3dc846508e60a8415788c506fa19443a140218042006c47481bd11ee1e640cd879b0d6a225a010c1bd11ee006c474879903361e6c47e8b15055e0b0200dc1bd11ee191c013801b00420094033806f036e0edc3cf819b015a0b6417a8b1511ca10041fd86a3034a06c49ac8adb117e039c45c42c18eba23120dbc067120206f447b878903361ea40db873e8373103c205865d0cc6364447d41b78f12066c3d487a080df01bc32340ad8f3e225c0cd86d30f2a23f2033c64700ce01be15d806e80cf0e4405688d711fe019c3d188fd0816103c6c9860711f502b616088ff00ce0e443d188fd0d9a0edc3be8647015a337c455832310fe203c19783f905f20cb40db81b8865f191c23880270036008401281a5036222fc45c8101067e366447241b7881e103420582fb05f213bc3b48602815b23fc03383910f4623f436681bd08ca0edc3be88f708e60d3c1f781b711560c8c05688810cae234c42e864318620a8c69785a10e6106de47f806707221e8c1db81b6858323fc03383910f4606f41db82c1036f06dc39f406f80de191a160c8ff00ce1e8c28a40ad804e006c0108025070e0e3446d80ad117106de32382c108e611940db832f01421d0c13a865687230e442fd88c4872323fc03381bd0f5e01b41be839111f51d6e1a8835311b6377c46941bd837a1d6c3d0c8fd0ebb103c20586071c1223ea3adc1bd066a1d6c47f87a71bcd1d6e0de806d11f61c8c1be83918c0a23e20dec8c5072223f40de88ff00ce1e842fdc5fb0c1623ea0dec39111fa191c23980270f4e066c3ad89010f1623a40de833127e2463c11c46b5881e102c35a86db0f8a1d72388c7110da63e22178cbb110360bc241dc35110762ec440dcbb710361a14447475d881e103444c875d0dea17ec36d8de28bf7103c20588850bf506ee0dd88769133232c4648619123506e60dc88cb11912216239801b004211ac012840b236a) (ReplayFast.packedGroup 6 0x10b427782c7192e32cc24490b710861fa442a85a1080e14749df88d7247a0b4429f87090da2177c63e8ad11e9e3b5c26086ef0c421aaa277c259041a20742778097100a11a474c82650bc300e40e98f590d5e1afc2f08e4889df025c2168459080626345c585cd1789083612c881d091210b41068b611f3a0b1c85b8841105e10b47ce82c704da4ff431c8a9509062cfc5478047276e45ac5b48b6d1ee63e02106c25904da120c2448407085a016428e84ef1f3a163416381090419203e19d81de89df0964241881d085a13bc8b4940f058e4efc5a444ef8a3a016412c826d090620742448407085a13bc1638c97041b168410690b689df09b4241809720ea4d7c00c883a84b3207427786a114d632a42448407085a284412c82c714f642da12cc489080e09645378dc31086024434a918d0d3a1a2c4078c7494f729bc4214a6b8d4213bc40e8a6b0db2328a535c4ef1b8e09cc81386a115d61224203842d14f63e4c5358843216e12ac34e82c70b222eac0d88f5d0eca3f9a537c7e92076235a137c13f04dd01262dd84a71cb243ec862804894d7147442a88d70c3a29aa277c6a116ba1a842779288901f2eac34a8d39101e34ea277c6a114f62e1c01d8489022e101c216803315060b1c53b9025103202440d881b314de0984316848315d61a7432b88cb0e1e13bc5d587350ba6008c3b2907118e63dc481e4a8389062bac24484070b4242dc9df884310aa1fa446b923d20ee187425f8ba5152e2a0c5a24a7b8d4220745ce494d806604bc11e82e1129a29ea541ca15094a424c23b4a7b847a0b8479c4a6f880e011c5374a79827e3ff253bc13f266d29be31682611d291b8e17784cf0dc62852536c7c5173129ae8138f930bba042425f8f830e15206e40d918c903b20745358a6f0d2a29b4538cb4f08c229c2536c42d103a011c34582c7276e01d45368a6b14de00d434a8265004e2f845f28483149929d6241940e94db29ac5368a6f0d161a545a78a7197c6238c5f24a6f8d1629ac40e89ed0d421a7469b8bab21a62792536ca6b085a20741638b6715021f544128fad172129ae216881d226a0b1a40ec6951039296e2418a4a94b315245b54a4b83a61c3a277c51d00b213ba517c45912ad207640e8a2f16ce028c01a8a9517c6120c13690230212292c5f0804b169e15a4526cf810e1a3f72525c8810bbe292a440c047110128be40e8097152a3e84413884521f246342cf8a2f16d2012c4118b3f0cca1c345b64a2f8a9207941fb83eb177520763508b5d174e2e8c517881d1f42510c2cf8823168a2eac33290d31751292e5a78593103928ce69188851a3d28be5cd854916b9288e0998e9694433b9c3458d628f532a546e3809f04e6371c398862d03a61ea250ec6a11739286e14293cb1b3219da50cc6a11a41284634a8d20941f1a2c6c38d131f5a4f443868d8088631a5463a417388ce118c3508fad27a210c40b948518d1630145f2422784fa089c4284a05885a0b1c89a89ed8d4234d22fdc4a30bf52796216841108b2272c350868b288a34da4eac6a11745272e04f8dc704424f144ab49b396ae3c845a8452b8a5611da4d7d2691ced248e25293269243113c5a4491d84f239b248dc47d1151246629692be922f113c5e24915a26a2f1a488c52d23ed243e1878309030a397a484c9091649242e25388aa920b11e4482413d8a4e04f41ea49098a4e22aa483c6271f49241629088aa9207048491d4901890223fe31988a691fb0bbc09089d491f701d49da43cf879e2eac1e68b9a91f316d43a3848104da487432b93e911ef432c2ad43698e9a0da247ad08f1b4e054c13c88f3a8da041a478c32505cd150e4dd8c76833f210c42488550fbe1fdc2a180b906c6067a477d1351a09237631988a38946228c46e48ed801a4c3a09cd4410272027c6e848eba5aa41ac61646ef8e5e399a217c6ed0dde10ba474c5df16a5239e5a9846117dd2396251871311b9238e241826d012642aa470c62d0e55103e316840e879f0f241e748df853208ca46ec4a3191236bc23b46ab8d560f6246dc12902222d7a46cc7232311235e02c90a491a71724465c2611c263e1c45b48c988aa3e8a163c2c716f11d7625188a288eb11d4746473984aa4da2206c26b0e7a43aa163c73925823014960875d0e722dc434a8b81081a026412a82851f8e0b2416381d7239d1036229875d164e1a545c087392582189c0178a91081a122499c822b051e08ec713869d170a4c24746925f16f92246251848900be389c3e38591112123161a282369187054c13c8f28917f3d5c21a401b8036515245ec01b1cd122ee00d8f489173006c7a540d58036035245bc01b2861031600d80c4916b006c51748b3803640d2458c01b1cf1204e00d8812915f006c7f248ad8036415a455c01b1ce522a600d902e8e27006c38948a780364362452c01b1e15228e00d90689143006c7fd489f803636aa44bc01b1b6d079e00d81e688ef006c23b4029803600a21a0c341052a08d221ac01b04be4ef431384a7145e0a648a58ecb22ea0d140ec820f0d9619fc29482d8881b1a545c0840d16ed105e3a98876881b225c20b84350819227667c8cf6886b113c9608627241a3ed45be44179862103444b8453082e1d4c43b8cd3086a223e31391ba90ef122443b823b1c3638a489684bf0b224c8a43bd28f1086)) (q (ReplayFast.packedGroup 6 0x2f8c2418a71008e1a2c9db81b917c900862298695152a0b4406d8085007210b4106845902b6371c8138021026627944e58af90e610836229869505a2036c042847d0b8a3dd45f1419f812e04cc7a9415b93da036e06d8085085a056c34a82d3058e114c10680ff033e2f1453a8b48833f114c24485a10956210441787d325aa011c03c8565208609e42f6819f12290b4e0429169012e3d4c09989170795056e06d8085085a1a5416982c708a6134c0ad80ff152a28846e38aa10e61134e169869501b6021403a809f1b8e281450c42d38d2a036c04284d305a6113c49086ef17890b4e2698695010a083470e8133204e0b4a269c0db085a29cc34a80db010a08340999027008e12244d78e7704f2118c03c87d50fae1f4c412883310823e842a584ab231a13542c8911f1abd12be26484bc81b71a5404280db08a6083423e826527fe114c2e28489085a0b1c2d084ab108220bc6028f7517de410c47340db8d2a11f40428453041a171406d415b813e371c16940db9eea49ba042c45302b6021406d85df169d056e4ea808581b61224216808502b612bc26982c7216e210c4128fad0bbe2d22269c4af02b6021406d84310266408c70e8b530862387426991930d0a209c34c8845231a26cc5aa44d38862387404b81330a86091c0979030895f056c04280db086210b42578e1d0266134c811882718ce21143428699231a31a46358f2118c9056e04280db02b610c4244842d0a62387416390b7108620947d68a1c8a631a845a244d39f4231820adc431085a056c70e84af858e44d45c5408581b61a540428489085a10c420782c7216e210c42a803b08fa23a4a1f907504da04240499297116643ac46c8b50881f04cc04b8dd0810b021434a8a95007611f406d8431091210b420782c7216e210c3ef87f909a617cc01086a1173604a44fd8a97116622d45d2852f0a6212bc4de45f3807611f45d389b11299134e01d847d02722d1441d8b46881f1a5406d84311c3a04cc2c6826105a71a8463a408581b61a54244842d08620b4c16390b7108220bc42188550b422a5401d85f3172a2d0c5498b970246403426a902504c218b440c840f1eae36cc45b84a5010a2e4ca0d81df1eda008c25f84d28be71224216843105a60b1c85b884310aa2a5401d847d172a2d0c54988b3116a048c5c9852f0a623db4257d0711e6d0b4e70e8c671f3a056e3508c5e81b710b43d482c70d2a036c0ad8569085a1ea434a80db058e056c1138483008e10c445993b717c1089e5078d5882b71a2c48a8489216e210441785650bda1f4c6d382791086209402393b70862056c7d6819f833e120c4598bc2833f357c33b87690d3a35920adc489216e210c4128047276e10c4477848311663e8468140db81b615a406d847d0862056c0cf81b991662f820cfc4310d2a036c0ad847d115236020adc42d0f524c5416340db8d2a10b43d482c7008e10c424490bb216e4edc3458153108220bc2b2854b0dda17cc26a8a6b033e0a84a20815b01b62ee20add441054210b4163815309aa29ac345847d01b62ed44598bb681b721043e98da702b6036c11384ae833f286c23e86a1174e22cc5d240db9082015c023840700660b4c09187d30b42067c06d81b894d71a2c23e8b9714d6345429684a30d3a163c3b48d1694d722cc5c947a9886204cc3d490230d161a545f7843102663d043d4c6950f51286e35089fa8f531ea450d926e929b26ec4a68bb6943710c4099902a9077085c4a647a9a4de10c4099902500561a845ce9025119600642e4941b083209e470c44318d2a0b44218842d0f522dac41d8a118d162db241dc62d04da3cf48ac87bf841e286a3d4c6a108622d72238c5b7241510c634a82d10f7e1ea423888e9086111c608580a3150222043eb8be9106645ac2a5869d17de13542388bf08f5310c43df8a9505a209b43d493fd10764a5c1688a950f7e10c441d87a904da4ff49b488fb8d3a2d5a41dc10b014609b454088810fae20cc8b5869d0eb623e45f947a9886209b43df82d10f5220ec2ef826d0f524a5a41dc26d05a2120447188851f0217245a4924516a11ea608580a3150222043eb883322d61a743ad883b178d1d6e442936917d910c63508ba70d421ea41688a9511f610c43ad89fb8d162ea23adca970eb523ee47d82d0907700d454087d50fae2094419939c8f531a845d382d10f7e20ec80d81910f5120ee3508ba70d420b4440ecb9d170e00d434585cf1752470c4428ba48f7f1a84168842d058e20743df4431a76a10c240ecdd3174e3be46e993b48f7f0b4421682c7028211643df8097103a045449a481da6c6431c5db47bf8d422e9c168814105a21b662408261204a006431691590e1d0b4634a86a107960b4401d847d041a2e8c831814b17c618b4395840b8d3a2f9a1e5c69505a23cc4168803b041a0f2c6638a77195a329c01d86d90c5a098464f8f5704424f14205470985de27ea377c0911b8d0f2e10683cb17c51aae25188ab0c661e1a1e5c2d10076083453b86d91032409404881b1169e00ec130862d1eae0bbc8128109014622045c8826117462ecc5f0823d05c2289c1e58be70f8a42045f242d1841a20745e04259a0ea0064136862d0f7e4dba106c25905a21aac377820d0d2a009a377c09326924ff2355c2d11e620962277c5df168d0b461068259103a) (q (ReplayFast.packedGroup 6 0x2ab4115823b1c4e1a742cd8be7240e2f82113c20702e6030c2298695152a00bc3458489085a089c16a83ad08f60a1412a808b1fa63f1c9e590eb15163dcc107872316a219dca0483bd23a24a521d6c695085a2d4c171c09508710b565a78be3012a012c253933b1c3e39643138fdb0bfe05b49e14227952a00bc5aa8be517de012c5f58593231a389c42182450f922ee4398805c840f05cc061848908a600bc34a868b085a081c02382d5058e4edc81c90a9044e0b8c313828504aa087c7e38235048a083c6df867708c6128c1d68de885c7356c6648d830f5614b4084812507aa350216ac20702e6030c345845309120b541718fad1d52208c416882727a2189c65787d1108a1c34231822d09562f8490a83ad8e562ed2171c695085a2f141428255043e3f1c122820f175a36fc33b92df094647448e442d588a62f1c5f28fad0f564f44098811317d644fc5dc42d1848a3dbc5db421f808e00bc229848900be1f1c85787d303961a9a103c0c3005e114c244842d040e0b1c8548bc10b9e462a103c1730186114c34a8a95005e1a2c244842d08b2081c10f82d105aa3eb42e7882d03ea1f440988113157e08ec0688f6f168d0b565a480d1009608ec5e185931c4d0b465e08b4f0b9e025499d898d1cb237aa10fc453178e2d545f28fad0096209c8eb8bea840f1a549a58bc482e7030c22986a10d2a1a2c0b98ba3174e2ea43138207174a1f142864207808e00bc2448593231a0df4713884116ba08ec12287d3173646b46d341738186114c350802f0d16008440c87c910861a745d58ba317522d148c6923f1749030e01784530d2a1a2c2168173018611e4265821f008e0b54171823b048a0d043a982d10ac246941038b6c868308ec150874517723bc400c915485c7114c34a8a95005e122402f90af0d3a072c7f9834085ab2fbc319936d17d24edc163917b16d60a760b293dc843f030c265847902e6114c34a8a95005e1a2c244842d043e0a7411d824505aa0b1c17183ad00ba1f24421869d22e61d6c1a043ad8212044c2938563116a1d4c5dc42e396aa0b445a342d58b6e4a1c5a388a517710a7623c84530d2a2a54017848900be1f1c34e882f05aa0d04442828f0c4e4cec25388b5191242642f6852526120b8c3bb804107860a721a0cab526122fca16aca8b26122d5a10fc4cb08f21a545a98bef094e087c1228bb72546083c6df421f8d2a2acc54a802f1c4e1a745f885ab17d2166c1638095043e0232103d039058d030e0618245047605cc22986950d16122416a8fad104e211434e84ab0b22081a16acbc508fe2eb41688bc6840f4d2c20b83871775030e0b982a1005e114c34a868b00aa1224203842d00be389c3e387cb0d3a1f4c41788271f5a0b546d3908f0a961594103856b075a030c2f7827d1006200442784db0d5212c441c87c285ab2a545e282d5058e166c5a48bc71792481c5e142d596922a845e38bc9267648241058f2482e71a540b98a950d421a7454b846b174d05ce01784530d2a1a2c2168341008e0b5416393b720720ed411f824517360f2c2a181728797348409e8ca2876b114c02393b7005e1a5402f86a1076a0f2c69142d58d160d04229869505aa08fc1228b9b0f523eb420b93d102e734ec0b988ff1a710b5601784530d2a122402f8e270f8e1a841da87d3105e3484691862d211e152c16a856b1a3d0d06216881d058e20ec11d823f048a1d0c5cd847f0a861d4c6918c6d0c5a19642539369110a22d41a0944705323b846f5867e907700bc22984891c4e1a842cd87430a8628ca40ec695152a10b42db881d047e09143a18b9b08fe105c9438d2315ce31b42668434903b00bc02f87cb0d42209c7d68b9c903340744f3805c8f5316dc5cd8b9d09964a1c5d344399c3e395c87d8e59094e05b400f843889cf028c08a80ba81bf037c0ba84e681170954045473780962d0a263c143098d1cc698f81128ddf054c2968364811702548fd93070506007c164808b010e0fac8e4816d20211bb63a9862d095246ac87b45f385c204ac05c45c586c625da20bc44f082d150e227848910ee1d4c3a38b9b1756091497445318ebe4262269c7350f6110ce291855a8863055c19743cb9a3e221469042d58946011c3e9882f00f2423c13c81530cf210cc77d42d38c4e3a32100c1cb05a9056e02387d3105e01e4461908e81b716ec0a84085972a29b45c94021885a008404280db02b600e4132914714e610c20adc08500421204100815b0d2a0b4c1e588e704da01c4049929687970b4c216820102b6114c21880210902036c22c82c70d2a011c34593b717de2fac1b485a9228a2e5c47e8bb885a70084240808504020832168c75321d508369ea90628403008409d84530861056e0428eff0041036e01080850076120422990670861021622986a1004210c409d842d02b61d0c81380851c3a20741634085804210c43a18085085a036a0adc021086204ec293815b24e506e63408ba8810b1a8404280210862149c2408743116a2d120adc4cb040102163508021086204ec9398075085a02140ad82c7013e31bc5cd8459024224d20add27308620084350813b0a4e403c28640db8276120413080db0276149c13088b71c761cdc25440db813e01c2042c021086204ec29380751ba239ec04f402188a61a5416880db010a10b4010819f058e) (ReplayFast.packedGroup 6 0x1a7c62643fd87fa10d2348d07308ed0ff61fe86910042177c624469187fa1d0a332d01f1e9d0f3e5d883cf245633521fec3fd091118ae4ad860f12bd162e5d08217171d0ff6a22842d04ea0ff2295c4c308a244547d0448980422cca229c25f11bd08ae99d80d10dea08aa21ac02116990ff624188b50c4e129c14c858b288a42cc46f84351ade007c10786b30d5e14cc76d85810cfd0df61828deb1bfd0b0e6248ad91899040e31382711eb90086229869500420b0c0818faf09124bfa081c69509120ff408182c306fa008429587c70cca2ad41bc8bee8a5700b47ef805d17c62f948b385dd0d1e4b9c5f344898a560ff634a82c307fa00843508faf174d0ff650d869500420df416183fd0c561a4408189d5231a00b4448846f8d422e921fec691091212ac08182c3004211bc8c6859f06ba18cc5f883fd17d11a4608188410fa6369c13c88430f920df40108fdf1bb62f8a081c6950205191e8b98be88207040c323852b00420b0c7d792fe8c8f040c1508b15091210b432388430d222d4c5f190b7231a2174163469182060b0c01090330ad20b0c010810304ce3d747c98489095616441508b15085a42dc2cf82c70d220fdc3b283788d232af47f3464786fa1f243238fdf17c5191e1618021206615a47ef837c82071a54937810300423ebc161410393aa49bc1be81030c8e1f346dd82c3004217747c9847b097e1a845a28b9b026227ec31388b51ff21942315cf770c55191e34a80210c8e0b0a237c46f04e22f8a323c35d174e1a445a9924b17dd11be5f186a30bba2b62081c37d08de040c850824b04862e6a081c46f06fa191c850837d004210b412181031689191e237837d00421a6c0308b45047639ac4fd446f86fa11bc8d786a900420df4161846f1eee4282237c46f06fa008432386a7250a2d4a353c7270585191e8d7837c8c5734245d3446f86fa10b471b82c6882f18ac70142c38586105c0108c05117d0b0e20b8a1c84370fac0e9828323460b0c95492fd043611bc71a441786fa105c9a59272882f0df439887ab089e191c20b887708fe1d1c406868b0d4e04ac5dc46a786fa113c010826700623edc52685c90d3a1a9c5f6480d8e62191c1be841710761eaa398c37d089e1cc43a190450a564bfa398c6470e622034010868b1ef62d52406c44f06fa21dc3a687470e7618e454a847f00423edc2ea946911f51cc6323880d0d421cc45d4480d80421a847df8b448c8f20740108647178221441be87ab006200845d1869b17c6376c13c9017048220345d946478c8e229445fc68b178d229632380210d4230145ce481d914a2074454c69517892076452881d16923dec01048a58c8e113c40e837d208a00849948b4e90bb012c5f4481d903a287241dc6a102562e6a40ec64713a9206631c8742901b00841be8e2502251a8e5d186a317cd1ea63ea908e8eb7029c409474588f222a239bc2791c9d1cc61be844f10ee1a44347885c8207047c0898103058d1c9e1ae80208e1b044c49b46f184e24562354c12b176d1a9e9e886f08c8f113c7da837c8c6b064473783c902a62474158462588fe46f22ffc27125b916e631386748b5709c456c45639dc613ec7c9452b980a008221ccf710eda457a1bec37d0042301421c450d88fe241a258c35d1ee911ae3458c5885a316c488f40858c5614aa010c2d1010a008459444378d42307a1dac7270c490eb6316850c85a30ed40428453004211ac591868b16760b4459b87c50a6d0b461da8021010a12c42358b23008e1a2c59d83ad0c4e015c2298489080e159c2c9851b231a0b4421b8841165e1f4c4178caf08f6369c7d9856508da09e459285ed0cee23d46f4872b165a04bc12a880c88d7021401083b50c722a542358b37075a012c2308b3b0a87481c29bc69d167911ae25883b508a60eb42358627094e0a3c99d86470cf510e601084388a1b097c6b744dba0e2109221bc4371f5912c61da808500422cd431c8a95085a11ac0b983ac88d7008404284398d162cea1eac47b0c4e097c45f43cb8c6a3dc21dac0850042495a1d6c08506fb00841a0c6a1165505ce23f8627050a09547e9917521d64da436d820f03b205ca168c4890faa20c442193ce840f41c431a40c38b724512042c0c30d1601542298489080e081c16882a1162a0d045cb8695172a11ec3138085047643ac7c086db0ba61a745cc872b171204c446e85371725021634580c3172e1a545ca8627040e11ec1a082d105422c542298489085a1a745cc872b171204c403087c91086463485b8b93010a1cdc1634341840e0b441508b1501862a4c5c886950d3a2e549848b9885a3030c10fc6a1170d081e22982071f6a087a113c5bb217d087e0618b910d3a030c34a8b9508a6081c43b87471731081e0618b8a82e70a149e588e52799030e1d68173044e10b40618207076a0b44313847b0d2a2a54345828504aa087c7e98fc7279643ac12285d90ba6083c38b88e50cee1bcc6f48f710e560d02168c04708a61a542448633050a0b445f48e8d25050b46017859306fa389c1688b6a876b1a5454a842d17c62ab41428255043e11ec7e390eb1f0209141078f73176619dc96f91d0875b089c10381730d2a1a2c5f7847b0c5a087c1228bb90e560b5634e8bf2844f081c0b980c308a61a5454a802f0d1612242168227058e42a45f28b4f17c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11da281c1651e9d135e45d831089131d2478d442f84be231220dc27123b1040e14c88211c7e366473f40f181e20a8458a842d02e6040a1b5cbd702462dea18dc59d24450bd655f8063005e3402078c36b01e2040c077c03904e603bc8a38a5a81e30c6c17a802101e230646238c2906d610b4081847f085e303c29388b517fe011c81f815d0faa1f6441287f509ae17242ee8c35006a489c20d84bf0c4a2b5424444d78c4e14342ff8489989a240c5d8442f80420bd408180f11832311c5628c2906d6055c0519077021622046d18bff0fe210bc29540f185ea008462382f500422b14563836b020611fc2db84d717fe03c460781370911135e7df836a89133eec28140f1808e147c05181651f661f543f4938b01e10dae08182f506d612240108b4d086b189c14c902928890dae03a82f5004210b426b82210b16122409d836b013e374421a436b8276162c110852708fe189c2db90f522f64514266877b14e62ec41778a0713860dac2a540739b6201ca26bc47f0c4e229c010858b044201d42988187013e250418384d68a6310b42db80210b16088417a86270a6212242b58a7308b2270c2f6823b146e00648ac823b17620dc47828a168bdb10b401084890b16088403a854a8ad71634a3b864b1e19152e9da826114e611644fe453d84ea4562298c141166514ae91d8c4c860f057418345038c4e3ec2228c02d14a110be23f88b50a4a14342ea85db28d10c6e442810285eb00845d082f5047e0c6c0818021085d10d65398a2e885f2efc5538aab2612102634f8bde85eb040c23f80210c4e0bd44538409169a011c21a42f58042040c5c78faf085a2efc22c922d00b616dc204809b1316096c67f896b26d20bd41208bdf132a2ec43c18753132510267df8b8e876b165462643ab894e054c04185310ae9040e010810317ad0c6e94c8fac84df00b4802422ba6ce43245ac4103885e08ac1378103081240cc7ef87c708f60eac251831a87571f4c6d382790c4e10b41d5431b88a23f7c3e387d31b4e09e43e68dbb025a189c01084d70636140c5d8824525da2f7c1fb825525b20ed2281c62704d61cac8758bdf0e463a0a26bc02117b111460238021086b2f646d28b7a885f040c1378b150456008421784351f3a2cca21ac47b008e1254010843509ae09b42288f8089af306499a8c0e88a300842288ae316b236847b98cee88a3011c24a8021266a2d9221ac47b008e00844598b33007609b4a1f90eb02121c8c2288435089a45545ec84bf0a36165c81f906b0a7911460108b7a886b011c24a802117b2146c2cb815d207e1f5c3ec883310c215942ba85ed0ebe0a1433b43ab8cf2083c7f9426f84de10bc115842d14e6008421a8bb108a20eac61a848322d2408c04b813304b10eae31380210d4604bc599826d2046472409983aa886b10d42288491827e408a228c62700422efc01086a309462dec8428bd8886b09ac3138021186a00d426186a308c6128c8e4872b188e1c8c2818c4c87571c8c295422b886a0eac2178103162a10b412a822a885f040c204c02117410ff65398fb4875718e41fe826f80422efc2288fb48207040c0108bd6833711ec31385dd1f61040e0cd8627075600ec1308f5704de040c03a82a1004208842c5831917620bbc2048b8e877b1cf432b431994ee027c18c43b5846619540e5905e8757040c150848904de066c02380750c4e00841d58bb1048204c403087c70fa6369c13c809b0442162c5c7869f17be0b4ca298bd9207e2dec1fa82e712a50eae010935104be0c6c10b823f203a1f1c3e98da704f208cc0e580191b3a17241d58aab28590c6e0108b8e84df066c081807505420c6c6e3809f0c4e09cc01e8f570bba09bc724431b8206008424483bd06ba066e081819b0912189c010831b1a9a00c4228900b1a16376c13c8da7202e1f5412087c9176201746019162863710b453981030336122418d849500ae18e432e80210e362ec4120813100c21f1c3e9882f211e152c2b2842f0bde3ed457a8d01005e1a7c6aa87c51a9e146c24884d70ad62b5c58f86d107691c6e02384950c4e008412f8fb51a0200bc11f901d0f8e1f4c6d382790466072c85743bd9762090409888988637040c0cd84891bb609e47798da683370c6c24181030c4e00841de8d0b1a9a173c38d8bb104c2232c87586db033609e46d387d50ff201ca38dc02121a61a7c6bb43bd8636040c1508627004210b422c8a730442162c1de8bb104c227f411e8b8e8a570084351852b094647f21dec075054200842c5842d14e611641108957013e09d453b8019137608dc19d8b8f177e2d942e7942a863709cc6e390270072120c08180750542027c53b82398266292a081c103089a0c6c771863907fa008411c8b4c8637040c2168a72820700845a681030e6218e41fe802104732f5c23d88b50c4e129c644842d00420a842c58221154e208414c871b0cf2083c46f823904be0ef47698bb11e9a0c6c34880f90262521438089c68e63040c31c83fd00421e72081c63907fa189c010873108f6177408186510e462f5c0108bb11f2612fc23d8131235e2d343e688b51b763fda398c0210e623efc64347318c720ff40108fbf0e611e765df900b171d1cc67da8c7a8e4f37b47424533a78614cc35985e68deb30240fe46a99bd233fa353c79d21d11a8e657943a8d37) (ReplayFast.packedGroup 6 0x11fc30b86270c62173c0fa8119111a2e6a318c639152a08fc3e085c90655185e3508b5c8bf314342c0c5d90ba6136e776933e875700440b9c639152a05ca1d3c25f01bb023476d80a1034e068406e432ba436127c31392b11f790b4e838848684fb221443b41cf893e189c644847f009a4cec14788b51caa17d46e48523115e3b947de84930daa195c15f81cd8b6a1ee2008c01101e22e3410f849f17222ca431c8a95039a2e2c0e78b930c62230c8c641cf95261c520e6cb2927422e42008c639152a0b4c00881cd08aa2f044ea844d093e1ad20e6c2d309b600440e68be1039e2f044ea847b093e189c13e82450e562eca13ecbe108f6122c017849f0c722a5431388991c4d073e017849f0b9e232441688270fa2211480e869d17462f9c0e78b4f00be45cc1cd81f5045a08ec5be859102122ecc1f587491b7e4abc90f87b90bf20cac11141cf809a395c8e18b7c839b07344ea405d893e01720e6d2bd081505a62458e0b0955017614788b51b92160484c401189b600bc169849f0756004404d822102d2164c3fc86a1168a1b445b9805d0aee186c4454169a74218e454a86a1152e2e9430b8b9c8023136c01782d3093e18e454a80f10c4e0a8464487bb101a159c2c9851b0ff21b4402e83a708f6004411d865521d61a44391811328110046247802f0c4e18e432e805f0f8e184430d87d3107a18946ce816702d2002400881cd039e2a34959827904fa426440188010ebe213c41c90d70ae10e9e226849f0c722a545bb82551b7e1a8c77885f5003e0e9c729405d8a36164c2478627191200bc31c8a95231a389c4218841047609143e4862500ba054c0848113118a11ec43048c5a20a2eb2406c80d089a231422686eb003e3fca462d3a1093e18e454a86b5178520369d0849f0c4e322431c8a95101a23142cf8617257a2f22462c631073520369d0849f0c722a543138bc308f6203444cc8c525e12036247802f0736389c42182450f9220349b38b68901b3dbc5da47bb8756136c16985ef16921eec5a8848b0b2600bc24f8639152a230c23d8627191218e454a880d1c4e2cfc11d88618d221952406c51d0236226458f472b8e561a8a368c48f1019160e3c6899c8757136c16985830756164c245862710c211346e786c71c0a028431c8a950da121860178e2709561a8411d859d10861f2414c8d6f26ce2d721d5c51b0b26122c1d58ee910bd0e9e27184e9074d160e26d82d30b0650d42374583a436013424f8627051e395c84c8dc902a60f0c2c18b7f0b4221822c1c04d051e372424f90991cae00bc31392070b02060c2c18fdb04561b1c3e5844d104e493c34e8bc890c300bc31c8a9516fe432409387c70f961f346d188270fea23240ce8bc308f63f6c16c85190e562c7c5da872306aa1944793869116d1136e26d8b348a87231416c43ab809a0a3c72a83ab1b9114be05085bd12b1136e169852f09b62cdc2a1943489b70b4c29783410a36164c245921b009a127c31c8a950c4e0a3c99d8e551b9219ec2fa83ab10c2211c8c6869d089a115459e86c7165e1d9c271847b1ee2136a297c52f0681239e12f847b285a45d446cc019084d2316395884a9187113435ac6b5109711ec3138c891cea09549e58fd30d223662297c52f166e1a7495e8b3c8f77127c3138c890e2b18e454a861795de115c00a884a8a5f14bc40e8b2e8a5f146c2c98b2305a6127c31c8a950c4e14bc04c8b2702ba18944209173089a185c35a815102462cb417091ec8c4b123c3e9883d286e453a297c2d30c722a54312844d0d6a2cb417085370c722a5435a8b2d025e164c1fb85bb08421c8c3a0873f05de214c29789788c4b0b4c28d85930c722a541cd8625108214bc59e84570d6a2cb409787ba8a5f11ec24f862719121cac59688c3164a1a4437d8f810ca21c5429782b50e821b2c2fa86789187047443c46b588f6127c3138c8904d610347c090710ba617642648a3522c91896312853685a70b4c35a80f1114b1a845cf42d38d420b4a445c5bb12b10b4e0788bcd01e22cc445288c301e200bc16988c908aa173c41681f50fa204c408d822b0d3a32ac65b848919750b4e45288c3005e03c431c8a95179e2d8c5de8aa316962e7c28e936708f6123c3e387d31b46222c70a82c702a60b4c1d8c69d17a90b4e2d8862707ee1cac73082d3029e0ec415a81c4918703c45e680f10a362d8c9ec8b4a914b229446180f1179a03c422a85cf03ea049c34e82c7179e3c845ea48c381e22f3401787f8914b229407888c308f62ef2461c8b3179d22960788b9f01e22f340788bbd005e11ec096940911331c8c9d244538396114a044d41f01112246226918c91034c648c64877893e1ce4351407380e63c7a42ec7f30fe21fa43e9913c90a3115407f483b891e05742cd85729067122c2cd91731efe113426a8e529043001c81b481d806e1fe2406d0c921521f1c2268c068ff3115471588c88faf064c4d547c58b42055488943bd877a41c21fcc2f907f11eae28d85951d991e0e78f88590a75171e26185c68ef700fc44b47318a363b3238dcdfb06211b4627484e30aee0e9e24f945d0b6616ec72383a708411a8e12a93cb1bd239d2312c3f7050a095416445ff8d4233f22f7c5cf20411676122859c8bdb4674694459d847e2e6a2b5c48b091e3202298c7530ac114ae31384a30762)) (q (ReplayFast.packedGroup 6 0x167c1d8840b00760f5418c440b94e649fc5de43b181e2004424188b316c618e454a82750922238c1d882c7169629cc9df42d38022069c1c38639152a10241698639152a09d42418627094611dc28c90d30922238c87587230e9e23942fa86790cea09e42bf844b08860054020844d287e042420584370a7e214c42b87d3104e2a349278b48886f16849094409802209d41d8c4830c4e128c23b85291f02322429c43878022069c86980f1070e0ec21d5c4572436189c14c88e6870f00440d390d30aee0bd624f90d30d45069e13e81a70c722a5400880f1179a0bd40f088a485eb03c400888a5179e0bd45a5432b825e1e0a17ac48304da43ac3918f810b26146c5518639152a189c40e8bbd1f3a1634163810902ba14fc34e885317aa20f443c86250e6a20ec5b1846d20e2135405484ae83c3120c31384a308ee1d741368c8905e9069e13e8011090607843ae88b3034e127c31384e504c21aac9b7801f0032027c22590250b620cac0d0858885a718e454a82d30aed078600881e1070e120c7e78639152a4f0c24f845728ba2b347b8871326f1078631c8a95002207841c3c1a713aa1a845ce881d17490d4622a8b9c86830984355936f0682006481281b3034249dc17a4341813e052c038433f82f61dc42c442f58a560bd2195c6711b32077a17ac6551bee4872169c0110906127c31387690b7217d4451874117f21b542d787ae84fb511400841f3825e443a0f0c49f0c4e322424186911195069e0088639152a017424f86271912120c1368fcf243a1c4c32a86db0eae14ac0d385330c722a540e7c49f1095069e241921d0caa1b6c31c8a951b6505de2d0925e80bb120c106401180222e3c008805d023303c45e540899f823f3a02ec011011201741a08c3500222b1c562827d185217e434d408980ba004404494190ea6162c110811902ee026c99f833f047e2bb411d91a9235505de02e811926aa11fc45a85230a4a486c169411980ba0224a0c82210022162c1a08d1d047e0e1c02e844102260d04008805d0112506468e823f0b1600bc31382f50f9e1ff408c85c908a6078208cc01115ee0caa044c02f00ba11041a0849f00222ec4122808902ee162c110809b110a4cfc2928523039e0d4408c806312561f3c3e3854d0a8e1ff40d3869f075614349f4877b0b9241c40f08ad303e62b821d5cc8b10f235ea0d3caed034d0d462208adb15ba0b4a0e7ccb118f634746a7811914624d920bbc27d00b9022602e847f011a0224050849f0ef6221423f829902ed069e57582d281130a8458a81ce80bb0044599805d044200442c580890136069c1a88ba0834f069c02e82210022162c044809b1762102465e8119075510265d881310757053c49541a78756189c24f805d044200442c5808901363f6c23d8aa71556069a1c3c09b067d0d4611f833e834f1a444ad86270c56194430286d3086e2572044c3ab08f6017411080110b16069c5eb846f01122e849de8408811300445d8802f16ca046c03187cd0fea1f1c6d187cf0ffa201c5d0804d08f650d45ec8089070e023476d8b7b001a054c0d281a103ba3c9c1a889c088df00441d58aa708dd069e0268627047608fc2ce8c091a562eac71f82991ade3b6c0509281194a069c0d08d2d023616544e24177893e372484c817705b114de02690ef1f8602821d5c34100222efa02ec0111666127c1a08011177e017423d82a1162a08ec1228f8121d62ec42e985d90e920eaa02ec05d169a11ec017849f0c4e32241508b1500be14dc5ec8f731fa514de3e38bd70a6e4bcc5b2453785422c54237c45708dd017623d82a1162a127c313804d051e01746cb90990786150a237c47b093e189c64486911fb619442148425002a1b7422384378bea3f021d5c8dd0d450e9e0268e5686830044599801106820eac5d0823f0b16173c2208b6515562a9c23f8411093e189c3ce901d1b3a11343e38009039622143e98bd91f662d340268dcf11be3b941d343ab88822d945539419039e2ec45a68119262e1f1c442887917b10d06008834116650e1e02682991c7e365c050815302da44ec5b24341802217bc5eb40898b2e18d2008c0f101120d0400881730bfd0d0604483410d6a10da1a0c0110112087c24f8639152a50641a0884b17150d0631c8a95039e2d0c2208b5b28322e2408c91010f8e21e44428b9281bb0574092831a811303c404488a50756022604483410112004439c8536811300441c386b5044211bc044809b08aa03743a986170c722a5424f844d28ba11fc31385810ca1185e5ce823f042e0cfe12f894e81bb127c226945d005e110431c8a950b3a017c3e388970c62149429182d28113127c1c3844d28ba004431c8a9508fe189c6e78ee5116a149423785670d6a110406e8651089a1b1c026945d0c722a5419f92a709d2028404440dd893e0e1c226945d002218e454a847f0c4e373c772804d0d6a0372237c6b508de00421c3c0110c2e1ad41c3870d08df2214237470d911e00bc220849f0c722a54313859d00be1f1c3188c89261215da1c3c627070e2214386438788fe2234245859d1c5216441c385768e1b402c5d246b584fa0042318cb4916c228945d646178022110423f8639152a486c45a81cf110a1494291846f0c2e122c31c8a950d422e74838850d175616643864617802218e454a81cf0882) (ReplayFast.packedGroup 6 0x2c403291e9037e053c0a8854304fa05c48a8427d802202c403285430bb60bac17c82fb23d22abc24f86271912168c0df814f02a204242ee85c909f203cc7408de90666036e1db827d05a5019606d80b10a86127c00881d50c4e32242d185db037e053c7e0801b02a20f542ee85c900ca03cc07b85f90692376c1a582931c2e0db427582d086db431427181c7097a16ec27e84fb1bd20ccc1b6837184fa0eda1b6c97706da264a06dc01103aa02c42ed849f0c4e322403985a3037e053c7e0801b082a036c3da876707ea034c1b843f5a80a10821b8c011093e189c64487b50ece3f5c70b436192d60aac4ab4315866a01b2180c1e10a660b4a0dfc49f0c4e322400880b10b460c9c00883d50162176c0df8df500e6150c8a48301062a25f41b88966860324c4496836d127d085e00b9246837f00442d1849f0c4e3224058832701620c048f4801103e2176c1758aaf00e6150c1ea84f906c2143450081c9037e3f1410b891306650d865cd841528261ee42dd8a00860301cc2a180110b460f5424f8627191202c4193830122910d7e51c832d00d90c9e32493d686030d842fc893306be24c2058c3f50c4e127c03980110b4628e403683270b020c042e38dc50a8617fc0a8814f086a21d412d8ddb21fa15e4058833388a61e5c3c589a8816301cc1fa8a390b02189c24f80110b4601b42a185ff0602053c193825b19fe0d2c7aa83330b8e37145d586051302249c05889748c0b0ab44b7860f12e115e624f86a70ce215e22ffc3f50c4e127c03985a3147201b419383330b020c042a184f90e2e3d5420f85771d922ec22fcc969253a25ca2e3ce331bf613dc2d9450d926624fc1b3892c89f333fc0084415976247c45cd440b92d21e3c4b943f58b020c04008825b103e07ea180c3f500e6127c313840b1b9a0ccc51c830100d9102e008840b0c0a1602205c01107ea127c3138c8903aa102c0a785a30afe1d048768fc103f6193c37d440b80220fd420587411c6217fa205c63900e6150c1fa840b093e189c644850d0b761ee494f85c709f237ea205ca0102a224ec52e840a87eb160424f86270a8601cc00884150bf20fd430b814f0b76184a1fac79f07ea46d41124617882a150c2dd81c88bf310542c080110bf216ec302814f0a860044309c435038d17e620a85810a8600442fc81c90c0b37e42ffc25b03f517e62dd84158a8601cc24f8627140205442d1893b082a28e403683350c1e24f208cc5b30231171e3da87b90ed63a922dcc01724b1168e31c850c8b3b0dac5d8458993c627843bf89de8b0300442bfc25b0ca5152e3ca879914c9151e24f83bf2485150e00880730a7b3efc04d45338a6629fc3cb8a608a7314cc527879514a514ce3c987910f1a297a295c27d17bd143654a8aa689a7112c279844685b30f0c16c44af8dee483a154c5bd014214bc4c182a912d911be2698fa90f610d8e237836306b22952237ca3d06aa2912229c9850f0a26221a4c3bf19120d2494941ff85f2074403681fe886f18ac30c8613134510d60798cfe8813127c33884090966112a20ac93b0817184c495406d8dd201b411243bf87860efc33d406d9b3601b2204c6dd1bc50f5612d8010876f31346bb90211aa90ed68108bd687630ec40fa8415188a311c8418c18876330d46a68c7b19c241b46a743ab988a0ed46234387851e02621b5c45517590d6e567844d0b66413472943578b7610821a0c9c70c3227a217ac49f0cea10f42c74217825604bc6294065842e01941ad8a4906ae295a169cb3d03ea35844ff8d5c84fb11545e44275a70229a437f878d14cd07860f085990b2635740fa8c5283c3078462781f51aad07862cf8c57204235820b9c28d02e5073e0e7848b137a12ac4218849104a1fdc20a819d19c5073e0e781e10339085e1e28a4100c907863f987f7104a38f420a8d56839f30740fa8ce482e742641db82c4823347545678e5280e73014008405da3e62272008c01102e60462008c01100ba189c29e801100ba01cc31391c509063f3c1a08011086a0172039c2a1162a078202ec49f02e60044553821700ba01cc5df803b08120bd418c407382e6004413a8bd7171e189c2e784c31e3e20a46dd8073063200644dd823716ca0ceca154073802209d40b98bd70906189c248836b114101760b98b8f0022189c5d8805d007601cc110858b174208f417082611eae1c22039c05d02e62a9c0e7405d82e62ec45eb8b8f177e01745d085cf00e501760b98b8f177e173c5eb801109063f3c28c826d21d6017439181090b8d085e0b98bd7171e2a9c00884831f9e146413e90d328860dac5ef8b7b0b46069c1d58bbe834f173c3c14173870e03c45c68011034e189c29e83870022069c078817304422ebc5cf823d042e0b4c2a543878022069c313853d0c4e004431c8a95034e078416984831f9e47141a0c525090609843c3936f0032027c0a0902485a7004421a81a683c3120c7e7849f110a189c13690eb19124da477285f52725069e00881e121a6069c34e8b98843f048c3c141e181e2069c5c6827d0022120c7e7821f0c722a540f0875d1166189c1a0421f834e09f45a18b930022087c5c8859309063f3c28c849f0c4e09b402e90eb02121c8c39f885310f218945ad815d02662dc20d3c639152a004424180f1034e434c1c388b305a62f345518bd516c6))) (q (q (ReplayFast.packedGroup 6 0x4400d827121d5034e29581a2814f0e4c0d781f91c02144a02ec011003609c424f862700ba1cf43248749014e0e2c9f781fb236a19ec19682b70449029e008801b00ba1d2435480a681571e5c50940a7893e189c02e8c890036192439e874f08ce004413881d5236a029c2d186cb0156138c06786e9147228ec87e844509f616e425e40cf88ce3f4476084bd09f61112055c0a70022006c138805d0e9e19243a480bf08f6120c05580a106662eac29580d313060ab44b640bf9bda1c0c0fd40ab803601743a7849f0c4e322439e801103aa120c05385a30d9619ec324846704e202ac05281fb1fa23b041c984e3088a12f428081c90386020c04d40ab803601743a7849f0c4e322439e801103aa120c05385a30d9646d43a4864908f609c431c841b1c02373405f81c90212138ca2b8511089a12fc19980aa817f004405384830a7902ae5d586a1058621f46aa40a78c4e017424f867b236a322400d87490c921cf43a7847b0906119c00881d501e2197415090c3051a0a3c58a8de7159e0d6c18886cb017e13b40538445097a13ec2808f630156026419980d3130626744d08997063e0ea435240ab82d6033c94f82b90682298c05540cf821206841998bdf05a64bc4307899c818b102c4b840ab8856044c60940a594721ba41128d9b041219fa032c0650b2a167c696405d8022006c06b889500b9019669985991a550176008801b04e2194c06b81f703d207c417282d70b92127c3138c8908f6120c233806500ba02ac6f48ded014a0e740848149018a0d6c1df876f113503162de830105a606ec29940ab8ece1dac70b8acf0052029c25c871a814b189c00d801104e2119c241847b0ca6172406b82e503e207a40fb806500ba0b5c24f8c8903aa37a46f6839d021204d405281b301560f040578bab0d3a2e82055c49f159e0d6c26982d30ce202bc34e8c2903ea3472052c5c9093e322405285470782026c0578bab0a6602ac1808387075502be4aa82ab054902ae1688ba0814b2b3c3bb80290d82033c05780ab018a144202ec2d7093e32248da867b1172029402e87b50f62141427a82a3088a0ee400e8af1073901762de8ded14c62eac1db805d0551029605287b528f61ec2052c2d71bda09d406d810908560e741dc83111d362dba032c011003609c432980d703ee07a40f882e505ae172424f8627191211ec241817300ca21a4567835b259a00a406a80a528ea19c49d18ded04ea068e169890d085630448108c1281af004400d82710ca6172424f862708f6120c03985a301ae0d7c51c806d07420e6419a810901b637a47cc81a481b71ec406d40d78022120c03985a3003609c432985db0b92127c3138c8908f6119c0ea821701ae02840d483c5123e06c436b81bf07d21e943b38acf06b6385c0f084e31bf651d425e83110ce212fc2808f6321de054c17583b1039e068c1498cd90b36494a175c0a10692068c1498cd9023e336a0f0c49f10e106fe36b80a10b9216f42008de9073e0424175945921de06fc3389361089a0b4c0f081bb8b4a07d41d541b18c4e127c0d4891f090601cc06b80a10022006c13882170b46194c2ed85c9191211ec23391b503620fa418881bb0f5a0a8c27484fb097a385c390834706f6326c2bd41bb8b460fa41888acf014209c410b86530f5e44bc15184e90a1612f470b8721068e0dec64d841e836302842de941103620dc406983488353120c06b8011003609c431383a1034b300c0a440d78022006c1388217090601cc2d186530bb61724313847b06720f741f383ef1c0e1aa424f8c89159e46d433a831101ae06a40dd8f6281af0ed41888acf07aa10f486280d702d606940d882d308560d246669471199506c61b681b087ab127c15143b5893e113415143398022006c13882170ca6176c23381d507320ed419c94050b761ed43dc86bd1bc10ce623d83b5089a006c0088271074204241cc86530bb6172424f86271912120c2338de9236a19ec33a843d05a609d470385a304e20e641dc90c5042e194c19c84ff07a90ed600d801104e2127c1da928b1bb63a1433890e6876b16cc00d801104e20e8408483990906194c2ed85c9093e189c644847b08ce37a433d83f5076a381c06dc27501b50fd67a184b31d7e394a1dac2710742085c2d18653076a06bc19c84f507ab509c2a243b584e20e641dc85a30ca6431428784e328c90e1e1da8d1c86db1e543c489a88693267430c895885d705241bd929285a3166499842a3959e4234188429385560a8c4a841bf8142267430c852e8363160c4cf41a392e218644a7406590d20e1c166401b8022189c00d827309063f3c81381a30266019476741a38022068c2ed801b0906409c6e381d5037e2ac404f921b036106fe00881a30bb6006c813848303aa127c31382a1162a32240d8c0890295068e00d8483002209cc7c040d380ba33d44b18d54815302a4069876708dd02c62ed81d50c4e228a032c71f23d5006e00880b10bb617742e4807303aa127c3138c89037e0f54032891f28f2168c0a8814f1bea0d7c0d181b51f82085c949801b1bb60d2c74282931c2e00541688e47282206c42758586836306c40a881a3036a127c48f947902124fbc175844d09c61452175c4e30ada0b4c96481e11ae6353c7da83aa85a70b4c1db42d189da035a13ec35f1d0906c60d880a080cb) (ReplayFast.packedGroup 6 0xd82069c62901a501b6008825b00d9038622c809b132625dc5de836f03ea2cc206dc09b143d034e05f80d303ea1a846a140d3988230f461f8bfd1036303205fcc2703ea346a036c0730036031432990eb017e472431380111eba116403687a306be0382036c0d3003601cc06286530b924da431380111eba116405390eb090601b40f880d3003601cc062865326d2189c0088f5d08b2029c87580bf0906038431386530b9200447ae8aaf00db006c00880f11f7e01b2069c01b00e60314329862700223d7422c80a721d602fc24191c901a61e8c1af83ef01af02840c640d38c4e00447ae801b08b2029c03990eb090603c406980a112fe25ac1568b9e81a703c400d8073018a194c2e493690c4e00447ae8459014e43ac24180db0f72035c0f883a1021206cc7df80d312fe25ac1568d2481c303843388dda81b701cc329801b0c4e47241be831501af0314008801b00e6194c3138f5d08b2029c87580bf0ece120c06b801105ca194c31391c91912385c6ed86710a9e026c040875b0535035e00880f10036194c2e493690c4e3d7422c80a721d6120c1d081091f7e026c069897f12ae0abc69240d588b202640c640d38ad62cc40fa8d450cbe351a067cd25184e17b469340c580e6006c07886c30d3e15dc69240bf8c4e118c50140b1838e072407a814e815f066c22c40ab89fe3e4a053c44d1dc629ca02ecac315e62c14583805d1615029604d899313221e34361406d8136264c4bf85c500d902260da81ad0a2901b65d88c2f1a7e2ed469e805d8062467a00dc01100ba096c00d86271ffd0176008825b0022176c00d81d500ba0c2417f84da80bb017400885db003611040ea806d0aa24cfc00d406d8d6e3b4c67f405d8022006c31386f08037004400d82710c4e022432a8011003601cc2d18271011201b402e81d5093e029405386271912194c3a79414814f09c424f84eb1bf6089406740a58112004400d827105ca43f403982f90836373417e84830b4601b402e81d5093e194c3a7873d0d9613ac22284fb161a16c464d81490142107a044c05d011201b4039805d093e189c2338483014a247c05385b108021e9472640a78c4e127c008801b00e6168c1af83e706620352052c49f0022120c32484670bb601b402e80a509ca16c4a038011003601cc2d1849f0c4e322402e80b128ea37ec18880a1044a09c470380a7175602bc95080ab0ce205fc17a40b1877e1dc42c740ab9bf6089406940a5893e0174052876908ce3932052c48300e6029400d8649002209c417283a1093e189c64485a30bba1724036805d28ca02840a48b0d09fa02ac053c0a70f261e5c4d340a7930a1e344c340a580da16c402e406d8022006c138862700da1954036805d0113168c058801080db120c03980a50142004400d8271011216ac05385a300ba397423381d5093e189c329874f0e7a1b2c2758dfb0b0e0efc05f806d062205fc06940bf80ba119c24f8e5d0022006c03985a3011209c4329874f03aa1cf436584eb0b0a37ec2d580a708360b946e690fd0a2210246ed40a79bda171c0fd40a58022006c04485ab00e6120c2d1805d1cba11ec233827103aa127c329874f0e7a02fc36584eb1bf6161c19f817902ea026c18883e7014a2eac053860f015703145d540a7930a0ab44b840a5814a1e643ca8984814b02ac4ce40898022006c03984830b460174233849f0c4e176c04480a506be029c7a8941101ab028460180d3993605242bd40a789ca0172052c48301121924008801b0b46017472e846704e2127c31384e51bf6161c1df91d305ca07a40fb84d68113004400d85a300ba3974233849f01121dc43b68e1709d637ec2c3817506220f9c00d801100ba01cc24185a301121dc472e876d1c2e13ac6fd849f08ce161c0ba831105ca05e404d84ad091219242e4847b0ace09c41a781db01e218e46ed86710896110c00e84bd09fe029405380c58d420eda053d4610f22152a052cbab018a14e412687ff1012213c16784d91331022672e8467093e1614275946480cb5174151405d81120194008801b04e20174604849f0c4e168c05386590e7a0e2c9f780a503f5029e008801b0112168c0328271093e189c06a80cb071609f2052c32d014902260328011003609c402e8c0903aa127c31382a1206610347db80cd07b60fac1f28b1519124fbc2e485db071e17a41ad85bd011219ec81382bb19360b4c49e879512710196008801b04e20174313865500ca004400d827100ba30242b185bd1b16035c2e480d30022176c00d807300ca09c402e8c090b7a362c2d1856301ae075424f862701aa1cf40658c891f9e1b2c28c9393097612dc25a8fbf0b9216f42c8809b02d6029c282843f0666079c409875f1bd219c41cb80af0212036a053ce5312fe007c3cb80a702d226446f6839682d7026c2de844d1ca6007c0538169072e07c46f683330ce202bc1a88ba082d30e046f481f91c020cca06dc0db1a3a4e0c0b48d1e81b707d48878c2a80cb0174008801b04e2189c32a80730022006c03280391f7e0c62032c011003609c402e80d700ca30242ee852b0b92068a06bc0110036189c60140658022006c138805d0c4e19540398011003609c402e8c09093e189c06a8fcf27263efc00880cb04e20c640328ded22ae3a12032c09b066643a43388a39015e01941a440d580ba)) (q (ReplayFast.packedGroup 6 0x9f624585930a362202138c48b0b2646e2133c47d0e260f5c6ea8a148367128c0d9845728b909663b587670f363dc4952417f849605fa0d9c4570b66127c2d884e51e6a0cfc2fa90c5087245ba0bcc49f08fa115c6ca8acd28ba05e43708f3b0366095e22b8acd1b2a11f479a875d26e908e623e8238849b094c9e5820d01f222aa11cc2530c664f2c10680f90df508962418258843314b445b42178a364e9a105c13f1e81080e0998f4083ff0e5492e41df84aa077a0fdc8bf002222a20fbc4e51231044605180350a3a04443c18f1f1e7e06546eb41f1890618b413088cb0cae17243919129083907be39785d1212207b4415845f221107b688a909082930cec0a441eb8a3a046c89b9102837f122c0df41e985c204ac05a41e7891e122c60041e181760d64060c51d01463d3c76b8541016e02ec1ec831710221f9406041d582363944001882083a3123c81b415b892a056a0e7c0cb1d39070e2c9851b089e443a0dfc48f191d06ee84e8060836b12642cb851b185a06d4429861f274d06d60ae851b185a04a4429885b0fa620f49d387f7207e056403d85750c46067402290ff075e0f1a0d9d3c31d3d06c601a8115014626d475786f8835f146c2c9817e835b28943e381c083532d040ab8b3e800300047d941a588aa1fea0d1d11b10b23e820c6c6a10319068617c829e8337149c23c87b2831f1b1c93e8dc8831b1a5c5ed417f8262391410141798d66178a0b5c69502d505d6a17848682e723b4988416b9d7a34b20b4c4570d8d0526319825681eb00bc6de40f188fe1d4c135920d243a23da06ecdf101b9038642684dc81b7037409293b081af1a74344801117b90356396814881a7095440740d188fe18b412d8656819f1e046da40cd939e1f5c4db40cb8b5e498a062d21b188502c612d8a4a80e71b2403940af9e320b8a055c47f1d4101be9aa806e815318dc21740a788fe0da2052c59b05e5026e01a8a0c81134354a164081a0a23aaa039c6bb0ab901be859948480db015ca05405d8ad6359c24c8c7e803722ec0c740118022066c037801b018a18e40788b0100da01743cf8627094e280c2f4807308b203d2037c01101e2006c31c8b0100da01cc02e85e900de189c05780d480df031431c80f100362c04036805d0bd201cc3a480110c92192c069808880bb00447df863901e2006c580806d018a01cc037808101ae0044053862700ba02bc39a87490e8e026c0688f931dc612fc2b18f710a021edc93387690cde19c40678fdb016205445008933054e24ba040ca390dd21e6c19a8e331b36082433b406f80223efc0378627002201740578073019901be00d86270022017405780731f7e029c05280ab01b50176039863901e2006c580806d018a1d243a380110c96192402e80cb041601bc0b580d3204e371c31384a7012219e4054808103cd02a62ea80a90295034e81380d31b8d01be00d80cb0416004402e8dc7018a18e40788b0100da1e6c03786768197189c00d80c50c7203c4580806d0022032c32585dd0e921d1c0b484a71406116438880e082d3004431c80f100362c0403680c500e601743a4816882d72ba43508b0482d3409c6e386490c96034e11c809e80bb00447df801b00ba0044062863901e22c04036807301a602262ee80a701360222069c20b0f364a3433b405d80223efc313801b018a17ec31c80f1160201b400885dd0b921cd43a4874700ba385c0b4816b01a60c9c3398dda81a700442ee801b089a18e40788b0100da031439a87470c4e17ec2e4807300ba385c2ea874914061edc23684f309f612f405480d282d71924065864b0c4e1e6c27f84f70e02280c23684bd00461bd20b4c0f1003618e4580806d018a00443a480cb0c960384078801b0c722c0403680c500221d24065864b155e3a120a4c131163d03869ef82f901c103d61af8a0881131164044820b031903860e881fc81af0bf4186822481ab029c068c45901364f82066c09b086d02be2419396814b029c22c80da80bb2bcc920805c81132644303898e80db006c008862700da128c07a80111f7e004404480cd0c4e1944008801b014e02bc03680f10baa17742ed8459282203840524089815e01b4251801b00220354044801b08f6116400880af00da128c313891f01a2194c133827107f60cc450440d18c4e128c48f8c89003611ec22c848308ce004405385db14061934a08876d1c2e138406880d702f23caa068c4a301a20a3c99d8deb06160be4071904b0afa1452044c01b002202bc03684a301120356313835f04ce0adc10c8fd90ca50226008857f00da128c3138c89003611ec22c847f0906004405380af01e2176c50194110eda029470b80d509c20fac2d88089223e522a057c06d0946006c0088627015e03d63b48a030afd03863138483114502fe1638ce8815f00447df801b002202bc05f80110036029c03684a301e2189c070870b0ca6099c0f681eb147202940ff8e3281c302fc008801b014e03c40f7915721d6120c60280a4817f004400d8627017e1c2c053865304ce036a05fc0110bb617540368627017e193445140bf802202fc39390eb0906004400d80a701e20294162828927bd02fe875848308fe006c2e480111dc6029c07881f7017e03d460280e081eb30bc69f8fb51a7902fe875848300223b8c00d80f10742042460280bf0136) (q (ReplayFast.packedGroup 6 0x480218bcb350a922cb208ec947023604745964315a51200444fd42e384c2511c2528011009a13942258f8b11950b567238ec4855f1d1c98185b50cae48749f4855b0b82105a117c1430942486c238404f8b521484788863f009e0bd20e7c481028238b49d586dd0b5a148425188a71cb6073c45e420988fe0be20ffd0bd1f8a082416441b98266430201fc4e50b1d00f625081fe800700f40018ba3173a00fc01d822e807f0b5401e8b9d00062e8c23c8021173e00fc01e82d500422e7c5ce800317462c540dc8ba702ea0abc05090ee837300f40dc42d5807a2cac5ce8a9700062e8c58a8b4500422e7c16a82e3170e3bbc24f84790c66074c45585250a463bb42eb8f2285c700f40088ba7173a000c5d18021173e127c23c90e30f8e368c9b888ab174a149c7f88b5c85ab00f44fd422f804241945cf41fb893a3a2c0a08184807f013431982991c7e242c76d80a1007e124a0c2c22f030900f60fd803d05aa004434a81aa8437025410d886285b7472c37641ab80422f4201ec003162a00f401d90650ad2301416d8568807b000c58a830505aa06ac0088305007a0c541718c05091e127c00884790d2a2e0471b845720ca132c24393710f8e00545f4883d1ca6111c2cd815d0d3a13542fa857317e2416428c904e862b2c8c2478b27093e11e422b906526e2005459b8e530b3613549898908807b127c008803d06090c4e71792a286231a54941430d8496114216acb1500060c1434a868b156a2fbc98482d481d7028c0b280eb10ca449a185c68516750c269858b3a860b15a4008869517c50c063428be485b711f424f8011049a05e2117c13b0a4e4bd4240849d09ca16a48ca822f1cb641f416d4185890212742728521121e1ae417a84771c420f0ca3a818506164cb20d5c479051e37248328019051e242c9518e6514fa3f2a01ed06508ae121c2db8015007a16cca2e8447101617d478e9059074651dc862912103563c0a17fc4a1257247ec7a6889685f31d1c15b42f58b52425a179c3c51f5501fe1f5807e85d73e341cc417588ae05d2161c01d0cb501fe128807e855f132c8328457090e16dc51a80b2855b3e3464a874907390aae3a493a2855319647c284af200502ce2e985d9099611ec0598a9b20e1000e00182a900224a22154c00313f50a4e094811d16b1020e12f93c123ed000e0018021010600440d941b58d3206d213ec0210d0a2f4211cc02117a506ce34a8bd082bf0084041c68b17a5000e0fd81b30bbe07ec04181b32302057c0d9828f074e004411c887f0d2a01346cb815300222fa45b582892192000c89d87ed0fd2211c16142398022495a0afc1b31ede0044147804d1b2e060c92b815f0a36075634a8be882bf0e9c0bb828f0022057c0ea8be9051238da0eac17f21c9057e5ba817f1701020e0fd80830366057c78c868b036614d415682e4835f1a045b5415fa3023c640af8b3b16da2e0c2188bea82bf1a140ea408383f606cc041932f03663c640d78b3b17062fac8ce8e37005a12fc144845726c2057c1578bee835f3c6498f92f703a61a145f48b3917022e5401782932191020e11c8bb923023c645c18b3b1c6e1f2442187c7107a2fac0d7828904fa0ad404182aa84731a1499781d589420a0c95c82a917d22ce41448fde83672c5434581b303aa1a540088b531566123c7988b81047204e45b5851d24da055499a8f3304ae01043f48be90587217c41942399e62004423e8535047205e40a590dc83ab1a545f7803b0d3a2fcc136847d156a18b47e986570e6a088c83841b3962a1a2c0d982c305e6026417a82eb0d2a2d4c5c0848f0d3a2fc41f68f6f16d605548d881d485eb0b0c92b42f3962a1a2c0d982c324ae0bac17186950d3a2fc4179805117d10bce24783eb0b2604b4016893728121134391835685d70b0c172c69517dd06ce16181b324ae1a545f78b5317021a745f892bd093e2fa401686d083670b0c8728051058606ca171c69516a506ce0d792570d2a04c45f4869d17e20fdc22b85bb08421c8c016940880a306cc02841af96762fbc5f5824b035d0b0e0088b55058611ec008869d11c22fca161c48f00222cec5dc82e317060b945f582c316da4efc0aa844d03aa3b8c1228b9685cb04c4247801102ba41b488584bf231a3e4c5cb86110c3600bc1228d9d0012039a171c01100a200445dc8131156a2fac2c9851b0d3a2fcc1fb802d163e1c8c2dd837927461ee47c682e906c50b5e0208aee85a704bc0918b7485a317642e98019146a02a436542cf8f8e01048a041a9860e06a2162c68117d10b0e24e8910856f18b497742ad88ae1b1c27493612302128413582ad0557115c9b08dc9050e0aaa157c47b17e909c626a8270855b062418285fd265a4f0c7ed429b88f6176414d42ab88f63e2c9968654855347ec7a691f6854f03f48fb422388ae4e42104c20904450a9609a922e80a3115c24e8aef09ca16c479a945d002a01447c585fd08521afc2338f110b0a05ec3ba92a1218a392a151c26527fd0a7e04b93f88537400c348415f8d8e13543e488430f9a36ec3e3883d024e1a642d080550942486c58a848b0a360a24a048271185a09f42b88643050e0a2c15d82b50c76057c38382a30f86224c18983d111a10a4e1418288851b024c7cd42898b26122c3e387c9107a210c448818e810f0a0c983801f010d) (ReplayFast.packedGroup 6 0x7c16980fb00d2167407f4069980a004439784110b96100c4d2806913d503ee008802117a2478407f40c5802221fa058c00300b2009c04788511706476c16384830c5a0b4c8ca8035098605dc0f8408f80b2000c0478b7d166a00c496391010f96209c2b48011136a2f8a047c02700b20c540018411162a023c0588b75165a2d1c1b592ca8163023c20880b1002218cc242889f01f603145438a85166e2ce40da8b22818b04a460280c481f730145938131018b11540d840ad815a2c8a058c08f10a22c9c22a80ae811f0084208808f0b4202c400894390c66129c242889f11560234872851902520314598817f17a1031625390b30c660a0c95c818101fa4d4c07d840327963a4497282bd1f82031496b86fd068102c604780b105060084184912b03124ae41448183058a2faa0c4c2390d022f42058c283260e007c491808f0b4200840588b310e622f3a058d307011e128407f844d1f1d023e1418b2716ea0b1c09892b90306079a013c059062a000c04780b10bbe062422a81ed004e063c0bb921903521cbc29f8dbb108e0e6c97541a996ea2d7c9df84ee831302c42ef81ed090611540c4818f96fa2d9c5f0832d108245ca0c4c01102ee486406a884310aa14fc39182b6816307b40a680b101db02640c3892903522dfc5b4815516a102c60f680b105061154076411d835e1a049018be881db03b459a8b3706124c04245811c81db0084822910117c62fa41448bd0816300448fd833b004203b40588b7d16ce06245f240b1889a0cec058885f00420a0c0bb81e703e62fac11c848b031d07ce0bb844d050612340c48b69031e2d8a0c4c44d031200949018b3083134ae436383bb09d206220f3cb27058e2dfc144910081db02c442180d516fa45cc5f040d582ee463493c84aa81631f243f49101164a2cdc0768b26811f016418a8003011e02c422a85df004e094c0f380d509464f2c0d5cd991ce903560d5869901a9079e2ef92bd03cd07b60f68bb316fa043c5b341ed8526236c5ba41e786021a140f340b1862a023c058800283cf2d545b693bf170506ae5f2868f17cd03565c28b57277e2dba058c48304a610447e980b1056e1c3c36d8fee811f016418a800308aa023c06a81ab16710356018904517c62edc5b58b810a3a168485480d5091a2fc495e8bee811f1b3c008808f142202bc59a813796464efc59340af8d162f945aa92cb1705023e12a8011094a0a0c8fd9307288e007c0ec808f20220084239866b1661016602c83151e02000c18a8059015e115409b41c3966e1d2c5f44137826e068e7549256826f149c09b900f00221a74080c68b17e502be02c83151e02068c18a8003082202bc1a38b5f176a2cb40f3829d168d02be0d183150006070c22a874b015e0404602830a82031d2c5918b37164a2ca46dc88231b46040418140af8e961a140578b3a8387016418a800308aa070a0f3c095063d070e0e18b3908fe079c17c8b3c83cf00443478b3a838704040d8824f1d5211fc316938922c219620d8cea9002228b43458b968347016418a8f0100060c540d1874b03571a141a441a380b20c5478083150006068c9a68b388347016400891c102bd040694d81151649016618a800303e601640808bb71766068c8048bb50b2606ac5af819f02662e242e884ef00ae10147a08bb92286208c78f41aba7d613ba0d1c101062a016404b81a303ce2d7a0d1c31500b204045d981f3176e000c28e84ef012e101408b84c303462e244cd8c0506762ee475d87ef00d9068e28e840503da42447898823257a49545dc410180b207cc18a80030356068c099810117c63d0418041018266067c0808f410362164c28d8685172e174419541b18d0a2faa080cbe904a6146c2c98133012e01ac0388017002a118c233812f0386443c29d810117a211344298153088a20f413841a383462f845b38be30bbe06c45a741a386b6115409780970d0a0d5c0d18b6886af1cbc1ab435b97d22dac2c985df27d62d4a0d5c31500b2025c0d581e7826605c473180171e5d06ae0f98003062a06ac5f181e717ca4af434c8be683cf07cc001831503561a145f141ab835611540f343578986094c28e81ed0a82214c6d18ed706764f2c4cd8b9683cf1a1434c854916da4af45b741ab88aa296202cc1f3062a000c1a6834700b20d5c0d5934d166e079c2c98b390d0a2cec22a811d967212ac42188251b7204720d5c31502da387c2358315275e000c3a581aa86af0d44199c02106650d463a58ea923224c321a3d45b16590166001831503e60d341a3805906a10476602948280b3000c18a81f3069a0d1c1ab8411090a10141ad8b39164a2cdc02c811d18461c6459d435b80060c540f9874b06b602bc5f7435b80060c543a5865d25fd0d5e1a6809506a311547548b2516462cdc08e881a869b2cd43a58be2868f11547548b39068e0d2659d92bd0d322cf21a3cea913a107ce18a81f3012e000c19fc4110673408c099916904490cd685e82270eca0b2492681c4863f3dec12a91fb260e021c00f8317a0220d343d08da883e7000c18b845500220cd418f8b35165a2cdc2c9851b03e50c7e008831e866b008418f8333a3222cc218fd167063d0cc65aa887917d50cb65f08879169d0c5e0018455062d0c9e88087cd1b763d9c8868540862f0044508811d062e0c7e43e83198d16))))) (q (q (q (ReplayFast.packedGroup 6 0x1a540008025170221445f140258d420092034c68b00020b9202fc01d0082411c73140018022057c02f806913761a2c008806916da517c345801100fe2d545f287c517061a84000407f8d16004402f8069006a510c5c188cb13760b8c2e48b6d17d6470c245859b089a084498940698d42009a02fc6a100550166316939a807b33fc6ed889707723f2a015c025004e0c540018b15005600f4034925700d2016422a919700bd01a60348011167611fc135868f055e2cf2034c75304d601a422a8011251e210c8b98beb091a1a3c255860317d901a600892c0807b00ac0128027062a000c01e925700060c540138025005600f402c807f08aa01a203fc00300560c5489587c91086115402f4059a6562e0201ec405002200f45938b3516762cdc056801116761a3c59e92e70b92115459b8b27238600dc7bd8b28807b1154018801100fe026402c80a517c22f9401e8b4f0efa16f405e405980b22df203fc0310022023c03f80a5a256388c06a408f80222df406a88430f924c7c115407f97ca1a3c01ecbe117ce519c8e1402b804a009c18a8003162a00ac01e807f09ca148495f831080ff00f41848ea9089a062c16186ea807b0bd437985a901e100ae0128027062a000c22a81a309ca0044015805916fa2cd45f2848d023e24dc85380ae8057004401e8b7d166a2d9c5f2810d005500f6008803d00fd01667da805880ff28440578136807b004401e4069966a41145f1405981fe2c9a015c68f03ea519c5f34025804e0c540018b15000200ac04b826909224d8c756813f1d32438403f8059089e4c340128bcd171a164c28d85d10f06045c4dd8b6280b304fc7a089bb012e4d8c24883eb00b21a14034407f88d200641f585b10392071472e817b202a4312015c001062a000c015801102bd00ae0108b310e962f42000c027062a000c58a800108aa3ab4134813f012e3a649b1849107d626ec00a90e108c612bc0158097082201643428069074e07fc2e58403083226344138507108a01fc978839b0956122c5a8407f8b62139406f817b039237ec76f406996da07945f2405996d607945f14001804e0c540018001011e0164034834d014a2a2403f40a58e962acc03f406988d60d449ed81c280b3115413593af00b21d4c06191cb037e02944218825006a4bea02cc059166a0ccc8998b3680b309ac9d7813507d646440df82ad05560294421882506323082000c00308aa2c540018315004e016400080110345000622a80690346050c3a991cb04d6098c22a81bf142202944218841104a4a3c3e992fb1646000459b40a58d1612ac5f5859917e501a604a84a1009a43bc9b58287045d0166013831500061044128805900224a8c24f93cb090a007c4558345034611348f0937d1ca5016600184550d162cec7da8be4804f009c02c8481062a01a409d820d062a009c03480a50d2a4bfa052c527071a035c080405980b20c54047800280bf4114323405982be009c034831500b22ee429380a5071a485a02cc00300be0c5402c802700d2149c05880c5061200c409291010f96209c34589b517dd031629382ff071a031459d868f16790316062868b17d6036c5f940c596aa1a3c5ab40b18d2a2e041c6921080bf01a40138059062a000c02f8bb9004e4704052c685176d017e02f932f2382029401a81210d72054c92b8ea903a2113494840a5a69a2c8a02fc49d080a2c9c5c18b75006212349978b4123822e04754861f0496113402f85a909ca0b3c3754069862a01a40528011004206cc24f82850c66094c0d58234814b2c54001831500b2009c0348021014a14840588bd30d1e2f541c681b2814b03145ba8a99153a2d7c2778bb9014a2ed2062c0c516da03b43478b6e81db23e4a3140c58bbe06fc0c38481080a094c06280ed0b6a0abc07d8bef16aa2fac0aa859b1cfa18f44fa40fb821e06fc20280fb014607542cd8e7d191a19a496d40fb96a648cc5a840ed821e06fc0768b5517d60cc45f981550fe20c6a076c0ed0d1e2fb455b8abb014903b65a88b570b365002062c1bf080a2d045c18b7f060e04540518f790cc23232058cb15062a016401380690bbe0612034c315000601a4047c01124ae00449a640698042009c02c8315000601a411c82c716c62cc4347920317aa2f3c290838d04f901a602c808f004e0c540018405162a0314034846b01f603b40588b5e81db101407d812b01da2db43428b6a81db44043e38ea908220cc4901933080d32c54001831500b2009c04780c5061201a475440c5a38203b40628b7481db09540df8187013203f45928b27166e2c8c087851f02ae166c076885d1292250c0ce855506ce252a07ec12b22021f1c07e8a1122021f1c23f833124061a3c1578bec81fb2d045ac887916fd023e18a8003011e0044208811d06d603f208ec0112872495c00884550d5a520a07ed09b1659023e0138059062a000c047802101fa08e41638b631662480c5e740fd880a0bfc18480fb023a2db45f78beb0dce4114245859b0f8e113441e92650d8d03ee02a8b8316ea2d645c08b7f091a187c28f8fe9038103165af8b2d01632ee49018bb4811f008401388b103120c5402c8309004e000c97f904500d311340c54027860a016400180b1004e1a5400884110349009e001831500b2009c04780b1018a14b4251801108224af44558f3d0eb2) (ReplayFast.packedGroup 6 0xb5c0c240e7808604dc3a2803081c3049407080e702720a8458a80430062080c22b81ce8407128c01881cf28ba095a0e7c1a1118e061209cc0e701c2010c09c82a48337080c49f413982aa00441678f4f1b46214c95e8ed50539039e02182af006211f4251824c81c30a8458a802a80d3010c2518905006100ae09b80110086128c01884790b52148426591a71cb60abc1b89239142a1d743178ef50db600ac3654043824a04e40218e370f8e368c182404383de04e4008803101c2049c1438fdf00861f1c24f806881c304e40188da5008e04dc0cd81848087039c83685970a36057424c82c7058600b47ef8da5098a130458f87c70016010c392883d287a4fec31080e081cf1264023802d01cd04e60e780310272127c22b82af024a500c0f78137007611f45668d95024612640ae8223097e133c7b688531b4620f418293fb09aa084a09cc1cf002200c403a82af024a0a1c0f78137030a23ac17281391b42068210fc1c10d2e093a0fbc0110e85073e01881cf08ae45c415741cf806211e40088075055e00ec10f8187060e073c04f829703ed073e018803b0d9a073a10fc4cb00763c348a38139159248dc84386db0b6a027c3aa8265101508361b3811c841712540238e0c80bb01d424a805c84074af43ac41f7844200044a041cf84a61efc79e4031802200c2060c0bd021d00c60f68031050d013e060927e8063013c0e78031039e013c0c293b3023900c60188bf70f96209c8e38184839f0abc3a1804f030a1254a0181f7024a080c0f781cf026e30147a08101027e02f417241cfa6c6073a101c4051e0204dc10181a1022e05947bc86091e9d07de0c281f7026e130c091820b03de301495e8101026a0de4848420b8b2e146c10f85d1045d07de48081ef02ba1ea424087e906c20c12085c1f520ee0692057c0a3021617da032d2bd0d260a72027c74303da0a1c027805b06f601d4754874b024a026471b87cf10de07b4143874b024a047c22681010ba20924708813700b6127c201896f1276019430e825105ca051c170836b12f6154c28b404f86f60abc3a1828703da04042e884050806013c09b80bd05ca02bc1058124815f3c7c4148dbb0986048c058923120fe06840f781f70269013e24f8075090218cc129824d041a3c0445583710342061c2a68125009e05544fb864113f1013e2408075024a02bc0d0804f03de126473e40af8902500c17f92f50a4e3a7c05783158d2604d2183c315060d0dee602874286f3216483f40658b660a8458a849f0b9619143498723026a16d421083f307c201921b8c481114d05fe2e585cd0221033e0bf80ce86df092411742158b9a091c170821486db0d0c479436b8a4e11da1b4c6db0b7e179a1b3c69706c71a7c5f8436182760832117cc050201033e7b782e4800733fc6ed81d3019e000a0e1c031045e062c9dc9039038647040af431f92d20c7c4b2431582aa0c52114c2e5061208a21afc681050d0d6e46b87d521710d5e092807502723a9c0d04351a7d60682001c62d04b633fc6ed81d3205a0ee4001434d937648621a4c62d04c214247ac423183da3e7408e40c1822e0302112cdc7044902be2da80ae843708c410d40738d8201ca1a3c1d720290166241805884275174109409b8986026a199c4050936015c30f83328683047419ac687050d0cce41b909083cb07940d04307860e07c2198c245045a1f3c3e587fd1d6217cc8be81e8865b0a1c3a581ec83d323b401781e88657092c031431fa37e0ecc1fc431989020bbc36f86e524690c560ae81a8800300042c5431180020f3a185c00119310c2600092aa860b000490243038002282a180c00115490bfe0008aaa85f3000456e42f580022c5a172c00117610b8e0008ac485a7000462542cf80023122163c00116050b160008cf28587000457f42af80022cca156c00118310a960008c0e853b0004626429380022b8a144c0010b4d0a1e0008bda850b0004687427d800235a2138c0011af1098e0008d7c849f00046784239800234ba117c0011a5508ae0008aec8423000462241ff800235d20fcc001162507d60008d7283e7000462341f1800233ba0f7c00117b107b60008bbe83cf00046a841d58002353a0e8c00117b9070e0008d2c8383000466a41bf800233d20dac00119d906ce0008cb08363000466041af8002330a0d5c001193906a60008cbe834b000465e41a3800233120d0c00116c9063e0008cb48317000465241898002359a0c2c001179506060008d0682ef000461e415f8002349209bc00117ad04d60008bde824b00045bd411d80022e8208ac001155104460008d00821f0004686410180022e3a07fc00119a103f60008c2881f7000456340f180022d32076c001174242045e540e9867609e40ef40df867603a206ac2550e1d033e1bf80cf03f1032e23f82ae801b04ac00640c587ee0cd2061c4830c5a40948ca814a8173055481b400d85c200c405c80b5082600341c440bd848e130c09781ee8163130c08840af899a4982056c151140224e2052c4a50105023e1f58251054901fe2f290151f1501a622b8c06804f29e4013402b8a52032a013c09f04b9009627884488043478c2ad4003834207f2000c0010d42000a000c6a1004a000418a802700d200ac916802100fd00ae0348027062a0094382802a80ff3aa43828b30804b)) (q (ReplayFast.packedGroup 6 0x68481e80a322a607ba044c25f0c5a11ec8ba808911b1046e089803103da02cc00881d128060bfc03a844d08ae06148218831106a1f243ed8d8f023a095416d80bb9fbe04da059c03103da044c00881d101663b8c7c9844d08ae132c0c2867d026d02ce172812b022600c40f6847b00220744016810105c20914059811d045a1f3c3e387cb0ffa1f4c7588d8f1b5a0614004800708ae078c8be80ba8167044c01881ed08f6500c17f801100ea00148bd84cb0b6e046c10e84270bb2174c05980171dda28d481e84a923ed046e00881d10342028c265847b005a015c2268457030a101c023904310621fa43de82550c5a3fc40e5838303dd00161728101048a0b8400881d1026e4e143e787c70ffa20bc002844d08ae410c0c240058c5a095423d8fd30b9201fc7fa800514561834514411386be043601381d0806300c43a582870062043408d81370b6e11fc09884bf21a24a1c08982e504aa18b4516810121be4e242ad4131823604dc2db810d1842208c6d1813105ca472c8a281ef1fe20682098c10d1a31046e0868fb48233147428d81a1232207ba086c031021a04b4261841114e6046c0d0851d0231046e8c881ef0a36046612a8326821b04dc018820901af035c09a4031823a1a34208803103a103fe1a081d081cf04c4a0b40e1a55a0a1a064c4a123f60a9c95c40b583a211840c2409d812a218c12a91fb260e021c00f816d062d019612e82e480c31a1c0e8405d81264492015c2b103ba09e4100402780220a1c02e809d05ca092c015805b00c218a401380650b62053c16087cf0f8e1f2c40b8da31d620324016813703421cbc05a40c981ce00ac02e8031004e019404e82e504960b0403087c71b4604dc3e9940300a23b5c319818506761cdc6d340b582020b840518f4f06ee02d40a982f2813b01740708065004e00c402e809d00a2018409b85b100560b040d0851d0f8e1f441a78057030a032420384950ed220fc30e815a81931f346dd87c71b461f4402b8137060204540c281350236147476b8f4f080e1254394883f0a82058c3108623098a130419e409d8d2e2c52034c33b0191019602e802b00ca0274073806100ba00ac00880ff03ea043c90c824901920cec034816a81ff038480c40e78056068204ec02b0342017404e80e184860dbc08e409d80c2017401582c120321f1c0fa8da302923b5a034c2512795018601893bb00ba00ac030806585ca06840d681ee80c300c400880270ac2050c3a88e7b0e860bfc189405d83ee009c0188f3100ca00c4a01802b0022009c030805d055e0a8c0bc405d80c200c401580271e6201741084061804e00c46e982ae80bb0a940f98da102ed00ae0fb8011050e00ac0138f21062900ae00882870062017422b844d0056009c8bd813706de061478a8f6f180a1f3c3e382e502021ff441782e10b9a1594305800480bb00441438031004e01842dd83f70eca0a8458a917b0022017424f85b308423dbc73a8e8f04b101760158c05004e01843be819100d2017401682a1030a0c0408a81ef06de0404023812d1fbe17347b790370f9e1f1c3e582e502ce1ff440b87d31d621cbc170838903d2369c1bb8005040a0c841d24069804e00c48bd813680c300c4015802722f600b40f78137026a146c09687290ee5010e2dd822702de4312015c1f7004e00c420782ae804f0184008821f0056009c0088043006201a404e81b104fa05549b8832f03fd027634b802700d200ac03080430062062c0aa810d027101a601580270022010c251803100d206c41918905026d01a60158061004e047412181bd034100ae03480610022010c015823904fa139448c8362805701a402180610d2e057c2728919005501a60928011050e009c03481270a6a010c296805b00c201d404e801101c2090c8a681bb0f8e054c3e98e611b4e09e41b682e506220ffc3ac8ed881c3018408e4069808600c4319936d026d00ae3498baa804f0184008821f0022010c0188027055e03840c284571e6a2b349bb8d94804f01d4030809f002200ac29a8043094600c40348dd101c20884000802705ca099c4b0872f050d009e03a802681c300c4030846480d3011c24a806900564cd4152406980d2010c48d803080d3018407e80110d2e0b3a015c06903f200aa030c06101ce2d640218069036a038408d8011049e01d40cd805b0132004412792bd180a09440df80ff27961ca41248391070a25ca073c0e100c200c4021805b00ea1d140da8011049e3dbc17281310e5e073a030c0e100b600c4021801105422c5403a80e7034a0b9418580610a6a0534101809903360bd40d8827d2686115c5778e210232007c53e419b80b614d40a6830b01320b94008872f0335080e070804301ce0694172805b0616018400883230362092c8a681bb02a6080a030c011050e00c412580610f8e08bc126c13726e20612117c7d3150206820d2c04301c2039c0d280e101ce084e10981550341084e19781a084070c8c3e387d31b4e09e423a8693034506960088287045e00c41098203034a04e6016887b08b604e20d2c1a526e2063a117c03105422c54251815302aa0be40d284790b52148426591a70b0e1d442708dfc8427042408681a508f2414a101c36f0375039e008828701c2039c0218f6f05ca1cbc093853500b601d40e7c151013200440cd4139a06e) (ReplayFast.packedGroup 6 0xd2c0ef823705720bc400f80248053014400189bb05ca0494028812903da0a1c01481ef0a36165c0d38100805301e401380750072074c8138dc719fe376c07b80f9057200a445b8e7109522abc21d82f080bf03040ea404180820432029c0bd021e146c202861f00bd001e003800b0936014c003c51d0c3e126c1ad806d000e1fbc970407b985a085c429407980f2047202fd06f2235014e0078f4680831a04001c28700be022408680410a6a01d4001814b006309842418e3900e20064047400380be049408680030061011e6c787d50cae2054962403180be022402082e504c2009c03a81010062047404f827b047a0f2418f403180820b9408082e10112120c3169195030a0bfc1309119004e0d1c7b081ed0076370c7ab86e3006218042f880470696081c3654047945608d451f82bb06a6291a020c089093626ec02980270132010402381a10a3a055479987ed0fb201ec13c941b03b2075c3358184813326ec24d93350341014e02f812480070224013807500a609cc6e39027007218b47438cff00060dfc15c8e70811f035404f40538112017c013853500ea409c0a582731b8e00e43168e8719fe074c00180c304fe0ae407b81fd00520bec0294089800a0aba02fc005055e00fe03c811d0112009c2d8803f012e017c03c8b150822023c04c8225036102660868089004e16c401f809907ee1a0c0d140998b62025c013803f0112017c03c8b15011e0b9405e81ab100a118c23388cd08d2099417c8dd90502422c166408f804e16c401f82f9012e04fc1f5826900e207140e4846902f60d1c862408980be01e458a85b1098600d402d82e50a92113404483f107be48b424e945d2541022602f85b1098600d402d82e50a92045c051851d012e06442b38089038e036405b87dd1d62368c42b8ed71e9e49ec2a0816106aa0d64396828910ce213c9168567085a139478884df08ce290c40283288113017c03c8b150b62130c01a805b05ca1524226811701461474208815302f63d3c3f58da31d62214c05b854101b21c8c396927514e614ac72092a080b7045c0518097027e0fac0e281c902a603643f3403f812e05c4099805b05ba00fc38e856e80f3009c03bc68d03a1013e7d088291b761f8c4118da3006a130c2a4804e80bf009c00282af03a20144143868d0461016e04b83f7037100fe09991231445004e24e803e801b146c8d94009814e400a002c0130012509482d8009021a363c0c2810d001242240a98dad008200140098125001a4f4c0f7400d8d7201e40f64009804e0744009812509360d7c0448e370f9a36ec004800d00b6017c09b923103dd017e08e82e5041207bc06d813480b738dc3e387d30026016c24e88ad02a201e409b805f04250036004808906be003424e811d115a09ac3168079026e007c5fd8212801b022471b87c71b461f4c1af849b162a004c006830700f609e410981c3021609ac065807727721a240d140778352034c057400d9c6e1f1c3e9835f001a0eb409e8279213e07d2006c0890bde38dc3e387d306be126c08e800d213e01ec0a9815500ee068203cc6eb271a04da03bce2506ca14b4087400d9c6e1f1c6d1827903be003419d80ae801b376c1d681aa80130024044835f1c6e1f1c41787d3001a37cc0c0400d9bb609e46d381848013022471b87c7105e00246f9815e801302240ed8e370f96209c75887cf102e0d7c08f801300b6023c172824505c20264006800904aa18b40564009811238dc1af808f05ca126c3e387d30f9e1ff403b800900f102b60a981931d6602b2006c00d249d02b611b80232681026608f801300b601d40a38255139a0b9c1948e21064a0332047ce370f8e368c3e9849b011e4e1c0c78155015e03a403d408f9c6e1f1c3e9849b075a09e484f807b1b4e1bbc0c44089800a07b203cc2450b9e4c3a002c1130026016c03a810d000a0d7477185dd1f26158c04c81250612113422b8f0f0a0202b40c28151124a06542f8820a800b004c0928005008e044c01680790a6a132ca0182ff020206141268457090e07bc2e985d91dda2b5409a808905ca03741144079800a043401680470082126c09b818521922bbc3e381ef0fa620f42cb851b02ba085c8db909e800b04040098125021a126c089847b005a047c05980050996068409e852705ca08a456a824505c21f3c09a826f102e0f340f7906106ed0016086811300f2023c2268457000a03b203cc10d093602cc03c81a08167047c01680b880f3044c12f862d021a126c6b7827900f21f543e480ba811f044c316811f093611ec009802d00b60b940a88229048a0b8419887cf0f8e205c3e98da308ba36b403b807902a6064c13c83730676077c0db818a80a3009c956403189924c9200ac12d0ccd004e089803103da0bfca01847b0166046c2988137025a18b412f801300a204640f78089099200541de8428802b1324267825f0c5a11eca01801103a2005400c8423055208dc3a48343026a06842ca80ea811311ec21382d10849004e01881ed022602cc08d818505fe0044a01807504be0b6c09b812d0112132425f862d008e101c23d81d1005a015c346811d07d60d1c300812b085241c439e83450152023c1cc81cb03420b7c05180128257006421180a90795022617f808904f2097c316847b2806109c2128017003208dc054834320e2))) (q (q (ReplayFast.packedGroup 6 0x324043816d0169009e00c8027050d00a6346811c804707bc0118027823a009600880768047000c23d80110a360bfc07894030126025405a82af024a128422b81690b2e138c89c829b271d00660018137000e07bc28d80f10c72006401188190bbe025415781250b2e033c0704023803218e400381ef03421d0c00fc003014603c40498095055e04940168ade8033000c00381ef026e0064157802d0a36007c17280e70b2a04d42cb8125061a1f1c096805505fe03c4a0180270342008c0b681850092009200fc003026e001c00c82af005a04b40f7851b05fe03c400f81a1004e1f1c031824304920474080836f10e6086c05a4027800601540788da31f723aec0a9833b1112221c0c28025a1e6074200fc003026e001c00c82af00aa07bc28d80f10686008c0c280251e2a1f1c87981d11c7e007c7f14025800603c411d824313de0a0c08e402380060abc09b800703de146c07888891c0a05b40e881251fbe115c24b90ce8033019423e863900060d3c07885df011a03fa007c0030bbe03c2003c003280603c40079181003204740e88335000603c42528137001e07448c094030032001c15791f70a5a0bfc258847b025a06140528221000217c40a780811391006602580b4800f047400391790319001e00180f1094a024400c82870432001a00cc11d00c2003e0018137001e006401181a10a3a0abc0088287023a090c0789181094a18cc14c80250ed219fc10780691fc5009600c80110419008e001801101e24eb410640198006003c1578011050e03c409b90a3051e0dbc092812700324eb47618923026a0cec00f914d0f9e205c1ba92a305c900660018137001e0abc07890a3024a049c008828706de068495e8c05026a040407a8ed4801f000c078800f0bbe0472007c0110319001e00180f1094a0bfca0182610b1a020c0a5400582a6037a001c10d0d02001400782cf000a009c1698003000d005ea2f82e48007000c0028211004e0b4c104930480134bd423f80092329003e0078287000604dc00b801904c201d42418071013e1b64293900f01ad00861ff89d28033076c0a2801b223218b4130801905ca04ec0a08109002e120c013807505c2008c0d782f9031608f41e48021008e0c1c0fd818e8047051417282e10066076c00d8261003204ec0a0801700ea05540108023013e2512011c22b2232009c03a87a7030e506c0fd81cb1e8a057a010c23d079227cc9148a2680373fd498d805880330514172813b0282042400b8483004e01d41628ae1052607045ac803305c209ec11e80a3191a07c429081fb017e363c3ea87df04c218b42738047097e2b541884017802e431c0924017821a09b400b80190b1a07b200cc1450276120c01380750031005e2088075004e517c00b813b0906006606a802303b20adc1508b15218e1d3439d854d0aaa155c45b80190d960c3c17e80e309a1006603984bd09c612a200bc2e502420b8413682a1162a032c863848303b650fc71d801900620c646318fd511961dd415b89dd0cc60da44ec400f82020a1c00d80050006084403a802705c603ec169849b001e008400b80d08043096c36285d52665005e01e825b0c5a1d3439d93890d96380c97a93250951003e0e9825b08fe03ec17187531c4a02a400782a51c06005c01091a70b2216d415681f328020a72010c5b7098d006e0778003026d005e70184331c06385c010400f8d8a1ac42ea8f0680170fdc2dd90bd018a053c97382ab0e920bb4175400380060222003c68d01f9000e0018079000e025c9af833f0035000e007801b006e002c00380790006130c1388017004a06c402d859127d500964dd80178016000c138801b09860bd4007803700f2001c04b82a1162a0434013853505ca0b840978253004a06c409990e100d6119c2348017020a0d1c7c6804304c61d643b0872d13e100960b2866509cd006e03c8007012e006c9af8c788037002c00380791e62079a007c00b000e01e4007801b054645a40f3401b850a3e74088400f80f2001c005800f22d20a1a007c41100f2001c005800f012e0ce4142400f812e124474c82848017043402b861f0016003c00d8411005200940879055104605fc78f402580520094172834d003604342618332805300fc0034025800e00fc00d800f021a126c02b80528037002c0038079021a006c172829f007e075428d806d13761fbc28181b28037003c005810d0c3e01e4003809700ae1cbc7968111048e00fc02f905510da05fc322400f80f2001c04b82a31d32067c402846904ca18e42f0400b80f2001c04b8075080a3cc401f800b00723a64132819f100a0b940d984690e5e0c0c6cf938903a637641dc801b1181002e202810d093601e40038f31007e0754007800b00ea0094134813f1d5a438400c8469137606cc08b83030df21fb43ec807d0465009603c80071e62101408882e5048e1cbc170825311aa4c6c4674007824a00a40868025000e000a012c025034100a609281ef0b2e00940918307243201e4150810d093614d418281a1022a0c041a882530fda368c07592db03da16343ec87f10ec6052c85c8159033a0d3c1ab8045063a17aa012c041005226ec1728125021a0094143861f00f607ba012c079004e01d417f803b04a618b47ab858d1e5a11f41508b151b6622dc254845704462b346ca907100fe) (ReplayFast.packedGroup 5 0xd3c00c81470002004c0019403079a04d400f828f056a032c070401f800e0f3409a85b5078a0d3c0c88019028e149c0098003003e00363dc87b50e020bfc001940304120384253876b001a18cc82580f325c9007e3a385591216038200cc013055e091401982e10242000c00381db069e064400c89cd003a274c1e681350b6a275c0cc8197045224c44d689b90f9e1f2c15e80c7066e1ff475889bf13b618540b9401d800e0d3c0c882b3057e43bc000810301690066090834f05d24c6c17382ef064a220c17b86af0abe16a42da81350eee0f342c4401385c2048400381db069e064408e80a1079200040a3893111e224ca000c1210006000400c801108fe02d4877801302ea07b200cc2af005e091414380e106561f3c3fe881700060a3c17f940305c24adc09a8dcb042a0b2a000c2af048a076c1a7811d07920b84000827712ce23c44b44001848a00bc03187cf102e04741e482e106e60cec3fe880703b60004015401581560c440104013894243bc1b5866d26c2113451682ae8007000c078400da1664d540be806e800f000c09b80f1000e07b40068743050e177c15780e1180a04042e89020801b000c00681ef01e2004c00381ed026e006400a81a11c3a0ff41574015800600340f7801301e21294072801509060244a2180850691005600381ed026e0abc051851d022e00d42618fdf03d600543e387cb0f9a368c7588dbb03c23aea00cc00301e2401c584844d1f6a0aba009c137000e07b409280130342006446980b08033028c0928123006a130c1578fdf03d60cbc3e581950fc1004e001813701e2001c0f6800d03de049400984a5030614b400c801d020e398c45b931c8033000c078852d094a4b3c45b80a08027129400880b509ca0134803844b089a3e8441188291b461f8c6dd809b0342060c296892323fe47bc009828b1b823774329400d826e001c0f6800b055e04b4261800d089a21f2006c003026e001c0f680110016003407882af00323c6408e84a10a36159c17f94030d8e13a43d58135003e008c6e4853702a621ac0d040238b760a541488edd1c8e1c047c8401f800616ec00882ff01e2500c11d823f0482511c08082e51bb633fc3a48edd1f1a0b5200cc00303da03c400c811d003e0b941f181a114e6013a00fc1ed048229cc8cc40198006061400881d103da03c49b9809d07c60fac53981e4801b0abc261851b0e660492005c01103a2003c0144007804e000c00381ef0046068409b8019050e03c4146801f022e00440e884970a36500c8fd825510e6021c19d80b502a63aec00587e9026a217c0064023800600641438011000e03c409b8023004e)) (q (ReplayFast.packedGroup 4 0x2400684a7074e387c1478e5905b2170a006c1350d060742004c0090019003e006801103a2000c04580288017002c007811c8017002c0c6400d80020492004c003001a0024025811c801b0a8400388b10e85002658a80090d1a2c62004c01121461d0a002c009023900060098003001a0004172800700ba03841478287055e0dbc96887c71b4600540d082510c664aec0028234802b0b940038f650005004e3a1800d800e005c000c00d00020404001943901c10036004811d000204047bd800280130a8401287428003076c1a780010012003400d8742801b002408e83c9047a000417081210006001c1a78191001a06843a182611162289c0f7806702ae49ac4f9400d8276149c00a87428013003c000c03305c2048400381db069e0abc12282290f9e205c00082e926360b9c177832505ee073409a92b7050e0044053877904e900061578033069e06440038019028e000411487cd0fea1f3c40b8013048a0b8409082ff0006500c00f8021001a04d495b8287002202d40048dc903de054c18d400d85c20abc1228013000e06441a78019028e000400f8021006608a43e7881702420ddc39180030b6a008c00e800c8047001c17082af00660d3c11487cf102e048412283730676004ca0180cb27960382010c2bb056a289a00fc0070322) (q (ReplayFast.packedGroup 1 0x348bd83f7034200440e8861f05060004092809500160abc87782c9030a08ec20383d28023025438c400d80160abc0078001024a0cb423c8003012a) (ReplayFast.packedGroup 0 0x5001e0a1c00380030012003c00582af000207bc092832d08f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30623 : (runProg 6 (evenMask 217) (s30623,get4 s30623 0) p30623).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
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
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h10 h38 h52 h56 h68 h74 h85 h104 h108 h116
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s30623 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3538,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z934,Z5320,Z934,Z934⟩,⟨Z1657,Z6896,Z1657,Z1657⟩,(R Z2645 u116 116)⟩,⟨⟨Z332,Z3859,Z332,Z332⟩,⟨(R u85 Z1176 85),Z5851,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1940 101),Z7140,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u56 (R u52 Z2860 52) 56)⟩,⟨⟨(R Z666 u69 69),Z4588,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1384 91),(R Z6570 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2264 108),(R Z7523 u104 104),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u108 Z3097 108)⟩,⟨⟨Z764,(R Z4850 u8 8),Z764,Z764⟩,⟨Z1533,(R (R Z6790 u4 4) u68 68),Z1533,Z1533⟩,⟨Z2424,Z7834,Z2424,Z2424⟩,(R u56 Z3266 56)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3620,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1038 u68 68) u116 116),Z5409,(R (R Z1038 u68 68) u116 116),(R (R Z1038 u68 68) u116 116)⟩,⟨Z1755,(R Z6951 u104 104),Z1755,Z1755⟩,(R u37 Z2706 37)⟩,⟨⟨(R (R Z405 u68 68) u104 104),(R Z4040 u8 8),(R (R Z405 u68 68) u104 104),(R (R Z405 u68 68) u104 104)⟩,⟨Z1201,(R (R Z5992 u4 4) u68 68),Z1201,Z1201⟩,⟨(R u101 Z1997 101),Z7317,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u56 (R u52 Z2878 52) 56)⟩,⟨⟨(R u10 Z683 10),Z4724,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u27 Z1402 27),Z6712,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2304 101),Z7649,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3155⟩,⟨⟨Z805,(R Z4888 u8 8),Z805,Z805⟩,⟨Z1552,(R (R (R Z6821 u4 4) u68 68) u104 104),Z1552,Z1552⟩,Z2450,Z3296⟩⟩,⟨⟨⟨Z88,Z3689,Z88,Z88⟩,⟨Z1109,Z5596,Z1109,Z1109⟩,⟨Z1808,Z7004,Z1808,Z1808⟩,Z2762⟩,⟨⟨(R u27 Z518 27),Z4247,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1244,Z6038,Z1244,Z1244⟩,⟨(R u10 Z2124 10),(R Z7374 u104 104),(R u10 Z2124 10),(R u10 Z2124 10)⟩,(R u121 Z2940 121)⟩,⟨⟨Z712,(R Z4768 u8 8),Z712,Z712⟩,⟨(R u85 Z1475 85),(R (R Z6733 u4 4) u68 68),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z2354 u38 38),Z7721,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3195⟩,⟨⟨Z825,Z5077,Z825,Z825⟩,⟨(R u91 Z1597 91),(R (R Z6842 u4 4) u68 68),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 Z2519 121),Z3322⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3754,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1131 85),Z5736,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z7085,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u56 Z2810 56)⟩,⟨⟨(R u108 Z610 108),Z4464,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u10 Z1324 10),(R Z6318 u104 104),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u108 Z2197 108),(R Z7445 u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z2980 121)⟩,⟨⟨Z735,(R Z4797 u8 8),Z735,Z735⟩,⟨Z1512,(R (R Z6769 u4 4) u68 68),Z1512,Z1512⟩,⟨Z2379,Z7762,Z2379,Z2379⟩,Z3219⟩,⟨⟨Z906,Z5146,Z906,Z906⟩,⟨Z1641,(R (R Z6869 u4 4) u68 68),Z1641,Z1641⟩,(R Z2588 u116 116),Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3566,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z967 91),Z5347,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6921,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u56 (R u52 Z2653 52) 56)⟩,⟨⟨(R Z348 u69 69),Z3874,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1181,(R (R Z5956 u4 4) u68 68),Z1181,Z1181⟩,⟨(R u37 Z1959 37),(R Z7149 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u56 (R u52 Z2864 52) 56)⟩,⟨⟨Z671,Z4648,Z671,Z671⟩,⟨(R u91 Z1389 91),Z6582,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2268 108),Z7536,(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u57 Z3110 57)⟩,⟨⟨Z773,(R Z4858 u8 8),Z773,Z773⟩,⟨Z1538,(R (R Z6795 u4 4) u68 68),Z1538,Z1538⟩,⟨Z2431,Z7842,Z2431,Z2431⟩,(R u56 Z3272 56)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3637,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 Z1069 85),Z5433,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1761,(R Z6974 u104 104),Z1761,Z1761⟩,(R u101 Z2732 101)⟩,⟨⟨(R u65 Z450 65),Z4080,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1212,(R (R (R Z5999 u4 4) u68 68) u104 104),Z1212,Z1212⟩,⟨(R Z2009 u104 104),Z7340,(R Z2009 u104 104),(R Z2009 u104 104)⟩,(R u57 Z2924 57)⟩,⟨⟨Z687,(R Z4751 u8 8),Z687,Z687⟩,⟨(R u91 Z1423 91),(R (R Z6717 u4 4) u68 68),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2313 101),Z7655,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3172⟩,⟨⟨Z813,(R Z4902 u8 8),Z813,Z813⟩,⟨(R u27 Z1560 27),(R (R Z6827 u4 4) u68 68),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u108 Z2462 108),Z3303⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3696,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1114,Z5606,Z1114,Z1114⟩,⟨Z1815,(R Z7013 u104 104),Z1815,Z1815⟩,Z2796⟩,⟨⟨(R u91 Z546 91),Z4296,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1251 u120 120),Z6082,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u108 Z2145 108),Z7386,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z2944 121)⟩,⟨⟨(R Z719 u74 74),(R Z4777 u8 8),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u85 Z1487 85),(R (R Z6738 u4 4) u68 68),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2361,Z7739,Z2361,Z2361⟩,Z3199⟩,⟨⟨Z829,Z5083,Z829,Z829⟩,⟨Z1620,(R (R Z6847 u4 4) u68 68),Z1620,Z1620⟩,Z2541,Z3373⟩⟩,⟨⟨⟨Z288,Z3803,Z288,Z288⟩,⟨Z1135,Z5752,Z1135,Z1135⟩,⟨(R u101 Z1892 101),Z7093,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2821⟩,⟨⟨Z639,Z4516,Z639,Z639⟩,⟨Z1355,Z6460,Z1355,Z1355⟩,⟨(R u108 Z2205 108),(R Z7453 u104 104),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z744,(R Z4802 u8 8),Z744,Z744⟩,⟨Z1516,(R (R Z6774 u4 4) u68 68),Z1516,Z1516⟩,⟨Z2388,(R Z7773 u104 104),Z2388,Z2388⟩,Z3245⟩,⟨⟨Z918,Z5180,Z918,Z918⟩,⟨Z1645,(R (R Z6875 u4 4) u68 68),Z1645,Z1645⟩,Z2592,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3593,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z980 91),Z5376,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1712,Z6926,Z1712,Z1712⟩,(R u56 (R u52 Z2659 52) 56)⟩,⟨⟨Z381,Z3883,Z381,Z381⟩,⟨(R u85 Z1186 85),(R (R Z5972 u4 4) u68 68),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1969 37),Z7171,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u56 Z2869 56)⟩,⟨⟨Z675,Z4672,Z675,Z675⟩,⟨(R u91 Z1393 91),Z6600,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2272 108),(R Z7545 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z777,(R Z4865 u8 8),Z777,Z777⟩,⟨Z1543,(R (R Z6800 u4 4) u68 68),Z1543,Z1543⟩,Z2435,(R u56 Z3278 56)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5452,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1787,Z6986,Z1787,Z1787⟩,(R u101 Z2740 101)⟩,⟨⟨(R u10 Z475 10),Z4116,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R Z1222 u8 8),(R (R Z6018 u4 4) u68 68),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u57 Z2076 57),(R Z7354 u104 104),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 Z2932 121)⟩,⟨⟨Z691,(R Z4755 u8 8),Z691,Z691⟩,⟨(R u91 Z1427 91),(R (R Z6722 u4 4) u68 68),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2322 101),(R Z7665 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3182⟩,⟨⟨Z817,Z4949,Z817,Z817⟩,⟨(R u91 Z1580 91),(R (R (R Z6831 u4 4) u68 68) u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u108 Z2468 108),(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3721,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1123 85),Z5644,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u52 Z1821 52),Z7025,(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R Z2800 u120 120)⟩,⟨⟨(R u91 Z555 91),Z4327,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6131,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2160,(R Z7403 u104 104),Z2160,Z2160⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z723 u74 74),(R Z4785 u8 8),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1501,(R (R Z6743 u4 4) u68 68),Z1501,Z1501⟩,⟨Z2369,(R Z7745 u104 104),Z2369,Z2369⟩,Z3203⟩,⟨⟨(R u65 Z859 65),Z5110,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1628,(R (R Z6853 u4 4) u68 68),Z1628,Z1628⟩,Z2560,Z3380⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3817,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1139,Z5760,Z1139,Z1139⟩,⟨(R u101 Z1898 101),(R Z7110 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2850⟩,⟨⟨Z644,Z4544,Z644,Z644⟩,⟨(R u27 Z1363 27),Z6522,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2252 108),(R Z7465 u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z754,(R Z4810 u8 8),Z754,Z754⟩,⟨Z1520,(R (R Z6779 u4 4) u68 68),Z1520,Z1520⟩,⟨Z2403,Z7795,Z2403,Z2403⟩,Z3257⟩,⟨⟨Z924,Z5192,Z924,Z924⟩,⟨Z1649,(R (R Z6882 u4 4) u68 68),Z1649,Z1649⟩,(R u52 Z2600 52),Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1016,Z5394,Z1016,Z1016⟩,⟨(R Z1735 u38 38),(R Z6938 u104 104),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u56 (R u52 Z2665 52) 56)⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z4008 u8 8),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R u85 Z1190 85),(R (R Z5985 u4 4) u68 68),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u37 Z1973 37),(R Z7299 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u56 Z2873 56)⟩,⟨⟨Z679,Z4692,Z679,Z679⟩,⟨(R u27 Z1398 27),(R Z6622 u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2276,Z7640,Z2276,Z2276⟩,(R u121 Z3142 121)⟩,⟨⟨Z796,(R Z4880 u8 8),Z796,Z796⟩,⟨Z1548,(R (R Z6805 u4 4) u68 68),Z1548,Z1548⟩,Z2443,(R u56 Z3284 56)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3663,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5496,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1797,Z6999,Z1797,Z1797⟩,Z2753⟩,⟨⟨(R u10 Z482 10),Z4152,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1233,(R (R Z6026 u4 4) u68 68),Z1233,Z1233⟩,⟨(R u121 Z2106 121),Z7367,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2936 121)⟩,⟨⟨Z705,(R Z4761 u8 8),Z705,Z705⟩,⟨Z1446,(R (R Z6728 u4 4) u68 68),Z1446,Z1446⟩,⟨(R Z2350 u38 38),Z7679,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3188⟩,⟨⟨Z821,Z5060,Z821,Z821⟩,⟨(R u91 Z1590 91),(R (R Z6837 u4 4) u68 68),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2477,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3746,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1127 85),Z5708,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z7034,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,Z2804⟩,⟨⟨Z565,Z4428,Z565,Z565⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6258,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2191 u44 44),Z7429,(R Z2191 u44 44),(R Z2191 u44 44)⟩,(R u121 Z2976 121)⟩,⟨⟨Z729,(R Z4792 u8 8),Z729,Z729⟩,⟨Z1507,(R (R Z6764 u4 4) u68 68),Z1507,Z1507⟩,⟨Z2375,Z7756,Z2375,Z2375⟩,Z3208⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5122,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1632,(R (R (R Z6858 u4 4) u68 68) u104 104),Z1632,Z1632⟩,Z2584,Z3386⟩⟩,⟨⟨⟨(R Z323 u8 8),Z3837,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1148,Z5773,Z1148,Z1148⟩,⟨(R u101 Z1936 101),Z7128,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R Z2855 u120 120)⟩,⟨⟨Z654,Z4568,Z654,Z654⟩,⟨(R u91 Z1380 91),Z6548,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2259 108),Z7482,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R Z3075 u44 44)⟩,⟨⟨Z759,(R Z4831 u8 8),Z759,Z759⟩,⟨Z1527,(R (R Z6784 u4 4) u68 68),Z1527,Z1527⟩,⟨Z2414,(R Z7809 u104 104),Z2414,Z2414⟩,Z3262⟩,⟨⟨Z930,Z5301,Z930,Z930⟩,⟨Z1653,Z6890,Z1653,Z1653⟩,Z2639,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3539,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z935,Z5332,Z935,Z935⟩,⟨Z1658,Z6898,Z1658,Z1658⟩,Z2646⟩,⟨⟨Z334,Z3861,Z334,Z334⟩,⟨(R u85 Z1177 85),Z5872,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1941 101),Z7142,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u56 Z2861 56)⟩,⟨⟨(R Z668 u69 69),Z4596,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1385 91),(R Z6571 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2265 108),Z7526,(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R Z3100 u116 116)⟩,⟨⟨Z765,(R Z4852 u8 8),Z765,Z765⟩,⟨Z1534,(R (R Z6791 u4 4) u68 68),Z1534,Z1534⟩,⟨Z2427,Z7835,Z2427,Z2427⟩,Z3267⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1039 u68 68) u116 116),Z5416,(R (R Z1039 u68 68) u116 116),(R (R Z1039 u68 68) u116 116)⟩,⟨Z1758,Z6971,Z1758,Z1758⟩,(R u37 Z2708 37)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4044 u8 8),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u56 Z1205 56),(R (R Z5996 u4 4) u68 68),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u101 Z1998 101),Z7333,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u56 Z2879 56)⟩,⟨⟨(R u10 Z684 10),Z4728,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u27 Z1404 27),(R (R Z6713 u4 4) u68 68),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2307 101),Z7650,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3158⟩,⟨⟨Z806,(R Z4891 u8 8),Z806,Z806⟩,⟨(R u27 Z1554 27),(R (R Z6823 u4 4) u68 68),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2451,Z3297⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3690,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1111,Z5600,Z1111,Z1111⟩,⟨Z1812,Z7006,Z1812,Z1812⟩,(R u56 Z2768 56)⟩,⟨⟨(R u27 Z531 27),Z4252,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1248,Z6068,Z1248,Z1248⟩,⟨(R u10 Z2135 10),(R Z7375 u104 104),(R u10 Z2135 10),(R u10 Z2135 10)⟩,(R u121 Z2941 121)⟩,⟨⟨Z713,(R Z4769 u8 8),Z713,Z713⟩,⟨(R u85 Z1481 85),(R (R Z6734 u4 4) u68 68),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R Z2355 u38 38),(R Z7733 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3196⟩,⟨⟨Z826,Z5078,Z826,Z826⟩,⟨(R u91 Z1598 91),(R (R Z6843 u4 4) u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u121 Z2525 121),Z3323⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3756,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1132,Z5737,Z1132,Z1132⟩,⟨(R u101 Z1889 101),(R Z7087 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u56 Z2811 56)⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z4468,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨Z1329,(R Z6320 u104 104),Z1329,Z1329⟩,⟨(R u108 Z2198 108),Z7447,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u121 Z2981 121)⟩,⟨⟨Z738,(R Z4798 u8 8),Z738,Z738⟩,⟨Z1513,(R (R Z6770 u4 4) u68 68),Z1513,Z1513⟩,⟨Z2380,Z7766,Z2380,Z2380⟩,Z3231⟩,⟨⟨Z908,Z5147,Z908,Z908⟩,⟨Z1642,(R (R Z6871 u4 4) u68 68),Z1642,Z1642⟩,(R Z2589 u116 116),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3572,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z971 91),Z5349,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6922,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u56 (R u52 Z2654 52) 56)⟩,⟨⟨(R Z349 u69 69),Z3875,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1182,(R (R Z5960 u4 4) u68 68),Z1182,Z1182⟩,⟨(R u37 Z1960 37),(R Z7151 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u56 (R u52 Z2865 52) 56)⟩,⟨⟨(R u10 Z672 10),Z4652,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1390 91),Z6584,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2269 108),(R Z7540 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u57 Z3112 57)⟩,⟨⟨Z774,(R Z4861 u8 8),Z774,Z774⟩,⟨Z1539,(R (R Z6796 u4 4) u68 68),Z1539,Z1539⟩,Z2432,(R u56 Z3273 56)⟩⟩,⟨⟨⟨Z35,Z3639,Z35,Z35⟩,⟨(R u85 Z1070 85),Z5438,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1763,Z6976,Z1763,Z1763⟩,(R u101 Z2734 101)⟩,⟨⟨(R Z455 u74 74),Z4084,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u56 Z1214 56),(R (R (R Z6000 u4 4) u68 68) u104 104),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R (R Z2033 u8 8) u38 38),Z7344,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u10 Z688 10),(R Z4752 u8 8),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1424 91),(R (R Z6719 u4 4) u68 68),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2316 101),(R Z7661 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3173⟩,⟨⟨Z814,Z4906,Z814,Z814⟩,⟨(R u27 Z1565 27),(R (R Z6828 u4 4) u68 68),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2464,Z3306⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1115,Z5608,Z1115,Z1115⟩,⟨Z1817,(R Z7014 u104 104),Z1817,Z1817⟩,Z2797⟩,⟨⟨(R u91 Z548 91),Z4304,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1252 u120 120),Z6096,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u108 Z2154 108),Z7387,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z720 u74 74),(R Z4782 u8 8),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u85 Z1493 85),(R (R Z6739 u4 4) u68 68),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2362,Z7740,Z2362,Z2362⟩,Z3200⟩,⟨⟨Z830,Z5085,Z830,Z830⟩,⟨Z1621,(R (R (R Z6848 u4 4) u68 68) u104 104),Z1621,Z1621⟩,(R u52 Z2553 52),Z3375⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3805,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1136,Z5754,Z1136,Z1136⟩,⟨(R u101 Z1894 101),Z7094,(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2843⟩,⟨⟨Z640,Z4520,Z640,Z640⟩,⟨(R Z1356 u74 74),(R Z6462 u104 104),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2207,Z7460,Z2207,Z2207⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z751,(R Z4803 u8 8),Z751,Z751⟩,⟨Z1517,(R (R Z6776 u4 4) u68 68),Z1517,Z1517⟩,⟨Z2389,(R Z7775 u104 104),Z2389,Z2389⟩,Z3246⟩,⟨⟨Z920,Z5181,Z920,Z920⟩,⟨Z1646,(R (R Z6876 u4 4) u68 68),Z1646,Z1646⟩,(R Z2593 u116 116),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z982 91),Z5377,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1726,Z6931,Z1726,Z1726⟩,(R u56 (R u52 Z2660 52) 56)⟩,⟨⟨Z382,Z3886,Z382,Z382⟩,⟨(R u85 Z1187 85),(R (R Z5976 u4 4) u68 68),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1970 37),Z7172,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u56 (R u52 Z2870 52) 56)⟩,⟨⟨(R u10 Z676 10),Z4676,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1394,(R Z6606 u104 104),Z1394,Z1394⟩,⟨(R u108 Z2273 108),Z7554,(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u121 Z3136 121)⟩,⟨⟨Z783,(R Z4866 u8 8),Z783,Z783⟩,⟨Z1545,(R (R Z6801 u4 4) u68 68),Z1545,Z1545⟩,Z2437,(R u56 Z3279 56)⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3645,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5462,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1788,Z6992,Z1788,Z1788⟩,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u10 Z478 10),Z4120,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1229,(R (R Z6020 u4 4) u68 68),Z1229,Z1229⟩,⟨(R u121 Z2093 121),Z7359,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2933 121)⟩,⟨⟨Z699,(R Z4757 u8 8),Z699,Z699⟩,⟨(R u91 Z1428 91),(R (R (R Z6723 u4 4) u68 68) u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2325,Z7673,Z2325,Z2325⟩,Z3184⟩,⟨⟨Z818,Z5014,Z818,Z818⟩,⟨(R u91 Z1584 91),(R (R Z6833 u4 4) u68 68),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2471,Z3313⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3742,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u85 Z1124 85),Z5650,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u52 Z1824 52),Z7026,(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R Z2801 u120 120)⟩,⟨⟨(R u91 Z557 91),Z4332,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6138 u104 104),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2168 u74 74),Z7424,(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R u121 Z2973 121)⟩,⟨⟨Z724,(R Z4786 u8 8),Z724,Z724⟩,⟨Z1502,(R (R Z6745 u4 4) u68 68),Z1502,Z1502⟩,⟨Z2370,(R Z7746 u104 104),Z2370,Z2370⟩,Z3204⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5116,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1629,(R (R Z6854 u4 4) u68 68),Z1629,Z1629⟩,Z2573,Z3382⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3823,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1140,Z5768,Z1140,Z1140⟩,⟨(R u101 Z1899 101),Z7113,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2852⟩,⟨⟨Z647,Z4548,Z647,Z647⟩,⟨(R u27 Z1377 27),Z6536,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2254 108),(R Z7466 u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z755,(R Z4811 u8 8),Z755,Z755⟩,⟨Z1521,(R (R Z6781 u4 4) u68 68),Z1521,Z1521⟩,⟨Z2404,(R Z7803 u104 104),Z2404,Z2404⟩,Z3258⟩,⟨⟨Z925,Z5209,Z925,Z925⟩,⟨Z1650,(R (R Z6883 u4 4) u68 68),Z1650,Z1650⟩,(R u52 Z2604 52),Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3614,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1026,Z5400,Z1026,Z1026⟩,⟨Z1736,Z6940,Z1736,Z1736⟩,(R u56 (R u52 Z2666 52) 56)⟩,⟨⟨(R (R Z402 u68 68) u104 104),(R Z4012 u8 8),(R (R Z402 u68 68) u104 104),(R (R Z402 u68 68) u104 104)⟩,⟨Z1193,(R (R Z5986 u4 4) u68 68),Z1193,Z1193⟩,⟨(R u37 Z1974 37),Z7301,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u56 Z2875 56)⟩,⟨⟨Z680,Z4700,Z680,Z680⟩,⟨(R u27 Z1399 27),(R Z6626 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2278 37),Z7643,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z799 u8 8),(R Z4882 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1549,(R (R Z6818 u4 4) u68 68),Z1549,Z1549⟩,Z2444,Z3291⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3665,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1095,Z5587,Z1095,Z1095⟩,⟨Z1798,Z7000,Z1798,Z1798⟩,(R u56 Z2755 56)⟩,⟨⟨(R u10 Z484 10),Z4156,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1235,(R (R Z6027 u4 4) u68 68),Z1235,Z1235⟩,⟨(R u121 Z2109 121),Z7369,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2937 121)⟩,⟨⟨Z706,(R Z4762 u8 8),Z706,Z706⟩,⟨Z1447,(R (R Z6729 u4 4) u68 68),Z1447,Z1447⟩,⟨(R Z2351 u38 38),Z7685,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3192⟩,⟨⟨Z822,Z5061,Z822,Z822⟩,⟨(R u91 Z1591 91),(R (R Z6838 u4 4) u68 68),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u108 Z2480 108),Z3317⟩⟩,⟨⟨⟨Z247,Z3749,Z247,Z247⟩,⟨(R u85 Z1128 85),Z5710,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u37 Z1879 37),Z7036,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R Z2805 u120 120)⟩,⟨⟨(R u10 Z577 10),Z4432,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6262 u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2193 u44 44),Z7431,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z2977 121)⟩,⟨⟨Z732,(R Z4793 u8 8),Z732,Z732⟩,⟨Z1509,(R (R Z6765 u4 4) u68 68),Z1509,Z1509⟩,⟨Z2376,Z7757,Z2376,Z2376⟩,Z3209⟩,⟨⟨Z883,Z5124,Z883,Z883⟩,⟨Z1634,(R (R (R Z6860 u4 4) u68 68) u104 104),Z1634,Z1634⟩,Z2585,Z3390⟩⟩,⟨⟨⟨(R Z324 u8 8),Z3841,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1158,Z5776,Z1158,Z1158⟩,⟨(R u101 Z1937 101),(R Z7129 u104 104),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R Z2856 u120 120)⟩,⟨⟨Z657,Z4572,Z657,Z657⟩,⟨(R u91 Z1381 91),Z6552,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2260 108),Z7487,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u108 Z3090 108)⟩,⟨⟨Z760,(R Z4832 u8 8),Z760,Z760⟩,⟨Z1529,(R (R (R Z6785 u4 4) u68 68) u104 104),Z1529,Z1529⟩,⟨Z2417,(R Z7811 u104 104),Z2417,Z2417⟩,Z3263⟩,⟨⟨Z931,Z5314,Z931,Z931⟩,⟨Z1654,Z6891,Z1654,Z1654⟩,(R Z2641 u116 116),Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3540,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u27 Z938 27),Z5333,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6917,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u56 (R u52 Z2648 52) 56)⟩,⟨⟨Z336,Z3866,Z336,Z336⟩,⟨(R u85 Z1178 85),(R (R Z5953 u4 4) u68 68),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R Z1957 u104 104),Z7144,(R Z1957 u104 104),(R Z1957 u104 104)⟩,(R u56 Z2862 56)⟩,⟨⟨(R Z669 u69 69),Z4616,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1387 91),(R Z6572 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2266 108),Z7528,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3105⟩,⟨⟨Z771,(R Z4856 u8 8),Z771,Z771⟩,⟨Z1536,(R (R Z6792 u4 4) u68 68),Z1536,Z1536⟩,⟨Z2429,Z7836,Z2429,Z2429⟩,(R u56 Z3269 56)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1040 u68 68) u116 116),Z5431,(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨Z1759,Z6972,Z1759,Z1759⟩,(R Z2722 u21 21)⟩,⟨⟨(R u65 Z443 65),Z4052,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u56 Z1208 56),(R (R (R Z5997 u4 4) u68 68) u104 104),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u101 Z1999 101),(R Z7335 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z2915 57)⟩,⟨⟨Z685,(R Z4733 u8 8),Z685,Z685⟩,⟨(R u91 Z1421 91),(R (R Z6715 u4 4) u68 68),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2310 101),(R Z7652 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3166⟩,⟨⟨Z811,(R Z4892 u8 8),Z811,Z811⟩,⟨(R u27 Z1558 27),(R (R Z6824 u4 4) u68 68),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2455,Z3300⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3691,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1112,Z5601,Z1112,Z1112⟩,⟨Z1813,(R Z7010 u104 104),Z1813,Z1813⟩,(R Z2778 u38 38)⟩,⟨⟨(R u91 Z541 91),Z4276,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1249 u120 120),(R Z6070 u104 104),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u10 Z2136 10),(R Z7376 u104 104),(R u10 Z2136 10),(R u10 Z2136 10)⟩,(R u121 Z2942 121)⟩,⟨⟨Z717,(R Z4771 u8 8),Z717,Z717⟩,⟨(R u85 Z1482 85),(R (R Z6736 u4 4) u68 68),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2358,Z7735,Z2358,Z2358⟩,Z3197⟩,⟨⟨Z827,Z5081,Z827,Z827⟩,⟨Z1606,(R (R Z6845 u4 4) u68 68),Z1606,Z1606⟩,(R u121 Z2529 121),Z3339⟩⟩,⟨⟨⟨Z285,Z3757,Z285,Z285⟩,⟨Z1133,Z5750,Z1133,Z1133⟩,⟨(R u101 Z1890 101),Z7090,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u56 Z2813 56)⟩,⟨⟨Z618,Z4476,Z618,Z618⟩,⟨Z1344,Z6454,Z1344,Z1344⟩,⟨(R u108 Z2201 108),Z7448,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u121 Z2982 121)⟩,⟨⟨Z739,(R Z4799 u8 8),Z739,Z739⟩,⟨Z1514,(R (R (R Z6771 u4 4) u68 68) u104 104),Z1514,Z1514⟩,⟨Z2381,Z7767,Z2381,Z2381⟩,Z3233⟩,⟨⟨Z909,Z5152,Z909,Z909⟩,⟨Z1643,(R (R Z6872 u4 4) u68 68),Z1643,Z1643⟩,(R Z2590 u116 116),Z3434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3575,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z973 91),Z5373,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6923,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u52 Z2657 52)⟩,⟨⟨(R Z350 u69 69),Z3880,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1183,(R (R Z5966 u4 4) u68 68),Z1183,Z1183⟩,⟨(R u37 Z1961 37),Z7164,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u56 (R u52 Z2866 52) 56)⟩,⟨⟨Z673,Z4664,Z673,Z673⟩,⟨(R u91 Z1391 91),Z6590,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2270 108),(R Z7541 u104 104),(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u57 Z3116 57)⟩,⟨⟨Z775,(R Z4862 u8 8),Z775,Z775⟩,⟨Z1540,(R (R Z6797 u4 4) u68 68),Z1540,Z1540⟩,Z2433,(R u56 Z3275 56)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3641,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u85 Z1073 85),Z5441,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1765,Z6977,Z1765,Z1765⟩,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u10 Z471 10),Z4088,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u56 Z1216 56),(R (R Z6008 u4 4) u68 68),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2064,Z7347,Z2064,Z2064⟩,(R u121 Z2930 121)⟩,⟨⟨(R u10 Z689 10),(R Z4753 u8 8),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1425 91),(R (R Z6720 u4 4) u68 68),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2317 101),(R Z7662 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3174⟩,⟨⟨Z815,Z4908,Z815,Z815⟩,⟨(R u27 Z1570 27),(R (R Z6829 u4 4) u68 68),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2465,Z3309⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3718,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1117 u21 21),Z5610,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨Z1818,(R Z7015 u104 104),Z1818,Z1818⟩,Z2798⟩,⟨⟨(R u91 Z550 91),Z4308,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1253 u120 120),Z6122,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u108 Z2155 108),Z7391,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u57 Z2947 57)⟩,⟨⟨Z721,(R Z4783 u8 8),Z721,Z721⟩,⟨Z1496,(R (R (R Z6740 u4 4) u68 68) u104 104),Z1496,Z1496⟩,⟨Z2365,(R Z7742 u104 104),Z2365,Z2365⟩,Z3201⟩,⟨⟨(R u1 Z833 1),Z5089,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1622,(R (R Z6850 u4 4) u68 68),Z1622,Z1622⟩,(R u52 Z2554 52),Z3376⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3810,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1137,Z5756,Z1137,Z1137⟩,⟨(R u101 Z1895 101),Z7108,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2845⟩,⟨⟨Z642,Z4528,Z642,Z642⟩,⟨(R Z1357 u74 74),(R Z6464 u104 104),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2211,(R Z7462 u104 104),Z2211,Z2211⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z752,(R Z4806 u8 8),Z752,Z752⟩,⟨Z1518,(R (R Z6777 u4 4) u68 68),Z1518,Z1518⟩,⟨Z2392,Z7786,Z2392,Z2392⟩,Z3251⟩,⟨⟨Z921,Z5184,Z921,Z921⟩,⟨Z1647,(R (R Z6877 u4 4) u68 68),Z1647,Z1647⟩,Z2594,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3599,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z989,Z5379,Z989,Z989⟩,⟨(R Z1733 u38 38),Z6934,(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R u52 Z2662 52)⟩,⟨⟨Z387,(R Z3980 u8 8),Z387,Z387⟩,⟨(R u85 Z1188 85),(R (R Z5982 u4 4) u68 68),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1971 37),Z7296,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u56 (R u52 Z2871 52) 56)⟩,⟨⟨(R u10 Z677 10),Z4684,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u27 Z1395 27),(R Z6618 u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2274 108),Z7558,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u121 Z3137 121)⟩,⟨⟨Z784,(R Z4867 u8 8),Z784,Z784⟩,⟨Z1546,(R (R Z6803 u4 4) u68 68),Z1546,Z1546⟩,Z2438,(R u56 Z3281 56)⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3651,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5464,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1791,(R Z6993 u104 104),Z1791,Z1791⟩,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u10 Z480 10),Z4140,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1230,(R (R Z6024 u4 4) u68 68),Z1230,Z1230⟩,⟨(R u121 Z2096 121),(R Z7362 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2934 121)⟩,⟨⟨Z700,(R Z4758 u8 8),Z700,Z700⟩,⟨(R u91 Z1429 91),(R (R Z6725 u4 4) u68 68),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2329,Z7675,Z2329,Z2329⟩,Z3186⟩,⟨⟨Z819,Z5048,Z819,Z819⟩,⟨(R u91 Z1585 91),(R (R Z6834 u4 4) u68 68),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u108 Z2473 108),(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3743,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1125 85),Z5656,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u52 Z1830 52),Z7029,(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R Z2802 u120 120)⟩,⟨⟨(R u91 Z558 91),Z4363,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6158,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2170,(R Z7426 u104 104),Z2170,Z2170⟩,(R u121 Z2974 121)⟩,⟨⟨Z726,(R Z4788 u8 8),Z726,Z726⟩,⟨Z1504,(R (R Z6746 u4 4) u68 68),Z1504,Z1504⟩,⟨Z2371,(R Z7747 u104 104),Z2371,Z2371⟩,Z3206⟩,⟨⟨(R u65 Z866 65),Z5117,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1630,(R (R Z6855 u4 4) u68 68),Z1630,Z1630⟩,Z2574,Z3384⟩⟩,⟨⟨⟨Z300,Z3830,Z300,Z300⟩,⟨Z1141,Z5769,Z1141,Z1141⟩,⟨(R u101 Z1901 101),Z7115,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R Z2853 u120 120)⟩,⟨⟨Z648,Z4556,Z648,Z648⟩,⟨(R u91 Z1378 91),(R Z6537 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2255 108),(R Z7467 u104 104),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z757,(R Z4827 u8 8),Z757,Z757⟩,⟨Z1524,(R (R Z6782 u4 4) u68 68),Z1524,Z1524⟩,⟨Z2406,(R Z7805 u104 104),Z2406,Z2406⟩,Z3259⟩,⟨⟨Z928,Z5215,Z928,Z928⟩,⟨Z1651,Z6887,Z1651,Z1651⟩,Z2632,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1036 u68 68),Z5402,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R Z1737 u38 38),Z6941,(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2700⟩,⟨⟨(R Z403 u104 104),(R Z4016 u8 8),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1194,(R (R Z5987 u4 4) u68 68),Z1194,Z1194⟩,⟨(R u101 Z1995 101),(R Z7312 u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u56 (R u52 Z2876 52) 56)⟩,⟨⟨Z681,Z4704,Z681,Z681⟩,⟨(R u27 Z1400 27),(R Z6628 u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2285 37),(R Z7644 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z801 u8 8),(R Z4886 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1550,(R (R Z6819 u4 4) u68 68),Z1550,Z1550⟩,Z2445,Z3293⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3666,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1106,Z5591,Z1106,Z1106⟩,⟨Z1799,(R Z7001 u104 104),Z1799,Z1799⟩,(R u56 Z2757 56)⟩,⟨⟨(R u10 Z485 10),Z4164,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1239,(R (R Z6028 u4 4) u68 68),Z1239,Z1239⟩,⟨Z2112,(R Z7371 u104 104),Z2112,Z2112⟩,(R u121 Z2938 121)⟩,⟨⟨Z707,(R Z4765 u8 8),Z707,Z707⟩,⟨(R Z1469 u21 21),(R (R Z6730 u4 4) u68 68),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2352,Z7688,Z2352,Z2352⟩,Z3193⟩,⟨⟨Z823,Z5071,Z823,Z823⟩,⟨(R u91 Z1592 91),(R (R Z6839 u4 4) u68 68),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2485 u104 104),Z3319⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3750,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1129 85),Z5732,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u37 Z1881 37),Z7070,(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z2806⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4436,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6264 u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2194 u44 44),Z7432,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 Z2978 121)⟩,⟨⟨Z733,(R Z4794 u8 8),Z733,Z733⟩,⟨Z1510,(R (R Z6767 u4 4) u68 68),Z1510,Z1510⟩,⟨Z2377,Z7758,Z2377,Z2377⟩,Z3210⟩,⟨⟨Z904,Z5126,Z904,Z904⟩,⟨Z1635,(R (R (R Z6861 u4 4) u68 68) u104 104),Z1635,Z1635⟩,Z2586,Z3412⟩⟩,⟨⟨⟨Z326,Z3854,Z326,Z326⟩,⟨(R Z1170 u21 21),Z5780,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1938 101),Z7134,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R Z2857 u120 120)⟩,⟨⟨Z660,Z4580,Z660,Z660⟩,⟨(R u91 Z1382 91),Z6564,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2261 108),Z7503,(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3091⟩,⟨⟨Z761,(R Z4836 u8 8),Z761,Z761⟩,⟨Z1530,(R (R Z6787 u4 4) u68 68),Z1530,Z1530⟩,⟨Z2418,(R Z7816 u104 104),Z2418,Z2418⟩,Z3264⟩,⟨⟨Z932,Z5317,Z932,Z932⟩,⟨Z1655,Z6892,Z1655,Z1655⟩,(R Z2642 u116 116),Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3550,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z954 27),Z5342,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6920,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u56 (R u52 Z2652 52) 56)⟩,⟨⟨(R Z347 u69 69),Z3868,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1180,(R (R Z5955 u4 4) u68 68),Z1180,Z1180⟩,⟨Z1958,(R Z7146 u104 104),Z1958,Z1958⟩,(R u56 Z2863 56)⟩,⟨⟨(R Z670 u69 69),Z4620,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1388 91),Z6580,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2267 108),(R Z7531 u104 104),(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u57 Z3106 57)⟩,⟨⟨Z772,(R Z4857 u8 8),Z772,Z772⟩,⟨Z1537,(R (R Z6794 u4 4) u68 68),Z1537,Z1537⟩,⟨Z2430,Z7840,Z2430,Z2430⟩,Z3271⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3635,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1041 u68 68) u116 116),Z5432,(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨Z1760,Z6973,Z1760,Z1760⟩,(R u101 Z2729 101)⟩,⟨⟨(R u65 Z447 65),Z4072,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u56 Z1210 56),(R (R (R Z5998 u4 4) u68 68) u104 104),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u101 Z2000 101),Z7337,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 Z2917 57)⟩,⟨⟨Z686,(R Z4740 u8 8),Z686,Z686⟩,⟨(R u91 Z1422 91),(R (R Z6716 u4 4) u68 68),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2311 101),Z7654,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3168⟩,⟨⟨Z812,(R Z4901 u8 8),Z812,Z812⟩,⟨(R u27 Z1559 27),(R (R Z6826 u4 4) u68 68),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R Z2460 u44 44),Z3302⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3692,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1113,Z5603,Z1113,Z1113⟩,⟨Z1814,(R Z7011 u104 104),Z1814,Z1814⟩,Z2784⟩,⟨⟨(R u91 Z544 91),Z4292,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1250 u120 120),(R Z6072 u104 104),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u108 Z2144 108),Z7385,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z718 u74 74),(R Z4776 u8 8),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1483,(R (R Z6737 u4 4) u68 68),Z1483,Z1483⟩,⟨Z2359,Z7736,Z2359,Z2359⟩,Z3198⟩,⟨⟨Z828,Z5082,Z828,Z828⟩,⟨Z1618,(R (R Z6846 u4 4) u68 68),Z1618,Z1618⟩,Z2537,Z3372⟩⟩,⟨⟨⟨Z287,Z3760,Z287,Z287⟩,⟨Z1134,Z5751,Z1134,Z1134⟩,⟨(R u101 Z1891 101),Z7092,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u56 Z2815 56)⟩,⟨⟨Z621,Z4512,Z621,Z621⟩,⟨(R Z1354 u74 74),Z6456,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u108 Z2203 108),Z7451,(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z2998⟩,⟨⟨Z742,(R Z4800 u8 8),Z742,Z742⟩,⟨Z1515,(R (R Z6773 u4 4) u68 68),Z1515,Z1515⟩,⟨Z2382,(R Z7771 u104 104),Z2382,Z2382⟩,Z3239⟩,⟨⟨Z913,Z5154,Z913,Z913⟩,⟨Z1644,(R (R Z6873 u4 4) u68 68),Z1644,Z1644⟩,(R Z2591 u116 116),Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3589,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z977 91),Z5375,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6924 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u56 (R u52 Z2658 52) 56)⟩,⟨⟨(R Z352 u69 69),Z3881,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1184,(R (R Z5968 u4 4) u68 68),Z1184,Z1184⟩,⟨(R u37 Z1962 37),Z7165,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u56 Z2867 56)⟩,⟨⟨Z674,Z4668,Z674,Z674⟩,⟨(R u91 Z1392 91),Z6598,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2271 108),(R Z7543 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u57 Z3118 57)⟩,⟨⟨Z776,(R Z4863 u8 8),Z776,Z776⟩,⟨Z1542,(R (R (R Z6798 u4 4) u68 68) u104 104),Z1542,Z1542⟩,Z2434,Z3277⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3642,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 Z1077 85),Z5443,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1786,Z6983,Z1786,Z1786⟩,(R u101 Z2738 101)⟩,⟨⟨(R u10 Z472 10),Z4096,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u56 Z1219 56),(R (R Z6010 u4 4) u68 68),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u57 Z2067 57),Z7353,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u10 Z690 10),(R Z4754 u8 8),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1426 91),(R (R Z6721 u4 4) u68 68),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2320 101),(R Z7664 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3178⟩,⟨⟨Z816,Z4947,Z816,Z816⟩,⟨(R u27 Z1571 27),(R (R Z6830 u4 4) u68 68),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u108 Z2467 108),(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3719,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1122 85),Z5636,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1819,Z7022,Z1819,Z1819⟩,Z2799⟩,⟨⟨(R u91 Z554 91),Z4319,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6130,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2157 108),Z7396,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z722 u74 74),(R Z4784 u8 8),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1500,(R (R Z6742 u4 4) u68 68),Z1500,Z1500⟩,⟨Z2367,(R Z7743 u104 104),Z2367,Z2367⟩,Z3202⟩,⟨⟨(R u1 Z840 1),Z5091,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1626,(R (R Z6851 u4 4) u68 68),Z1626,Z1626⟩,(R u52 Z2557 52),Z3378⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3816,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1138,Z5758,Z1138,Z1138⟩,⟨(R u101 Z1896 101),Z7109,(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2849⟩,⟨⟨Z643,Z4536,Z643,Z643⟩,⟨(R Z1358 u74 74),Z6474,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2222,(R Z7463 u104 104),Z2222,Z2222⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z753,(R Z4807 u8 8),Z753,Z753⟩,⟨Z1519,(R (R Z6778 u4 4) u68 68),Z1519,Z1519⟩,⟨Z2401,Z7788,Z2401,Z2401⟩,Z3252⟩,⟨⟨Z922,Z5186,Z922,Z922⟩,⟨Z1648,(R (R Z6881 u4 4) u68 68),Z1648,Z1648⟩,(R u52 Z2597 52),Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3603,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u52 Z1002 52),Z5380,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R Z1734 u38 38),Z6935,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u56 (R u52 Z2664 52) 56)⟩,⟨⟨Z393,(R Z4000 u8 8),Z393,Z393⟩,⟨(R u85 Z1189 85),(R (R Z5984 u4 4) u68 68),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z1972 37),Z7297,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u56 (R u52 Z2872 52) 56)⟩,⟨⟨(R u10 Z678 10),Z4688,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u27 Z1397 27),(R Z6620 u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2275 108),Z7565,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u121 Z3138 121)⟩,⟨⟨Z787,(R Z4876 u8 8),Z787,Z787⟩,⟨Z1547,(R (R Z6804 u4 4) u68 68),Z1547,Z1547⟩,Z2439,(R u56 Z3282 56)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3661,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5466,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1796,Z6995,Z1796,Z1796⟩,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u10 Z481 10),Z4148,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1232,(R (R Z6025 u4 4) u68 68),Z1232,Z1232⟩,⟨(R u121 Z2102 121),Z7365,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2935 121)⟩,⟨⟨Z701,(R Z4759 u8 8),Z701,Z701⟩,⟨(R u91 Z1430 91),(R (R Z6726 u4 4) u68 68),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2341,Z7676,Z2341,Z2341⟩,Z3187⟩,⟨⟨Z820,Z5058,Z820,Z820⟩,⟨(R u91 Z1586 91),(R (R Z6836 u4 4) u68 68),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u108 Z2474 108),(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3745,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1126 85),Z5661,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u108 Z1846 108),Z7030,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R Z2803 u120 120)⟩,⟨⟨Z560,Z4384,Z560,Z560⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6246,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2181,Z7428,Z2181,Z2181⟩,(R u121 Z2975 121)⟩,⟨⟨Z728,(R Z4789 u8 8),Z728,Z728⟩,⟨Z1505,(R (R Z6747 u4 4) u68 68),Z1505,Z1505⟩,⟨Z2374,Z7754,Z2374,Z2374⟩,Z3207⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5120,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1631,(R (R (R Z6857 u4 4) u68 68) u104 104),Z1631,Z1631⟩,Z2577,Z3385⟩⟩,⟨⟨⟨(R Z322 u8 8),Z3835,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1147,Z5771,Z1147,Z1147⟩,⟨(R u101 (R Z1904 u69 69) 101),Z7118,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R Z2854 u120 120)⟩,⟨⟨Z650,Z4564,Z650,Z650⟩,⟨(R u91 Z1379 91),(R Z6538 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2257 108),Z7478,(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z758,(R Z4828 u8 8),Z758,Z758⟩,⟨Z1526,(R (R Z6783 u4 4) u68 68),Z1526,Z1526⟩,⟨Z2409,(R Z7807 u104 104),Z2409,Z2409⟩,Z3260⟩,⟨⟨Z929,Z5216,Z929,Z929⟩,⟨Z1652,Z6889,Z1652,Z1652⟩,Z2633,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3619,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1037 u116 116),Z5405,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1754,Z6947,Z1754,Z1754⟩,(R u37 Z2703 37)⟩,⟨⟨(R (R Z404 u68 68) u104 104),(R Z4028 u8 8),(R (R Z404 u68 68) u104 104),(R (R Z404 u68 68) u104 104)⟩,⟨Z1199,(R (R Z5988 u4 4) u68 68),Z1199,Z1199⟩,⟨(R u101 Z1996 101),Z7314,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u56 (R u52 Z2877 52) 56)⟩,⟨⟨(R u10 Z682 10),Z4708,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u27 Z1401 27),Z6678,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2291 37),Z7647,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z803 u8 8),(R Z4887 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1551,(R (R Z6820 u4 4) u68 68),Z1551,Z1551⟩,Z2449,Z3294⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3670,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨Z1107,Z5593,Z1107,Z1107⟩,⟨Z1801,Z7003,Z1801,Z1801⟩,Z2758⟩,⟨⟨Z512,Z4216,Z512,Z512⟩,⟨Z1241,Z6030,Z1241,Z1241⟩,⟨Z2117,(R Z7372 u104 104),Z2117,Z2117⟩,(R u121 Z2939 121)⟩,⟨⟨Z711,(R Z4766 u8 8),Z711,Z711⟩,⟨Z1470,(R (R Z6732 u4 4) u68 68),Z1470,Z1470⟩,⟨(R Z2353 u38 38),Z7699,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3194⟩,⟨⟨Z824,Z5075,Z824,Z824⟩,⟨(R u91 Z1596 91),(R (R (R Z6840 u4 4) u68 68) u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u121 Z2516 121),Z3321⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3752,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1130 85),Z5735,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u37 Z1885 37),Z7083,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u56 Z2808 56)⟩,⟨⟨(R u108 Z598 108),Z4444,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1307,Z6282,Z1307,Z1307⟩,⟨(R Z2195 u44 44),Z7438,(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u121 Z2979 121)⟩,⟨⟨Z734,(R Z4796 u8 8),Z734,Z734⟩,⟨Z1511,(R (R Z6768 u4 4) u68 68),Z1511,Z1511⟩,⟨Z2378,Z7760,Z2378,Z2378⟩,Z3211⟩,⟨⟨Z905,Z5145,Z905,Z905⟩,⟨Z1640,(R (R (R Z6862 u4 4) u68 68) u104 104),Z1640,Z1640⟩,Z2587,Z3413⟩⟩,⟨⟨⟨Z331,Z3858,Z331,Z331⟩,⟨(R u85 Z1175 85),Z5850,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1939 101),(R Z7137 u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2858⟩,⟨⟨(R Z665 u69 69),Z4584,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1383 91),(R Z6569 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2263 108),(R Z7504 u104 104),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u108 Z3094 108)⟩,⟨⟨Z763,(R Z4849 u8 8),Z763,Z763⟩,⟨Z1532,(R (R Z6788 u4 4) u68 68),Z1532,Z1532⟩,⟨Z2420,(R Z7817 u104 104),Z2420,Z2420⟩,Z3265⟩,⟨⟨Z933,Z5319,Z933,Z933⟩,⟨Z1656,(R Z6893 u104 104),Z1656,Z1656⟩,(R Z2644 u116 116),Z3530⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30623 ok30623)
