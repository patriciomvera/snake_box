import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s34773 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16980517057) (lf 57349) (lf 57349)) (node (lf 15100813465) (lf 963877534184423468) (lf 15100813465) (lf 15100813465)) (node (lf 9298023808194401697948) (lf 1080958476622889004) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9298167940976811344028) (lf 120957285662756) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 11342651529) (lf 3211569) (lf 11342651529) (lf 11342651529)) (node (lf 97318121808009) (lf 116561319755860) (lf 97318121808009) (lf 97318121808009)) (node (lf 8412670172896167502018) (lf 6936615357632695353352) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 64328745918501) (lf 129752707727386) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 10671562903) (lf 3293533) (lf 10671562903) (lf 10671562903)) (node (lf 855780697969049742) (lf 9371657643955939688476) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 15906513101) (lf 114358605185036) (lf 15906513101) (lf 15906513101)) (node (lf 68726792429613) (lf 8707800048277673082928) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1302559) (lf 878297595049787416) (lf 1302559) (lf 1302559)) (node (lf 8120639513) (lf 7379454321087469649950) (lf 8120639513) (lf 8120639513)) (node (lf 1540282755446358038) (lf 7231817309306648477710) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 16443416757))) (node (node (node (lf 1597575) (lf 3178761) (lf 1597575) (lf 1597575)) (node (lf 55528894308389) (lf 1035935128356700206) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575583) (lf 9298167915131978907694) (lf 12953575583) (lf 12953575583)) (node (lf 140202699612319) (lf 122058407919676) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 9961593097067773902854) (lf 3506491) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 128655344124076) (lf 1080989267981631588) (lf 128655344124076) (lf 128655344124076)) (node (lf 8486430125394151096454) (lf 122054918258696) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369543845) (lf 8707755003485306273824) (lf 15369543845) (lf 15369543845))) (node (node (lf 1261038684137005064) (lf 3359079) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 11216124835161333661736) (lf 8412490002516081475612) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14966989007) (lf 8707583855704349605900) (lf 14966989007) (lf 14966989007)) (node (lf 9298240007368016167084) (lf 8707800059272789360708) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 86441664369572614550798358) (lf 878307490923020316) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819325083) (lf 8855337962174994251806) (lf 12819325083) (lf 12819325083)) (node (lf 14430052505) (lf 8707655914397899292686) (lf 14430052505) (lf 14430052505)) (lf 16980598971))) (node (node (node (lf 13221601413) (lf 3391763) (lf 13221601413) (lf 13221601413)) (node (lf 8412490009117514285188) (lf 900827140340645946) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11806208975238511067168) (lf 8265042170506912530496) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1585320401323032608) (lf 129756331606096) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 14027202703) (lf 3293509) (lf 14027202703) (lf 14027202703)) (node (lf 11879686285) (lf 8264852997332330070040) (lf 11879686285) (lf 11879686285)) (node (lf 114912455614601) (lf 8117360100739585015816) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175128777) (lf 103365099356196) (lf 16175128777) (lf 16175128777))) (node (node (lf 120409073901723) (lf 3482023) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363716799950966136868) (lf 7822257242551085383708) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 15101206733) (lf 103363488743436) (lf 15101206733) (lf 15101206733)) (node (lf 1974481) (lf 129755660517446) (lf 1974481) (lf 1974481))) (node (node (lf 122608365592719) (lf 900827138461597726) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738221912093) (lf 7379562412976084877352) (lf 35738221912093) (lf 35738221912093)) (node (lf 6376087635) (lf 8707800029585975410702) (lf 6376087635) (lf 6376087635)) (lf 16980599005))) (node (node (node (lf 10134610055) (lf 3211553) (lf 10134610055) (lf 10134610055)) (node (lf 15503515783) (lf 1080971125838446656) (lf 15503515783) (lf 15503515783)) (node (lf 7121298999747529801888) (lf 9298185950421209350228) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1843361) (lf 96767358402586) (lf 1843361) (lf 1843361))) (node (node (lf 936845490254872712) (lf 3293521) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 130303739076749) (lf 8855337958876459368472) (lf 130303739076749) (lf 130303739076749)) (node (lf 647179) (lf 8707854069482969071624) (lf 647179) (lf 647179)) (node (lf 1630370142566047842) (lf 122056797306916) (lf 1630370142566047842) (lf 1630370142566047842))) (node (node (lf 51131384569869) (lf 3375485) (lf 51131384569869) (lf 51131384569869)) (node (lf 1515687) (lf 8265105201110486532124) (lf 1515687) (lf 1515687)) (node (lf 8043744303020015894674) (lf 129751768203276) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2007157)) (node (node (lf 53330676293661) (lf 954870334661230632) (lf 53330676293661) (lf 53330676293661)) (node (lf 139100906021045) (lf 8855274919476792344620) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332555816989) (lf 129752707727386) (lf 53332555816989) (lf 53332555816989)) (lf 2089087)))) (node (node (node (node (lf 548869) (lf 139654890127552) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 1080971124496269356) (lf 1335331) (lf 1335331)) (node (lf 4362592315) (lf 1144008871808794668) (lf 4362592315) (lf 4362592315)) (node (lf 1826911) (lf 103365904662576) (lf 1826911) (lf 1826911))) (node (node (lf 106507) (lf 3391797) (lf 106507) (lf 106507)) (node (lf 11342749833) (lf 1026938375871692886) (lf 11342749833) (lf 11342749833)) (node (lf 8412670172895966150788) (lf 8190993954647226564616) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13134604253569890156580) (lf 8191147090228696973344) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 14429642899) (lf 3318163) (lf 14429642899) (lf 14429642899)) (node (lf 62125695688749) (lf 7379454319987958022172) (lf 62125695688749) (lf 62125695688749)) (node (lf 13758931085) (lf 1146892) (lf 13758931085) (lf 13758931085)) (node (lf 13429788191944845590572) (lf 120958090969136) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 18144022421519) (lf 1008913529116033048) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953526441) (lf 8264916051025648255006) (lf 12953526441) (lf 12953526441)) (node (lf 14430134471) (lf 87970459942926) (lf 14430134471) (lf 14430134471)) (lf 25233924152))) (node (node (node (lf 873787397950718084) (lf 3178765) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274414894044026257412) (lf 878304193998700596) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325179) (lf 9297996781644673400884) (lf 17114325179) (lf 17114325179)) (node (lf 9371954918371161194654) (lf 114362363281476) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 11745353871) (lf 3350935) (lf 11745353871) (lf 11745353871)) (node (lf 33538393350181) (lf 126456924405862) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535120453701) (lf 8707556831907562078216) (lf 44535120453701) (lf 44535120453701)) (node (lf 134705543946405) (lf 120957017227296) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 12416458905) (lf 3506535) (lf 12416458905) (lf 12416458905)) (node (lf 132503030849705) (lf 9371720694350722990108) (lf 132503030849705) (lf 132503030849705)) (node (lf 14966972559) (lf 7674584201973245181964) (lf 14966972559) (lf 14966972559)) (node (lf 9298240007367613317292) (lf 120959433146436) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 88521357615247) (lf 1026927927893983260) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738222026805) (lf 1008893186003435550) (lf 35738222026805) (lf 35738222026805)) (node (lf 15101141145) (lf 103363622961166) (lf 15101141145) (lf 15101141145)) (lf 16846119099))) (node (node (node (lf 1006706695) (lf 3408153) (lf 1006706695) (lf 1006706695)) (node (lf 1368103) (lf 1026927929907249210) (lf 1368103) (lf 1368103)) (node (lf 12953575613) (lf 900825486644019264) (lf 12953575613) (lf 12953575613)) (node (lf 15101321425) (lf 129757271130206) (lf 15101321425) (lf 15101321425))) (node (node (lf 11879587981) (lf 3227975) (lf 11879587981) (lf 11879587981)) (node (lf 15906218149) (lf 8264898033328603856920) (lf 15906218149) (lf 15906218149)) (node (lf 14027399365) (lf 7305757404690416893960) (lf 14027399365) (lf 14027399365)) (node (lf 16175112361) (lf 8707745998485074772004) (lf 16175112361) (lf 16175112361))) (node (node (lf 981886983818403986) (lf 3473779) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 134702859460773) (lf 837755300651417628) (lf 134702859460773) (lf 134702859460773)) (node (lf 16175079633) (lf 7674737324360576057356) (lf 16175079633) (lf 16175079633)) (node (lf 958547) (lf 8707863116264642429008) (lf 958547) (lf 958547))) (node (node (lf 8191210140627843104910) (lf 1026927928028200990) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723570810925) (lf 9298059825442386935848) (lf 68723570810925) (lf 68723570810925)) (node (lf 14967087323) (lf 120955809267726) (lf 14967087323) (lf 14967087323)) (lf 139105067049149))) (node (node (node (lf 13356032135) (lf 3227941) (lf 13356032135) (lf 13356032135)) (node (lf 26940786663433) (lf 954873085252239432) (lf 26940786663433) (lf 26940786663433)) (node (lf 680003) (lf 1035951067651424352) (lf 680003) (lf 680003)) (node (lf 6778806307) (lf 8191237158922709663770) (lf 6778806307) (lf 6778806307))) (node (node (lf 1234031379621265427) (lf 3473749) (lf 1234031379621265427) (lf 1234031379621265427)) (node (lf 26941189316623) (lf 1080947481506611224) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679555) (lf 129751499767816) (lf 1679555) (lf 1679555)) (node (lf 1925347) (lf 7674728336952530599984) (lf 1925347) (lf 1925347))) (node (node (lf 103914386186381) (lf 3539325) (lf 103914386186381) (lf 103914386186381)) (node (lf 1368215) (lf 1008892086491807772) (lf 1368215) (lf 1368215)) (node (lf 12544308438262509879364) (lf 96766553096206) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 8121131061)) (node (node (lf 10625756967207516225564) (lf 1080956277062393896) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557138605) (lf 8855301941074556616748) (lf 106115557138605) (lf 106115557138605)) (node (lf 68725987057693) (lf 103364830920736) (lf 68725987057693) (lf 68725987057693)) (lf 1720444884831944766)))) (node (node (node (node (lf 548899) (lf 3162371) (lf 548899) (lf 548899)) (node (lf 1368227) (lf 1144021519279570988) (lf 1368227) (lf 1368227)) (node (lf 4228341807) (lf 8265006131814288850990) (lf 4228341807) (lf 4228341807)) (node (lf 69825364418591) (lf 120958090969136) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 1206980094170578948) (lf 3522869) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 6789194545579406164104) (lf 1144031966183538774) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 98531217821735768226848834) (lf 87970057289736) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 130307497681093) (lf 8117414157129253093408) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 7895918115861830975622) (lf 3490145) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737416605737) (lf 8855193845887406506012) (lf 35737416605737) (lf 35737416605737)) (node (lf 1695823) (lf 8117261023746805940236) (lf 1695823) (lf 1695823)) (node (lf 130307900350637) (lf 7305793462074738245692) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 52231030448159) (lf 1135014318682636312) (lf 52231030448159) (lf 52231030448159)) (node (lf 1531963) (lf 810734802398773278) (lf 1531963) (lf 1531963)) (node (lf 14430036119) (lf 7305649321597894688782) (lf 14430036119) (lf 14430036119)) (lf 8389615707))) (node (node (node (lf 4630585349) (lf 3293453) (lf 4630585349) (lf 4630585349)) (node (lf 99517413531813) (lf 1008913530995081268) (lf 99517413531813) (lf 99517413531813)) (node (lf 1581121) (lf 8855446060660679245876) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 1605700) (lf 1843297) (lf 1843297))) (node (node (lf 10805698701) (lf 3473729) (lf 10805698701) (lf 10805698701)) (node (lf 59927477755949) (lf 1144046259834699888) (lf 59927477755949) (lf 59927477755949)) (node (lf 1477220814650114056) (lf 6936714436824497684488) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1612345298024710182) (lf 7231916400593078714404) (lf 1612345298024710182) (lf 1612345298024710182))) (node (node (lf 17044376608787) (lf 3195245) (lf 17044376608787) (lf 17044376608787)) (node (lf 11879686313) (lf 7822203199355556839452) (lf 11879686313) (lf 11879686313)) (node (lf 62128917192777) (lf 6936768482219049484300) (lf 62128917192777) (lf 62128917192777)) (node (lf 202317723697200) (lf 8117504250012521594950) (lf 202317723697200) (lf 202317723697200))) (node (node (lf 122606352326807) (lf 1135014318951071772) (lf 122606352326807) (lf 122606352326807)) (node (lf 33539064504365) (lf 8412490009113151242280) (lf 33539064504365) (lf 33539064504365)) (node (lf 117661972889752) (lf 8707745986390446866446) (lf 117661972889752) (lf 117661972889752)) (lf 68727329366109))) (node (node (node (lf 1543626759) (lf 3162395) (lf 1543626759) (lf 1543626759)) (node (lf 11342766243) (lf 1144021520219095098) (lf 11342766243) (lf 11342766243)) (node (lf 106115557171361) (lf 1144019866925072448) (lf 106115557171361) (lf 106115557171361)) (node (lf 15101321377) (lf 8117288053041151606810) (lf 15101321377) (lf 15101321377))) (node (node (lf 14027071625) (lf 3490121) (lf 14027071625) (lf 14027071625)) (node (lf 103915728511141) (lf 7379481339386699038744) (lf 103915728511141) (lf 103915728511141)) (node (lf 13490495625) (lf 8707745983091911983112) (lf 13490495625) (lf 13490495625)) (node (lf 131956832239784) (lf 8707755005684329529380) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 33537319477275) (lf 3408249) (lf 33537319477275) (lf 33537319477275)) (node (lf 134152768102564) (lf 8855301932278463594524) (lf 134152768102564) (lf 134152768102564)) (node (lf 6107603027) (lf 8117504218126684389388) (lf 6107603027) (lf 6107603027)) (node (lf 1666398940121808978) (lf 129757136912476) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 18144022470681) (lf 1135014319085289502) (lf 18144022470681) (lf 18144022470681)) (node (lf 95509714816837451367415836) (lf 9298167911833444024360) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 14967070931) (lf 87971265249306) (lf 14967070931) (lf 14967070931)) (lf 16980484317))) (node (node (node (lf 40134926082057) (lf 3424553) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339370061833) (lf 1035937878545055816) (lf 31339370061833) (lf 31339370061833)) (node (lf 1728707) (lf 1144039658134372452) (lf 1728707) (lf 1728707)) (node (lf 15772475619) (lf 8707755000186771390490) (lf 15772475619) (lf 15772475619))) (node (node (lf 115459056910483) (lf 3408215) (lf 115459056910483) (lf 115459056910483)) (node (lf 1360121175480778766) (lf 7379409283991684235292) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 1794255) (lf 78074720927756) (lf 1794255) (lf 1794255)) (node (lf 68727060930667) (lf 107763951239216) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 121506840682637) (lf 3441023) (lf 121506840682637) (lf 121506840682637)) (node (lf 3825639465) (lf 9298185919634883772444) (lf 3825639465) (lf 3825639465)) (node (lf 14295916741) (lf 114358739402766) (lf 14295916741) (lf 14295916741)) (lf 7852564565)) (node (node (lf 10805829785) (lf 1144021519011135528) (lf 10805829785) (lf 10805829785)) (node (lf 139101174472877) (lf 8412670155297269645356) (lf 139101174472877) (lf 139101174472877)) (node (lf 12839492374438441861148) (lf 120957017227296) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 140204511576254)))) (node (node (node (node (lf 1335429) (lf 3326211) (lf 1335429) (lf 1335429)) (node (lf 55528088969251) (lf 900827139535339566) (lf 55528088969251) (lf 55528088969251)) (node (lf 8523341871) (lf 900815591039369262) (lf 8523341871) (lf 8523341871)) (node (lf 105785658228184424395685918) (lf 107764756545596) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 11611119757) (lf 3506487) (lf 11611119757) (lf 11611119757)) (node (lf 12550791331) (lf 1080987068958376032) (lf 12550791331) (lf 12550791331)) (node (lf 98531217821735768159698950) (lf 107761266884616) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676933) (lf 8707745996286051516448) (lf 15906676933) (lf 15906676933))) (node (node (lf 1261025489527685128) (lf 3391845) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 11215908654132681343016) (lf 6420241642551826022428) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6375989319) (lf 6936696424625011425292) (lf 6375989319) (lf 6375989319)) (node (lf 139104127590605) (lf 120958896275516) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 52228882915343) (lf 878296495806578716) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819341499) (lf 8265006123018195828766) (lf 12819341499) (lf 12819341499)) (node (lf 14430150857) (lf 8707601871202370748430) (lf 14430150857) (lf 14430150857)) (lf 8255266875))) (node (node (node (lf 9463472261) (lf 3244303) (lf 9463472261) (lf 9463472261)) (node (lf 125906229502117) (lf 107214464286772) (lf 125906229502117) (lf 125906229502117)) (node (lf 35737953509409) (lf 864793391090106426) (lf 35737953509409) (lf 35737953509409)) (node (lf 53332555735073) (lf 129755660517446) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 11879440521) (lf 3178821) (lf 11879440521) (lf 11879440521)) (node (lf 59926403915789) (lf 6198817661073102192664) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490512069) (lf 90169080578056) (lf 13490512069) (lf 13490512069)) (node (lf 127008761233574) (lf 96768029491236) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 85232590957988797898440714) (lf 3285391) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16174686377) (lf 8855220867485170778140) (lf 16174686377) (lf 16174686377)) (node (lf 1513271053890756686) (lf 96766418878476) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16175177937) (lf 8707854103567829532742) (lf 16175177937) (lf 16175177937))) (node (node (lf 87421577519247) (lf 878297595452440606) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570860061) (lf 8855247895680004816936) (lf 68723570860061) (lf 68723570860061)) (node (lf 6376104027) (lf 8191246159524894654478) (lf 6376104027) (lf 6376104027)) (lf 14020088513050675216444))) (node (node (node (lf 9597689991) (lf 3440927) (lf 9597689991) (lf 9597689991)) (node (lf 11745419427) (lf 1008913531800387648) (lf 11745419427) (lf 11745419427)) (node (lf 12953559201) (lf 9298239987019668127816) (lf 12953559201) (lf 12953559201)) (node (lf 15101305041) (lf 7305649328194964455450) (lf 15101305041) (lf 15101305041))) (node (node (lf 936836692953890952) (lf 3178833) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 130304812916909) (lf 7379562404179991855128) (lf 130304812916909) (lf 130304812916909)) (node (lf 1646729) (lf 108860778528776) (lf 1646729) (lf 1646729)) (node (lf 131956697792680) (lf 114360215797796) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 51131384569883) (lf 3506553) (lf 51131384569883) (lf 51131384569883)) (node (lf 516135) (lf 8412670146501176623132) (lf 516135) (lf 516135)) (node (lf 14295916691) (lf 8707854071681992327180) (lf 14295916691) (lf 14295916691)) (lf 2056419)) (node (node (lf 53328528793625) (lf 878300894658461736) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557187741) (lf 7379481350381815316524) (lf 106115557187741) (lf 106115557187741)) (node (lf 16846119067) (lf 107762474844186) (lf 16846119067) (lf 16846119067)) (lf 139104664527037))) (node (node (node (lf 9740205152083657170950) (lf 3359023) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 92919941079177) (lf 1144024269602144328) (lf 92919941079177) (lf 92919941079177)) (node (lf 11953868501719538221060) (lf 78074452492296) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 59930162520133) (lf 8707854079378573721626) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 2080563219) (lf 3539287) (lf 2080563219) (lf 2080563219)) (node (lf 97318524477583) (lf 8412426952121298173980) (lf 97318524477583) (lf 97318524477583)) (node (lf 1925339) (lf 96766418878476) (lf 1925339) (lf 1925339)) (node (lf 68726792478765) (lf 8707755012281399296048) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 990879889489084556) (lf 107212852920331) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362543129) (lf 9372026939125384740892) (lf 4362543129) (lf 4362543129)) (node (lf 134705007206597) (lf 1163278) (lf 134705007206597) (lf 134705007206597)) (lf 16980549845)) (node (node (lf 106113677893785) (lf 864785690951942188) (lf 106113677893785) (lf 106113677893785)) (node (lf 139100905971869) (lf 9298167914032467279916) (lf 139100905971869) (lf 139100905971869)) (node (lf 139103322218653) (lf 103365099356196) (lf 139103322218653) (lf 139103322218653)) (lf 17114734817))))) (node (node (node (node (node (lf 90117) (lf 16980385985) (lf 90117) (lf 90117)) (node (lf 123708011454617) (lf 1008913530458210348) (lf 123708011454617) (lf 123708011454617)) (node (lf 9298023808194401632412) (lf 9298239971626505338924) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9298167940976811278492) (lf 122056797306916) (lf 9298167940976811278492) (lf 9298167940976811278492))) (node (node (lf 13490135177) (lf 3244337) (lf 13490135177) (lf 13490135177)) (node (lf 11879653541) (lf 1135023667417153620) (lf 11879653541) (lf 11879653541)) (node (lf 7822338331541218279556) (lf 7231763262812585050120) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 59930162274341) (lf 90170691190816) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 10268893319) (lf 3342685) (lf 10268893319) (lf 10268893319)) (node (lf 1450033) (lf 6346436651858344083484) (lf 1450033) (lf 1450033)) (node (lf 14027432077) (lf 120955675049996) (lf 14027432077) (lf 14027432077)) (node (lf 13429788193594314408036) (lf 114361021104176) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 18144022454295) (lf 878300893584719896) (lf 18144022454295) (lf 18144022454295)) (node (lf 12953526453) (lf 8264898036627138740254) (lf 12953526453) (lf 12953526453)) (node (lf 1540278906820018198) (lf 8707556835206096961550) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 1135041811574325428))) (node (node (node (lf 1335443) (lf 3211529) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 1080971124630487086) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114341567) (lf 9298185929530488422446) (lf 17114341567) (lf 17114341567)) (node (lf 140202699579551) (lf 129754989428796) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 9961593105863866925062) (lf 3522875) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 128655344107682) (lf 125357412778084) (lf 128655344107682) (lf 128655344107682)) (node (lf 8486466154191170060422) (lf 129751499767816) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 134706081079493) (lf 108862389141536) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 10805780631) (lf 3408231) (lf 10805780631) (lf 10805780631)) (node (lf 11879702701) (lf 8855211860285916020764) (lf 11879702701) (lf 11879702701)) (node (lf 14027448463) (lf 87970325725196) (lf 14027448463) (lf 14027448463)) (node (lf 8855504637150434525356) (lf 114362363281476) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 86441664369572614550798350) (lf 900827138327379996) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 16845856923) (lf 900806794946347038) (lf 16845856923) (lf 16845856923)) (node (lf 15101239497) (lf 96766553096206) (lf 15101239497) (lf 15101239497)) (lf 17114816747))) (node (node (node (lf 13221798021) (lf 3490067) (lf 13221798021) (lf 13221798021)) (node (lf 8412526037914533249156) (lf 954870335869190202) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11806208974138999439392) (lf 8412616123096857378880) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 15101321437) (lf 1704016) (lf 15101321437) (lf 15101321437))) (node (node (lf 10805682313) (lf 3342661) (lf 10805682313) (lf 10805682313)) (node (lf 15906250925) (lf 8412426949922274918424) (lf 15906250925) (lf 15906250925)) (node (lf 1646791) (lf 8191147077034557440008) (lf 1646791) (lf 1646791)) (node (lf 16175128745) (lf 7305793448880598712356) (lf 16175128745) (lf 16175128745))) (node (node (lf 837756402579759250) (lf 3539313) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1387172460931514421) (lf 8264979100320919928860) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 16174948557) (lf 7674728317161321299980) (lf 16174948557) (lf 16174948557)) (node (lf 1974449) (lf 8191345275000580702288) (lf 1974449) (lf 1974449))) (node (node (lf 7010483411371519295630) (lf 954870333990141982) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723839311917) (lf 864783495485456424) (lf 68723839311917) (lf 68723839311917)) (node (lf 8255168603) (lf 114358739402766) (lf 8255168603) (lf 8255168603)) (lf 16980598973))) (node (node (node (lf 11208351879) (lf 3277089) (lf 11208351879) (lf 11208351879)) (node (lf 8486285992611741450374) (lf 107215269593152) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1597507) (lf 1135023662652391508) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 8117414153830718210074) (lf 1859683) (lf 1859683))) (node (node (lf 1204243) (lf 3342673) (lf 1204243) (lf 1204243)) (node (lf 130304812884109) (lf 900803496411463704) (lf 130304812884109) (lf 130304812884109)) (node (lf 876635) (lf 120955406614536) (lf 876635) (lf 876635)) (node (lf 15906726115) (lf 129753378816036) (lf 15906726115) (lf 15906726115))) (node (node (lf 88521223397517) (lf 3391869) (lf 88521223397517) (lf 88521223397517)) (node (lf 1515671) (lf 9371909845535072895004) (lf 1515671) (lf 1515671)) (node (lf 1744981) (lf 84671925010446) (lf 1744981) (lf 1744981)) (lf 8389599349)) (node (node (lf 53330676293657) (lf 963877533915988008) (lf 53330676293657) (lf 53330676293657)) (node (lf 103916399599773) (lf 837764096744439852) (lf 103916399599773) (lf 103916399599773)) (node (lf 51133398294557) (lf 1261594) (lf 51133398294557) (lf 51133398294557)) (lf 210015244730462)))) (node (node (node (node (lf 155655) (lf 139654889996480) (lf 155655) (lf 155655)) (node (lf 11208532131) (lf 94566053601324) (lf 11208532131) (lf 11208532131)) (node (lf 4362592303) (lf 7379508373079091216430) (lf 4362592303) (lf 4362592303)) (node (lf 69825498701911) (lf 107763951239216) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 122891) (lf 3424565) (lf 122891) (lf 122891)) (node (lf 12416589993) (lf 1080981571400237142) (lf 12416589993) (lf 12416589993)) (node (lf 1630279) (lf 8707502788712033533960) (lf 1630279) (lf 1630279)) (node (lf 15906676963) (lf 8707655924293503942688) (lf 15906676963) (lf 15906676963))) (node (node (lf 10671546503) (lf 3342687) (lf 10671546503) (lf 10671546503)) (node (lf 35737416622121) (lf 7822176177757792567324) (lf 35737416622121) (lf 35737416622121)) (node (lf 15906611405) (lf 5903651734897633214476) (lf 15906611405) (lf 15906611405)) (node (lf 13429788193594314358828) (lf 8707863098672456384560) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 52229017165847) (lf 1026927927625547800) (lf 52229017165847) (lf 52229017165847)) (node (lf 12953526425) (lf 8855211861385427648542) (lf 12953526425) (lf 12953526425)) (node (lf 14430134423) (lf 6493992582353198022670) (lf 14430134423) (lf 14430134423)) (lf 2056315))) (node (node (node (lf 1089541) (lf 3195149) (lf 1089541) (lf 1089541)) (node (lf 88255274414894044227608580) (lf 878307492533633076) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12819226783) (lf 7379562419573154644020) (lf 12819226783) (lf 12819226783)) (node (lf 9371954918371161129118) (lf 120959433146436) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 13892968591) (lf 3375425) (lf 13892968591) (lf 13892968591)) (node (lf 26941055082509) (lf 1135033563021803622) (lf 26941055082509) (lf 26941055082509)) (node (lf 40136939708425) (lf 84671522357256) (lf 40136939708425) (lf 40136939708425)) (node (lf 9003074083391570215076) (lf 122056528871456) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 12416393353) (lf 3539303) (lf 12416393353) (lf 12416393353)) (node (lf 12953460911) (lf 6862972507520915324956) (lf 12953460911) (lf 12953460911)) (node (lf 999913480378695822) (lf 8117306059743079727116) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1974385) (lf 8707863109667572662340) (lf 1974385) (lf 1974385))) (node (node (lf 105014166282395) (lf 1035935127148740636) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738222026797) (lf 1026907584512950302) (lf 35738222026797) (lf 35738222026797)) (node (lf 123159665344712) (lf 7305793436785970806798) (lf 123159665344712) (lf 123159665344712)) (lf 9372081034554964132026))) (node (node (node (lf 1543577607) (lf 3424537) (lf 1543577607) (lf 1543577607)) (node (lf 3154452519) (lf 1080971125435793466) (lf 3154452519) (lf 3154452519)) (node (lf 12953575601) (lf 9298059838636526469184) (lf 12953575601) (lf 12953575601)) (node (lf 1843423) (lf 1818718) (lf 1843423) (lf 1843423))) (node (node (lf 14027071629) (lf 3342663) (lf 14027071629) (lf 14027071629)) (node (lf 12684992653) (lf 8264916047727113371672) (lf 12684992653) (lf 12684992653)) (node (lf 14027399365) (lf 103363220307976) (lf 14027399365) (lf 14027399365)) (node (lf 15369576617) (lf 107763145932836) (lf 15369576617) (lf 15369576617))) (node (node (lf 981886983952621714) (lf 3506547) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 103366442524836) (lf 9297996768450533867548) (lf 103366442524836) (lf 103366442524836)) (node (lf 8855446076609906966728) (lf 8117459182130410602508) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1007715) (lf 129756331606096) (lf 1007715) (lf 1007715))) (node (node (lf 8191210140627843072142) (lf 1035935127282958366) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723570810909) (lf 8265096200508301541416) (lf 68723570810909) (lf 68723570810909)) (node (lf 14832853203) (lf 8707863079980758712334) (lf 14832853203) (lf 14832853203)) (lf 16980549869))) (node (node (node (lf 7305658333200028598407) (lf 3309861) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339370061861) (lf 963880284506996808) (lf 31339370061861) (lf 31339370061861)) (node (lf 811075) (lf 1080987063925211232) (lf 811075) (lf 811075)) (node (lf 7181492323) (lf 107762474844186) (lf 7181492323) (lf 7181492323))) (node (node (lf 10403111059) (lf 3490133) (lf 10403111059) (lf 10403111059)) (node (lf 34637904994319) (lf 6198817663272125448220) (lf 34637904994319) (lf 34637904994319)) (node (lf 1794253) (lf 78074720927756) (lf 1794253) (lf 1794253)) (node (lf 2056427) (lf 8117450194722365145136) (lf 2056427) (lf 2056427))) (node (node (lf 121506572230797) (lf 3359103) (lf 121506572230797) (lf 121506572230797)) (node (lf 104465954029718) (lf 9298167905236374257692) (lf 104465954029718) (lf 104465954029718)) (node (lf 1531287651155091538) (lf 103363622961166) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 8389566565)) (node (node (lf 10625756967207516225560) (lf 1080971124227833896) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 106115557138589) (lf 8855337969871575646252) (lf 106115557138589) (lf 106115557138589)) (node (lf 68725718556701) (lf 107762877497376) (lf 68725718556701) (lf 68725718556701)) (lf 17114816735)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195139) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1859747) (lf 878300895061114926) (lf 1859747) (lf 1859747)) (node (lf 4228341791) (lf 864786794020339758) (lf 4228341791) (lf 4228341791)) (node (lf 105785658228184424664186958) (lf 122057602613296) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 1206988890263601156) (lf 3359031) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12550791341) (lf 1026943873429831776) (lf 12550791341) (lf 12550791341)) (node (lf 98530627489893313900199942) (lf 90169080578056) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307497681061) (lf 103364830920736) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1253401) (lf 3514795) (lf 1253401) (lf 1253401)) (node (lf 62125695672361) (lf 756690507358601244) (lf 62125695672361) (lf 62125695672361)) (node (lf 5436465223) (lf 84671790792716) (lf 5436465223) (lf 5436465223)) (node (lf 139104396091621) (lf 107764756545596) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 17044242358287) (lf 1144021517937393688) (lf 17044242358287) (lf 17044242358287)) (node (lf 1414197357364871227) (lf 8264979101420431556638) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 118211661586583) (lf 7674584203072756809742) (lf 118211661586583) (lf 118211661586583)) (lf 8389615675))) (node (node (node (lf 2483134469) (lf 3326221) (lf 2483134469) (lf 2483134469)) (node (lf 125905692598437) (lf 1026927929504596020) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356162593) (lf 1008905280631341108) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690051153) (lf 114362497499206) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 11879440525) (lf 3506497) (lf 11879440525) (lf 11879440525)) (node (lf 59926672416781) (lf 138551552344184) (lf 59926672416781) (lf 59926672416781)) (node (lf 1477224663142154248) (lf 7305649318299359805448) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 15504007367) (lf 7305703376888051138596) (lf 15504007367) (lf 15504007367))) (node (node (lf 32437673631771) (lf 3244397) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953460909) (lf 7895990175650529263644) (lf 12953460909) (lf 12953460909)) (node (lf 12396716473473078771784) (lf 7231916387398939181068) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 202317723467824) (lf 8707800060372300988486) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 105014166282383) (lf 1144021518205829148) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570860085) (lf 8855211866882985787432) (lf 68723570860085) (lf 68723570860085)) (node (lf 123159665246360) (lf 107761669537806) (lf 123159665246360) (lf 123159665246360)) (lf 68726792364093))) (node (node (node (lf 4764852231) (lf 3195163) (lf 4764852231) (lf 4764852231)) (node (lf 11745435815) (lf 900827140743299136) (lf 11745435815) (lf 11745435815)) (node (lf 12953559225) (lf 8855446071655795523656) (lf 12953559225) (lf 12953559225)) (node (lf 15101305041) (lf 8707583863400931000346) (lf 15101305041) (lf 15101305041))) (node (node (lf 14027202697) (lf 3162443) (lf 14027202697) (lf 14027202697)) (node (lf 97318390243469) (lf 8264925054926368129048) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490495625) (lf 107761266884616) (lf 13490495625) (lf 13490495625)) (node (lf 1080990369708572840) (lf 108862657576996) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 51129505521691) (lf 3424633) (lf 51129505521691) (lf 51129505521691)) (node (lf 134153036538020) (lf 8855337961075482624028) (lf 134153036538020) (lf 134153036538020)) (node (lf 5704933395) (lf 8707800028486463782924) (lf 5704933395) (lf 5704933395)) (node (lf 2056437) (lf 129757271130206) (lf 2056437) (lf 2056437))) (node (node (lf 35736342749213) (lf 1144021518340046878) (lf 35736342749213) (lf 35736342749213)) (node (lf 95509714830349899516968988) (lf 9298185926231953539112) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16846151899) (lf 90170288537626) (lf 16846151899) (lf 16846151899)) (lf 16980484285))) (node (node (node (lf 9740061028098481635332) (lf 3457321) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 10920724719606218145828) (lf 1080973874818842696) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1859779) (lf 76974940848136) (lf 1859779) (lf 1859779)) (node (lf 15504007331) (lf 108861986488346) (lf 15504007331) (lf 15504007331))) (node (node (lf 1237015) (lf 3424599) (lf 1237015) (lf 1237015)) (node (lf 11879702695) (lf 7822131141761518780444) (lf 11879702695) (lf 11879702695)) (node (lf 1925327) (lf 84671790792716) (lf 1925327) (lf 1925327)) (node (lf 62129722712109) (lf 7674737344151785357360) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 121508719763613) (lf 3473791) (lf 121508719763613) (lf 121508719763613)) (node (lf 3825639449) (lf 9371972895929856196636) (lf 3825639449) (lf 3825639449)) (node (lf 14832804037) (lf 120955809267726) (lf 14832804037) (lf 14832804037)) (lf 7852564533)) (node (node (lf 12953329823) (lf 878297596391964716) (lf 12953329823) (lf 12953329823)) (node (lf 139101174472861) (lf 9298113870836938735660) (lf 139101174472861) (lf 139101174472861)) (node (lf 12839492372788973043740) (lf 129753110380576) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 17114833137)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 55528357404707) (lf 954870335063883822) (lf 55528357404707) (lf 55528357404707)) (node (lf 8523341855) (lf 9298059828740921819182) (lf 8523341855) (lf 8523341855)) (node (lf 123710025195679) (lf 108864268189756) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 918828892453707908) (lf 3522871) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 15772115119) (lf 123158389522528) (lf 15772115119) (lf 15772115119)) (node (lf 127008023060679) (lf 108860778528776) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676901) (lf 107762877497376) (lf 15906676901) (lf 15906676901))) (node (node (lf 1261038684137005078) (lf 3424613) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 11216124826914795126824) (lf 6862963500321660567580) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 5302181903) (lf 7231844329804901122060) (lf 5302181903) (lf 5302181903)) (node (lf 139104127590573) (lf 7674737355146901635140) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 52228882882575) (lf 878297595318222876) (lf 52228882882575) (lf 52228882882575)) (node (lf 105016045559963) (lf 8855301933377975222302) (lf 105016045559963) (lf 105016045559963)) (node (lf 14430150809) (lf 90169483231246) (lf 14430150809) (lf 14430150809)) (lf 17114833147))) (node (node (node (lf 11074084997) (lf 3260687) (lf 11074084997) (lf 11074084997)) (node (lf 125906229436549) (lf 1135014320561684532) (lf 125906229436549) (lf 125906229436549)) (node (lf 11806208975238779568176) (lf 8855337977568157040698) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1585320401457348688) (lf 1622086) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 14026924169) (lf 3195205) (lf 14026924169) (lf 14026924169)) (node (lf 59927477723149) (lf 6641539518842936737816) (lf 59927477723149) (lf 59927477723149)) (node (lf 110514274869385) (lf 7231916385199915925512) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175128805) (lf 7305757420083579682852) (lf 16175128805) (lf 16175128805))) (node (node (lf 102815008792731) (lf 3375473) (lf 102815008792731) (lf 102815008792731)) (node (lf 16174817457) (lf 783712105122873372) (lf 16174817457) (lf 16174817457)) (node (lf 1513271053890756680) (lf 7305757406889440149516) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16175177905) (lf 120959567364166) (lf 16175177905) (lf 16175177905))) (node (node (lf 105014032031887) (lf 878300893987373086) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738221977645) (lf 7379535391378320605224) (lf 35738221977645) (lf 35738221977645)) (node (lf 6241869907) (lf 8707754993589701623822) (lf 6241869907) (lf 6241869907)) (lf 14020088513050138345532))) (node (node (node (lf 10134560903) (lf 3490079) (lf 10134560903) (lf 10134560903)) (node (lf 15503515811) (lf 1026927930309902400) (lf 15503515811) (lf 15503515811)) (node (lf 12953526449) (lf 1135017065582624840) (lf 12953526449) (lf 12953526449)) (node (lf 15101304993) (lf 8117306067439661121562) (lf 15101304993) (lf 15101304993))) (node (node (lf 936845489046913160) (lf 3211601) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 130304007577741) (lf 8265006119719660945432) (lf 130304007577741) (lf 130304007577741)) (node (lf 647235) (lf 8117504215927661133832) (lf 647235) (lf 647235)) (node (lf 1925227) (lf 8191345250811324891172) (lf 1925227) (lf 1925227))) (node (node (lf 33537319477261) (lf 3539321) (lf 33537319477261) (lf 33537319477261)) (node (lf 516119) (lf 954848890963263516) (lf 516119) (lf 516119)) (node (lf 14698602707) (lf 120955675049996) (lf 14698602707) (lf 14698602707)) (lf 2056403)) (node (node (lf 53330676293663) (lf 878304193193394216) (lf 53330676293663) (lf 53330676293663)) (node (lf 139101174472891) (lf 8855247897879028072492) (lf 139101174472891) (lf 139101174472891)) (node (lf 9224371956933029675162) (lf 114359544709146) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 139104664395965))) (node (node (node (lf 9740205152083657170948) (lf 3440943) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11342766245) (lf 1008922877850550356) (lf 11342766245) (lf 11342766245)) (node (lf 11953940559313576148996) (lf 5682236760618164142088) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 59930162520101) (lf 120956614574106) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 5838659603) (lf 3178845) (lf 5838659603) (lf 5838659603)) (node (lf 105015240155279) (lf 8855148809891132719132) (lf 105015240155279) (lf 105015240155279)) (node (lf 1053962173398220994) (lf 103363488743436) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 68727060930661) (lf 108863462883376) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 990895282853224602) (lf 878287699444989976) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 8120705081) (lf 1134992876326813724) (lf 8120705081) (lf 8120705081)) (node (lf 1098999269653364932) (lf 6051225688587089690638) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16980549813)) (node (node (lf 12953329821) (lf 878307491996762156) (lf 12953329821) (lf 12953329821)) (node (lf 139100905906333) (lf 8855464070661142249516) (lf 139100905906333) (lf 139100905906333)) (node (lf 139103053717661) (lf 107763145932836) (lf 139103053717661) (lf 139103053717661)) (lf 17114734785))))) (node (node (node (node (node (lf 155653) (lf 16175079617) (lf 155653) (lf 155653)) (node (lf 15101075617) (lf 1026927928967725100) (lf 15101075617) (lf 15101075617)) (node (lf 9298023808193998979228) (lf 9372026947921477763116) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9298154428528259072156) (lf 129753378816036) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 13490266249) (lf 3309873) (lf 13490266249) (lf 13490266249)) (node (lf 101716168319113) (lf 1144030866671910996) (lf 101716168319113) (lf 101716168319113)) (node (lf 8412634141899923931268) (lf 7674485120582419595272) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 64328208785445) (lf 7231916398394055458848) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 14429659287) (lf 3162463) (lf 14429659287) (lf 14429659287)) (node (lf 26941189365801) (lf 6420223628153316507676) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832738501) (lf 122055186694156) (lf 14832738501) (lf 14832738501)) (node (lf 13429734148749317144620) (lf 8191345257408394657840) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 18144022454287) (lf 878307490654584856) (lf 18144022454287) (lf 18144022454287)) (node (lf 12416622761) (lf 8855193846986918133790) (lf 12416622761) (lf 12416622761)) (node (lf 1540282755446259734) (lf 7231844330904412749838) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 25233924212))) (node (node (node (lf 1597587) (lf 3227913) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044227608610) (lf 107214061633582) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819325103) (lf 1135002771931463726) (lf 12819325103) (lf 12819325103)) (node (lf 9371954918371161194702) (lf 1540156) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 9961593105864873598986) (lf 3277117) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 128655344124066) (lf 1135032463510175844) (lf 128655344124066) (lf 128655344124066)) (node (lf 8486466157489704943750) (lf 1114120) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 134706081079461) (lf 8707800039481580060704) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 10268893321) (lf 3424615) (lf 10268893321) (lf 10268893321)) (node (lf 106114751783081) (lf 774704905868115996) (lf 106114751783081) (lf 106114751783081)) (node (lf 14966972615) (lf 6936714439023520940044) (lf 14966972615) (lf 14966972615)) (node (lf 9298240007368015970476) (lf 8191345268403510935620) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 86441664369572614550765582) (lf 954870333855924252) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1126004373065261210) (lf 8412724190796216795166) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 15101239449) (lf 7231970431693979353102) (lf 15101239449) (lf 15101239449)) (lf 17114816731))) (node (node (node (lf 882795696314450053) (lf 3522835) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 8412526040113556504708) (lf 963877535123947578) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691421873) (lf 8486403099391829803072) (lf 106115691421873) (lf 106115691421873)) (node (lf 123710025212113) (lf 129757136912476) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 11879424137) (lf 3162439) (lf 11879424137) (lf 11879424137)) (node (lf 12684992677) (lf 711652312061558808) (lf 12684992677) (lf 12684992677)) (node (lf 13490512009) (lf 8707655911099364409352) (lf 13490512009) (lf 13490512009)) (node (lf 15503794345) (lf 7674728330355460833316) (lf 15503794345) (lf 15503794345))) (node (node (lf 981871590655615122) (lf 3359091) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1387172460663054372) (lf 8412553052910864777244) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 15101206729) (lf 8707745985290935238668) (lf 15101206729) (lf 15101206729)) (node (lf 16174948529) (lf 8707854109065387671632) (lf 16174948529) (lf 16174948529))) (node (node (lf 8191075032088930599054) (lf 963877533244899358) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723839311901) (lf 8265042157312772997160) (lf 68723839311901) (lf 68723839311901)) (node (lf 6376087579) (lf 8191345238716696985614) (lf 6376087579) (lf 6376087579)) (lf 139105067180253))) (node (node (node (lf 13355835527) (lf 3326241) (lf 13355835527) (lf 13355835527)) (node (lf 1384489) (lf 1135014321366990912) (lf 1384489) (lf 1384489)) (node (lf 565315) (lf 8855464099248444571744) (lf 565315) (lf 565315)) (node (lf 6913040483) (lf 103364428267546) (lf 6913040483) (lf 6913040483))) (node (node (lf 1812127763) (lf 3375445) (lf 1812127763) (lf 1812127763)) (node (lf 8707709976289488437388) (lf 8855446045267516456984) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12175328519692063621130) (lf 8707863076682223829000) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 16846266603) (lf 8707709976285125509168) (lf 16846266603) (lf 16846266603))) (node (node (lf 103914654638235) (lf 3416479) (lf 103914654638235) (lf 103914654638235)) (node (lf 1564839) (lf 8412724189696705167388) (lf 1564839) (lf 1564839)) (node (lf 51132995625029) (lf 87970459942926) (lf 51132995625029) (lf 51132995625029)) (lf 8121131109)) (node (node (lf 10625612834976808796184) (lf 1008913530189774888) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139100906021037) (lf 9371783753541599313964) (lf 139100906021037) (lf 139100906021037)) (node (lf 68725987057749) (lf 90170691190816) (lf 68725987057749) (lf 68725987057749)) (lf 210015244730430)))) (node (node (node (node (lf 286727) (lf 139654084690112) (lf 286727) (lf 286727)) (node (lf 1351843) (lf 107213927415852) (lf 1351843) (lf 1351843)) (node (lf 4362592287) (lf 8412553062806469427246) (lf 4362592287) (lf 4362592287)) (node (lf 53332690001951) (lf 108863462883376) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 221195) (lf 3473717) (lf 221195) (lf 221195)) (node (lf 11879653513) (lf 117660831383638) (lf 11879653513) (lf 11879653513)) (node (lf 56630151028807) (lf 78074452492296) (lf 56630151028807) (lf 56630151028807)) (node (lf 15369789637) (lf 96767761055776) (lf 15369789637) (lf 15369789637))) (node (node (lf 14429708439) (lf 3375457) (lf 14429708439) (lf 14429708439)) (node (lf 62125695688745) (lf 8264898035527627112476) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832738445) (lf 6936669403027247153164) (lf 14832738445) (lf 14832738445)) (node (lf 139104396091627) (lf 122057602613296) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 34636831121423) (lf 1080971123154092056) (lf 34636831121423) (lf 34636831121423)) (node (lf 12416524441) (lf 774706005379743774) (lf 12416524441) (lf 12416524441)) (node (lf 14967038151) (lf 6936714440123032567822) (lf 14967038151) (lf 14967038151)) (lf 8523849851))) (node (node (node (lf 872488965) (lf 3244301) (lf 872488965) (lf 872488965)) (node (lf 99517413499043) (lf 900827139937992756) (lf 99517413499043) (lf 99517413499043)) (node (lf 17114325167) (lf 8412580087702768582708) (lf 17114325167) (lf 17114325167)) (node (lf 9371954918370892693662) (lf 122058944790596) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 927837191354310790) (lf 3408193) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 59926672416805) (lf 131954482544752) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535120453641) (lf 8707583853505326350344) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892455) (lf 129753110380576) (lf 1892455) (lf 1892455))) (node (node (lf 828750302635278472) (lf 3391851) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16174686383) (lf 7084333436405832597532) (lf 16174686383) (lf 16174686383)) (node (lf 1712209) (lf 8707601870102859120652) (lf 1712209) (lf 1712209)) (node (lf 62129722499121) (lf 122058944790596) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 122606352326811) (lf 1080971123422527516) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738222026781) (lf 1134993975838441502) (lf 35738222026781) (lf 35738222026781)) (node (lf 1008923978503880856) (lf 7674728318260832927758) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 2072701))) (node (node (node (lf 2617319431) (lf 3490073) (lf 2617319431) (lf 2617319431)) (node (lf 6912548903) (lf 107214866939962) (lf 6912548903) (lf 6912548903)) (node (lf 12953575585) (lf 1008911877701107776) (lf 12953575585) (lf 12953575585)) (node (lf 15101321377) (lf 1933420) (lf 15101321377) (lf 15101321377))) (node (node (lf 14027202701) (lf 3424585) (lf 14027202701) (lf 14027202701)) (node (lf 15906349229) (lf 8855211858086892765208) (lf 15906349229) (lf 15906349229)) (node (lf 114912455598217) (lf 7305793433487435923464) (lf 114912455598217) (lf 114912455598217)) (node (lf 16174882985) (lf 7674737337554715590692) (lf 16174882985) (lf 16174882985))) (node (node (lf 1286173) (lf 3252619) (lf 1286173) (lf 1286173)) (node (lf 1098981675520925860) (lf 9371783744745506291740) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1728595) (lf 8707754992490189996044) (lf 1728595) (lf 1728595)) (node (lf 1007699) (lf 8707863122861712195676) (lf 1007699) (lf 1007699))) (node (node (lf 8191210140077751713934) (lf 1080971123556745246) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 95507501207548606221221916) (lf 9298113868637915480104) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 16846135515) (lf 122055320911886) (lf 16846135515) (lf 16846135515)) (lf 16980549853))) (node (node (node (lf 1122313) (lf 3375401) (lf 1122313) (lf 1122313)) (node (lf 26940786647049) (lf 1008916280780783688) (lf 26940786647049) (lf 26940786647049)) (node (lf 1614019) (lf 1135030259722158176) (lf 1614019) (lf 1614019)) (node (lf 15504023779) (lf 8117459189826991996954) (lf 15504023779) (lf 15504023779))) (node (node (lf 14161207443) (lf 3539285) (lf 14161207443) (lf 14161207443)) (node (lf 1360121175547961382) (lf 6346391615862070296604) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 1925325) (lf 8190993956846249820172) (lf 1925325) (lf 1925325)) (node (lf 1941613) (lf 8191237171017337569328) (lf 1941613) (lf 1941613))) (node (node (lf 121508719730843) (lf 3383707) (lf 121508719730843) (lf 121508719730843)) (node (lf 1515577) (lf 9371954881531346681884) (lf 1515577) (lf 1515577)) (node (lf 1531287650685304900) (lf 107761669537806) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 8389566549)) (node (node (lf 10625756967207516209176) (lf 107213658980392) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139101174472885) (lf 9298059827641410191404) (lf 139101174472885) (lf 139101174472885)) (node (lf 12839492374438441861204) (lf 108862389141536) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 17114816703)))) (node (node (node (node (lf 1106053) (lf 3227907) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 878304193596047406) (lf 1351717) (lf 1351717)) (node (lf 8523341883) (lf 8265042160611307880494) (lf 8523341883) (lf 8523341883)) (node (lf 105784551419033653416149022) (lf 129754184122416) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1206988891270258698) (lf 3408183) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 12550774947) (lf 1035951072684589152) (lf 12550774947) (lf 12550774947)) (node (lf 98531217785703672605851654) (lf 96766150443016) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 125909316706469) (lf 8117450185926272122912) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 18143619768329) (lf 3539297) (lf 18143619768329) (lf 18143619768329)) (node (lf 62126769446957) (lf 9297915703657241051164) (lf 62126769446957) (lf 62126769446957)) (node (lf 6376005711) (lf 6051252709085342334988) (lf 6376005711) (lf 6376005711)) (node (lf 132507057823917) (lf 8117459208518689669180) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 52228882915351) (lf 878288799225069596) (lf 52228882915351) (lf 52228882915351)) (node (lf 11585104751533025091610) (lf 837756400163045406) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 999917328870719638) (lf 8117306060842591354894) (lf 999917328870719638) (lf 999917328870719638)) (lf 8523833451))) (node (node (node (lf 4630618117) (lf 3162383) (lf 4630618117) (lf 4630618117)) (node (lf 125906229469349) (lf 1035935128759353396) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738222010417) (lf 7379562422871689527354) (lf 35738222010417) (lf 35738222010417)) (node (lf 53332690051105) (lf 120959567364166) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 14026924173) (lf 3522881) (lf 14026924173) (lf 14026924173)) (node (lf 33538124849165) (lf 139651063988344) (lf 33538124849165) (lf 33538124849165)) (node (lf 1477224663142137864) (lf 8191093033839028895752) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 15504007335) (lf 7674638258362913259556) (lf 15504007335) (lf 15504007335))) (node (node (lf 85232590831888008332066826) (lf 3260781) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16174686381) (lf 8264925057125391384604) (lf 16174686381) (lf 16174686381)) (node (lf 1513262256791076936) (lf 7674638245168773726220) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1657386792527724592) (lf 114362497499206) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 122606352326799) (lf 878294296917508126) (lf 122606352326799) (lf 122606352326799)) (node (lf 33539064438813) (lf 7379481348182792060968) (lf 33539064438813) (lf 33539064438813)) (node (lf 123159531028632) (lf 7674737325460087685134) (lf 123159531028632) (lf 123159531028632)) (lf 14020088513050675347548))) (node (node (node (lf 4764917767) (lf 3277083) (lf 4764917767) (lf 4764917767)) (node (lf 11342766215) (lf 954870336271843392) (lf 11342766215) (lf 11342766215)) (node (lf 106115557105825) (lf 1008916275747618888) (lf 106115557105825) (lf 106115557105825)) (node (lf 1843421) (lf 87971265249306) (lf 1843421) (lf 1843421))) (node (node (lf 14027202721) (lf 3195211) (lf 14027202721) (lf 14027202721)) (node (lf 130304007577765) (lf 8264952076524132401176) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712329) (lf 8117459179931387346952) (lf 1712329) (lf 1712329)) (node (lf 126459139653800) (lf 8191291207615796346916) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 33537051025421) (lf 3449251) (lf 33537051025421) (lf 33537051025421)) (node (lf 516153) (lf 900805695434719260) (lf 516153) (lf 516153)) (node (lf 14430150867) (lf 114358605185036) (lf 14430150867) (lf 14430150867)) (lf 2007267)) (node (node (lf 53328528793629) (lf 878296496611885096) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115557187765) (lf 1134999473396580392) (lf 106115557187765) (lf 106115557187765)) (node (lf 14967070875) (lf 96767358402586) (lf 14967070875) (lf 14967070875)) (lf 16980353213))) (node (node (node (lf 9740205143286557491204) (lf 3506473) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10920724715757726105608) (lf 109964249989192) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1613893) (lf 8117197971152999383048) (lf 1613893) (lf 1613893)) (node (lf 8634112179769926238370) (lf 8117504225823265783834) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 2080579607) (lf 3473751) (lf 2080579607) (lf 2080579607)) (node (lf 12819243183) (lf 7895918118056491204636) (lf 12819243183) (lf 12819243183)) (node (lf 1794243) (lf 87970325725196) (lf 1794243) (lf 1794243)) (node (lf 68726792478821) (lf 8117459201921619902512) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 121508719730829) (lf 3506559) (lf 121508719730829) (lf 121508719730829)) (node (lf 8120639541) (lf 1080949680529866780) (lf 8120639541) (lf 8120639541)) (node (lf 16443482325) (lf 122055320911886) (lf 16443482325) (lf 16443482325)) (lf 7852433461)) (node (node (lf 15100813471) (lf 878300894926897196) (lf 15100813471) (lf 15100813471)) (node (lf 103915996946589) (lf 8855446056262632734764) (lf 103915996946589) (lf 103915996946589)) (node (lf 12839492374438441811996) (lf 1310752) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 17114833121)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 1008913530592428078) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575611) (lf 9298113871936450363438) (lf 12953575611) (lf 12953575611)) (node (lf 140202833862815) (lf 114361826410556) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 1171471) (lf 3359035) (lf 1171471) (lf 1171471)) (node (lf 102266259734690) (lf 1135030264486920288) (lf 102266259734690) (lf 102266259734690)) (node (lf 8486466157489772093634) (lf 114358336749576) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16443547845) (lf 7674737335355692335136) (lf 16443547845) (lf 16443547845))) (node (node (lf 1261038683667218440) (lf 3457381) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 11216124835161333678124) (lf 7822194192156302082076) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6375989263) (lf 8117288045344570212364) (lf 6375989263) (lf 6375989263)) (node (lf 139104127393965) (lf 108864805060676) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 52231030431759) (lf 878300893853155356) (lf 52231030431759) (lf 52231030431759)) (node (lf 12685107355) (lf 864777997927317534) (lf 12685107355) (lf 12685107355)) (node (lf 15101255881) (lf 8117360104038119899150) (lf 15101255881) (lf 15101255881)) (lf 16980599019))) (node (node (node (lf 13221568645) (lf 3293455) (lf 13221568645) (lf 13221568645)) (node (lf 6641602578041397330052) (lf 1144021519816441908) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11806208975238779568160) (lf 1008908579166224442) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1585320401457348640) (lf 120960238452816) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 11879587983) (lf 3227973) (lf 11879587983) (lf 11879587983)) (node (lf 11879686309) (lf 7084261376612771282968) (lf 11879686309) (lf 11879686309)) (node (lf 14027399367) (lf 7305703361494888349704) (lf 14027399367) (lf 14027399367)) (node (lf 15504023753) (lf 8117414159328276348964) (lf 15504023753) (lf 15504023753))) (node (node (lf 102814874558611) (lf 3441009) (lf 102814874558611) (lf 102814874558611)) (node (lf 8855301943827497320616) (lf 9297942725255005323292) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16174948559) (lf 8117414146134136815628) (lf 16174948559) (lf 16174948559)) (node (lf 16175177937) (lf 8707863110767084290118) (lf 16175177937) (lf 16175177937))) (node (node (lf 122606218076303) (lf 878304192522305566) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738221977629) (lf 8412553059507934543912) (lf 35738221977629) (lf 35738221977629)) (node (lf 8255152219) (lf 108861181181966) (lf 8255152219) (lf 8255152219)) (lf 14020088509751603462204))) (node (node (node (lf 11208302727) (lf 3522847) (lf 11208302727) (lf 11208302727)) (node (lf 11745419399) (lf 1035935129564659776) (lf 11745419399) (lf 11745419399)) (node (lf 12953526433) (lf 8412724220483030745172) (lf 12953526433) (lf 12953526433)) (node (lf 1843409) (lf 90170288537626) (lf 1843409) (lf 1843409))) (node (node (lf 936845490254889100) (lf 3244369) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 103915460010125) (lf 864774699392434200) (lf 103915460010125) (lf 103915460010125)) (node (lf 745551) (lf 8191291192222633558024) (lf 745551) (lf 745551)) (node (lf 7315742819) (lf 8707854084876131860516) (lf 7315742819) (lf 7315742819))) (node (node (lf 51129505521677) (lf 3187075) (lf 51129505521677) (lf 51129505521677)) (node (lf 1396149973103722518) (lf 9298113862040845713436) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 14430134419) (lf 8707863078881247084556) (lf 14430134419) (lf 14430134419)) (lf 1859795)) (node (node (lf 35736342732825) (lf 878307491728326696) (lf 35736342732825) (lf 35736342732825)) (node (lf 103916399665325) (lf 7822257251347178405932) (lf 103916399665325) (lf 103916399665325)) (node (lf 1810525) (lf 120956614574106) (lf 1810525) (lf 1810525)) (lf 139104127525053))) (node (node (node (lf 10268778631) (lf 3522863) (lf 10268778631) (lf 10268778631)) (node (lf 11879653543) (lf 1026937276360065108) (lf 11879653543) (lf 11879653543)) (node (lf 11953940565910645915652) (lf 6051171642093026263048) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 55531981545509) (lf 8707863086577828479002) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 5838725143) (lf 3195229) (lf 5838725143) (lf 5838725143)) (node (lf 11745419407) (lf 711654511084814364) (lf 11745419407) (lf 11745419407)) (node (lf 14027432133) (lf 107761535320076) (lf 14027432133) (lf 14027432133)) (node (lf 62129722662957) (lf 8117504237917893689392) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 990895282651873420) (lf 878288798956634136) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 3825541145) (lf 1144000075715772444) (lf 3825541145) (lf 3825541145)) (node (lf 1761367) (lf 6493947546356924235790) (lf 1761367) (lf 1761367)) (lf 16443547861)) (node (node (lf 15100813469) (lf 900827139401121836) (lf 15100813469) (lf 15100813469)) (node (lf 7084401006900703232156) (lf 1026915281094344748) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9298167940976811344076) (lf 108862657576996) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 17114603713))))) (node (node (node (node (node (lf 286725) (lf 139654890127584) (lf 286725) (lf 286725)) (node (lf 8265006124671624773784) (lf 1080958476085649452) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1564735) (lf 1135001672419835948) (lf 1564735) (lf 1564735)) (node (lf 9298167940976408625308) (lf 1343524) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 7379454317793297612932) (lf 3375413) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12416524453) (lf 1008923977362178134) (lf 12416524453) (lf 12416524453)) (node (lf 8412670170696942895236) (lf 8117206978352254140424) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13134604257418382426148) (lf 7305703374689027883040) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 10671546515) (lf 3211615) (lf 10671546515) (lf 10671546515)) (node (lf 35737416622125) (lf 7084306414808068325404) (lf 35737416622125) (lf 35737416622125)) (node (lf 15906480325) (lf 129751768203276) (lf 15906480325) (lf 15906480325)) (node (lf 13429788193594314407980) (lf 8707854091473201627184) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 52229017165851) (lf 900827138058944536) (lf 52229017165851) (lf 52229017165851)) (node (lf 12416622745) (lf 756691606870229022) (lf 12416622745) (lf 12416622745)) (node (lf 14967038163) (lf 8191075022739054264334) (lf 14967038163) (lf 14967038163)) (lf 206716307144760))) (node (node (node (lf 1597603) (lf 3326217) (lf 1597603) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 1135014320159031342) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819325087) (lf 8855274923874838855732) (lf 12819325087) (lf 12819325087)) (node (lf 8265145767599913156766) (lf 108864805060676) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 11745222791) (lf 3309885) (lf 11745222791) (lf 11745222791)) (node (lf 1417261) (lf 1144039662764933220) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 6493947543058389352456) (lf 1646665) (lf 1646665)) (node (lf 130307497435301) (lf 8707854082677108604960) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 10805780617) (lf 3457383) (lf 10805780617) (lf 10805780617)) (node (lf 11879702697) (lf 9297933718055750565916) (lf 11879702697) (lf 11879702697)) (node (lf 13893165199) (lf 7231862344203410636812) (lf 13893165199) (lf 13893165199)) (node (lf 9298226494919463764140) (lf 8707854102468317904964) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 88521357615255) (lf 1008913529384468508) (lf 88521357615255) (lf 88521357615255)) (node (lf 1548349) (lf 8855446048566051340318) (lf 1548349) (lf 1548349)) (node (lf 14295834777) (lf 7305757407988951777294) (lf 14295834777) (lf 14295834777)) (lf 17114816699))) (node (node (node (lf 1105927) (lf 3375385) (lf 1105927) (lf 1105927)) (node (lf 8412526040113757855876) (lf 1008913531397734458) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115691421857) (lf 8855337980866691924032) (lf 106115691421857) (lf 106115691421857)) (node (lf 15101321437) (lf 1802332) (lf 15101321437) (lf 15101321437))) (node (node (lf 14026907785) (lf 3211591) (lf 14026907785) (lf 14026907785)) (node (lf 11611185293) (lf 9297870665461944008728) (lf 11611185293) (lf 11611185293)) (node (lf 13490512009) (lf 96766150443016) (lf 13490512009) (lf 13490512009)) (node (lf 16175112393) (lf 8117450188125295378468) (lf 16175112393) (lf 16175112393))) (node (node (lf 981886983952629915) (lf 3391859) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103916265447589) (lf 8855274910680699322396) (lf 103916265447589) (lf 103916265447589)) (node (lf 16174948553) (lf 107761535320076) (lf 16174948553) (lf 16174948553)) (node (lf 1007733) (lf 120960238452816) (lf 1007733) (lf 1007733))) (node (node (lf 8191210140627843104918) (lf 1008913529518686238) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 33538661785629) (lf 8855337967672552390696) (lf 33538661785629) (lf 33538661785629)) (node (lf 8255135771) (lf 8707854072781503954958) (lf 8255135771) (lf 8255135771)) (lf 139105067180221))) (node (node (node (lf 13355901063) (lf 3195173) (lf 13355901063) (lf 13355901063)) (node (lf 22542605918217) (lf 1144021520621748288) (lf 22542605918217) (lf 22542605918217)) (node (lf 581699) (lf 9298185957018279116896) (lf 581699) (lf 581699)) (node (lf 7181475939) (lf 7305793443383040573466) (lf 7181475939) (lf 7181475939))) (node (node (lf 5570256915) (lf 3391829) (lf 5570256915) (lf 5570256915)) (node (lf 1433647) (lf 1008889887468552216) (lf 1433647) (lf 1433647)) (node (lf 1695949) (lf 122054918258696) (lf 1695949) (lf 1695949)) (node (lf 1941739) (lf 103365904662576) (lf 1941739) (lf 1941739))) (node (node (lf 121506840682651) (lf 3441021) (lf 121506840682651) (lf 121506840682651)) (node (lf 1564823) (lf 8855446047466539712540) (lf 1564823) (lf 1564823)) (node (lf 64327672045637) (lf 90169483231246) (lf 64327672045637) (lf 64327672045637)) (lf 8121131093)) (node (node (lf 10625756950164884652056) (lf 1026927928699289640) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139100906021021) (lf 7379562415175108132908) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332555767837) (lf 96767761055776) (lf 53332555767837) (lf 53332555767837)) (lf 210015244501054)))) (node (node (node (node (lf 548883) (lf 138554573062336) (lf 548883) (lf 548883)) (node (lf 15235063971) (lf 1135014320024813612) (lf 15235063971) (lf 15235063971)) (node (lf 8523358271) (lf 7379562416274619760686) (lf 8523358271) (lf 8523358271)) (node (lf 69825498701855) (lf 114361021104176) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 1155085) (lf 3506485) (lf 1155085) (lf 1155085)) (node (lf 12416524425) (lf 1135024766928781398) (lf 12416524425) (lf 12416524425)) (node (lf 56630687899719) (lf 84671522357256) (lf 56630687899719) (lf 56630687899719)) (node (lf 15369789605) (lf 7305757417884556427296) (lf 15369789605) (lf 15369789605))) (node (node (lf 14429642887) (lf 3440993) (lf 14429642887) (lf 14429642887)) (node (lf 62126769446959) (lf 8412471988117571960860) (lf 62126769446959) (lf 62126769446959)) (node (lf 15906480269) (lf 7674539165976971395084) (lf 15906480269) (lf 15906480269)) (node (lf 139104127639781) (lf 129754184122416) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 52229017165839) (lf 107212585238552) (lf 52229017165839) (lf 52229017165839)) (node (lf 864792845361676440) (lf 8264952079822667284510) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 14967038103) (lf 7231862345302922264590) (lf 14967038103) (lf 14967038103)) (lf 8389615723))) (node (node (node (lf 2483101701) (lf 3260685) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436579) (lf 954870335466537012) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114325151) (lf 8855337974269622157364) (lf 17114325151) (lf 17114325151)) (node (lf 9371950412022486253726) (lf 129755526299716) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 9597722761) (lf 3440961) (lf 9597722761) (lf 9597722761)) (node (lf 33538393350157) (lf 1135039060579942512) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535120437257) (lf 87970057289736) (lf 44535120437257) (lf 44535120437257)) (node (lf 196819494387750) (lf 6936768495413189017636) (lf 196819494387750) (lf 196819494387750))) (node (node (lf 1269787) (lf 3178861) (lf 1269787) (lf 1269787)) (node (lf 106114751766697) (lf 7379481341585722294300) (lf 106114751766697) (lf 106114751766697)) (node (lf 53331750412361) (lf 90169349013516) (lf 53331750412361) (lf 53331750412361)) (node (lf 202317723697232) (lf 129755526299716) (lf 202317723697232) (lf 202317723697232))) (node (node (lf 88521357582479) (lf 107212853674012) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723839311931) (lf 7379472340983537303592) (lf 68723839311931) (lf 68723839311931)) (node (lf 123159665344664) (lf 8191237152325639897102) (lf 123159665344664) (lf 123159665344664)) (lf 68727732019293))) (node (node (node (lf 4764803079) (lf 3522841) (lf 4764803079) (lf 4764803079)) (node (lf 6912598055) (lf 1135014320964337722) (lf 6912598055) (lf 6912598055)) (node (lf 106115557171377) (lf 9371954901322555981888) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101321425) (lf 6936696432321592819738) (lf 15101321425) (lf 15101321425))) (node (node (lf 11879587977) (lf 3457353) (lf 11879587977) (lf 11879587977)) (node (lf 15906218125) (lf 774702706844860440) (lf 15906218125) (lf 15906218125)) (node (lf 1646789) (lf 8117450172732132589576) (lf 1646789) (lf 1646789)) (node (lf 131956832239816) (lf 8117459195324550135844) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 18143888236557) (lf 3375481) (lf 18143888236557) (lf 18143888236557)) (node (lf 134153036562613) (lf 7379562406379015110684) (lf 134153036562613) (lf 134153036562613)) (node (lf 5839167571) (lf 108861046964236) (lf 5839167571) (lf 5839167571)) (node (lf 811091) (lf 122060555403356) (lf 811091) (lf 811091))) (node (node (lf 1318945) (lf 107212987891742) (lf 1318945) (lf 1318945)) (node (lf 95509714830349899919622172) (lf 1008898683561574440) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 14832853147) (lf 129751902421006) (lf 14832853147) (lf 14832853147)) (lf 16980549821))) (node (node (node (lf 22541666164743) (lf 3408169) (lf 22541666164743) (lf 22541666164743)) (node (lf 31338833158153) (lf 1026930679290298440) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630403) (lf 1135032458745413732) (lf 1630403) (lf 1630403)) (node (lf 15369789603) (lf 8191246166121964421146) (lf 15369789603) (lf 15369789603))) (node (node (lf 14161240211) (lf 3359063) (lf 14161240211) (lf 14161240211)) (node (lf 1360121175547961358) (lf 6420178592157042720796) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 1695939) (lf 8707502790911056789516) (lf 1695939) (lf 1695939)) (node (lf 62129722712165) (lf 8707746005082144538672) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 103914654638221) (lf 3408255) (lf 103914654638221) (lf 103914654638221)) (node (lf 4362543157) (lf 1026906485001322524) (lf 4362543157) (lf 4362543157)) (node (lf 14832804051) (lf 108861181181966) (lf 14832804051) (lf 14832804051)) (lf 8389566517)) (node (node (lf 10805829789) (lf 1135014319756378152) (lf 10805829789) (lf 10805829789)) (node (lf 106115557073053) (lf 8265096202707324796972) (lf 106115557073053) (lf 106115557073053)) (node (lf 12839366271999406669852) (lf 114359947362336) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 17114587327)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 24741763391523) (lf 878307492130979886) (lf 24741763391523) (lf 24741763391523)) (node (lf 4228243487) (lf 8855337970971087274030) (lf 4228243487) (lf 4228243487)) (node (lf 105785658228184424664121374) (lf 1441840) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 9887652997285959254020) (lf 3424567) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 15772115117) (lf 1080987063388209219) (lf 15772115117) (lf 15772115117)) (node (lf 98531217821732469624815622) (lf 103363220307976) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443613413) (lf 8191237162221244547104) (lf 16443613413) (lf 16443613413))) (node (node (lf 31338296188937) (lf 3375461) (lf 31338296188937) (lf 31338296188937)) (node (lf 62126769446953) (lf 9371702679952213475356) (lf 62126769446953) (lf 62126769446953)) (node (lf 5436465167) (lf 6493974566855176880140) (lf 5436465167) (lf 5436465167)) (node (lf 139104396091565) (lf 108864268189756) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 34636696870927) (lf 878294296783290396) (lf 34636696870927) (lf 34636696870927)) (node (lf 1414197357364863002) (lf 7379562407478526738462) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 15101255893) (lf 8191093037137563779086) (lf 15101255893) (lf 15101255893)) (lf 8523833403))) (node (node (node (lf 4630814725) (lf 3211535) (lf 4630814725) (lf 4630814725)) (node (lf 99517413499013) (lf 1080971125033140276) (lf 99517413499013) (lf 99517413499013)) (node (lf 35738221944865) (lf 8265006138411358617658) (lf 35738221944865) (lf 35738221944865)) (node (lf 53332689952801) (lf 122059079008326) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 10805698697) (lf 3547567) (lf 10805698697) (lf 10805698697)) (node (lf 59927477723173) (lf 1144052856904466556) (lf 59927477723173) (lf 59927477723173)) (node (lf 13490512069) (lf 8707601867903835865096) (lf 13490512069) (lf 13490512069)) (node (lf 15503777959) (lf 8707655926492527198244) (lf 15503777959) (lf 15503777959))) (node (node (lf 85232590957989897477251082) (lf 3309933) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953460905) (lf 8412499009715336232988) (lf 12953460905) (lf 12953460905)) (node (lf 1513271052884099144) (lf 8707655913298387664908) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 1974509) (lf 8191345269503022563398) (lf 1974509) (lf 1974509))) (node (node (lf 122608365609119) (lf 878296495940796446) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723570860077) (lf 7084360464600666636328) (lf 68723570860077) (lf 68723570860077)) (node (lf 1794139) (lf 8117459183229922230286) (lf 1794139) (lf 1794139)) (lf 14020088513050675347516))) (node (node (node (lf 4765048839) (lf 3359007) (lf 4765048839) (lf 4765048839)) (node (lf 15503532199) (lf 963877535526600768) (lf 15503532199) (lf 15503532199)) (node (lf 12953559217) (lf 1080973869785677896) (lf 12953559217) (lf 12953559217)) (node (lf 15101304993) (lf 7231862351899992031258) (lf 15101304993) (lf 15101304993))) (node (node (lf 792721504878035080) (lf 3342667) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 103915728511117) (lf 8264979098121896673304) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027399305) (lf 8707754990291166740488) (lf 14027399305) (lf 14027399305)) (node (lf 131956832010408) (lf 8707800041680603316260) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 51129237069837) (lf 3473785) (lf 51129237069837) (lf 51129237069837)) (node (lf 466967) (lf 8265096193911231774748) (lf 466967) (lf 466967)) (node (lf 14698586323) (lf 8191345237617185357836) (lf 14698586323) (lf 14698586323)) (lf 2007251)) (node (node (lf 35736342749209) (lf 878297596123529256) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557187757) (lf 9372080988917983051816) (lf 106115557187757) (lf 106115557187757)) (node (lf 14698569883) (lf 103364428267546) (lf 14698569883) (lf 14698569883)) (lf 139104664527069))) (node (node (node (lf 9740205152082650513412) (lf 3522857) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 10920724719606218145800) (lf 1135017070347386952) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 55531042054213) (lf 76974940848136) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 114359544709146) (lf 1876069) (lf 1876069))) (node (node (lf 5838675991) (lf 3490135) (lf 5838675991) (lf 5838675991)) (node (lf 11879702671) (lf 8264852999531353325596) (lf 11879702671) (lf 11879702671)) (node (lf 1925315) (lf 90169349013516) (lf 1925315) (lf 1925315)) (node (lf 59930565189677) (lf 8191246178216592326704) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 846764701413228684) (lf 3539327) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 4362543145) (lf 9298239962830412316700) (lf 4362543145) (lf 4362543145)) (node (lf 16443416773) (lf 129751902421006) (lf 16443416773) (lf 16443416773)) (lf 16980549861)) (node (node (lf 10805813401) (lf 878304193461829676) (lf 10805813401) (lf 10805813401)) (node (lf 139100905971885) (lf 1008900882584829996) (lf 139100905971885) (lf 139100905971885)) (node (lf 123709890928797) (lf 96768029491236) (lf 123709890928797) (lf 123709890928797)) (lf 17114833089)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 55528357437477) (lf 1026927929101942830) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575599) (lf 1008901982096457774) (lf 12953575599) (lf 12953575599)) (node (lf 140202699612375) (lf 120958896275516) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 9961448981879698046982) (lf 3391803) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 128654538801314) (lf 1144037463741677664) (lf 128654538801314) (lf 128654538801314)) (node (lf 7896134315035445444742) (lf 120955406614536) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16443547813) (lf 8117459193125526880288) (lf 16443547813) (lf 16443547813))) (node (node (lf 10330428900450345598984) (lf 3539301) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11216124835161333678120) (lf 8264916049926136627228) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14027448519) (lf 8191075021639542636556) (lf 14027448519) (lf 14027448519)) (node (lf 9298240007368016167116) (lf 8117504248913009967172) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 86441664234464075638292494) (lf 878304192388087836) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 16845873339) (lf 8265042151815214858270) (lf 16845873339) (lf 16845873339)) (node (lf 15101255833) (lf 8191147080333092323342) (lf 15101255833) (lf 15101255833)) (lf 16980599003))) (node (node (node (lf 11074117765) (lf 3326223) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113757855906) (lf 878307492936286266) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11806208975238779502624) (lf 1026922977675739194) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1585320401457250336) (lf 122059750096976) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 14027071631) (lf 3260741) (lf 14027071631) (lf 14027071631)) (node (lf 12685025453) (lf 7379409281792660979736) (lf 12685025453) (lf 12685025453)) (node (lf 14027399367) (lf 7674638242969750470664) (lf 14027399367) (lf 14027399367)) (node (lf 15504023721) (lf 8707709969688055742500) (lf 15504023721) (lf 15504023721))) (node (node (lf 102815008776339) (lf 3457393) (lf 102815008776339) (lf 102815008776339)) (node (lf 1482805) (lf 9371729701549977747484) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 8707709956493916209164) (lf 14027432137) (lf 14027432137)) (node (lf 16175177905) (lf 122059079008326) (lf 16175177905) (lf 16175177905))) (node (node (lf 122606218043535) (lf 878307491057238046) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723839311925) (lf 9297996775047603634216) (lf 68723839311925) (lf 68723839311925)) (node (lf 6241869851) (lf 8117504219226196017166) (lf 6241869851) (lf 6241869851)) (lf 16980599021))) (node (node (node (lf 13355786375) (lf 3178785) (lf 13355786375) (lf 13355786375)) (node (lf 15503581351) (lf 1080969471201927232) (lf 15503581351) (lf 15503581351)) (node (lf 12953460897) (lf 1026937271326900308) (lf 12953460897) (lf 12953460897)) (node (lf 15101206689) (lf 8191147086930162090010) (lf 15101206689) (lf 15101206689))) (node (node (lf 936845490254889096) (lf 3260753) (lf 936845490254889096) (lf 936845490254889096)) (node (lf 130304812884133) (lf 8265042148516679974936) (lf 130304812884133) (lf 130304812884133)) (node (lf 876623) (lf 8707800026287440527368) (lf 876623) (lf 876623)) (node (lf 8255283307) (lf 120957285662756) (lf 8255283307) (lf 8255283307))) (node (node (lf 51131384602653) (lf 3219847) (lf 51131384602653) (lf 51131384602653)) (node (lf 1564857) (lf 9371900838335818137628) (lf 1564857) (lf 1564857)) (node (lf 14698569875) (lf 122055186694156) (lf 14698569875) (lf 14698569875)) (lf 137455329886418)) (node (node (lf 53328528777241) (lf 900827139132686376) (lf 53328528777241) (lf 53328528777241)) (node (lf 103916399665309) (lf 8412553061706957799468) (lf 103916399665309) (lf 103916399665309)) (node (lf 53332555817045) (lf 122056126218266) (lf 53332555817045) (lf 53332555817045)) (lf 9335178535360133824700))) (node (node (node (lf 10268778629) (lf 3178801) (lf 10268778629) (lf 10268778629)) (node (lf 11342766217) (lf 1080980471888609364) (lf 11342766217) (lf 11342766217)) (node (lf 117111747289221) (lf 6493893499862860808200) (lf 117111747289221) (lf 117111747289221)) (node (lf 64328745918533) (lf 122056126218266) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 10268893331) (lf 3277149) (lf 10268893331) (lf 10268893331)) (node (lf 12819226767) (lf 9297870667660967264284) (lf 12819226767) (lf 12819226767)) (node (lf 14832771277) (lf 108861046964236) (lf 14832771277) (lf 14832771277)) (node (lf 68727060930605) (lf 8191291214212866113584) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 990895282853224588) (lf 878296495538143256) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8120639529) (lf 9372080982320913285148) (lf 8120639529) (lf 8120639529)) (node (lf 52232641470535) (lf 6936669404126758780942) (lf 52232641470535) (lf 52232641470535)) (lf 16443547829)) (node (node (lf 12953329817) (lf 954870334929666092) (lf 12953329817) (lf 12953329817)) (node (lf 9298023808194401697964) (lf 9298185928430976794668) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8265136760400524181660) (lf 114360215797796) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 16980517089))))))
set_option maxRecDepth 524288 in
private def p34773 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x406245ec51120f202ec71d84df09b60ac486a8707126224cc49a895f129a24e444088bd114a43646918c77086e0f4c18e8321067e0b9c132826d015a34bc00a801f048619dc3508d470062436e255847aa1b3137c3838937121220c442850d38f5a17f42aa90d2a1ab144483c86450b92189c27f87ad0bfa435431550d78dd61d7a86ac5550b92434e3f585752181434616390cf841a0a8a492c9551249433668081611c79432e28c8e3ea19315543af50c78c86180a841d0830e0d251e4a38750a0f341e471d50c5803e0902861c8051645216e489885a9dab422476a50798a26390a428c4e101290bc60a8843709c213741579079106220a4415890912ba257c442885110c20c741908135026e0794125841101ca0df417850c1a1561d7a85fc0350126405c26d84790bca14fc62950bd8bde42ee47e88da80f724c44af88da80f301ec0008078a1730d8435c50b78e8213f485b5019806a138426d86030bfa05342b19019012d42de264854aa16b13fc28890b38e824032858c82f10c607b2466c955119942be4a9890e91e7255447950ad841a090a855c4730dd213ea854c6eb0dd21d7a853c8e310cb22a443250a5886e07a2851d057101d0f362768243067e0f341c882a4a14311b401e84d10909239e8428f3490932124473509f8baa051a84ec2130549426e3aa87590fbd26564ca81f31341422601f9088a13311cc3af5097858e3eea84ac20d0539424e106823c87170e2c230509189c21374497893712ba24244288831026a001404b508f802e0522840c03f041a4202846c8a91065422e2b985fea0f3138483c5089858e026a431c93910c5419e1529067054123f64af88fc85e3421c4aa887b05e1421e44b835ca10b145479f5083926a3e7c2f85081858e08f283fc0ad00b2038283ec15f0be141ee236850900821a84242507982b6025283bc02d012541d682888e0a0e7137c82a507189da0bf4108829e9dcf0acc15d8ee6a0df0834014506d805a01da835c39d028d41a622c880a90ab24e442a5067841a0b92832c20d0549418e01e80868f9f1f0c3e7875ea0c3017c25d84a0a0bf0b1482ec20d0481416e1599055a0aa024a82cc7b3057605843838f7b012924068228900a0af113422e836aa0ab3dec383505384ca0c82828c9091109413e28a8e2ca03700d480d504d802e412e287809a9f33142c7cc41af835e06cc1b55049849a3d52823c6390a7541164848936a087142404d462d8086121a314c62d09e218a2820c4f309f2189a81fc03d09a2121a81ec78d0fc940ee1c3834e906b20d44ae8820a0730d8c1af81cc91af235c27250379176236a81ac0352067024c29a8ffb906622a44714825929a20924b5cffb12d540c64af8930a05f3f5c1a1502d82660e52815c153072940a6455902792da25aa812c5c5033204d2811d0170125408641b88bb92be22ea80fc573090540767be8828a037024480cc479202f20cc45488c291172554445489d92da227280ac1571bb1404e3bb838907da08d41a65011829e378a807c68b0ebd3f7e7ef83429fb33f641a1500d89aa152a805c58d0c4d40260938206a00f15bc3af4fe186ea3f82802c7671ee61e1c477cffb11dd3e16139835d1f0a21b2801c77b06a122461258ff8903b2074448500192ca239a7ffc3ed07063ff63bd834e9ff725b44a74ff986fe3faa7fbcfe704ed21ce4a088729feb179c0998ddc9fe722bc4a9c95512a53fc61dd8fe29fdf047c7f6c81b12b13fae13b8fe98f0e3f9e439894112ad3f961c1834e9fc70dfc3b4821d1fc31e1c1a08fdf911225420e4c42f038507160e283670391375e6eb81571c3d22d640e88b49097212c08f4fdd91ea249e4a089269fb33f6408d484992ca21224a2c8470235207e40f89450ea13f6e7e088469fb322244244fd7915a22264b288889127207c449835c9fab22bc438c95510e124864b689209fa7046c1ae8f85108d212e4258955115d24fe4a0893e9fa305746e84fcf8f361d7a7e6c77f06a13f2e26c8df1824e021a426c157029e37c240dc81b10993f263d3875e9f7f19947df4fc7924225b44234fc5843e09ca7e1c92112da21b27e0c96d11dd3efe24786b09f7b1b9c7ddc20d053d3ee610582629f6f173c0a24bb786f60dd45db4fb58ef21f7a7d9c35d1f0a22aa7d8c45b08960daa7d7c58d093d3eb64998fab929a22f27b6c0411ed9128623784a09f5300cc15580931f4f0c6c7d2c82b12be22027d1c38d1ee1205e049882d102e22f423d4fa1905e3e7e49c88fe9f3b1194341847a9f371194341803708f53e6637384fa9f2f0b3c3914f95918221ae484886a9f270e6c0d5814290d300cc43480938112024a7c8c7390e453e3e01b826d09563e3602780769f17022c0514f898b021d444788965128d23164ae88c49f0f219c4af88229f0b25b44494f8380a6028a7c0c8291eff257441a4f7d92ba21427bdc937121220c2434c227105a25344344f7986ae0d6c21e4f778bca1db43dc4911922624427bac40907560e4a7b9c54f0b013dc612b836a9edf10a43d383a49ec71dc437e8f629edb14242424f6b881a076c2204f6984be1ae27b3c24f05d930b61ba837b18593d962ca81050b693d8e33286869ec302640fb817e9ebf0cc47aec09905c93d6e1b7822307760d027acc28b04fa0daa7abc36f075210ea7aac6650d5d) (ReplayFast.packedGroup 6 0x1a5634a86a90ebd421e0cd889aa10b3df42df8135001e2112837c02d012140961c3836aa03701240504fe1856641da7d7c0491f153e16293806501593d5e09385b292db0a24043491d833224744b2c00b0141258e26184a092bf01244148f7f1f15257602f846f20dd25560168f84929b022480d4817806a205a4a5c513217d2526289909c928f1da47f0494188ca4362496c65d216524760469024923714947d7447988ca11e223ec46508f911ee232847a8933119c24c4139811a04e209bc08d026d12462338490892f119c24b449588ce125209ac08d0269029604580a4813f022c04f40a181160282249c467092524662048f568123022404840958112025204bc089012d239e47388b78a264212420c8b71081228e45b88a290fb22dc43e4877916e21da42ec8b710b9213e45b884e9227255484348a992aa246a40cc8a9103120fe454883e89cb257c272401392be004a433c95f10cd03a648980e891ef244c47b48eb922623aa468c91311a124264a0891c919f2504467490592ca251a370c9650dc1204e4b2881291ab25944b148d392ca246244fc965113d21e64b6887890af25b442b48a79212229a40ac94d102923264a688c8908b2574422481192ba204244cc95d12091d464a58750912b25243a846e1925a1b82272c8d509c9211646984e486bb22641ae4843912a0d72074c84301d1210642280e89027210407440139026004a40cc8190025205640a8012902320440094f838a36022c7c150f3807a121281fc46d207d43c620c903c8c5b11b43164bb786fe2eda252c46f09491276237849c8ac311c42b0448388da120a7adc7731eb5128e23784a2893f11bc24f467588e619d2240c46d090112262368488890f11b4243448588da1212872c46d21c93ef61648fbc9edb11b47b650ef8ac617fa14ac023052a0522876c2bd1f7543ae45d8822a1d30af412050e785060902872c0430a0a15e43548488a1c7195c8454fa38b9a3e8a837c03b20dd422e282908aa1c319bc01450df8a4a402a86ec1130b5d436e346869d0ebd028e029808b08ce208c41b88c700ea01dc05080a3092603dc20b824b1f09436601a82b90d06205a869c7a10545016e02d90d2a1ab1ab436950bf811242fa869c05d06d53e16836807506fa3e1244bc7ad0cee1c2a176c35d112e255443d82ec9f873f0c13950cb9f5a1c1285ac4a9006a42d429b50bf805a42fa413c8a9104d42fe85a909c8b5b15f408985ac9f6f059c7db50b591b620ac048509d895a14da848c46d0a0a15cc0218482a1071ecc2f8501f809e41b2123c28706d508fe1238019047d40663bb87de837306e41b5500d9e861ecc7a44fa38b961d7a473d0cb11cd240648087089a1b0a3c1b5489b86ba22dc44d42f19c860bc42898d0c90a7257c4294e918dd24272731c36b00c60bf40564e558b6a1b647d186ce9c9f1b6436b866d0d71361e236850509a600f480f4d0d9e821cb479a4d0b88da13f424142f185e23892676cced1a3234340a98d3c99db33b40a7815d1cc533b674881571c9d27ce6a08f1902ba3a4a49cc8231057257c41546598cb2152a49bc47109f524d6324854a91ff11b40218484917f07cc406485191fe24e445f42f19c76146c1788d7890671ecc38342f1a0f202fc17843d385fe0daa178d0791c76146c28c851109be0bc441989351b8a372c6c387b30562057c3838645126e18c4484883110a20f4c6764935a0f202d471d851905e220cc27084df1e9e3d4c82c8d5e906741e43298832879b10841e681ca9267109c1d24833a16a41e2178d0791c76146c41982f0926324c40ad815102be3442498c93102c2056468549319a3a055472848bd82b6057c6ad48a593aa27ec18589f2906737d40ad8d79016a3422322c4df09ba1ecc84143cd86c61182178d0791c760f34322851b05e2140c288864f21650f4e28190b285e306041788ead1b9e35840de883285e3060427084df0562229417881bd07a633c2178c2b109be0bc43d98707126e242441888511a110bc66ad82f11cf522960c084df1b12348c75481bd0f66395484887068c8b41e432290b490670bc474043cda0f238ec28d851109be137441983cd0a0602d46e78dc905621ecc3838935127223fc2f886312165221621b831c879b20cc71d851b09c2137c1e68cf11b9e0f4e82c8dc8879b20cc83c8e3b0a22138405d83cd1d5a3d446b08ce9086e0abc04a883112122214453831d06420b9c132826d015a3b8c00a801f00c60f4c32788a487a70f4c19f88bc914b14443a090b71e5e12ac85f900c879b20cc83c88a50c9e0f32452c2b10a2202ec26f870721b224c449a8d2318ee257c49c84371102229418e832107a60b9c132826d067e02b46978015003e018c45ec74109aa090c36b868f0d710f3615885110176138426f87b31d52356c6718437012a20c44848937110a229c382831d064219dc173826504da02b476f8015003e1d041e6900c906741e471d8833016a146c6bc48338a22172483c86450c56189c27f8e3b0a36138426f883319e2373c15980951062242449b90d30e0d20ce28885c920f2191427f8e3b09c2136c05d88bd1d5a35846748437055e00b404a8831106624244548885114e230c18e832105ce099413680ad1dc6005400f89330f5a0f4c19f82430cee1a8486d8f2e926717f42b98f2f0956)) (q (ReplayFast.packedGroup 6 0xdaa7eac2771faa11023cfc0f503b2047a3cec79d0f3e13ea960c1f10152072a95fc4190fc94af618c807705ce011c05652bb895214d295cc46d0a0a13ea95bc7690f0d4ad620e83a4a5671db42f587b8a5631db41bc92af877e0d0a956c76702364aae7f68786a553103c21e52a7881a10f2952c4fd21e54a8e1fc903aa5431d9c937529f827624ca94ec40d25370dec3c392999fe610f294bc6610b5d4a5626f88dd0a6d4a4e3968948a523145c29b925b1f1549e639c85010a9548ee04581990b8a48ec0504f9d905a20ac7d58f9d24f211ea873c043041a1a84873528f80664a3615c8092a517000404852818a6a099c07b9280a51349344a4524b82ba492c92a5287885e1fc2927c655249d4a163d685fca5071b6c3d68724a50318cc93fc731127a49f649288f324f71abc3a78580a4f3013c41188c700ea01dc24a837d23b12236439888c90df09cc4378686a4ef013c01884651046231c46d8075092614d408a863703be02444a6882d23ae3eac3b8847aa4931724924527589f21c8a939c16724e3173c2ff486f91a621ba937c7871fe610ea936c56f0aea4632935d2691ff64952934c02d24cf05740485265a4a614d2931c12902460daa930d1171041497e3e8865b0c0613e438f525da22e236292dc83f11c5496642288d8a4af23647bf901aa4ab18e429a5253904e238a928c0131027204c421524f8fa217f2926c8c911b9492e7fd8090a49314a4313524791c214da7bdcf7b012549167fd8092a48716fc2725135836a44d243fcf7f10fd49067bf9220a47f0074043523d8baa072a91dc83f11ad48e6018851b0956406c810d02108f5486e3bf921aa46f11ec46088c310d6209c1139235801a01da914c4ab006248a2919c4b920f548c63d083a49f0f3e1c113522f8d32133c7b64f959f2a089a916c82700ed48ae32585aea4533e3c3419104a3ff174c8ff52279136256a912c5d309f5488e01b868308f94886029851b0141487e2c8849ea43b192c2d9521b84720d328a9c4d322a5486630a857d093d485e04c829ea42b017c23784c51235484e1ba8786a42304ac1e9520f8c0617fc3bc879d0ebd4836032920b88de130c48d52098b1a16aa903c8d50f6d4816375912e8d47063c31a91c68d231a44351875ea40744b48de9201907e240a8ffc6eb09f547f60c2901aa3f715cc25b8482a3f3142484451f78582026a8fac0410a1215cc2678482a3e7190c2fe51f18a161c8a686c27f1a1947be095812506d547b62e48f98a3d711dc52d516d841a45b21e9c2fd07a547a60df81c106d544b631a912ca3cf208c415906ea3cb08bc01451e38d4218b28f0c1870b8a04d28efc6550bf9477635c86d080c30184031836a837306ec0dc475191d61d428edc54f0cca15ac34388e9921223a28ecc24d1f8641228ebc54f0b0215ac80088f0a3a7163429285d523a5475644d88f90b023dcc2dd85eea3a7192c31351d18b7e061442a8134a39f007c12151cd912621b413b51cb8ac625328e4c117113623e28e3d1bd03ce4716431883aa3871a6424051c18076021c14080dca37f01a41b551bd8a3a063c05051bb8dce0b0c39d8722a373161c2b051b780a6146c0c2814f236b02847c08090a36715f424c86ad0da943a610690e8a363012403a51afa322024288ac677222946b614f82a304a646ae2128300a34b143c8d251a980820b3c82151a78a1e0b8401f809aa34b0b3c04d51a38d6e128a8d0c2ab0125467e1098674a33b195c3e88602a337463c7c15199854e41728cbc2f3053d465628e81990149464e3d08932a323405c23d518f906e20ac049518d8dca1b8c3af518b8f020d328c4c23d04821a941a751878fa21c928c2c7ad0bd9460e37286e3225d46067d1875f0dca13ea8bfc67708f545f6236850709f545ee28e8faea2f3099403b517785861c8a8b8c50722e145d610786b30ce945ce0118240a2e31a9c47f5157855609b48ab901ea2df1a6c14186d8a2db0b24120516b8b9a173c1d25169a0ee24e483651678dce0b0c14f5165801a21a28adc50b0d4a1a4c8ad5163835202b28b0c5d70ebd457e332824d0d5e1dc48aec92311a61a1a49bc7d70f8a3e8c49b875ea2b73e8c30185ff0f8a401a8acc2ab1f1e455e49c9076a2ab22ec4129127a24e41da891c2c9041a0a2489151538a0e1a6487951519f023e0a8a7c6e7058644728a6c7cb0ebd452e28591498fa21c7a8a3c837105602528a2c661101d450e3309141901e203489fc79b0fe144f60f780aca27710a43d387f0a01f1a5c80748958d0e242444a513989ce13cc39151378e6e1c8a89ac5290c5544ce17b8fbca2630e141a7512f8ae215dc3af512d8b7217ba895c8c3225342340485127806a12ac80f9125843e11ea891c03b0d360902890c73b0d361c8a88fc42507494476283873b0d321c8a88dc6610b6944663d4893282170dac083810b0051445e7bf80a090ab215441d80a0a22b1eb438451138efa15ea888c77d0d55443e3ae86aaa21b121424185710efa1a343af510b874a3a42884c2e71f15441e2cd849e893b163424e5105a1d611ea881c7f11011440633085b2a1ff049c26c85b4a1fb15f42d550fb920a248a87cc64d0c4d43de21e889f913e22b287ac6ad0afa126286cc52700ca0b9c05650bf85ce43b2859c5bf026d228e4518976a13b1c1c354c4e30be1) (q (ReplayFast.packedGroup 6 0x1276292849ca17742ec2f8535f9f5e092c02480a1005a01d407a841726bd496627b80288a67496429952eb88de4baa028c05103120282930d26100e94ebe21881e8a18b005486253ad807643a29d5c51f09824ea602f84a0a74f242c41f80a0a74b0a749d1c02302914e8628b80490a6e4e7e9298076a73b12b44a49253203d4e6e0a5802305393e9e7d38094834f03ac0d38144a7330e141a5539782be42929cac2c51f7509e613c820b04794e4e7d08094a7230b7c3738842a71f1a94349875ea71b07d4056538b8c664e2628a8538a4ef144c93b527589d649d29c3c03d090d4e16209889aa70709349bf538188361f9a9bfc6650d614df60c6901aa6eb0e741504e558a36395299dc2c9219d23fe27e88fea5db10dc19041358b7e054c09a52bd82be18d42dc9082a433056c04b407b80f61c12904c031095e11e287dc03508f143be2678573267542de33286df21f63d52839c5b911323dfc31a91bd031e011c90c4e55918a3dfc02992df014215f4976491780924b6410f906c8cb313fc32c4843841a0e74151470d8a1613e43868604902b013c24a473d8566024a334c14d21dd1386159907280df14449ba8e4300de136e27f892c863f1ce4726406fa6ea390c28884db1c8e01bc71d851b0a3235e472580bb016a02fc6528d091bea057432484d50e8242dc71884ab235e253433b85631ca901be9ba8e430e7a392c28e8d79017601ba074c7550af501be652873d1c9614746bc80651c8e4dd472184dd016a02fc0608d091bea385c90492690c6a20bc4318f9f0be21eb49be8e3101d207a4934882f10c618d40f684dd1f3e17c43d6883120a214746bc85110302061c0c58191015a0b9c03791af00e20c6418f82a705660aac3958e4d1c0e0d7634d872080df1374934882f1f3e17bc2b2847700dd03a6218865d0e82203a037c67709ba49a44178f9f0bde17c43b687ad10c620b4412883120a200b428884e109b607b408b92bd04d209b4037889306ba210c48b80e9102a19a448287af0d0d4af601692bd063e0a9c159872b0e4239329bed3751c8613f4288892ca4f319742da520982ba02fc6fa51298be244a4481473da4f2393472393751c86144432484bd0e7a158c9be92090a954df69ba8e43097a11bc48d8069003e0054288858d242a329432484eb0a0613f431386251a1238c42178035237e16cc931838d070e37d4934882d1f5611f491186770486381a904d3750e82390a39ec6492411193e280864f0e7a152a93cd3751c86144432484bd24f14dee23784b71235407680e8090a6f3113c19e53778fa61c82973d2e701294dd62898e3b0a2e35e403285152416392a9b9c5c9249f142c9275371897223fa719d2151c654dbe1b9811a824303f47b9411982420d5c08c47e38f1a1f8a8d1c069234546fe03391bea6db1424241527182d649c29b5c081071a04b29b4c91d105143762be90dca6cf1cac99253658b1a130c2d54e558b6a16ac0828e550db20d7c040812ca6c717242928624a6c312bc0248517105220b47bf88251f16028403b932f01ea105c125935f86fa3f4a244c041091149969328074a41312f4904535d9eca16aa9adc04f095601d2026c04d11254d667f48272a6af42b417252b7868a222495b53558a9e15aa95bc951256d4d4e46f8534a6a30cac14f534f829e4b1a9a6c0650a4e127a9a5c59f093d4d2619d86d8a68f12dc2405345895e14d28e7c015239d4d0e2049226a683146c96f533f8a2e14d299ec19920354cee2828480a6731d9c3c353378a1a05d404d53358d2a010c24453278092498403b4d3fa64e34fa69bceb71a6d4cce3e6880ea66305cc201487d80624414997410390fa24aa07fc10301fe00a2997c4af006201d2996c03501254cae28b8f8aa65305cc3ea8600a64f0acc75b491d9efa3dfc28e891ca64b20ac46d8536a55b1a7c17252ab86e603d4956411fa556047a991c38125594c863458fa2a35f00d48d7531f821200a2772c7811f92202a75fc78106a13abe15d82b91d5d3ade75f8ee5056a3ada75fc2af05563afa69fcd251a7e4c761548d2ca6373e8c3e685750c014c663e6877d0c014c5e46a896e9fab102c185824b1fa94c562ba8fa2a627409c48653118a2e0292987c5170a6d349615982ad05623492986c76924254c2e4a9893ca61313642d95307806a408c23c53058a2614da981c02f2603012403b52ff89f213ac04d801905454bf60249290902f119440b52fb809e4a42923c31d20f2414492352f99efe3e0a97bc05b010d4bd62ca849b893616d2979c72d0a71445e024911710514bc629d8705094e19dc24352ef8de62112976c1810c4d4bae032891aa5d3259409a52e79f4217ba972c5b90a2a1392971c82d10563eac46d84790a6a158c31886008c0f014c24a46018c0213ac30352e1806a499a96fc05309254b762ea81ad0c4d214642885f2a5b73fec29c52d9805a01247d780a120da01d420b80f5060a092c4aa52d78952495296ac4ed09d60e74969c14925a3008c15152cf809e124a966c03108ca16fc04688db11b2237445d84e51efe209423c86dd0dbe028403a80770ace15944828193032e0df41258842a59740dc23c52c982ae4b1e01a8090a58b005400e85cf02d613ec0a4829701353f561bb8fd4a5870e740a447298eca1e12390c72109da1ca212cc02904b2) (ReplayFast.packedGroup 6 0x5304190508f85960e740b492d525fe423c04d54c1a0622202a5fc16b297b173c0a354bb8a1a05ac7e8c6551fa1525e0469496910b12bca5b8c77110a331a98ac06508de0b1c01f820d262a00a41e9828704821a7c3af80f10dd652f2442c4af094e33a4032920b00ca149c24f84a10d66221298ac06508de0b1c01f820d262a00a2442c72d0afa149c0328caf19ce16442c485150c6e4e2446d88e111b240c482888992976138c36d86150c2606040c380ad19560b9c1e994bd19720ab4442831d1996074c1658169073a228c58d54bd858e00fc10690d1050e0e8c120869f0ebd52ee032846f297232e4163803f041a00a498a83d3050e090411e8677068e1c141588ccaa9731a0c1568704a96f02bc68454b580ca149c24f85890b2202bc25086b700760a244ae808701e204ac0dc83d320fd4c567c2829d027f109c09f81c680f701ec9c44fd18c064c54300484d909a3f446ee51e5847647928b9c01722e545e60239179218952ce2df81570be152c60ad94aaa95f13ac27c8724a95b06a40a3470d8a161c843868726a9573a4c0b08ea8a02f025c80b8478a95314547a754a78a263362a52c0352947491429b51778dce45daa50c61d0c4616baa4fc2d927ad46062859180a93b0574896549b8a161c7c27c85fca8df139ca375499a8d6507aa4bc5c5108901e6089826500f1525639d835c826f17140c38136a9271b9c17b82a0a92317c42fa84dd08ee14d2a47c4a926095236106911ea91719742a554898c9218aa7c8c5011f21521e3bf903aa2c317648b054858a161b9c3e88726a23f0a8c88f829ea71318dc9c452d18dce4b42a41c0230285520646d938aa8ff4b6c048547d8036009c11e547b8a5202b2a3cc77f069951de2b78604a8eb04341b55473806a12a4a359304a8e350bc46c503788f640dca1d4f95806e3e5291dc51d24754a861bd92a0a21b133c88651d182a64742842c08d210916163b48584a8271dd4a095401862e5002425c1d710954b1628692c4a5af144c96b487d895e21f294ec763253941660449058a5bf146c96f540b8ed6502a9d3c651274d4b063b28786a43300b490c4eaf85663aba890c42b25810b5616a9120a7ef0dd49fb4279807609e2303c51b0c0d4f8620a93e08c9f14843274843858a210a994c65b2651439e15e90e6a37317448dc50cba19611ea9e8c50d27a13f961f58fe4a6771b9c99d536d80824db2244c5090911467e374919e9d7f0e1c75f52a38ef64a8aa37c4f30e4951b6a358536a7af142c9eb525f8a16497aa35d03708f551a628594678e7651963739186a8c7136436c54618a4a11bc8f6545f8b9e059c301545d883e0c02a2dc5b90c294b461ce92d10285246e237891aa7e700ec9f94669a1f619a4963494d88ca2532a2cc7370e49515e01e93870b36021a821c041208543ce25d90f2a54b13349525455808647eaa29c04f265d514628984ad102947ce2e491f29f2705947c9544f857e0e6417a829ca89b148432c544ba3de021aa24d3bb1ff64f4aa23c6ef1089511628f849ea887009c14f54418a4a13eaa1fc4a91f3550f61738fae92ab105c12580f512a950ee28a86330a6947c637391f0a83f1454a0f5439809246f2a1bc5b90be1207e40f89610f7142662389098a86b133c83d543391fa40c42f784e30e0950c6039800d044d4816032937a91ff11b427d90ab2409132e26586a111fd50be23385b90a322112a16c5cf02ce438aa15c69921dd4d4e2f785151f3e4d4aa14c563284f141c25b91c2a84b1b9c14f54238a3a41caa10c03d0976120a8fdc50523f5495e28b925724a949c645c88c31f563dfc41388dd1f1601dc1868536a23314349384141828244627cacf9508f5507e31b8534a5bf12ac96f541d808215cc9b6490b831e147431a85b91215506e3a280d6a45b145c92a52138a3a02828e3d22d118523be0c791c68b0b03dc90988ef0b09228e20a87970726228c3f254198b1e189aa0bc7930f7150263b587930df61eda676c76b281124c64988ceca82b183409054138bce4d52a08c7812075503e1278f54a81b0dfc3c3540b8792088c1a054098e021e4c1db87b6a80f0e0499c540586fe1e229edc41527b5212e07a837910964a9aa01cdd502ae33e2a00c37724df1da493753ff80e209da9fec7630f0d4fee1258272a7f31dbc1a153f78ed20d029fac77b06994fce1408240a7e3409c81e53ef8f260e529f6c78d0fd14fae28b9117a22e41ba9f4c8ab204e1f929f3c7870f724f9646a8950a32b496c8ca528d806a4a3480b9222a5371d8c94d53e38faa180a9f0c7970fd1479e016804923ce01da9efc3850efe08d41a853dd8cee46ba9edc7970c1e1fa27f2c7811fc91cfe39f87d30e494f664128072a7af1f7439253d584be0c029d3c7ef036e18aa485d3a70c2920fe41f890aa7a7057404a428580760d1c142823c910b0aa444253d182ea4ee29e7c16b01354f3615781610129468601991a0a79709ec7dcc6b71f714f262e792c28fb71f6c3af506b8b9e05b483553c7858a08fa9e2c36b07a60e6414e53c384da0aac190404d84da0c6a025c04b00994f061a3828704794efe15492eca67b147499e487f90fe0c6a9dcc03f27714ef6165809aa77718e429c53b985ba026a9dbc38d05214ed63e0875ea73f013c256939ea7670da4148539fa73e25229d8c3870695)))) (q (q (ReplayFast.packedGroup 6 0x42fc1328073022616d488085fb040e55363119286a17f1b6436b866d0d55255625387430506203c36c87ad0cee1c2426f86db217e3eba338c0350126205c98386770ce220b44128035009201d403b85631282196c06a87430606125a24dc181040d125e1328113009220a446292970da215f4356849709360124416882510523dfc79a8517014225547d74f9d806a3e72338c9411b36205c33b874305061b64141874308be19c415e833c8ce31d0c40b867705064c1c2b193290cb6117c19191730986203440786d10f3610b43f88f6904be498ca5086730ce23edc88f4669905622ec334554b8d3e1a3c3af50078aea401a80bc0350bfa180c2b1814d202d55262e7816d0c05551e3a086d8aa8b1fbc40655438e82197403c50d7854a3a4486b54378c6a50daaa0c1611c3954fe330880ca97b059ca5e553d88b20594103553b8956407aa9cc3f1040d47864a08dfe837306e47c2501d829e40748f055338b2a16c2a92c14f1bb55456325858f261122164428e42a9fb053c71f81bd1bb5536e2e7814aa3c3053c8f048859c2e22143968e4ca99f1ddc35554c78f1252d64b587e4910b5494257951511094c4e28a9534a5eb1fa4989863c995f0d1c1c74885910a5494257803529fa1cf441588db25ea52d465793892a6952d697a94cf2a494bd6442803529fa1cf441588db105a3eac4189045056654942538059298e149c90a849f094252d4a998eab0a2a14e431886b70b12164490a8e830d06488c385856329b64bd2a99d215006a1cf441588db106241149c4953309be52e47705533806a1cf441588db2712129c4168fab1062411415985390c62149c02c84a10d6e4854770868324461c2c2b185b529b71eb4a6d91eea96b531ca9284a72969531ea639524a9fb54942578ce9110a549425484a729fa0aac71c94b51c0953f64428035012620ac46d953329f954de31b8df2aa673ab49c49532a9fb5494976c4a91c7101e62da80790db147660f885b48def250404484650a26013ca39930529fa19fc8ec86f711b6236446e942f21f6139446288250aa254da922d2452609437601a8093260e20a4416856321b9476645c88c3118a209ca28901f28a60df410f91d8a2ab236c46e915525d954de9ce945128a60df412682730ad623ac43a4f9d8a263e72a9ad20d19cd54ce9068f52a6ab1bac14f484981ee046c4249354aa6306a4a8e552fa4c6081aa96c38306d554ae33b86d8aa5314547a95525aa4a385aa93c677102d549644280351c9a1cb439e882b11b65402a91c56322355486300856324454ed69da857aa0d31984834551f8a5206d4056551d90860e74a8dc16509f2051a442c8852a3302c468455178afa0604a2d54fd8062252446d88d911ba22ec4628825241253f423d5515816e3292a89c5e508f1544615887b30e153f1e8248fc70235543e9068d5eaa1b23e4a85c84f0235542602794fd806253f403b50dd904a231486e54eda6aa53b482449638a4e258aa7ed2cf092a514c07b94fcaa0f10141498400a46b50441a7877b0c013e563ea880e910b221472144a58d7a12927c4c0311f361a0c156826d11863e5441392349bdb159c2b28f88910b52dc4428d091bda385a7e1c03111b622ec23d88dd104a2364462804f102a514c03b9049049a045c7e15505830e171430b54fba4a64d12976c04f0a2600c446d88d911ba22ec4628825241211ec40a915f00ed37b69769505219637b46f25315a4163aaa6f6cca525da54146f680650a4e482c261849f094216442c486b3262937b66f692931d4537b66f6803111b622ec23d86770e5a53eaa82d2ed1be553d633b94f4aa07432c76f4e59a11e3962a7ecf731fba4122976d2ed1c9a432c70354ef84da3b8a976cca51c9a1cb4a7e92ed2526507c8238f3b241a3d3a9e2c4ed212d4bb601888db117611ec33b88e120a2540c976803f00ca149c16e820d20ba53bc13d93c50b22130c24f55038062236c45d847b0cee1cb4a7d8e3aa9fb393439694fd2a0301bc29b54ff841e19d2a7ece4d194a00c446d88bb08f619dc470905127a24bb639692ed1c49437696790dd28a553eea7a939ea9f3054c8f050d9a1b24e5a863c5c9218d1d462a7875126a953de33b905ca5db0ac497694f584ca417601f82c720b953ce15887b3213b057c84e515d8cca457435750cb8e5a432aa78c287068e4f0411f802b22fd53be10682c5068e0912a76c8eb125125b601d84d912d953ae822870aa9d30efc4a354e79fce09d2a72c231070a0fd41a554e38db61c1a83ac53720ea0c6aa70cfe70f11512e47b8f72827f1364a254107820e04fa94ac18729b9432e7cd80370d060ab47d592952195537e311880aa1b30c740c090d8a9bb054485254dba9b23e14210842f10155366216841f1015535e395832090670ac44194885910a390aa69c5bf29a518be317859f0c5550c6435882528614bfe97f870aa9ab14340b59088a9a7054c2f754bba97619543e087cd200e44629e7c50d279d531610694c4a9a3172428686430a5200fc10682c727a24224a6892490c5650642c38f6f01e2434427b829d014e00a2a68c2c7041a02a484b829d0dd64a7a123c27b048d533e25494cd895e326aa65c0eb029553262b181130b61221644294c7895238eaa62c39d058a0a72442c8851c85530e8228708a983061c2e28614a5ff) (ReplayFast.packedGroup 6 0x20ac10f9556a92319dc417882b0e423e7c46d87ad292154d63df875eaa4f19dca92c73b0a1645daa7ec6310a69126e8d88517267e02840898631093553c63ee850b0e4d531639d933f0c62115ca53c7d3101d51de39d944b8dce527a9e4c2e704ca0cf29d1cf7f1f5d4c4e3ee870ca41f063c91050c78c0e4d049108f83049e3d547ee941480ab4c4c02a82bb218e389202ad20f00a94c4e9d188170cee4c4c02a53a3a18e0ae415d8df8a18f015486388170cee4c4e146874328c5483ea9393aca3c31caca3150c780aa02e402a80d323c23f0c6bc8055054e00d49d6867708f646bc45c814f02ba3dfc863806f1bb6483c71e50c7806a46bc0ae814f029a52646f18e4b1c8e1f5496a90c6a41f5314835818105ce02921edc3db0541478615c8e06a39748b48bfcffb25c145e60b693c88693147c1a4405580aa3292808c15d193d0a761ce9375053a13e49d1409f809246c40e8809e9f3b3d6436c491781ee475a075c15d1c01015602a80eb006a024c4168825260e158c40b867709aa550a075c0552aea030401a80eb012246bc414882d1efe20946bc806f122d03ae7e182bb054e05340a7815d01d638941538fc3050605740a7814d00de391c6f18035298a0e742e782e702923ebc8b98659a2fe20da075c20d1ad6358c6b9944f01d512fe25f854a87c31354aa34349897e1962075d4c5073a173c1798149002e03ac9e0836a837f024c41588db10523dfc28b95532036076499f4055837e015464e41bf806a55c40df83e1102e19dc049882d104a3e7402a834905ee43b427982bd05ee45e40564349a0220a0c01a80931062229c9838563102e19dc24b82bd05ee43b4106829d047e13b427c86eb07220cfc1a48e1d253e056c1e887ad0f66181471e4349857a0a0c1a45011850600d404988291efa4c1c2b188170cee06f43048181057a0bdc876820d053a08fc27c86eb072224cca7e83df1bb6512c8598e3c9f3b01548f043e1928201541f082831bfd0f86ab880551f390d26876820d298a13b427c86e90dd6513c14e81c7020e04341a4823f0cee54948d7434988ca0d241ef83e10ebe51dc2b0884d23953e7615d8e1d054e0bdc37748f1918a20a2377c7432aed171e3a186d0837f01540df453b85ee3e120dfc4971bdd0156ab881bf20223e7429d8035012620ac46d941f1052231440b86790cfe19dc983894101121194a538cb919b2339c81a94a324aa0a0c3a185290c621bbc67188450b921b442a886ad092212542be80550c4e3dcc0de88f11956171c4824fb9a04e1fa229dc53b05760ae401a94a719260bdc7dc882d10563eac46d847b0dfa14da808c1bf2ae23e7401a9011012620ac46d941f2a6940464a080350576324c17b8fb9105a20ac7d588db08f61bf498985369f7302440a78c97298a323a7cec1bf0a77125c64841bf837e14ec01a809306063e7471d453b837e55c429d8fc28def1d0c36c453b806a024c41588db283e483472541bf860606fc7e186f71c7506feaba95711f860aec71282f71f0a01941418fb9054e00d4876820d298a558427684f9053a513c808882d10563eac46d847b08f253c433b86fd0ac60daca3a823f22e614ec29b9047037e15841ef8631241e52a2808d01120dd3f0e24b8df48def2504289804f1f863e7437b934520de1bf40ef887caaef115c19e55759282381a8bfc8bb22fd55ce46c88dd25b33dfc96c5571811e036424bc0bd092d55be0b081551ce94d661bf9358aadb0d9435c556b835a437a7bdcf7b0e1555a628e8844aacf0b4419e5565819e32e2a75d4eb1061558e02f84a2aac31a3caae555f87c20a8aaaec6b3233d4eb614093aca4c3012493045ed8b7217b296cc82525b1556e93185b2aab322ec46c88dd08f63dfc4128916aaaf208c41b92d8a89708347dd829d09da0f843024929a89624a2aaac4e30bd9554e83b89392361554628b94a2aa9f06b40b2839d213d3dee01a8f7aa88f46fc48d5115a22a1b62965c5890b5540868b0814a9f2b158c6e1d2cb0a6d125e24b8671819e32922efc0cf1919125e06a8671092e12bc6e185df1f2a0ae46ff4f958bbe0124253874308be1bb401a847520ee20b44128661101e25541328073022616d488087791d9b15542bd4955a17e1ddc36c45df894e1d0c22f86ed05062554153833d0db21b5c336825f0bbe1ae24aac45f20ee20c441490451efe19844aa4dc3892e12bc06a8d708bbf1d0c22f8661101e20343cd82830db21b5c336869f0d6e1d7c3ef858905a2440419e842d24c5125e33880d50e86117c24b8f951282177c8108dfe8bbf2504024803508ca41dc40b9307105220b441588c5104a236c03a81131d9a4cfc6e185df1dbd3b362b186610b6a4a5c261857d26823b32999c2b91acd3e5624b89411b35370e0448517288e4c3a24bc0d50e86117c6bc84972042390a24bcd790092085406a8743060600d483b8817260e20b433b8563104a01d403b8661092d19c606a874308be196c33882bb1b8612bc7ca4dc38ce20aec32d80d50e86117c6e18f9520430124153803520420b9c19e8265274201dc37e91049f2b3e5470e5021809200d428b92911f5e1bf48104dc38ce20aec32d874308be203c3ea8da88ce3035433884af1b8601242538035012620b441288291efe20c4822865b0e86117c99986ed08ea2554406880f0f36)) (q (ReplayFast.packedGroup 6 0x1b406c501d91fa145c045863902a616fc9dd84e50de217c23ccc517030a406c7bf88d9106e23f4024808b0c72054c2df91d1277617c400786f109c904de920882881cf20ac45d8827224d03962e281870c6e1454016901d029e003c07380e520de20a4417882b1efa2264a4b886311b604dca6086170f3207a4a0f84090fca12b4ad0c97111e6160aacfc4cf26d956761b783a9205e2462acdc76f282d565e0978178a0970b8c825559580fa00a2ac9c09902fd561e34d86d8a3031a5c8c05581829e39b2abfc4af00a9121e33b8563090d440e0af9102aab31dfc3af50dd85ee0afc86e47c58b121f12aabcfa10be9550e8998ce0a6431a5c99051dd8d361b8c120820b23b9550625480548b8f1ab413285c6aa5700c42558093105649daa93c4cf2a1b158c9b647c581de1f1291ac3872469531626786f6a96303bc8dc52859f464a12a53c6a121dd526e35084cf0db1525602784a911b6236446e88bb118a209423d945100ee19dca49c6ad04ca1b42936c6550fa2142ca4d926d0e3d03ee07d91d6a92319dca4d5477a386460c88e5469aa1a1602a25c4cf0da551168a78e44a87b1cec34c86d8a74b1d0c34c957ea6cb0c9c056533f92a61ca2964c6e722f947b629491eca5771f3c407523d8c96203a8e5c5632387141c26791c2a3771cec28582c328c945fe15f9374a2ef1d0ca95517386fe09ca881c7b30be943762e7816d2749207e0598d4e8d030b0ca49467b8d0219ec40f4e3f93ea08845024e338442251a70fccfd006637ea68fc6390c66347a6ffc5151abd37761c783530ea61dec8814dd79bae05540b08ddc9bdf053c6f041bf806a20ac45d809108f611e40a681be99433f341ff4c91a2fe4b5a3edc101038d1f263e487da92cb0afc14f4819a5b6024a409d23d02911f162b785608e1b06048054659830a259409a44c180be1304a22449b88f611e40dfc6770ac61c3204fc09f01a606fa10bcf690dad06fe04f9593037e085c24d80352b0e0a9c146873b0cb238f46f7815d25c246bc414882f0cee23147cf872109b21eb436994370d5a38fc3038e328cb3448c32c87c52396380415a8e1e8f8b379415a8de88cb300d4ac4867708f63eac46e94c48937564c285873b006a1964ac041bf813e564c39d81bf019e35c46b28d73093618e4153806f2069144628992ba893735c46b28d730c7205749709491235d06feac980352a4a19dc23d88c3211a06fa10bc0cf013d06fe01a95970125027eac981bf0a021cec01a9581042e564c0df809f2b0619dc8d7901101aa324204fc2a7042e126cac981bf0e7600d4288867708f646bc46188272602099404f80d50a9b52aca58815d1c3d027e28080d5006a027c6fa4511ab06564a10bd593037e140439d80352b02564c0df85010e76085ca25959c842f00d4ac981bf0a0246ec33b847b1186209c45d849b260246c4a3b8217056a01bcaab42178e760a9c28091bb0d361b9c39287c506fa012401a867708f622e47bf88c30d2e1a2c23280891bf203543af8fa32132085c1338de90a9a3e6440c81150a22204a24dd593037e140439d80352b02565cac18677235e35cc0ae80d51ac906fe0df8c9d194200d424d8093105a20944148f7f011e554c980806f2b16073c06c4ca19ae206fe24d95931bfe549c0df8035012620ac46d933f0c6255ec98385631936327ca1d9365194137fe24d8035012620b47d5847b0cee20ac46d8825260e158cac9873b18f2549c6b9943b1aea192c86e8079098635ba32cc2a728d1126e6bc9593011e03646ff849b193a38f403791732a820124153873b0cb245ce01a95428cb300d40a681571bb64b4496a818122ee1964050449b8936329428b82a70e76556499f917308be50f28b9c631054e1cec01a814d25920ad40b081551c023774141869b267652547de823f22e649d42128fff028a06b48a052c9829a387c2f3845f2b29126e28b873b08aa126c64f92c911b6529c99f52c9854e00d42328089105622ec04892c908f611e40a685e3191e19dc27286db25aa1c8a24dc73b006a1154153943d029a126c23d86772afd50f628b91e720de0994414833d1efe50f26ffc73b0a1651dc6ff850b2b36567664b82b50dce0b54649559b8092145c28581cf0e7600d48bb867708f621f445c88c31efe209cac59300ab2b126c23c5559806a556446d4dff9c3a0ad4aca8dfe87b7142c39094af07b6180aaccc06f24d5455628991552689529e31894a6a2ab236c4159154ab2f1cec28594771ad60ad46b395958d3645da9d2c39d2749564e02a8e4cab231d141a4449b809222e44618fab1efe209c46e849aab1f434c88f44bf8a3e12faac6cf690da1562e1be80491f5e02841258fd2ab131cecabf5587812620b47d5847b0cee0a3439d94628c9f135432750dd8a264372ac2c5132a11560e39d850122ed5606049882d1f5655d2abfc2d926ed55f627c8604aa4f00d4049882d1f56549c23d50d58cee4352abdc035012620b47d5847b1056236c41488c51efe4c1c863933ea6c33dfc46290c6837f41dc01a81bf26c1402e324851f2015204e8fe937d10253f4e07a84171fa555e610882a4a7bb130c03c43db829a4f7204fc6e722ee1c9433b847b1172230c7bf8827013e0b9c1ed833caaef19dc1f0557588f619dc8bb55718e8a512aaa3c4c7093d550e8d7809123ce) (q (ReplayFast.packedGroup 6 0x5a0e4cd824b132d59c6179821124b20a927accf59070e117cb405479a12a51e2105c20b0481375e6eb967119f55a0626c812cacff092c9ac4fe9849645cc1bf87671fd13d663a18f58aafb13b4abe567d963a2d041db8b5cacf718440904f59a0761dfc36c844b1eb159e615e9094a00b03f43089004acef108ca965675883e097ca965673955a47920a1c143038540fe81f812ca9b705fca6d8176ace3375c67981591a05204e1a7875701e1050e409814296432dc45a283b716412d865b093b0aaa717ac2f48a7a9eeb00b4aa94b61870e10740ff8461041a0af47ba4af595ea59c45b0861116d959c6307860d16c52bd657b8af50c162c02b37c7a1256959b6778966b8e5a3c8ab28cb1f164e179458e53f38b4212842ca4f75870e0d3c096877f27e5095612a8f74abe7094c05495f2a7670e349b580812765227e205889eaa1b129ca86535f806214748f38091105a20944148f7f26bd57be0ab9650920757bc48156698a4624b280ec58d203a437aa34c5cf233940760db901ca31f00d48c791bc89b7148426d52658a2600c4255804f0a22499446d88d911ba22ec462882508f24b3c03b856501ee0df4a3456678dce0b2499d820d0e461c9435286932b1e1e8484c875f0bae13eab32c5cf2cb54646018919120ed42c6934815d216140768d1955a801f145c0c291d10142003c41b8f7f11b24072026c2ad0099598e28b88b91f563dfc46288dd24424d043068534a7eb08c49fa4f7584a200a244fc3071eea227c21d56618e6e518ab2fc50b0b921f449b986030ac605344a655358e6e08929b1c2530601072632185c90b1a246c86f936300ce0722903c769261a39f6903895084571b9c1504225844a46343e586970e41089639187250d2e1a2ca9a40078456001c1124d839cfa063c6c1565d8ea61d64355565b88de596a985d30b0f0d596e28f84fa8e671f943999659927e25cab2bc36506be0a42b2ac5172bc648b2966c0490a2e14dc9669290aca300d4ae69649929a46bc41596492ca1594e910925b0a21594646d8510a0e714740ae9072a69f053c48e8829269d593e44e962aac9b5574897556b8c9a1754ab5564b809e49923e4c6e90f9159269b08828ac8f15d48f9548d8dce5232b22c4eb2449590e011814aa44b11b4912910c8bb317642eb90daa6d357340ab9368a6174c2c3994fc584960c147e254758eb21d6c2ca83690d714fd61c293f48f7b094ca3a47bb8f761d1c3de4443885a44fa21fc44306aa10fab20c36f205e4aa2b1fc20508c158f6291854aac770e8c86b563989e213cc3d556378ed23f7e7ef930c9a63388c6928eaf1a6158d6a0f925b237958ce02091a502e2037ab18d1bd24b64e227c6c02f04da3e32b17c03d0976017c043519d8a164672acdc3b32b3557561bc95d4a4f3135493c52d1859a4b42962c021258958b605a95eaac571054ae847c58bae1f124b1c06512c54ff61bf93fca243040489040a38a36028a923c52d248d42de33f90b6a4ef324493b562989924242b13c52112594f6608985b2a51709b401691a110d220b400693d8a0e741cc4858829251556de96795b700e916b62b985aca4bb145c024925d2689589625e92eaa5e34b9c418882b0ac6411446d92f0aaf712a4abd5245806a12a492256238976017c14486a120c6441e879938709ce441ab10c4d320f5578e46d95e311b1587e356961d89b21b5ab0dc039234958660c28af6ac2f00bc1368076a3031a2c8c05615808256ca8f8c72b23e1584e34d86d0a87b12e4a1e552b8aba54aab08c50d02e24222981c26d2605583e29b92532361583635682652c17133c36b560988be1d0c8a2560785ce425ab02d57f1109449601888251f5644949804f87805e3e1c98055a784da569a932c513095a4992b01c5632b49414e2189052ac0319dc35455ff8a3e24b2afec571090557ee264941cabf316542d950cf858a433aafbc7e10c253ade1b8888c9d5f3abc75b55f585560acc76e512ba25638baaf9c42b060151d62159474a543103c95048d191a22562895c2b905663ac2699c035225611f2693ce2f1a660ab4693487f90fe3e2aaf8d49d02ba480c48180012bdf423493355ed8596410a46fc18f0c6616e42f788fb12063e7c7bf886511be02940f4830f2715122633b8488abd702cc44251858ac64612af4c88501b5579e33b8720a88317542379440abcb0b8c99b55e390a63dfc32c55e1894e5072aefc1ad1f6d53ce9bd801523f5225631c872d2776236c47e903129e51bd633386f50f1e2252aeec15720dd576e0168096abb305a49dc547b80b251ea384c18524411aa604a8831105e41147cf86a90e11575e05c809eabab075c953488d8682223413a55d382aa358aae8c7970725573e188843aab9b055c048455d895a144c93541098aba042407855cb8caa4f8a909c04924254a269449450ab93158c31655c780ca149c25055c58a2e3eba7d4c26d1f51452628586772291570e2ca9100ab8318c42b190feab7f158cadec12709b2446aaddc0b91109012e02588aaab67141cad955b9899e45c2adbc57d02264402adac4cf090956ce34c84b90909512e34c944aab631fc440352e3806a46bc049814d25c552560189494ab5f141c34c871eab5b12a486555ab895e432aad4c4ed21a1569e396939eab4b138c2f955a38952027a920c08f0a5a) (ReplayFast.packedGroup 6 0xfac1ea83ed074e0e1c0ff868926d640fc36c833b0a912c86715815d1bd5152636c87fb2186023c5908afb02ba15243a78dea9643023c71587410e9f0384add80dc8d132c7c0ff8aeb02ee0e1c9b5812d00fe1a249a4905f1c0a0aac70a468983fe0e1c096807f02ee4dac15982b90d12417c6fb4689888a0cec579456992ae254448490010d121d3c2b44b1f870e07fcb404b1d9842179c60e4b1980da04b258bc50301352c3622c81769617145cb074b01910a3bba57dd65116022bec5fc4b018bd617a45f74afd96022bf42f485e516152c065e68bd10bce2c5257fd5f51ab20ab46954afd97962c3257dc5e717e52be627a802895e72bcc36c4259883e096257ac039266d2bc632a8af095e73dc43674af182ee0fac1f686011d7e0fac1f683d515e2180c27690ce95e313e486747e9a62e1fa2577c0dd00fa02b2576c10901e215642d54aeb82ee0fb41f489a38e6e1c824b9c4af294905de1c38f5902ee0d940ff846092df1e34307841b25e9204e209902c8f6b183c20d93ec8f2f0ee4a0b472f8f0a42bc31e4397933e26944d989af0ece5a42116c9a90051080e4d1802882ef3ffc0bb4183ac9e2584a0b4177a8222d84b3b952d0842394cb46822d02ee0e1c576921b0406060c5a28af916e62d645b78b650c1e5a14b484183a822394cb46822d02ee060c11bc7650ee22d6a0c1d41116c23d64b3b952d080e1084729968d045a05dc57682032d120e1c90d872f12e6204c0ff8807030608c40cac73705c9060ea088195030608dc1cb8afc846f504411b8b410f2e2d7211bd411072e26bc5a48b7b0f264f6c2f2896f29ce235429687b50dda0b9410682372b2a03821cbc7852d22253c5a5902727d9060e5be8b5f169a2dfc5808b170f0a0dfc2f287930496253c4ac889d1126244431e8183072d0656a08860115fe2bd42d08aeb04962bbc3078b7d16be1e141bf85e5129e224c0c581951ca12bbea088af315fa2bc42f2878508ee255c4a88909200215a43a793b1042a1a22575cb170c1e2baa4b9cb5716d22dac5b687710f0a4fc44a7479796b62c64585472f96622bbc5958b3f166e2cd43b8860f2d222cea101c38715da486cb46822d02ee394ca968421080e5a24b3b8f5916c2504410188050f2e1cbc5988aef167e2cec59b877112e62c14a06894f204e4fb4308859f16651cbe1c39411080e486c3cb872f16e62d645b790f12d0a07e2397c387080e486c3cb876b0e5e2dd45a38afb16f22c644b98b1096331e4cad4472f870e101c90d87970ed6101c3978b7d160225cc58b824b06fe50344a7889301fa167c5b1497384620204b2b472f8df643c44b8897312a624fc39787310a5a0c343948b13010203823cbcb4b16fe2dc45bd8797163e1f92576d68d045a05dc729952d08425a24b3b8f5916c22c8433b8b1d16322cf457688050e4234c45938b770dfa5022698cd310e02502684a8d369a632ca459190f10df62d0eb2c873095db5044b3e87710c022d0c69885e528122bb45948b1b0c1e5a4459254098e0208ac7834d3196962dfc57f969116f52cf65b096891ca65a3411681771eb259dc5908b1d16325044b3e8b3d05620abc18483051a6220143008b432812179458a81ff01021d04070540984563562698cb77076e2d1a59ecb2116c2394cb46822d02ee3d64b3b9689163a2c645938b29167a43c458fd33f12e12c76a088d31164e2c745948b1b0f26593c4b08f7728122c7a698c22b212a34c2590d68d045a05dc72996892cee2d84590838728f22d144518b72a1872c9c58e8b2916362c94581876d2c9e253ca064b21ad1a08b40bb8e532d122d841c3947916412cf65a48b7b076e2c9258fd0c3163d2c665958b3d076e2c62b42c7670eda2dea0fcc96b0f0905de0fc8176845b08b40fc903b0efe5a4c9d8523586fe3f125aac3052cfd08b65aa822d040648d2116cb552d12394cb4688130a1a08b2ad4c24b06fe50344a7889d204e224c1cb819527d9539e4b8897512a624443c2863b0bca2d6a57fcb6b15fe183c5bf4b4396865a145b54b55ad1a415c0bd88131ca65a245b093b12b5208b213ac27516aa2d6c5b78b7b16762c9423b8701060a3bba13ac78506fe255c4a8887311aa09d41258b3716562cf46768b18845b0e1c096806d069e1d849d8803f042a4dac04d822d00fa5a1c4cd89af132e092c3c2837f29cd5a36a96842116c25044b4684ed09f2051c0fc92a320761dfc9d891df02fe5a4e9b5905c91a3008c15244b191a212c2b48c78512d64f82b46d68916c241949d84e53aa5a1084b448b61029a394c0a393b109f24192729d68d1eb2080c4018805029a5a245b09411070e204c729969309ee13b4b48809b002a0064b43569396c25a241509691a7620e1c90d968d100a08c42d486d89ca70534498957d20ce452c90d850b0e49319eb488e2302be05647294c5d98ba179c2f48c6098bb31742f58c66ad23388c75381511cf15a3e3a084bead1b3d640ff952d08425a24b3b8b61070e0d3c9d8812d00761dfc3ab9411010601f49b585ab2d1a3d947c2968f07c20372b47c387069e1dfc82e93b0ad1b053491a93b1213e5a2c4098dd7013608b401484ef09ea18aa6edce1d02b2376a5e5cbcb0bd62f42b45c4e709d618aab44c41f2a595a1e1c38029276200ec09646738ce6130c35c4813870e204ab42c3b7163d))))) (q (q (q (ReplayFast.packedGroup 6 0x4a0e205843aa4e30e0c1f48460a4bf0e2c1d38946a4b7093413b5259860a4fea5aed325012922863c98b5c826704cc450406180c202b291bc37327f148c609981d51ba147364cb899d044226a211bc07f05c658b411b8e2a911b1dcc110888ca33b093c57d4b5d8bd22d728cac0f52709461e01b8dc2a263311c62c83af1875449601982b5012543068ff90c0a20b141c241483f907e185a861c5172bc614e2857c40b04960ddc8e65091855e388a81fc835260140b639b87bf0e3d3eee1198fba9a1700f46855023a32a4e2a80ec0350e793ff60da82069ff711648a248198a2e20627fbc65b27c53f168ce87371f89080610080869fdb4b6c8d04fdb8e7a3fec9794fc5a642497a59dc56316753e0616686e71f3233cca784f598e563bbe22c87d32289394e86d90ee8af314142e585cd21b612042bc8e529dd70aac9454e9f8cae172480e4e5389e213e47d186b30cea007c2504e5191b60a9c0df49a38fa6268a6f4c36306be072a698c5e52b351c66080842f1ee11c3e387871909f51fa63ee87e899e7172c2789180977f0b1c1068bbf20b931c620e841f05491f1e27b84e905c61f1c3924c6f8f7e1f2c84c4c6d8d361c7a3e3c7c70fb24262381c4e30e05318e018923698c3084417e942497970b3c28786e70e4e00fc8d3933b041a41741f38bca98bf144c256925485af05a416b904298bb092c186917298b704149f948a188260e540d0885b114130fe21081ca8e93092c18582728e8f30944a787870e8e1d24ad087e4984b409c7e087e50e9a160a611c40b2535308627e8480983b145c050925b245907260e4920b0a4a4b122f8c8fd09ca4a0c2f84c1b8b722d92606c6330b724d4a604c05f098e021a603c2ad1c112ffe256915697fb012428b8031095e49c25fcc4af28762314ac24bf3ab1e1c925f8c6e70a1e13ea5f7c3772b9d204e3c9881297db0e24129829097cb14842a184fa97c71a84267862c97bf42f49794bdd8ba61facb1c862a97af12a445c8fab1caa2374318851097ab0a7c1508213073e44ba5e6c2b3179a37ca5e9c6eb073e433a5e6c2ab179a1a6c6f24bd18a42174427d4b698a021ce434b8b690e492f3615389a3055e1f4c6f44bcb848a0e147fe4bbfa2620912323c6472cbd1bd63b586f4977b12bc024912510724caa5d8c6e726763ef428791a70d36109459f872696ff00c4882930096fb0b3ca124b7ba2ba51425bcc2330d9d2dde361905c96eb1404aff4b738e6e461a5b8c5032bfd2dbe269909085db105c07a82ec96db0a0c82e4b6b857241da5b4c7c70ebd2d9604595688f2b409c3ca87e492df17940ec896e96c7046c7f6930c96c317a45afc3cb11d52d761c08b5b8ec64f9a5acc37b03a7074c9534b5783ba4a6a577caef01c12d561bd81e125324ce2085c42b02152d363b783bf06812d2e0f1843c91db0dbc3ba9413077a23b440e834296934ecc10a894692eb07f4ac948f78c22106cb3d93ed11ee25d25a3c13b01520712087c10f263d2d1607a81d926dd2d0607b854f0b063f6c08e4b3f87ce48c209ec559027a03c2475c76d0686223c40e88eb12d215ac3a687b88913158c2444b3d8a2e33c259dc67715f12cde255809e966b12ac40a4b33897a128249ac52112692cc62dc863322512cae7c092129653168c407495f92be41da593c63528b52c960168093127254ea590c4af27412c7e0f98f84963b10f458dc8af162f254c3c44b0f8bd21ee2586c3752c6d2bf625780310092145c37e853725222c2c9d088d904960df47bf8fc5014221b457dc41701ea224a575c4af16150e1e024887c80fb01f41c38b0d025905de27686eb221901f6093838702ee2bac03e8afb08ae0fa41ea823509b24254b3a86d70e820f4c06e4afb80fa0e1c7e6817707d20fac01c809b09da0f548674af9806a408c23e423b88e211b427486030af508be11d822f0efe479492c8af915e31eac84c4aeb870e3f3403e484d88da13a439286aa8fd355f49eb4569a7ca1e5a2a4d3fd06fe3fda1f6c7670f090d4674f95811a9509d606f8b1701ad060e5908cfc80ff21340c18d0280fb01f475f8177070e07fc9b5812d00fe417a12cc1532c3108de6f581531bb1082e05d95ba830733d40a98cf280fb060c1c381ff025a01f403f854915d605dc68383e907d6026c27684e907aa0a84151802304b1060e1c381ff025a01f403f806d207e4dac58f8af115d605dc1f483eb07aa0fb41d386d50db259d419d87fb100a082c11b818318ba2bf4380821f04ea1d945aa8b1c84eb31b42f38c62830709d42b4835118be30fc638876d03050d463b18351177a1e14344d3e5282d0d463b1837f0f0e254446a83510f2e30322b4cc6118de2f4c611876706a109d6380827518b62f546128c63060a11dc77542758eca09d45df8bd70f0a593c4a742758eca087c1bf8b550f0e307460d84770ad108de34482370e022c5410f82748d132c3c5b78b71166e1d8c1a8c24b060a3fe2105c5ab0db21fec36a83e907d60f541f683a715f6112409f820b0d6e0d443ab87611eca18243448b2516365a4459446898d122c9c5f18c0718121e4c3cb84150fd12c9e3b2878512a223543b28b2717e61e5c5ee4b278eca2c9c5f684771c552c9e4a888d50f2e4acc3c68be48d132ffc5f88bdf17fa2ec43b685eb0f260dfc9f34549963e2bc4575817707d2) (ReplayFast.packedGroup 6 0x5c0627a84e90bfe1de43e09098adff1cb470e56fd877627dab15c3a92c55294652892bf14295bee3f28a3cadf34fa448c56f79fde0a8ab7aca3907762832b79d6dd261a1e1c3b38a2eade329441d58a10addf103c2048a509403283450889ff136e28041bd9004addb11cc23687130d555bae1498a1ca94b0feca5256c3856237ca111ca5b14565b0c10a822305ca27eab70c47308e21f3cb7056e988e611c43bd875eadcf375c4d256e592b61e22b71c46d08e215eab70c75f09ea00943d087c1029224c2b6fc7792b095b763bc96db88da11c42fd857a8287108408081429fd70dfc1268feaadb31824307860b13a25b0454756d78e82387265fc4ab197d5b5611c9408ada708b44d856d18df608b41dc8a48ad9f1bb490356cdacba1fc265fc4a9197d5b2e3b496c2ad435a844f753e79b6a4f9ab64caa514660efc52d56c793de1bec4f5563794120f2451b555993ea251c50650f7881243dc1c9422d804e006c0108025045a1bec4d6540988e611b4b1b531d88e611c4aac4eaf93f60efc4fa4db5ad4a502269bce231d5e4c7469b4dad910a3cba642c46d08de36d46d68dc109561a0c64282891b255b16239846f2a115b0e1ba92b6ad8311c4237810d0b295afe27a84ef035a18aab5ec3810f0d5aee1c0837914c55ae63b7876314715ade212933aad6b094ca2e56b394c60e4c5264d2789ee11b40138d27110a46b21c9c79308120ebc1c956b19dd21a0c78056af86f6110445789530f0e1d8c3b28aa4a9bf11c4237810d0b2a192ca6f4eb588da11bc75a8eb309523ac2a74caa514b62a8ca748a32ac3322d421d4a05ac32283c5028a08ac33586437f86fd15495ab60368ff8ad5711cc23687610ed61d8c3558aa2ad5329d45208a2d07662c3261fc101187d2a463068a909f731d8ca06878d083618447dc894ead4f256c45a931ead4b0efc1d78a28ab3b2934ace8a38a63f0ddc20483af263d5a8e20483af08755a864ec83bf13b91cce20c8732ac730854b1c5241839e490293bc4ab24ed42d604490b495e3108c57851c58dce47129adc03126b540b6372902c8e330e3438c4ff782e63fdab4fc77506852f462388bd0968f07bc5a34bb1858e2ec23a4c3770e911cfe16c873eac870dcc1a156058a5a58120d8c64d036157ce01a847aa2eb1a3c8ba53718d424dc2599c51f1665204e1dc88128ce7096c33953cb864e57ca685c069279513362668d0a86530ca4b214ddd86be37728aac4a922a9028e01680a2a483027492050b58a2642d2b02c6ed2c095a7644280dead3713dc013969986660a7a71fce3f13ce276411189d4aceb59d453d4a21849609345105697833237421a8c4e908da006c2378f1506a2412c9dc965cad2b11b423885f72cb15a4e01284f502922a6452589ad14fe3fd44e641b189ea13bc0d89418ad23375c4cc568d840a07ec4d356898bba15eab43c3d5045d2bc627b84f5083a2bc2b42ca8308ee2a92542ca79154e11dc5425681943e11dc50d567d939211dc4e15677acbe165c51c85a5151a263c0ee80f71fb159d623b8a92acbf11b423896598f0215eab28c2cb1edd4b0e27a802525855926185967eac8710b49b1563988e611b410e821f14762a94b1bc77f0d554aae4e6898d155a29fc9558a36a9cf009c00d877729cd281637d8a04abeb006c01081ff010d510e27b9442a25713a400d95f49a4f44ac693561995421c04557560f93e633f2affc4f7004e0b3415155f583f6026aaf1c7790af5573e239846f1ed138fe71f821d043e28caaafc3f72abd3f2e00d80211f9556a6013801b0d36090aad0cfc90545565620e82a4ab0b1e6c84c4b4d86de2d32ac0c5e5134d55f65068ab30786298aab4c18f2369551e1568a048c5f13d4277862eaa5b014c8c7501582be4052a84c2570d71539e3bd8242a957136407054a587ce0a8aa3cc315062229cc36589eaa8271e041a9540994560ecc51f51eba3d629529fdd3fb07560ebc50753fb93f60edc53243b1a7f627ec1d88a2aa7f70eac1d489f4a5a713dc96953f5a7ea27dc1e48a4ea7eb0ec41d98a0ea77b006c8d250c38c72430a869c4e900364ef2843d0d321314126134827100622ff423c847b00a6145c396929325124a4446c88dd20920bac7bf88c5104a5424495908720354be6254851b006a11e49838dc311720c2497c53f38952592496353f1a4c60e3a9f3ca6514760ea452753e5934228fc1dc8a64a7c7017caa353478a0a15cc9a353db8dce0e74166964305454b4e01382a2a5a305940d492d0a38b0e7416692d2a13f06b484f50158a32014c0c780a1238a429267ac031095e40da13cc361069e09e24f9d0151c5522f667a88bd13e5158600a80170b121584278849ea1c311cc87048d191a20522587c7630f1a2c3a6f4c0a91bd218243f153d786f64b049cccff325054e1620f832b26a54dbe1c09636a6a707fc1c552fd99624bf46c64c29878a0ef46144285841a0b141424cf5a95633d27f7c7a10fbd309e1d683bd184d3de63b1929b0f0e0d6c7f7488f877a0d0c4478889103622b47bc811aa69340bc21f489381ea1034449532586fa4b027ecc3730ede0f2c7ec4bed849e4572192c32517d94c7e18b843a96bf17ac5af50198e36406298bc37b0f114bd62fd8fb4a5b704ec2138b3ea58b0fdc9fa529984624e62197c389065e1182945c1cf2b2d)) (q (ReplayFast.packedGroup 6 0x11cc013801b08e2008401285b50ef21d7c3d08a41075a5b6c101481384ea23dc406881304ea23dc407493b92761cc2409c27514a623dc5368a7314ea0dec27784e90a9611cc013801b08e20084012958518de1f3c3bb877b14de28b4986895112b6222445a8f5b13fa107c520829314320c3c9eb8f6b077a270496d8202883f4c344ad88b5075224647118e1d2196251a13ac2750fee09d4400827514f229cc53a8813083e2864186830913be27f4b6292c514e228b4127930d129e248481386af0e964afa20fc2750f7a13bc47b84e90a9629b41f98afb0712107a1f9c4e900360fcc1f887d308b22c3e04d874e95f709d447b8a6d09de13a42a587bd08e6006c2388021161d204e13a8a7911ee29b427784e90a961ef4239801b08e200844098afb161f31bc3e78885270a107c043845d01bd2bee1c4847308e21f3c20fc41f14ea4e14230898703e60e043c489c1129e183c8139380902709d447b84ef09d2152c3de847308da11c450c8c6f0f9e22146d1881304ca5b1436786770eee2dfc3558289198d204e53a8a7308da11bc4ef8e4f12aa092c1bf836106ca0854230935318ba07cc4c3886d15f627023f1c32b2d3109d613a87bd86565a6a13ac8f704ea13bc27487fb0a961ef450c87e308de11cc7b4881304a61b5a409c4f709d2517444295ff05261c923f1ca7714ea1fec23784731ed21d8c2119353130e5af44a7889d0fc611841c486d68f7b29dc13a8a750ec61fec21187bd26a6261cb5e894f113a1f8c23083890f8f1f1c36b47e389ea009c00d8021004a07cc0fd89c1040605144098f6f14811f1e239846f21711ef653b827514ea1d8c3fd8a7309de23dc274854b084629b427b83a708b21ef44c396bd161e254439289fd11aa1bfc6f983091e0218e43dd47bd8f7a29dc13a8a750ff629cc27788f709d2152c2118a6d09ea11bc089859b020a1f8c53485fd00fa277c2f28a2d061a092c77a8efd24be08842a4804f10f91ef653b827514ea1fec53984ef11ee13a42a5842308e611bc3de8a711ed228642d981ff0fc6277c186824b0a9201b4b4d80e101be0e2c3e388848f7b09d447b87fb09de13a42a584230f7a1f8c2d94b0f874e49c49b78a2c8fc70cdc27b84e9010207fc1c580df01c2221417187248f7b1ab413a87fb0dad09d653b88f714da13d400d802109de29e43c687bd0fc61894535860b14ea201c3b1833b0f0a253c81392bf2e264fb49f08a191382101c52081f3224237a45a380a908c2021c1eb82748fc729dc53c878d14da009c00d8021004a29d4403876306761e144a78951204e235495f87b514322704a6c81f32d8237a42308609074e4f845878a4107b2080a3deca7714f21e3447b8a6d071229d43b187e3198a253c81392bf0f6a28643de89c0998b4c34b5e8a2d130e041403e47e394ea1d8c535860b03f21f8a47bd4b52e1a29d46628a7921e20dec1c0837514a6261c51688030b4a01f453b8a69020a040453588f7138143c653a8a7314f248dc5298337040a200c1c48a770ec61e343c3894f12a2409c46a90f11432107c23083a70f6e1bfc4fe927107ae5aa291bca7514e629e421888090f12253c4ad8921113a22d491b940714821e84a3c96e9145951e6a038a410f420e9c013801b004200941de83bb040627f42fc82932032286453796c5281e29c2a03c3a9075628b496289fca46f103c21d830f062a28644fe82932ba22902662d70d14ea1fd43fe8a7714a61d8c1bd878712a2256c44488b5280e51e46628385071a28b44c383bf246d51e6013801b004200940fe81f5040627041e281d2a80f0c0c198832713fa28641e19282998b5c34a03808114ea52d453987fd14a60dec3fa8a770ec611cc238878712b622d4a3c8cc50d361a5c1488fc904a6290450c830f2d453316a5a8a732e1a29d43fa8a770ffa294c3b1837b0f0e2544a3c971512b622d446a8957127e0204237970f13fa0f0c18a843f0f763be439a8cc5292a4b5ab8ac6ff13fa5c3e11993b2a8f329d43b1837b0f0e255c49f970f14e5501e53a94b514e65c343fe8a5306f61fd453b8763280e29a43c38957127e5c3c53a94b50fea29dc3b187fd14a60dec3c3895b116a254446a847308e21df47e48a410f260ebcb5187b728f21bb44fe96d52d51501e4c38a5314ee29d4539940712ae254449f8889256228b49ef970f94de1bec539847308de1b3c7b48a19061e1cc2b86ca75296a1b644ef970d14a6200c3fe8a7714f21d8c9fe878d129e254481388d521e2286432e970eae27106c30893ecae1f107c1958a77040a52d4539802700360084012970f0f6e1bb437f874f13fa0264b8882030efa4acc534571188da0b1c85f570f94ee0814a5a84f709d2009c00d8021004a0e9c9a9963f010e0e0c06f80e1145a22141e587250132080ab86c9df06fe52d4539847308e20c5cb868a770eee1fd453c840f0f12256c45a843b18de1d7c3e083a70eee5c3c51696d51fde27f41d58a40ae1f0e9c3bb83a9077629044fe871b1fdd5c36218837f14e611cc23887ad27fa20244a8895b111222d498f8a410f4e3f2498e877d145a29a41df969ea46b29d44ef8a6f13fa48d450c95cf0da952d653a88050ffe1fe45298a7714f20dec3b1878d081e52d43c3570b8e2a5b52b84d70515015c1e4d783bd14715c1653a847715455c0e1bd83a924dd) (q (ReplayFast.packedGroup 6 0x1df45158a5506ea17945b089a103860e9c1e4897d13f5070e18193f70f76085415686ed13f60f8c7ae41b1840613d4274847308e211bc0e18a5914c606c435d8a5d102629943b1878512a2222446a84071f921df452a85fd0bca1b243a189dd1dea12ac7f5497d8e2a0264956440794ca1d8c51f840711ee5c2c9fd48f78f263ddca0b8a550bba597a203ca3f0f2628ac6da96cf145628fc239846d1b6a34c49fb8a55042a44420d8c1c314b2080c531847308e2296c23b876514aa5b7c532872912a2256446a881b03621e044be8fc9147e33b44fd833511ee0e9c9f2941103de53944c289bf13ba01c4b5d879e8363296423b8a552dbe1ca44ac891112a223544448a65145608c42038375281610a489d89fb066a06c24bed6df14ca298c3b28a5908e611c43c08fc9147e33b44fd83350e9223dea0b8e090bd20fd44d04749804a0e9c9f294110132536ca6f85b2880f5b7c5328a5909ea13bc5158375281627ec19a82310f4e10a489d8407074e0f2c1d289a1027626fc31381d90b362612203c375281627ec9fb8e090d060f8c3dd85e9134108c65158a3f1b6a1e4c9fb8683240d070e101847308e21fcc0e18a9b153a0dec3b1823115261e1c23b895112b629ec44488b52d46291c7e4878114620efca0592832dd6280a118ca9b0fe62a743b1837b0f0e25444ad8889116a5a8c52387a7263a28c41df93f88387080c3f98231039e11cc23781db03c6101c4e7898f085e537c0808a8d0e921aec554848f0e861cdc3a088850e9e3bcc0e194bb0c723bd23a4c4070462076c4e781e3131e04040f089af039e4dac27b8473004e11bc3a187370e821b543a78f69242d101e11881e303b6078410187f3039e11cc238837b0f12255c4ad8873116a101c3a488f7085e25f43f5875f0f021df43a187370e8222143a780df00da009c00d85b323de0204124824304ee3ad44cb80991c7d072e00d80210e861cdc3a086c9110a037c0e58101010d25f621787430e6e1d0444281cb124b04042d948f786f61fcc27a84ef13a2189cb51913b13791d26a6f859b12f9101e101837b0f12256c45a89591222254446a894f124208c40ed87f308e211bc20386bb0e921dfc2d594df1eca27444e189cb137618242f283bf0c7610ec7bb84a906b21d2c358474988e611c4237875f0fd64d72203c2030fe608c40ed827595f659f2118c20304622a6c1bd8275080e29ec3b3878712b622d43a448138eee56123a4c43f08821fcc2058409153a287452383c30526280a203ca9b06f611cc23896df0efa2a747e48763148e1e1c7f996a284eb2a6c1bd8a9308ee1d9453d96df2d5e1e1c1ac840d0816253c4e38a1d1242537cae78a871f7e2a52118c7f304ea0ddc1bd96bb06de27b4559898f14720f045268793075e10fc45688d51eee2a0475f8231046a28346768aa2878311cc23887a71f924c743c0970884eb1fcc13a843f1ed611041d3840b08120f0451389b9142a0f143d3929f13350f0610187f304ea10fc220840b08120f043c489591222101c7b5832d036244ec4de94df224216ca0d8c46f0c1218fc25484af1d0e32f40d88d0d1f950f06abe8329944a0a4c5264275840622bc492895310e21e2413a8203154611cc236846f06522aa43618f6913da1d0c39b8741144a1d247ea84af2d610ca61e084ab27060ca21e0d25b065327b419c846d0e6e1d044428329144a093c9bf84a9197e5ac41448eb484eb1fcc45789530f122acc459891110e211bc35d8aa904ea0f0492d86c913d90f0625784ab0e823a7213ac6c913da09349ff8277131e12bc0fb86410bd226ba101c8f714da09d45298813078229d41bd898714d61fcc53b8a191636009c00d8021004a5a8c21f8f6b14820e9c1e289c10f4e4a7c1014a1994ee294c53a837b09ee009c00d8021004a073c0f081db0406270421781010f12256c45a96a314821e9c4fec13b253e070c1f189df81520a7a4c3ca5314da29d41bd802700360084012880b13be07840ed81e3040627044c392a325b628b4b798a411fe624624efca79081e29d41bd847308e211044578953267229a44ef87cf0e8638224efca7114dd0f0647b827510260f045298a6d14ea0dec3f98a7714d629cc3c4894f12b6227445a89fd13be270495383a7077e504451649df91ee09d45298813078229d43f98a7714d60dec3c4894f113a04040f889de93fb073c0ed89c10202277e9b589df06220c2c4fe8a1905260e4c5204a7394ea29dc529837b14da29a42f2933912b2244453981db13822beea6f85aa94e729b4238846f0c7a18249ae4a6b8b6a294c3f98a7708e611c453583bf075e28b452087811f9129ae5368a7514a61fcc53b8763130e5af44ad88b512ae21cc0f1837b08e611c494e8c23087a270450c840914824f2c7e482930efa48d21e0ca5314da29e42078a7510160dec1e08a6b130e078c58e4a6b94da29e427a847308e213bc5398a690b361894535860b0f9e3882539c37b081e009c00d8021004a4ce45aa894f12b6080c45a92a903b6270496d964f14810f0653c8a7506f613d423884ef08de29bc5388a692672253c7e083c1254628b41d48a4125b618ac4e08f652cf629aa1e0c3a709ea13a4013801b0042009410185ff077a0f041d68a2d13fa29043bd87171fdd29c61d380270036008401296dd2822080c1de8a2c94df) (ReplayFast.packedGroup 6 0x70c0d882230462040413a837b0f12256c45a8951111213d427487f30c060c0c5a68215065217a42f289a504761df44d491cd1eb61a0c4cc92070f26267c149899b0816308c3a481cf276625ea194c78912a22354b5c87f30e5611cc231847108de1ee43dd878b0f1e1e443af83292972158c5b0892f0f0625e442286bb0a5e26ac3a0848d1e6109d627a84e90fe6180cb5c872b08de2a6c4d78a3903c217a41b7827503a610f44e7840b29be289454695cf1552123ca838f1484eb0dbc45788ad11162354b4f8b4d0f721eec3c783288203088c11896b9038606c4181847308e209d43448a9b14720dbc1ca8a4d0f4e3f24214877d154620744848101115e22ac4458b4d1eb608843418a0d13da1eec1f182930d86177494f8a2515523d844e7919d131d20760e1840d0816273c51295cf27961b52080c4f7004e10f43a481cf03b6263c4e7810113f90e561b784090f26207455189090f6e505c67686830bba28345a68099110e222444e88ad072a4a2c21e490986de259c4b4888b116a2d3421e8749042a08840e7898f276627b240ec47308da11c43be875f096608545a6881d12d25a24a0b4689844608c4b5c81c306f61e1c13a822304625ae4239846d08e2254446a86890efa1d7c3c596890f711a264ad88b512a223544ab890903860dec13a8563044608c4b5c82030362261c4c489c11466270c3db874b0f261a1c51486891c7e27d41838a13279623dc4dd49c38bba253c44e87af0d061c04aac80990d1228a4204839525164a6a344c7a707c60a4c94f8a130d1226ea4e0c95111120dec1a1498991aa22240a6846f152628c47ad8b4d14061a0c04c87b70f261e4452392e707c634ec25496d6930f235444496b90fe61cac3dc87bb282e1e2c3c7832929d22d343808a292ab20f8c149929f142626ec518868983b6308a194d2231f5a52e213ac22304625ae410181c30fe606c4239847104ea11dc19487832cea5c146168fc90bca1e2434487da865306c40e18223046209d419489671116254c4be92b1261a263c0fb873706061b243a089ed0622283404c874e92fb4c5c51c43298386088c11881b1065209d238acb0d14610ca6b5c86c9065228c44ec85e506220c2ca0b89f514260a4c5144329961a2a6c4f685e506220c2cacd8329141909d6b5c87f30606006c0108a81145e0dec3c38951111223545a6821504ea1c54364874113c20c444ff80990e9e57a40fb80868e2b2a0438a89ff1fe216d44f081f7276512ce39b965c84eb5ae423984710f0629f43af86830f161eda118c2230406070c1188275096659d44c38a8106f61d8c3c3894f12b6227445a83930fb61e9c4be498784065c143b3837b0f0e253c4a8895b113a235445a83931eee1f6c3c5897d87be4a7cb3e88f783b64a9a3edca4308ee2922259c47308e21e047e4875f2cbe1e2c2ee84b306f62d6a259d65f0bba2a8c3b587b9096625823a4d6bb169509d611887f309ea13a430182752e0a597c540427583861fcc118822306f61d8c3c3895b116a0dec27a84e90c06080cb2f835103a609d21a8c9a508ee26a2118c2230406070c3f984f509d211c401084ef0d764c743c587eb0f4e08c4301874906f61d8c3ed8c5b06a21e244a888d51eee1ee42f4965f13490d463b1837b004a13d40a4878b152a291c4d38a870812123c3c3929b129e073c44e902b06a11f6e3ed8a471312269c2048b568fb71d8c1bd878912a223543dc85e9133e25ec20481e325351d2601284f502922a6c4d78a4d03c217a420487db131e5aec3a447db955226bc238802109de11bc62d8a8d091e0d4479b81f10c1a273a118c1c3263a1e9c3bf8223036208c43ed903b27be0fd44f6831114191f6e52684091536263cb5d81e30e9310f445584b3913a5aca118d31d0f160dec3b182310f0e254446a87b90bba597c2da4231a63a1fac3c586bb08e200842778c5b04622c5c4b342318ec61ee42ee965f0b55088e10181c30fe606c45598a9d06f61e244a7895712a2256c44e88cf111222d411186bb15561d243ed8a4f081210f40e781e103b6078c4d889d1132210bca6f8a8f091e12cc51d931d0f161fac11844b386064fdc10a93b313de0c441368a0f09661c5404c852d0e9d1f6e1bd87f308e611c43d38fc9263a1df451d969f15051d263f9830309ee0e9c3a48a4f0f4e4c7451d83bb077a283c4d887150526026451382e506163eec4f7474987524fecb858a3a8447080c3f98ab3153a0dec3c4895b116a2544444894f113a11cc238846f154a11dc541822314761e047e4875f149e1e2c3f587ed04620e9ca08834f080f0d8cafc423188120e5421e812f039e076c0f189d10fb62642111c37b0fe60c0c7ad8a0f04464fdc11089ef046210f42058409144e0a4c5274231839e078c5a48990844724841d48a4f0526289c18589ef0d86503c55541c38406070c53296df102647aa0e1ca590406298c0d887ad0ec6070c52d84770e5229544a7895112b2256c44488d51036088c51f823119da1e0447b89fb074e4f943a4903b03de261494c89bf2d761e7c8ca826913b9088e4908a5b08ee295423984711f921e045158375281627ec1498a1704464fdc11089dd0d86503c52e422394561d8c1d383cb0e6e27ec4d080990606088a0e1ca590ec61eb4181847308e21e144a8888911aa101c3d38fc9263a)))) (q (q (ReplayFast.packedGroup 6 0x40410181b102761ff42398471038609dc5578ab314ca0dd4586930d07520ef44a7895b149e26c443c8fc1116a1e9c7e48293253e1df451389d115060c3c205844103ae264417781210b3e2a3a177c18f05dd09de3fe827714c60efc32e83c19c3a12a42378e1a84ef1dbc19f802109de2c341df83cb1b6a26843d38293253e07f404c80ad142e197406e80d906060cc403688912d41070e08081b102761ff427b84e90e4a070c1ca8e23076e198413b43b7955a1bfc5064395867e0f247574277820206c409d87fd038613dc239802708de09dc36b83439ed20a7a13bc4e909ee1c94711930d128e254444482770dfe0ab453082231c120c9c51142778ede13dc013964312fe2d2413ac327053d070e5578ab314ca283c1bd831507763f8c9378e0913de102c1938a26827706c4080820309d213bc2a5880f03862abc5598a9d0a621da41ba930d12a22564444881b04ea2a7421184f7004e387413b8a0f27ea0f1c3d392b5136204ec14f89d1270a2d144c8427786664d4c13b8329846216d213bc33326a6006c01083c083870404407842309de13a42a581b1003600840e18a9b06ea4c344a8888904ee0d0c199935327f20f2c4d3968d06510d0e54c84f709d21c9450186ff0792388a13bd30d12a222241ba876f04e9070e0d8876f020209dc55683750f1225444448275020209dc556820303620dd43c489591036203c19f84f709d211bc0e184a9095e0d0c3928a092c6e388c7f18947199227ac156828d1c110d0e10184af0202108c1999353131a1e7c4e681f308c20cbc3e342778202203c21184ef09d2152c0d88203003600842988277068638741e583b3079226bc5268a0d03f602643d3829306660cbc070929f15de021a1a1c531101e13d4274834307de180c4d785e91c790d0e27b84e90e4a283437f8e4084ef06c43b78203261a254444483750a62256440d81c304eb0e9c1a1423189ea0e520e1c101101e108c27784e90a9606c400d80211c3a0f2c1d983c903860ccc9a982310782267a118c47308e23f243be85b4838713dc01393f513321e9c94f829f136e4e145a2897e8363040410184f709d211cc23884ef038609d421187fd0a9606c451b96b9146228e4298878512ae25444ac893f11aa24441188e1d04ee1c944fa86ff076e1cd451482a91f921a7c76b4277803600841999353130609dc4ce83c183f60ca604c832f010e038213bc5e903be1902118c23107de0f5c4ce8a290bd21e5a118c45908ae0e9c51b84f709d2006c39289f50e9e1bfc04d87b707b21e4c51441b189de040427482750ffa152c27b801b263a1fac0d883830efe11bc1a6921b046a08c4727947506d201f42d94275838604041018275065228ac98e87a7147e0f0411893fb04ed0f0623783e8865309d40e183c11472070c13a83290783040423783c107d30ed490d43c1a63a1e9c0808203046209dc1e183af13ed0ed61b083851c9d0ca60e1837b0ec609d4080820308e611c451b83e9076a0f146da899d0f4e3f24149900f0d3e284c7af830f13b2092c19443b5946e0dec3b18787129e22741da83311c120c3c509829307810fa651b84f709d21c944fa86ff0786388a13ac1c304ea28ac0808a37040628e4b5c837b0f0e256c45a895111aa40044ab893f129e227449083a708e611c41da86bf146a0fa43a5879314523f243be8a2f07d61eec2f5899d07c627d418a843b0e6a0d6425486b087d728bc3a687af0ad50fa61d3847308da0d4437686ff13ea08cc355877d145e4acc4ce83e307830e4c51443b5947228dc239846f13b21b5c18b8f690446284a13ac3a70202080c98e87a704ee09d21a8c76306f639f43c3427788e611bc7b496c504ee29845568a2313d60c2c1114277a63a5b1423784731ed21e9c13b8a17144a28544eb96a727f909deb628277061e0c344ee427788de11cc98e86b904925b143d3878b04ee298c4ee876306fe0ca62a484af261509de1118a4d13da0ddc98f889f115e22c45068871127e5b5413b86ed095e1cd2111c76306f64e643c341c3820211cc2378aaf156628ec98e87a7038629941bd8223074e09d47b496c5144e27bc18792831fe6501213ac2312bfe5b52111c2230462486c1c286d684631dfc27b8473109a08d436b4223a63a29943d38a4f155e11cc2378f690d725b145138361061e486c19e93fb1c11070e98e87a7149e1dfc0808aaf156611cc237838303860e9c1a6921b042a08d450789ef0dae0ed41898f691362289c7f28fe91505070e0808aaf040613dc274801b09de1ff454e854b0a6238740d8c45708b20fa41f58725161d04063fd87f90386088c08083bf075e06c451c83c1149906c61018223038604041df83af078a08c41e181b1086e10d41d387f304ea5a944fa897d0526253c509892106165a843618a35049e3d5436496c884eb1d8c239847108de0ca43c3894f1f8209d43c094110ebe0d3c3f58406865311b498e87a7096608e44fb42758ec6080c238846f2cea1f6c3d3929f2cfa09d423b85e50e5e50543048f65151109d64ff829314360c2ca7289e0846311cc238899d133e1e9c7e4931d0f020d42080c2230406070c0d88231020209d41948714872b1df411d43298386080c0d882230462040413a837b09ea13a43f9860308de1e244ac8911065226740f085e90c8212a479d43298406) (ReplayFast.packedGroup 6 0xe2a0d8c11f0202080c0fc8809100e085c10583ef040a08cc22b844924e208d41eb802509ea052434b81b1044908d61eb802509ea0fbc0a4847308da0f74355420b9012115c1d384f709d21c9411a869f28865ad41058324876f13a4277846f125a14ba11ac4e909ee1c94239846f109a085411a82892ab20fac4a38ab3076e0f621f5c46f147628dc37f83d99e8212ac674422587b208943b187671505085e08081f91012115c2248807040a047c27b84f508e611c4012821707de49c41eb81490f561d7c1eec7610efa08941ecc4f509d218144d790d300fd08961eb83ef06ea28bc51d8a29133a0fb42f58568842f04040fc8809100e08141d3811f09ee13d42748473003611c41128217281221343be92d307b2181404d83dd258601fc4d789971fc626721eeca0d161a27d21e3d6ad06710e4e4f789f113aa27644f5878d0dfe481a19cc65d2d39085e01080252d0e51f20fcc11f08e611b423787770fa61aac0fc828305a2085c37741f982020ce4406811f0eee11cc23687d30d5613a4277892d03f10dc623984710f9d07e63e98661110a13a43a780df27720b7414481f8867313a4277880308ae152c1f94201803600843a782012bd107e61fc947c838700d48cd411f823e1d04277811f09d2522a08fc393023e1de4239846d08e24ed209dc74308c5047e19c81010726080c27a8473004e006c277846f0276201c405833b0e6e22140e1846300da047c2cd80810c4a1b5461f86b906d2092403e8243078e0dc40fc8aa315122a944f38fb913910dc651d8a39146227644dd96ab0f6a25aca0641f98ee60dc44f789ed13ca26d40fc87b486e30dc444643c7956a2a9c51e8e3313e108ee11d8a9f1522274a11dc23b138e182c4e2423b8c1e1844543411f8406040419c813b1016201c0e184b30406040409d880b100e0cec19c8737110a070c27b80272d6a565408f41c388de116470e84a91e2d047e080813b1016201c19d8737110a5ad41c486c306720e4c27a84e90036118c3a7846100da070c04d927104761d842d98d0d021a03cc08f83eb078e2acc4c789af14723f640ef8a9a878f1e144a789591242409c40d83c707b90fae512898126de284a0e1c06d100e1b0c405846d08e205d41ec857b0ec216cc686810d01e6047c0e18785129e2564490902710360f741e38a27143a1ed44dc43dd953e264c1f589d2878f503c5558a950f6a272a0e1cab51146293209dc13b038509de1ec809a83870e4c2d2820302020e4c33088090e86118c39b874f110a0ce4259827f0386388c8699695013218748d583fe8387202439b87430cc2118c03682890caa0a3c3a784f709ea13a4239801b08e20f1c04d81c30d0609dc3c0918b07ba1eac3af427784ee298c4a38a2a84ef101c13b8ab2880f251c51e8a3b130626742078b56878f202439b87430cc2118c144864b0caa165c3a788850c625a541e38eb50d062a9c5518a5b146630b4207926e878f02640a6846f11ce0a242b183c7080e12a46dc8db70b722f7a203cc852a8e364a1e3c099004200941e384a9080e38721e3c099029a11bc4738563004200941e3840782d20ffc0e28111073234321e3c46f1c42387474788df1e290ce608083930406101c210848d1012123c259833908c61cdc144846300da18c42b1846f0caa192c47385f7078e1a0c2a443c7910a11bc1e386411e8a37047808f33202a3d22320c46f09523be479c8f3d1b76057c46f461d89ee009c90b45f7ad925a540e145499db212a4769452fa5da3d2a259c01b0042021c37b8462891f10842d28392891b108409dc805027510860808407100e202c19d8463074e13dc0138421270a56549a9442189ea201c405833b003611c401084ef08de021c1c4846106ce108431595f888c7038406f87372c59101e08084f509d21984403880b03f6180c23784710cc213d4277810103e618ac0ff85b30b2a0da4203845d067611cc23787372bd21ae489586d5058e0a42203c1fb03fe13d401281f3028a0cec1d380212bea030c39b896d05ca349cb48439387261984231439382761d0409d87372e12080c0808a850276101c3a196850ec61e3444280df0f0a253c44e902707261b54ae792bf2d010e4e3c6827f257e5a04180945d084a47ac1c987da88c70404238846f08534d7427a84ef23b218aa203d709040604ec40091eb0ffe0404542847108de16ac7b28609081e0dec3f38b1712e10f1e75084a90e823a9209dc4070db1040609d8101078e101eb6286ce87d70e043cf411f9546262c54989c90702076408f43c78276040436c42ef9a1a1b6213bd677135d070e5528a5b1546262c4d4837b078a07747bc41b188da11c41e3413b902611cc236847103620cfc09d87fd038609dc1778a810efa3f2420085f70af50f1e32a857a85df06c41ba81c284ef070c1d381b102761ff413b8b0d14c509de08081b103861dd41d3836f04ee3f7c5564277836204ec0e182ef074e0f1c586836f0eea0e9c1f5898f205e09dc21d8a25081a273c30e912087d70dbc3ba833f2562222447593492b3a22b42f581d704ee26bc4e78a250c3a2d1a1e3c1b102761ff40e182ef06060c3c18b831506ea283451289ed04a608cc1f4898f078e3f5c95843e981024eda1e3c563074e263caea89cf29be16c21bac3a716190bbe1d38b0d156509de18792828387)) (q (ReplayFast.packedGroup 6 0xc9cac6422589d2006c04d84f5004a051427b8027042f277c06e42018fe60804637879b2dd2021c27480270036085c04286cb048a0dc41178303110a57a406f96570136073c0b181f703de44ac59f92f525560894b7f8e22845f0dc400d82010f365ba40138087042e1b2c122808518de13a411788851c1257a406f96570136058c8958b3f044908be27b802704e908961d88a3f2dfa28a210ec4d92bd1085e100879b2dd231bca3e82030fe613dc239802708de0d0c368420388e611b4a67420198de1e6c04384a709ee13d4013802109de11bc100809903a657a419883232132539c15292db015a027c67b8d071a0233ac67f8f9b17ae598c682420186e21fdc3fa8c6f0f365ba404395850ec21de43bb87cd09b2080c100969d01660c0c1988323117a47344cb899b2cfe26ba100c20101bd082e1de83a9133d080e01284a709ea04342d081f1028a3dbc101820b14722a3454d8a6311da26ba105c3ed129e256c7e088b50416085c4ce8a2b13760eb45ac421789ea00940a2841f137e29647fa89a0841726f452394151489080e5178a811486107c52a410d88e211bc2d78207021a52842ca4201858203620fccc2714c1074e26c808683632654b46860f1365050e1b481cc823f13dc01395a0820313dc0138c6f0f421d3c19182a4810f13a400d8021023e06c43a181430e261b243a081012daa07e404381d325462c3a0fcc11f03621d0c0a1871302025b543bb87410ffe13a400d95e901364a8cb6d85b483a706c408f86c91f9504060e981b1023e1d0c0a184730eee1ffc080847108de1d7c3e096e30851074e0d8811f0e86050c38987770d925bb43a090810e9d050e27484ef125a06c439b8142839705a482541438202047c100821703f213a400d80210e9e5a740438143039610749a983d704ed072e0fc801b0042021c080880b0b4a072c04c820314ca298c52a8a2b03a62682101c1f904060ddc1058a3915022acc5af89ae841707e4101837702021e244a888d5041628f451d8a2f133a1e341e292b284170ddc3c489511112082c54189b1077a5a7a105c76906ee1e244a88889255d080e4f689ef13b227844cb81d3976e2d7a0e5c1f90036008404381011016167c2d2864b023e085c0d884e908e611b4013823d01361aac35d87610406074c1ec84270395074e03681d31552283451c96f5049a087475b41d38c96006c01081d3084a2d1c09f8a0104920c441e3420394ca298c4ee8a2b13f608741ca89468287040408f8201042e5a740fc801b0042021c3a7888509ee009c10581430545074e51083c7062222920a1c101023e085c0d8820309ea009404c81490286202c32585a50b3e07141ec838b07820ddc3c4894f12b6227445a81d3133a26ccb15899e83a7074c1d68c2883a72c340e989ba828711c4012846f100a050c118862f26b9085e330880b03fe07ec194420b8402047c08092d320d21d3c04c82dd046a1002100c11f02020084012820b281208bc08f820b28125b543bf81f902020084100880b15e20f541c1935308c225b489595e8840313a400d80210cc20804b4e809b010e0f7c81d420b8e6e06c20fcc1b10d92047a0d8c10109ee13a400d80210362082c10b82250dae0d6440488070e4a08140fc808706710e4e4cb89a1062e26b21acc20b004e13dc08f8777210d08961ee828f0102085c0d8811f020211c42378359100e08941c9864b0efa0d9ca994359823e11cc1ac846d076d0f761ac811f042e06c4080847308da595c1c983b78eee31bc35543939012201c1c4963e86b3085c10581b1023e040434f869b05120a1c1128359101a198419c435989d213bc401854b110a57a489580de844b20244038af12c7d085e274820b09ee085c6378724842f0c0c105811f020211cc2388225042e1dfca0482150ebe1e2c1c988090f420edc1bf96e5116a21dc8b983dd06b2299c50896f117dd0f761bf917306b2531a1dbcab514c6283452696ef07561f948148bee8727047c11282170efe0c0c239847102020e4c3af878b2812085436b820300360084012846f06561ae41b4824900fa021c1db9673156a28944c7873300e212a466c43b786fe53848b942258202047c1c9820b040611cc238822513aa27b44f889eb0efe1d7c1ee89ef0dfe0eda1eec78b13d60c0c3d089db07ba200c19589e513ae14c439943dd882a275418189dd06f60eac9f4843a872711cc236833710121ddc14186aa844b11b4013801b13aa08f44f689d912aa27bc1e48392842f082c08084f708da009c00d8265047a25549a888088417047c239846d08e2082c3bb875f0f8215ec08f820b0eee11cc236871b0202085c112846f0d5608cc36b83230d72092423883030ebe1e843c582152daa0f744f889d713b627744ec84192df10f761ee8a6314aa3fa450b43ddadde0ddc139886d10e2409c4578a5112325bea1e0d70707810f661ec89e08717298c52a8a5714ce0e2c4df422589d213bc496822487b327b44f189f1136a0e2e5db9004844b040410b880d023e11cc105877708da1c6c35582332e22080210bc11f08e6082c3bb846d0e361aac11981b108de393c199847308e20d841b2875f26a611843e096e32235082e0d8810109ee009c4048807040a082c638832e841706c40808809100e0ccc105846f1c9d082e1b083652c7d07e6239846f2ada) (q (ReplayFast.packedGroup 6 0x283cb1c925903a60cac5134225820204ec54e8083010e169c4c88599151e03dc12189b103f6201c21184f709d20cdc1c4846107de0892121c38103be2d8a09dc0830b46021a041c0830ffa040409d80f30202090a122c7eb201d090e27a84e90bfa391a11ac26d18c504ee04387bd020204ec0fd84f709d213d42fe8201044b1c940e9420187de564a0fcc98d0df6262a0e9c4e909de24b413a41b18b5e5284b60413b8ff6020a079c0f3150626c42f38a9c81e7554cac089a48107020c0438545040a03cc3de827481e7021c26c80830202021c2a284f709d220143928333040a0b3c0704083810e04040fc80f3010607fc09d880681e707e408084f509d217f440386cd0402116422e81d30e6e1b1c10180f320ba0d2a079c47108de13d4277820103e618ac08084e90bfa07e4012801b03f616bc2ca80f3100e1b1c39b814508b2073c19d86cd094e009c1218249048a08940d895031c7906c60fd84f5004a07cc0a284ef0c5611640d882351c4109264d7897b2646269211ac1591bbd06c60fd84310362554c54e96d9156d080608081f9100e0cec26c846283a710c427a8025018611640fd81f3028a375cb73968d132a074c4bd41f98202151c40341d3936625bc4d8410182021354043410182020804124880d03f213dc01394a503f213dc013873703a6080c11a809902c6563a124c1f903f6021c3de8c6f04e907e6080820109ee009c124880d0fc631bc0fc808704eb1364b4e424998de07e40e982358e865a720fccc6f004a021c0fc82770b42006c2cc8249019213a404d8101040213d42778329046a09d43158145040e0fc4b3788012d263c343968e4884eb08d4100810103f209dc04380b1094e07ccb60880d0e5613d4277846f00de14dc46c8e3b1caa35e211ac201020213a400d81f9013603241248277010e16842cc832909ea11cc23884ef04ea5afc31587cf232608d41cb427584020404274801b03f2026c064824904ee021c2d08599065209d477f4329804a13d430496c1028a081c21881b107e20914b3788012d260894396823484ef021c0fc80c30162040410084a704ee0ca411d8515030207c445f872b0a6e16bc46d88d90ac622ec7bf8dc3241200040508c8c86530ca413b810109ea0804277862508de021c0fc80c30192129c19a81f1117e1cac2d7856311ce370c018833919850cd61948277020213d410084ef0c4a092404381f90186032405884a7004a051419a872b06863c2c72f8cc31e0a4b346cf43438162030c237833900620d0c7a68f371b8a41249cf434388de0d0c7378f3d259a36e21a1c0310a2625246e188dd0ac6209494b811328a50ce62748ce52196422465a4335820213d410084ef0c4a3c34673810109ea080427786251e9e040427a820109de189404384a708de0cd479e8db90e5a4b347374335820213d410084ef0c4a52549498f5286534ef40fc427783f213a400d809b059e07e40648f030402040427a84ef0c4a09d411d81f1049211b423895e3252d09d60fc80c3010e129c2748cdd1e923e2476a424982025c0210ec46f248e330c77b92fb1b3d07e60fc80870e6e085e26c82038e8657a20fcc101040207e4637821c83f3117c40641018cc204040fc820307ee1dec1a984e9211213d4012810103f2021c10183f70ef6168cb7487a102921f0496287ff06a631bc10a88032dc21d3cb7389af132e0e4c19187672d064d62080c1f9040607f404c81012dd1080e043820103f2080c10b87ff004a006c2d18fff09d2026c3bd84f506e20d3c1c296e90f421f040a496e71bae26cc4cc8393135e267c1d592a0842f07e41018087003613a404d85a90b463ffc3bd8a63042e167452b4217930a03dc4d08a552646073cb70420383f21dec2fc83f909ee009c63796f683f307e410185f907f625d2101c08703a6200c3ff81f903fa13dc274802704061b2c39182752d39082e2378e41194614d4a4a8e38840711b4239947d076e11bc27b84e908e61b44391969d1ed20cf20fcc0870b52200c10b81f90f42168c4d2899d134225ec3ba820b2c8622244a8930d135d07e610b820309d2006c0fc87c30f82375c04d82c1048b375470481591c2107e610b820303f21f0c3e082359bb638f20fcc0870b46085c3d08203100608043ff81f90e5a1f0c3df87c1044b378471181591c8907e65588a3714c207e44c68a7f0eea0774b204217842e006c0108025044a31bc0e986612ce25a72112c66108e611bc35c87ff042e080c40182250caa091412483fd046909261988c6f2d3909163688245203208d2122c77708e611b43e983fd2d3a1aac1919566844b11cc23786b9010e02141128777213108d627b8027223d08963ff86d0842f080c043802109de1ffc1128217046a02b484c87770cc2037c0429462846b11cc23884250f9e0e92112c20309ee11cc01384710cc2089419187cf223d089627b8027053e259411a421d843a021a10bc4f709d2009c00d893303ea0f9404d82168407009404384f5028a07d40a4822505260f9411a8245059e5a7404284e92112080c3ff9462848b021c070874f010a1c6c38b822f0fa222f211ac4f709d2006c19a8331058643b48fb8203045e195445e422f933a26b44d78997239a266c9868fe718b9089627a802502921e840a281f509ee11cc013846f0ffe089484c8777053e) (ReplayFast.packedGroup 6 0x96c1308028842f0d943f8420b86f2224c4a24203895a3e32100c6770be6158c61041f9829e451c38441d3873a0a920d8c4bb269905261ce81650287520c1524133a8a223c483b411f856e301a086c1752b9504060ad82bb0129021e096936b010b0d84727401b803611b4718402782ba55a2012c3810f1100862568c988037009c00d8085010d006e043801b020200844078027094e13a427b811f0202006c38f846f0c621514325802506622814473820a81e718ccb2940278036047c080802108e611bc043880f10121b442d48f69021a296c5528aa31316279c50f840b06161d8c111824b2d5e3fe41d383c5075e075c0a180f31492009c4e4410d88de11cc00d81010042047c3688f69021a1dac09996c70d061bec5308a232c922ab2099c01b023e1b443568087020200844078631094e13a427b871f028605240998511035a236c029882b228a136432a8ce1195a322c970962d18ed04ce043801b020204cc27484f7023e1c7c26c8cde835b144c288924d09290526043801b020213a427b811f0e3e11bc26c8cd6828711bc00d8101023e13a427b871f1c72006c0808021101e021c0998631094e13a427b811f0e3e390409dc513292a14d2086c46f08e6006c0808021023e1b447b48087101e16742d48a6513de2acc4c88a8f144e0ddc96080f70816092c91340f38036047c08096d2804f1e9c94f401b810e1d0c39b801b004b19840e9401b82020084043854708de009c473801b0e861cdc44284a70e56202c89d81d309b2080c012853711ba20940a1810109ea13a42fe846f022607dc079810d1b6e4d6c643410d99c6026e0188aea804b0084080880b09ea13a42fe8087094e026c079810d004a36fa04dc09902de07e470e4025820213d427485fd004a044c0fb80f302923d0c66d8e7500620664930402782020084043809b0c96202c3f587430a8e1cdc27b802703a61364101809902c605bc88f409b80361d0c043873703a6040404380210ca2202c04d81f10361026e27a84ef0c4e1684103401b820200843a180870a8e1cdc44286cd094e1cac08f84f709ea13a4013801b09de11bc2b185a703a6168c2cc84d91016080c82e81430c4e1fac0d681ef2132026c3c082cb2ca204ec1528e1d05ce41e48c392fc828713dc27a8027004a44ec15182a5013210b418082070292050a08fc11f0d8e021a08fc11f020200845948086823f13a4277892d023d04ce0808021010e1514407411f820200842398471010e1b2c35e880f101216a42ce81330efe4c747e4878b023e080410b8a6313da2ab44c78a8d149a2aa41bb80f7263e10241268fb2842f5b5437680870d96008410b89dd13b60ebc1a842178ec65b5437682390efe50344a888d50f6e0e9c1a94201820200845328a83132227bc5598a8f1556293c1bd87672d7a03dc1269342823f11cc0808021101211c4099877f023d07e6010810127f628fc52783c313ed04ce0808021101204cc89d8101004248f2099c13302760404010880f09ee009c71283ff080202640fe874f06462592099c13b0202021c010880f0c62202436584a70cee11c423795a90266387480787eb11ce14d446d88bb08f600dc6fc413b804204049f34133820213dc2748725010e008440782e30e7e10040fe82248107014c48540218106080409980870a8e169c36684a70ff60cec395813b0862040427a84e9004e006c01084ef004a1b0439b888503f2180c10b809b054e166426c81d30c4a07cc226845d08b208ec0888e2106d6098c173821d2019085e0998737010e151c10b41f982660cec043873703f6074a099c13b0106040427b84e9004e021c4038423026607ec7f281f90e3e08849a881d283f3020c04381331fca07ec08081f906660264112c4e909de24b4a5541f98efa13dc239802700362134365823c8267020c09d8101046213d409d810109d2180c04180870b4e1664100880709ee1c7c09981f908b2115c0e941f99c4607e41128f6f133e0eccb2f899c844b108c27a847308e200940a481451f9207cc3c0899d07922664149832f045d07e671184f508e611c401283cb03f205240a28fc903e61e0451885e91306077c75341f99c460ee427a84ef1ede319c5228a4703e617a431389bd0c1a3d32099c0830276021c2d385990202080440384f5004a07e41168225039e07cc22c81451ede092437d8a991516292c4e680f70f260ee43068132849308b45498aa115462924b6888a0844b04045028333010e13a427b871f03a508860fd801b06660fbc04c832f26ad08060808ab30202020c04382010d9a169c4f78991044a1b1c552932512a22224b2f810113de2a943b2837f147608841a24225820204ec04184f509d2180c7f28a3b261a020c043859902022a3c4ac8911010613d409d84e90c063f9451d87690bba2a7404382010b4e264436689ef06fe1cac25385630ff62adcb6c85850c76144c8c392b68403021c09d8083020213d4274847308e200942378807084616642d38a8f13220e0407b878912ae256c10088730c0615d40fd8fe51f9228ec527822513de092419983ef01321184a6d900706c21fac35c83cd155602a41268a270822226a100c1010106255c100965f147508064398101010e020c2cc8a8f0b4e264407b838102762a7412189b103f608941008249820227bc27b84e90e4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x324ca1f8ca2878f37d427483c70b464b5c46d88bb287e33a496b84a9006e0b6c33b88dd104a2364462804f28a2171c03b45a38166359a274cdf5078e0c0c25484e900a658d476f85a30a2216a43418ce3247207641c345a98952014cb1a85a30a22523c01b851319c216a441088b928a611e423d811503b21a1491091d71072232496f44e9816637221e3c4a90a260f1c31c92d711b6236445d8f7f118a13a42d680532c6a30747c180510c0e4d040c6824f19260486018964b2412472409045ad8a5a22146b344e9a5ae23644628f7f11b622ec29688850952144c16d8037287e19f423c84e900a658d47c180510c0e4d047b9824f11ea249c35744e9991614bc6d04495a41211ec101936110410f1e76f84a9078e014cb1a85130b46144467184e9092a208c41081d911763dfc462887d218e48222d1c8db0b4e22eca1f8ce0892b00dc91c93270d0609b478343c78a5a22146e395ad1b39045e1e385a3022e37d424a9153018a33f22c0c017247d13e6b0e8e4f04b6097c8b34495a5ae12a4289873b051a02e406284d909f200dc24a805319d513e60628cf6822f0f1c2d181171bea13e4639873b095a013c62f88d911ba2314412945119ee1ab4017807704ca512c6a344f99bea168c1e381170c7231cc254873b02750b6e25492d7006e51aa08bc2db1bea1cec91780b309f2326428786390a26119c256804f18be236c46c88dd1efe231441292cf1bf600bcb258077022e04541338d6d01163074b1a937d03a2226c2f888f90b76160227cc50f0a26119c25492d711b6236445d8f7f118a13e4649803708f611e433b867d0e461b6c63c808b00a658d4028934109ca16f46f6449591b6236445d88c508f6435424a45a3878e340c2d1922f1c55168e6fa80b30952143c18186ed0a261cec2d685a3291e507c6e28edb0b5200dc45c95748b5b1cec25483030dda144c3048d730b46523c70080370b5222e42ce45a99efe23147c180510c0e4d04127927e8b4712a446d88bb0b463b7a2d3c0310952144c46d88d911ba22ec4628825241211ec96794530d0a245a2d1c0370b3b11ec2c2c6770a9115a639b95ae8a93143c3738f968a8b1a8c901857d299114be62f925304050f1e1e385450a5d151e8a98e2a8a8b454c718452f878e37d42978d5b0a8a317c63b454599f223744128cf7040631da297cdf5245e3ca42978c5f19a514be9178e0b1bf6237441284fb8406326227bc7d328b113be33b89a2878f0f1c01b8e06878f13bc2548df51c8e4b5c46d88bb08f611e46848e17078e02bc6bc43c7a5ae23644628f7f0952014cb1a8c1d1f06181c1e3934089df13bc018803719250ca6254804f28a20ca403b44ef9bea13bc25492d711b622ec23d867709f613dc63944fb9bea13e696b8737292913de28786e7059e44da27ac08d248513be2778edf1ab6338c25484e9104622ec23d8677059e1cac93a913908d903ee07d881089df523c46e88251c02327c274cf8f1c2104e638e841880173df4005813889670224598942f0de24e2a1cfc39f0545123e146832d05e6393a246c61b0c42203200dc01b1f0111ce00d870e88e3006c860446f80362f92085c01b0215043e00d810e88db006c5f842558036095207fc01b01fd118e00d91ec88af006c8c0442d80364792214c01b0f39108600d91fe883f006c7cc4419803613ea014c01b005110568a98df285ff0e6417f82a088231cb4a5144078fba06fa1fcc2df07b71a6c4d141bf8a2606fc1539245260e40d4971872b0ac618c4a4841bf837e236ca4785110e5618c41ed43f385be0d721f8d5e7235d0fbe33b82cd13450fb645d95f287d7459c1088e4e87bb044c98443d98cee2db21eacfd126361f0480385fe802712a42898467291e51b446d821b00250f361a993b10aea16d21e4c27906010f1e09082e91fba3d52079c19901e50f0642a90b2800f0efc00343b98e6e452a055c01b007e3ef499d820d179602ac0538bf100521ea42af938e876f1b9c5f94133857204ccb0691688767231441283b1a59e01d426785ac81cf231c07388ca875b347c68e43ab811600bc0278513095a119c46d88d911ba3dfc46288251f064884a2892cf00ee093c20b80fd04de244c44d885912561abc33584e525ca16fc0d04397805e013c28984ad08f621f445c88c31f56231441388dd28a24b3c9408076872b47a403043938036143c16d95250fa254d432a8cf30ade17f21c5c0f7049a49fa1c1c513095a51b46e1948f25124e7c332877111ba0934412886f06fa4d6a16ac03f0a1e0b6c39d82d5050647721b8c6a1177d0d66a368dc30ee245721a8d169294604cc1a2c2650e561ab4b0543439036046a124c249273d0cee7e3946c86731cb47564337805a00c468d426984d22dea19ac0310a2612b4a47939f28da370c94488d911ba1dc433288c5104a1a1c967935b123e03dc1be950a86670904ac386730da10cbe28984ad28da370c8af9288865309348ae427782c2420a13ac2f3064e0cb472742618b6a08b42d9424984ca53dca36423f8d362f2a11ec6db2c0d08ee0b2839d2959083e120823f041e1e043af42398fa2142c1ed82a7202e4b8c27c91488463066428e8157236908be5e6932c845b1df4864422589824eac95284cd0d7e166cb1742238ac64e1a002c0530a36474400291b6844341fc06e421d8036) (ReplayFast.packedGroup 6 0x1cac28782e1041a0eda11ec23d09e903ce72380c90e2603cc0368475072e3782079c1cf0a5a1c5470a88851aee3814079849524c91c560368475072d1c4e0618ca48e0700c402785130e5a4a4c9cf8dc328da236446e82710ee2231441292cf10924cba360c0c30b3b122c2b3c08f006d0e5e047848b001e02c4104c2091ada31e46d180310dda08fc395859d1186209c7c78d9a8413073c1cb8c991d96144c1d585371de21cac2a48677040609b44108f7f1f060b9c1848b7d04123e1a1cbcca500621bb42b3948f0e56152433b847b17fa0e5c75c463b8a5a02ac06f449580622ff424a45678062236c46c83ab11763dfc462920908f63e0c303856717d918366d08c8b040636622fbcc7f110a32ea19dc5130a6e236446292cf25122374412803128a64e7c07b827106750dc6a38943a865b1eccaaa88328653174c20c42ddacc62f5c78642d581863232124d3c5211108fe0189289273e09b438a418d807e4f4403590e506e104ee6bc87091bc501ae9e8803f0a260634169828301664f3c09d820d21d2420434f868f290e0d3c1b1836106be01ac35c8029021203c43ad8559074a59e4173832d1f061b5c7bf84a711b253f42d7413b816635b40598249007e0b4c9e7828327a2144c233820d21d2420434f9487069e0d8c1b0835f00d600a408480f10eb6156488f83a50db659e419685af0c62190c288813b19122364a4b8c7a831b37d4296823f031a037a124c4a9095a320a0c6c52d110a382c01f82c7279e14b444293d10a2653447178dd91c3218ec71640598d42134c9c3828900760164389418980621cb41244169910a3c9a007c0370d820b540078d0882431c0c2449102801f37d4a1a8d7900a6391c0078513024205a4735860d018a3bc20b4c12125ae23647bf85f700a6003c6f18f8305ce144c44a8e2505ba05a414e41219c6218e402984a925ae06b4b29963511b623640c4818d11763dfc4628f832682093c0908ca485ab1b0401b82d5065256e46b04329806e1b0416a8d07006e1b0416a8df51ab6448c31c82151a8e0ca463b42d59c9a14b489182d501bd1c4e38990628e2f00c4a4c435d8e6e0d7238ac031095a144c9cf824d06b11b0601b86c11a111c4e82f941121591c3e05c8ce28d8f221471846c18d8e1b02381c7b30e0617c2363d4350dda58b471846c18d8250d411f8e2e8d8337d43608639047e3d42360c52d042a0ca411f85f88653144446e882511b2231446d88bb095200c4247920908f6159c19446bda642107a320c5cf0c811ac639b86248d4719dc33e46898cee19ca01bc0371a1119f639b926c8ce71b9c16694f08c8305b48e2463b8c6e4bcc85392948c5f136414689548c4b49b4990924e8c4322146bb432f80620cbc9cf42c1854e4cdc08f4037806e0b048fa8e308c3700bcad342c18c3637d431082c11c0d1886376852d2bd635e230dc61b1c9918761658af4821b1434086461b8b5200da308c52d2c6517e6add8ce88b8f47d471745a9859e1b9c2868b728b4f00bc02784ad0a2606b428888db11b223742d388bb118a2094a4c9209259e01dc34294ec8a8b1f5cb2344e98fba0b8caf281750056126a247c04f095a144c0188511035a236c46c88bb118a482423d84930ee2476a122c6430fa24dcc39b88070ade091493642db857e0e749cd40838a8a020a0e8c68d1ed1045e15f848f26e900de08b8d091bea07447238e4d006e0b6c27485a90b8e17de0628e168b8f144c44a908f1c4916a6269936d0a12428433b85c7018a37542b185c70c72144c396889525e60ab446d9433029a410c1658e6489d3171c72e85f90a2616a216dc0371c9a391c0e88df50a2602bc16d84e9112a423c6b542db89a64db42b1851305b613a60628d6885b718e497988db11fa534c6b140379c9a37d472381d105b613a42fc80370bee423c7898513056e182c062852d2cd9182e3d986392776236c47e9031213917de6fa85f705b517e60628df689d337d4289889509d200dc30585f79bea014c0078e6a89d3144c0298895001e13a46e942db8bf217dc16d861105b636ca308c0b91de10b6e34182da8bef14b42fb8d8f01723ac2306c8950c17423c78945f98bf256b4302c0af1ad917e62968ecb0bef56ec6cd45c78c725954a8687092402534a01bc0530c7212a416d803725ae594c0d6963511b623640c488bb1efe231423c8f83268224a4a0745bb8a5a56ec6bb452f9b9e56ec79743c79b3256ec76442c1ab5a014c28984a9287e58d445c8f7f118a48847c180510c0e4d040c6824f1ece49f443d4275889655120e8cdf5078e391c29781d11946334c160852d013a16ec6fa851319962254020850904ea331a2dec7b3008214249b684850ac619dc48091028b770b5c06f42c180a6003c65542758582133c88686eb074609d415041d19c0e317c46c8f7f1f062314a28824f095a144c96788dd104a236c47e92570312063402996350c7200bc98091b104de07448ea452f9bea391c1e3852f0b7632642de85c68be31ecc83e45c7998e02cc64645bd8a2637d431c92f311b623f428988950c72332c8478cab2a4e534a2ddcdf51c8e328c297ce070a5e02cc6bc452f8a5e385a2d6c56329a516a644a84e9a11e37e21e3c5131bea12a4274863925ae236c46c88bb1efe23141e380532c6a30747c180510c0e4d040c6824f0242)) (q (ReplayFast.packedGroup 6 0x14b4442860c8e134b94a4046118c22385a381c1290246398a360c64b04ca0a3c13f91e928f60b9c04083192a2a10c4aa28d0c8c231844718463b8f7e202230dc3af21ed18461ee8e07234220c482282ab17fe00cc3088d870c3650ac674461b8a0a144c3968fdb0c6215cc87786770d3a1a34942870a8c23171c30891531c9918463088df50556144c39694491c8d18468a98e4d1c8e00cc2898fdb0c621cb48d0882b11b620bc414938b016e3e7c6bc8f7f0a26014c7c5922105ce060430884d3024e00f4725911b08b205dc5ea900907c60fec7488bdd006d184609384d31c4a446c0b087b32c0641622e3cbff1949168ea158e048b3b18e40ae947e84f309e464945679b0e324a24ac7b32b4a4162208d02d225d0f760078d08876f20ac93343a591fa52ca177c67705dd0b562be95f684f3454c7024241805a324a11ec513095a00b401542238faa3fea101c00f19f106868a98d06828719dc111408d82860e8c897803d09064e1c275808d21b5065e28386992b5e4614240418da25e470a08dc30d22a101ae2ae802d095a144c4a494a311b223741d592d8806f44bc2da402b85661042007c48b001e00dc015811b01920314035402b806e003c020811b05a64f3caf0802a823700dc24580c90acd00de007848b011e046c061803727a253540578169841a0b1c01c82890482420434f834f04f20d7c1809355074a425208dc11b095212b464c84a7283a003a08dc02b023637d40b4818c8237046c1ee800f005605ac0cb80c30a1a42242ce4197801e00ac0b5850d211200ac047848b034200dc007852d091602c40cb41a1811e122c0d080b1006d068608d8d7718f2186c6b3419782d6173c167846d209a577c295411b801e00ac0b5811b2c36046c015800f013a14b406f816b28d1046e007802b02d6143484486c1001e1434015816b2112046a0b4d4d5001d046e08d81690a2638147178ca31c2a080c24a94fa82d3122c0478037039e046c00785dd076e08f470b411b801e00ac0b585cf013a14b487180de811b03bc0a2402182d2371a007c08f0916003c06182d5011e122c0078021032e046c04684ad095233448d3818982c62ec2046c11b011a058c8d38e4d0043023c245800f0312065c0104189832e046c04680b10342144c63c8d6d031235a20d0c05302c606841738248834306849484197823641ec2538196804312a4010457f8b7218cc85d938a8237023c245800f0186046c24dc4ad1949065e08d802b011e122c007816323f1046e0cb808f0916003c0588d7302360b56047848b0192003a08dc1970236023c245800f00da02c416a43c9817236620cbc08f0916065c0074209819e328a0cbc0c9032e385a07ec837118e03f20cbc7130412073c0cb861b1c0200ac0b19043054e4a4c46c8f7f118a4d04396928900a64a4417488db206223f430d81cf011604bc233908f01fa18cc972857f0dba1b7c35789231bf224143d9832d0ee21c2a0cbc61b032e37ea104c02b02c6126c10483c923523c3a1e4c1cf005604bc1e48ee31ea2080c1d5882128760e5e7bf88c501f9082624d82091c2a0e5c70842099c9a126c036802b02c602748d2801916fa0b9c7c18839104a4c0c1048ede893700ac0b1849b018646a4674449b9c9a0274061820919c50f26015816323510e5e0368396831b073c2ce402b8792073c015808d011e122c01b8e17018a06321eec0b11ad10f266fa80c90056385a09dcb011b4100ae046802b07ba126c05783c90e5a144c29b802b1bea23647bf813a8937122c0c643c9879247d404643c9879200ac2d183c907ba126c181852d1b59168e03684fb860614b406f449b80da00ac181863a87930f741e48bb11d010f76245802b0acd0f261ee802b060602342ce93d1058e0f2405580af19450f261068d7718f24cec3738fbd223e10943a983c887bb122c0158df50e1220e446493410afa20ec4318185013a0c0c046808f0a5a00dc9e880df1c4a10dc0a894dd03ca18c41ee402b811a47d4015808d02e2030c0e7850d0bba126c844823d8a261cb429b88dd104a1c0c11e449b805602340b880c30606143484483b7876e3262015c08d005611d42e380b101860c0c308402b811a05c42869089016202340b8802b1f8a35da015ce4d0dce02340b880c3234a0b3c0158019053e0b9c7c18837107222ec412823d093613a4ac7408d811e122c00780c9011913d631c8df4820705bcaf6408d82060234a1a8e30847b13ec6fd411b9c2e08f408d8ca4847b393491783968207023c245800f0186040a0d0c72d1c2d040e0818ca51c2e046e30d8e0682070234726922f1c6103ce1869300811b023c245800f1c8e378c07981cf011a03240cb8e16811b032407986ed0a5a221416a80f3011a385c02984670a261cb4a479291047a236a046c1031bc6144c018804f039e065c70b808d0342208c46388db265e01dc967945128760df412680f70236211c19dc9211f8249ea0d0c8bb287e168a046c1cf032e16fc04641978e5a0cea07ed2211f06181c9a08417049e03f40d0927d10b1040e27a8103019e323a081c103032d177e64980b91acd065e05985de820716fc181808d9c0e02342898467287e22e47bf88c5108a48847c186070dba065c1278f6702061aba27ac0c3076f3254ad68c9281e703cc3898e4d039e469c0b78215066a) (q (ReplayFast.packedGroup 6 0x39e40bb811681b3453c104408d81f2004c09982ed023202348a780130306003c29681cf013a03620c1c51328921cac1468033012620a47bf920f236e48840c088c500a6060c16ed60b21ea133ca31864b0d1a18a42d587eb225d060e28994490e56133c146803d02ee18e40ae848b1ea639fc08b8e2128c61eccb00408d99c600f41468033012620a47bf91b7039e48840c08f8305ce133c007848b0e8605dc73d811728c605fc346808c82330ecc00940f98266004c1818119095a49046fa8131056a03e439d818284b7479c80f8157072e20820c1ceef1e2503e60098303095a03e208cc01302660bb4019818302320b741538c990e760a340678df524ce20a47bf8f8305ce459c115833d003e0064108825a85bb00cc04988291efe3e0c173873b0586459c115801f00320844669828d067a096e20e813e823304640c180530066144c66880cf1bea057493391b51052063c4628f2b09b2096a08cc18300a6144c376928f105220ac7bf88c511b604646fa9255241e129c2898cd304b63cb20c1c033001e333c06782dd1e4e0e540c18090872b122c26c828d10523dfc7c182e70e760faa16ec0cf1bea136402985130dda4a3c4148f7f118a483c792825b8c960b7211fd14f19c104ce009823f05da096c1ca81330aba124605e8df48267453c2488f510e5604ca248c4ad0066144ca5182b91ea10e566e4914f0729101e0278829105a2314412881520da1ab4132944a872b133c1ca928f1aed0e562ae8df5009e12b40198513105220b446288252b6d04ce02784ad0265096e11f801305da00cc1d9825b01720e5439d91c30ac64044048882f1f3e1c3c31c85f50f5a460cad7439580260ecc203803302ba18e4933882b11b620a4019851328fe1cac05c84cf091633a417b82b90966339c294864b04ea09f4a628e4f0cee0da41b086a91cc61bc40c081bd210a32aa13ec52904fa0a2c1ca44078e1e004a12dc01305da08fc1d9803304b61cec8a986992386141c643856323061c7c80892670c721eb4aab425b80260bb411f83b31ae63234019851302ba18e4a3f872b099e0a3401e848b02ee373c15c961d298a393c33b825f04b61aa44b287b31b510ece3388df486b3117c8a1423f85da004c1ac823f0aba3ca21acc35900250ec63198f2c86b337d405e8db285db004c17682b505720d64a158e4c86b33cbc39d86e7293e3c4a176ce311b0e00cc049851305da40cc3188ca5105a209441488c5009e0ec2176cd8709350b76146874328c6587485f86ad0efa43f424c423f99a602e46d9421f8eae4d7207cc0f90261080e2899305273e2c2c46c8f7f2b1504c6029803301263dd48b4882904de099c7bf8f8305da488208cc0cf193103e615c8e2e80af013c32b851321de1a743468fa321c605348378829076620b2009c0570406015c6fb8611006a015c08c821f0262004cabd872b054e0ad407c8e08843f046402b83590c2104c63088057023208fc10f82b51c123d64098421f826212a4289872b192a4cb44168fab2be619dc41488c5164a524c40a41318952144c92290b528e6461c15382b5029a19dc10f85631c124e749898c7f1982055c9688ca681f312a44d187d30cee51bca5782dd08f5004e9f9957b00a600d404484a90a2651cca479187002623642a98f7f118a3e0c9108607049e03e4098884112563d521e3c4a9080d08fe08c80570c2208fc1accdf5192206fc708423f8232015c30884a9047e1cac77795bd1c12158c15a9306847f4914a3982a7056a19dc4d18e08837f12a40df41198c22015c25489411c29015e1ee861106b20f1c02b81192af5015e3088057078e14b428984a9006a00ac2488533055e0a9c2dd8c911bea08fc3958eef1d8108fe28984a9006a00aca39823f0cee268c65845bb86b20f1c76f4533997209a6996882d104a20a446284a9260e205c3b88513006a00ac134953a878f015c2e3435980ae144c30884a9006a00ac1e385332af60d64153830906263e0c41b883911762094af9953b0cee521465b4533878e144c30884a9006a00ac29681bf092322146cc43c780ae144c30884a9006a00ac8d082ab105a40d4a51957b104a18c439582390c19015e30885bb0e261b0408c80571bea324476f4119855e0a9c28984a9006a00ac00792f927e60d641848f83106e3dfc45d88d92be6144433b85e70e2a2bfa02bc6110b761c4c28984a9006a00ac08c872b0952049c26c8edf00ae144446d88bb2a4643ea02bc4d9024e14b423a83c72a46049c26c8631006a0224254851308ce253423c85e11172211446290ff261215f4249849100ae1ab433586af0d9e248c345822d0f161b8208cc52d0a2618442548035005611d42dd8713078e1b0415782a70112119c85a94731b861dc433b81cf00da1c542f385e30a66199c343891f11a6213c4a881190e52049c26c8ae28e2b268c75e46c18c2216ec28984a9006a40d499694a32af6205c418882b0e5619dc82888db0d811c4e01a851309520aacabd91a11056236c81a94a3102e19dc395883120a21b063898df5283e37d431c8dc91e9e1b04a31471389524c1c28995c1206916ee30884a90b761c4c0dfc7d1037d1c4e28984a9006a00ac77143598952144ca4788d91efe23147c1860705d20d622ddc5130c2212a401a802b055640d4a51957b0c621cac11c85ba8c1b) (ReplayFast.packedGroup 6 0x3b601083dd0a2612a401a80ed04f20b6c01596051c1205846ce42db84f203b401082db1c220f74009821504d20abc78c42db89520f7400982150a2632440b0821b066a0a1470483130bce54ec87590fa84f303b4010827885a300ac2fb427987ba0164080cce302c2325a07cc885191503b61ee80350952144c29680ed0dda09e2076c3dd258e004c10a80ed01f20402076c2dd00b2016c652402181da00841ee8143047a382a0a1c059193103b616d802181da00841ee89f300264e44717402181da004c29682d100420b7c16e82ed0e56050c9bb42ed8026085419742dd80b2327a168c52d0c42004c1ee84a90a26086c15383da850b45541ee421ba60e179c81a40ed81da38ac1ee82851bea086c4a5872b1dde14b46d68db08437016410d8012850b01641ee80130aba086e1fc8cd081db004c1ee90b5095246bc33b872b0a5a03b401082df26ed040613480d881db0164009805b01da0b7c65140f987ba4b1c4168825216a12a40098215009e41b418980d881db0f7425491af0cee016402d89a31945016e25483dd258e20a441588db105a20948d78bf91299016602d80590026122c15e84d9050200ec9d690930e861a7c1da834e80b7004c02c93ad0d3e1a3c16882810076424c1428bd3041a513c02d875f085a03b41b582f30ddd03ae080882b11b620bc7cf82bb0c72495425380f880b30b74009805907ba2dbc72386a1051200ec0b0905f1c49016602c82dd00261a84269828907ba144c093896d218a0a9c04a8829118a0a24093896d2202011c8d940599bea016428983dd002600ec14482dd0d42086c41588db16de38448f093ba80b30b74075801307ba144c39682b3047e0254253882910563dfc46288db25e618c402c80532442060414486a12142139c27591b30c4e3d5c5b78df50c7258c47a7405985ba016428983dd01d608fc1598095105220ac46d80130d42129c14492f30c622314093896d008e46cc98440598a260f7407582dd00260acc04a882b11b64bcc6fa863916de01646b942dd9c62144c25480eb07ba00d40158e1685b71bb41ee85130a5a12a401a8279910a00ac6b4405d824e195c02e8173088e081a12dd3951edd08fe39682b316b9086e8cc8094837f06fc1ee420982ba3912075c0eb1c99080e0ae8e4680bb0a2401d84d9024e25b497b805d08a20d1c9f841df82c238620e8d6632be5060e3e091de82871a6c00941338ade4dca098c5cb271d046616f94f0822f18cc2f640fb8cee5442075d1230025039e3728328811b1b9c166937481070f2465b406b82c2303202bd2d11cad004e1ee80130606144c02b84a92a8200d4041808d009e0e0c06c92c7265a01ac9709277091e22ec0ef90fb2be61cc4997893d104222a44628f63102903662548513105220b446288251f562054a9d945321f657cc126837d0cca1dc4437408d8106004c02b84a92bae32e2041c057095200d4044851308ce01ac6488083009e54ac07392770b4e124c41588bb0c6e43ecaf991270d0a086c07d88208107004c02b84a900d63244aa095d7010644946718ca3078e332a041c0130a5a015c254809f19225504aeb882b11b6507c67185f9048a339a035cdf50026015c25480bd013d015e04680571bf601ac2ae80830b463802041c05700d6004c920808d1bf6020c8378101029e03ac6b38dd321ba37e2041c04f095a144c414882d1056231441288db102a41b41a2853680d7004c04680571bf609e42b3806b0bbe3804649848b051a020c08093d3054e1d0c1468df928c658740e886ee8107014c289882910563dfc46288db24424eec0c0872b05b901ae2ef8e030ace014cb1a84a71c020574029808280af023408b8119002637d406c956500ae01ac0098131054e51dc7024131895a004c181813080d712b46fa808900260c0c289846702660a9c76f806b04b61cac379826508be0cf41738f83106e3dfc41584e511b241bc2f0853481b337d4009956500ae00b42568513099e03640a182a720ee40ccaa886330e56101c76e40d9895a02240098303026603641b886f300d5036615d82a7005a12b4029848b1bea119c75e80d91cb6080c379923a826712b4098d0771056028a08cc117002637d404681310232033c09984ad0a26060c39d840720ee0a9ca3b4183817a366208cc0cf026604640c180bd057600b4044851308ce365c6ca8d8d2a9e35ec0ab95cd0b7e252c9778828830700b402784ad0a260d42099c0bd18f904c66fa81192aca04c41538133028712b4044814306e21b6c88e8e04828751dc76e41339bea04c408c9565095a133c05e82bb054e02242458d951b1a18cca1d837101b2236c37c83a51af504c608c9565005a12b428990330c663b7a02bc4ad00ad046608c856700af00b402b4119895a159a08bc08d1bf503e60ae87b32206050c354408d80260c0c07c813305da144c267808d095a49046fa813105720ad4a2283ab0a6e50ec398845f04b624f44a1826f12a622d43c4843f1891036622a8165073a100c1fe90030e860ed2046c0f9099e004c099805305da00cc289848b011a0a9c15c82b501b237d48db811702ba18e493391b528fe20a44178181031e1cac7bf88631f060b9c08c914f1c4632a467285d505b504668a9828d007a388c19e8431088a113c0f6811325ed045e15a82b9099e08fc8a9803d1c46)))) (q (q (ReplayFast.packedGroup 6 0x415c05145138f9e4512288c03b05120e0a086c655021a13c41a844e5898e1b5a268c05f0b2e169425186bf181112ce71090c3211e39ba116c5090a4e12e49b68f6d00ca1284359934d045a166c34e83958852165c40387a3072a1062256c00f1c6d0d4626193e32752162435b86b30f9e203c224845306a112a6877857323f61a3434e81830ac21d7a0e6c1cd2a5d126eadf92228927158c87e448f806a0acca75873c831b1b8c372818c88cf3b4c6a78fed1df510fe21f8d0888ab00c4257946c88a340840118406849b0574598824d0f5a51ba227c4af2069111e5959076888b16d47668f5686671a6c199416582ca051a21fce4702ae378a216c6e718d910767de96b726c50e7e2c3839e843706fc10d405982a60162139c5bf04e50dce257871683bb07741b941c989860722203c75b2c750e7e294839e8223019c08841838b9a060a201c7371ddd0ff6092951487db142c5b941438dd6050a1f5c50b0a890f763458b6887b7142c49b437386e6223a1e4c30b215d0f1e2618e9e83934bac0e443c1897215e21dbc37316810ece1be93fe87573cdc736891d1b6d0e961578816873f06d487c4397889a117409392f6872b1e943af855b0aae16c21c7c7a90abe1d7a087c10f0b290e2e0fd82050c050e0e02f84c51be10dc61b88daf1d2e06147344371820236140c38d8086a313141a3d1bf243e0daa088c59302210d168668e1c86870424014433b86762d44588830b16710cee19d830f061a2c1a19dcb05062e2cb219ac63b229a202208dc11b1c390cbe3bc8fce823755bc08d8d508653423c733402f833a00ba176c64b100d0b7e821816301bd0b761a9838e8417075c10542db80ca458c07042d9a2ca45a2126c51704990b461db8906832f45f42db8196850b0b649bc426784ca01ca10cc049004d06760cc863324b900be2578465005e012404586332876497446d88dd0336067445d8825241211ec980856504de099c10c925084f3129ca1d427382a6061428e8635252a218442f88531efe4ba20a8c1510c6e247442f94dc84d3145c0c786370c290936933924b1052129ca11423d8072072a10dcdf7055e37e20dfc2b5037d074631985b9217a4e2a0dfc2ab1c1106b601e84d10ae244120acd5d31ad5050e166839e82770e8c80740598a36014c02c411b82b2343a080c18f2d2d03f6285871f167617f2076c2892b0d028e3d6914480eb343409f405bab9a499c6e84059830a0f02010c3fb2a71004e01891c708f5003e009800f294e004c00790e707ba0164080823d1c220f7402c802d095a003c04480130a26119c935807500b603b483b80212b9a058429b85352876028c2f0811b0de603f208dce4d1c2e3894353958880eb144c1ee8059095a040411e807502c2055c9358df5001e004c8738e091ad254c46ea4101801e004cadc8e4c81fb139407e40f99f42125206cc1010129016602c8ca4801f003c71840a386260c2480f88351f05016e1ee804f095a004c10a8513105220b44158f7f104a236c7c1906d0a6e0c34051402187ba41dc2568013042a144cab9400f87ba03e42568013042a003c11e805b001e03e41ee95412c0a08f46b4400f81f212b41ee8021013a027c010809d00b2003c29680da804303e425683dd00260854289813b0606008441188c724ee54eca2992cf102a0df412680f7037d008607c813b060603641ee802d002608541c1811b0042388cad1815b0921008607c84ad07ba22ecaf9867721f61dc4415932d054e1cac02780210bba022400982150a26119c28592750e4619a436d863109ca06b42a88f6311d215aa09dc11b01f20f74296814310564cb409d80f9095a0f740a188bb2be619dc415932d054e00848f882ec828712b41ee8013042a144c41188c724ee54eca2992cf102a03dc1be824d028606fe139834310e9050e28983dd095a236c29b88232a76004c10a831304d104ee71182af0275046e1ee8021078e393207cc14300b20f7428984a9006a03e404e811b2b4633a40158cc681f30f7425480590a26046c07c805519d103e601a852d05a203e208dc1bf00430084723405baaf6028c57e83ec8043008413c805b1c6103b625683dd20de252c03a811b23cd016e256851307ba49ac9f995ef043603b47bf8f8300b62bf40e8839680b712b428983dd24d6004c10a8285066a0c2402d427985ba008402c8c99013a0f74ad183dd27e603b47bf922103023e0c1738059095257bc6478c911bea058401a80130a263ef4a8e8e090056388a076c4a907ba22e446c90fb0bce1442010c0ed1e5203b46b6802104f212b428983dd24d6124203ac3dd005a013c2568013042a144c8378829105a20ac462882511b64b3c40a906d00ea50ec126837d01ee09cc19d886c84f3050c076c02106060f74254805501da036413c95a3017a12a402a82091be909e601084a907ba027c899801281b30f74009821501b24b1a076c0ed095200841ee805500b2004caa18c8681db12a401083dd00aa0c0c076828500b70f74289805b0026085464883350952179c31990fb1172230c4628827259e2054a9d838b28a503b6076805918f103b61ee802119221242010c0ed1e5203b41ee802103be03b41ee852d04f2252cb3683dd04f212b4289906f009e20b4412906d04ca20a446288150d5a252c39580ed1e5e584c00942798286) (ReplayFast.packedGroup 6 0x736158866117e906767218e4b04a201ec44280c3033a131c28a872d2716236c42988d9065a073410b8d78839b0cb42328d650b720732196c5151bea225471242179efe508c32c84e72bb2378a0e6c72d271623645b286db211e425c6e882e7204506762dc84650e5a4e2c46c8df5001e35bc7bf8b65031e1b6cb03931080f7390c0ce807b1dbe56ac671407b833a22147218e4b04a2030c76f872d0a2a0ab4341855f25e6236c46c8dc91d5240c445d889900f61c2c91184e30dbe1b743b6875104d1067610b969d042e390c725888504a2001c0ce8369065a07340ce432d8e5a4e2c46d88bb065a32c467a835124110cb6396938b11b640c447e86332a220cb41a8c6770ac6130c1a843698e5a4e2c46d88bb20620ab4ad5868324461c2ca8885eb192e05bc1658b22833b18cc396800f2716236c81888bb06d205bc1d58cb31b22067472c43ab8e5a0ab434192230e1619842f58b6686d31cb49c588db2062003c6fe872d2b561a0ca888cc8842f390c725888504a2085c39683690756423c6cd872d1d060eb68618e5c87570ab4165908f038a2e2c6fa818f1af10da628a872d2716236c8188e250e5a0ac430595110d063a0a10bc0c304a1043e2da810f0b6507360b7908f08b219842618123228a54fc3e18955042e595c0e642ef901e108c403410f8aaa043a128ce4304a2001c177834d801e389a177ce431c9609442d18515006a003c2b88fda84a3342412a82511c86392c28a80351fb618cc31b82ef1bea0acc996882d1f56126c76f42ef8a221d3a12ac0071c610946af480071a8e392c72180071e5214543198fdb005a334a116c00f1c71086625c84a8830715cc28281831ca5048602f855c81e320348a0842f040d028e0168218800f001c72640758cc2314a003c0071b0e028c00380751c86392c269936d0ac61cb40618df52712003c46d88d911fa03c40908e3481e302bc07841218e5a4e2446d903111fa003c31b82211c3503c6165908f2086053489683aa814701d402091fb00ea142400380c30082390c3968e4b2c42157ca1090f30976122c036847509a212c2003c07523ea08b403a8e431c96001c0078e351bea1cb49c488db206223f431b81212b3e003c70d856303a20534af640079c96390c03a822d286a1cb428a800f01e24bcc46d88e12062219c82880a319aa3b3c156826d0642040c78a84cf1eda19dc003870a8147145497988db206223f4007872d0442028c0818cc881471cb428a92f311b640c447e822111ba20944709051001e040c75d82ad04da0c8421882510cee028c38542519eda129c98180b11b4d03c600780410a121cb43198cd51d9e133c136910d1eda1d6c3a987590cee159c289834d1e2a0bbc148836904a2094c12a840701e1000e00180090e1108b603a804123f608b406f80751c96390c72384b926da158c396938b075a236c13288fd022e1eb48a281232c161adc82b43ad8e5a4e2c0e888db11c2053447e90512086045c15387ad064210c48a242ef85622ecc04c8550845b08b403a4221aa22122419640d986c20c0203ace430aee168c03a80dd01b200f48fd80d90b76169c2bb80751c86392c28a81b10afa0eb468e92f311b22264a608d1111c2414457f852709761cb42c885b1044206040dd861509c60bbc03d45bb80ea03747258e430c66169c06c84bb0aee1cb428a938b11c223648288899048216c41568d2e8b6306c42c882e706360994908962e8aef01d4721872d1c96145400785b10aee37d431b8fed1bf915de06c803d23f6392c72180750b6216ec2e3882b0aed171e39688db27123aa22ddc2b30e5a145431994491fda37922d8ce43001e0acc03a80d90e5a392c28a85a71bea51246c38e348b4f588c06c44b198a612c42ab40759c8601d406c45a3801e353a03ac0750b2f003c71d45718c6638d21d6c6370759036606c80e08abf18cc31b8ea884834d34a8b8f8481b3390c725855f099e036433082410a0a15cc877911b0d1a07dc1ea4241801e1cb428a82411a9618cc2334241801e090479d455f9c96390c25b855f09531414254455f81b2048c25b86610e5a165c2b882e51a4a2fd406d863312c634ac63a86b704da415c2af8bb28ae312dc3308459228a15c43e1868d0a2644bc96545978e5a0acc120857710624114828859508620c741738b1f01b516563309145112e15c22bbd1a11c0115c636c855facae4502120c72d0a2a18cc7f682411fb50366021855f0d42529c2678be3090a15c4a4d84ed04ca003c2bb8cff0e5a0acc06c883120a20c8421891452a7e426c19745778cc211642c9939481b30acc83b80d88abf12dc9b88be30246139c27685770ae2526c8ba828704f6157a2c9c80f088620322bcc4e7284115465dc8b11077a0f2c97f434380ca4d34106953106850e6e0b0855084ef05849c9827682cb06ac1cd8164872b149c9a695c70b2e166c336839504c115ae08380288abf19843af855f068d159e1b181292b85156e36795090db10d4688d86cf0db2095c1f44075824e134c88086612b7a00f41c1827f00be361c2c8807520ae45142ad910d1f6a139c1a8455fa0ae156a2aec59100e9156e3f6880c8aaf31ac3948789261a31941b68fcd1861154e15682b31a511546a8884950cee57222a2d12f0c5914d627988428a27116428941238986048c2c891008a67)) (q (ReplayFast.packedGroup 6 0x35ba07cc0f900760a241c185971c8503e672181070e56165c07c8459098e049c33095bd2612485422285630aaa578c3c0880b227610040a681d11c9503e601a8d3f103218cc90a8e211c9205843d993cd01f200d47bd84e108ee08fa0c3c55305563b5a0b5c737020d056637382cd2359054e15c8033251e20644158d9d2902367a0a8c00f242a3832083ce43020e04de90a8596826b10d4135831882470acc72041218a2e3732083c0f122a603c408386610a161f448a2880705de1fc43d2838a821f077c715410d883a45b2085cfa50631041e330812709b2446c22287530ef20bbcad84101826e0252078c0071c2d000e0ae86370a2a5124a3f857f0df2000a071c00f1c19026627384f11fed001e003825480eb18dc6f54007910a02646bb800700ea390c04c8e4b194612bc02496351be901d603a80e32c22390c72580750132001c071865b0a2a33a401884af17fa48242b1911929de4c9c0cc8e8081c7001caf440af80622c82003c099000e14bc04c8e43110a01d472580e3015e03c49e88e230a1a042c32a83d529760402078c0e300ea02bc3a740e39c96001c03a8e43013203c444281070e9e038c086865502d6388c080c101021e0ce40a88e80821f05ac08081c52a6e2e9a083ce43013208b2078c22d098e196c09395bd024615d485f827f1a1a415c17785fb01e1026604c8075021e1434b4e817121120264b4e800700ea390c0878099110a05c4286872d020e048426181352cae048c111865b26c6450422e8af32cba442c1ea413589861b5c4aa86b31fa1048626181230cb61434a2f87c50f5a1f344aa965704ca196c9b19141086211741488af3042219dc854829f054e4bfa083c00f299a432c7694099820e390c08780750e5a392c4428135024218dc9e880c30a1a195408594bb07aa071404c8ba717ea061c1588d7e826b041c721810f00ea1cb47258885000e048431b800f0caa13642ab8c6b12a222246b780e3021a02641e68bf518620ab415893f6820f392c03a88851c86043c32a80c3007214343968515024218dc0c793892c622e9c46c8047038a3dfc2e7816b279e446405286030ef215bc17382950052041c86b4121818637d2087c88501ba01d411195e9021e390c4428075000e392c0578ceb006a3494049883120a2145401584a70e5a0b9432d8bf500da049c566812102b22c8c0f781fb079a2e2c5f48bdb0c1e212c1d48c051ede2f82090c65b024e1cb469282e502ce173c0d3813503562c8c0f98be90242054c6c6410f821e57a20b7c00f1935043e08780af00e904d60b38fb7040e414c2c0401d824e00744b6410f9c86392c4428075000e57a4087822305ca1cb46928127159a04d45c5903903de07cc5918be90696054c5ed81dd19f619fc3b7848e826b049c566865b17ea01b40c0819b0c1e30147b78be102de07ec5f4884b075e0ea409a416f824e2b345fa8b23201211741a58c0104862f6a087c22302ce173c0d3872d05ca34940878b8b03ea06ac0f982e51a4a1cb45f48b23024234943968ec102a70f141de813598062f6c3e683528243349439682e50d062fec98c86ab0cda3434b0e410f830252f432d8bf50c1e44ec602410b89b20a2434786d881ef0a2460440e380be143401c84d90caa038c98c90bf0d7e1aac147827f2752558c374866f21c213c40908109074252fc08588d081c71954aae83d4815f0a2401d83830cb601f601d812712da136400f810e80eb01d4726407b964a0c340e14075800e01d479480751c86001c1288e4b00f603dc03e872d2716236c429803f0a2a083406f834d00ca00a407180af1e26423c74d94f91cd502be39682b10c163a6a03ec0af001e1cb428a807d1bea36ac44a90c306523c4203ec72d2716236c429851512ba038c03e8d85112a36948478371026a360203ec51500f903de03d8e4b1c8601d40038251018602c4396820d058e18cc07b8a97140e08140fe8a5f21120c4427691ad13d103de6d9820d058e1cb49c588d91efe16e45b286db053e0b9c9958049193101ee7258e4300ea001c128807b02de085c07b872d2716236444c88e120a218cc28a8cd31d960ab4136831b05ce130c12040f78e5a4e2c4709051001e14546668df51d862254156826d1e220c8421c84332716238c43288d91132003c3198515211e0b2c7338c01030e054ca6095050e8e03dc0f342178a2a01f46d9416f8a2a181403ec72d1d3622548618f13211e39aa03dc075000e094403d80b11b6501360268eca80f7390c03a82510186392c396938b11ba2094470905111b640c40038cd31d960124156826d2c2e0c8425384310b2901d67218e4b04a2221403d807502de5a7403e8dc881ff4174840908f290d01f63968289007e0b1c106905d21021a7c0e68c0901fe40ec03e908f038a04045c58b8506222e6a0e6c00f1e7505be03a807b110a390c72582510186003c396851502de321c6db803108aa12bc6e186770a6e158c46e819d904a19849ee416f8a2a1cb464f803108aa12bca7a93a080eb0674b4e8e431c960674128807b001e18cc4428217007e0b1c106807502de4ee49e0824909ce13b486884251ade130c9ea91bf094101d639681cd1b4e320426184af00e9085e2dc84650e5a4e2c46c8b650db61cb49c588d91efe18cc163909705ce4cac8118049042e423c65542179996) (q (ReplayFast.packedGroup 6 0x81625c95c70d66141ca1386990821058e46d882b20de34e20a9c16119f1016e08a852d00b6037a051d0c31cc1016e08a8da3022a0814051805b031a14b47308f0d267a18cc7bf88d9040e14e202dc1150146081402d852d05be054c25c8f0d26da158c7b6869d1e1e17640b180490082142408182951c121ecc08b88fb221a3dfc884840682a7058c2849441052e427a051d61500b7085c10280a319f2368c016805b10523dfc74691fd1cc1028e10b8d3903ea368c01682050146054c6f3815d02464faa0a9ce8904261672051c02d040a177430486330146084c745938b103251fc46c82a71dce05347bf8152842f085c10e818d1e19087610286090c6633e4016821d042651fc0ab8dd4843b33e42dc8633043a35f4aee8157105e3e7ca1485ee843b00b402482311ba9085e0fa818d1e1a08142ee86090c6634e401682130a7251fc46d88d9029a05844158f7f1c1241dc15381538c124b5414e937105ce45ec6d081531b15084e29682078e5603c2102c5171b4507d6a1386992aba1a642838410822b045465241df8dfe44a20dbc6331c91065e27684b72bf905963a1960902ca0d620c6c4b926f61634326806903ea06dcaad416ba29e353208ace3102d604540ef80bd031a37d4934802d096e4814725934d0afa20bc7cf88291132057431c80890a4e14542dc800303fa2cc40ee92bd0c261bfc17c82fb06560c8c3788191207a0d1c422897706da58644fc418d831a02cc102418d9bea49a44178f9f0c72149c25b9205269a15f40cb818d1ea5065e934882b11b620a444c815d0c7200b428a85b916622c9c9c5861303222d0c81e411582d6003c40f8e3102d602f46fa800f09ea065c7a0800f02ba49a43a1882f10c6439c2678ed305720bdc08a8f3f0a52192c13a827d298a393c33b83610d5201843d68181275e203a08ac2b9005a0574934882b11b620bc7cf886310522264418886b211a022428a85b900062cc489692bd283e1ec43d786f10df6235c008846b08d2089c482811500e209bc4568191087642c20cbc00f040e3cfc2949269105e3e7c0c6c73b099e06340cb4207a4d220bc7cf815d239644b208ac5b90a2a003c0f381e903ba185c2b68115081e309447241fd8c661454414882b1132236c13c824083bf02cc68441dd8a2a18cca2d416b9c6207740ef8d7902d634220b2c7c302c905ae87381fd02d6165a0f9d6090e86117ca9f879b1f6a1f7c88d869d0226099ca62416582ca3e4c27581f282d712dc28b8e07251e117c33087432c1205aca9f8829105e1eb472587e111323e7c31985b9022e124c3094205a29e35820fed14f1c9907d6292864d26f6163486f8015208259120f9c017221907be15d827683bf07740ef8d791bea012428b800f1a1200b4051815d236a06040c28e3b1c964dec8e9801503dd077e0ee8d791bea003c71d87990092145c684802d014605748da81811bc6474c72541dd819207746fa86391af2145cb2a91fd094e20dc9b688fd0b5907760ee81de83df56cc74041df801e38ec02095b31c9907766f1800f1c7637d428486391af201240ee815f21ce12e4703936d056e158c2de92030db6510472541dd85ae38920b5c74302d506ae2c6921c830f1d0c0c341938986202416a934c82d7130c905858d02d5061e32582750986163486f94470b56174422d95e3101d05ae034864d220209d49314127a2760cd2091c18123a5048639d84c322dd023616686e709ed008e16686e7011a0e7415180230422084c180945d06be10ac9ed902109d61f6465087268103192c26c92150e6e143c01c82cf0a9254d4345875b0b0e09842d580810ab2587410e8e4e820f1cdc19940f98f661a0c91180f91182138ca6140f990a2488a061c2af0562354a00ece430b2e007401e810701320e0a04ac5250841024e0b082af012a20c441790451f3e024a04cc6c30d92418427390f281270584a8884870929007600e8e1680fb4854776401d82d6007403e828900760e0c1a6407d9c52007600e816b00fa0a2401d83830186168a03ec1ab003b00740b59123110900ae28a8120803b00740b580f9020e00ec01582890706066a015c00f00560b1404c8e3a8057448c144803b0e560e0c01a805d103200ac2538035012620a47bf85170cb60a2400785dd039e049cade807d12da16042b185750c12577c0238af90c7a4cac0508677121e0ba41758e730326473c489836d069d017615782b31c4500ae28b802b2122554200ec01d0a2205aa00ecd7102d6448c091816b01f24cb44148f7f1e6a070c91082e70302017499688291efe196c144820d00763cd49108181003a049c26c95bd072e15bc2ba820721ae17ec7b7880a803b173c0b3801d0289026632d84c702e6026499484590faa4f8c9d48555266210143598ee482d702dc718816b018634220b5c16b030e03e4083865b0b2e017c26381dd02e6026499484590faa127c9d485550d861adc40592150aea40241c1913b085e006418090d683bb030c69f8e07006a024c4168fab2b7a158c9118e4c830f3c8c0c381ab818635520c3c16b2b7a158c061818715f23b643418f4a834f0acc57c41878aa6061c6a940f9818602dc07c8e2b01f2351c07c8d6d02d6390c07c81070e5638bc0078e2700be0acc093921512da387c1d8881881f3391c68481070e6e03e46bc419b801e) (ReplayFast.packedGroup 6 0x2ce1e3802b0165039603c802f0a4e048415782ab026604c428a80b3179a0dcc07286770ce6107c2e78e64826338847708673083e2f4c098412180f212bc351919080f300bc0908079025b35e401884af0a2e04b498780af11b20c149d1412d86120c4c81f8fae80f300c42579077105220b47bf882501e6372425790771056236ca1d803110523dfc416882501e637349838563232219dc325807881e7554407995c48243023c01783030a5a0384201808f005e0c0c296812101c101e6261873700f10486906802f095e392c28a81211e320abc1d29077260e25cc33b882d0ac61cac0ce41218a2a18cc22782af1c4903262b7850b0fa254d433e86550e6e0a9c38880fc816703240a680b2819300c4257865b0fa20324300872b1f2902ce25780c926ce4b1a04fc5151e19019e93185ae805f385c03380b3005e46ec04f40c98fa212bc11c8631268a3944227409f80ce00bc02d84af013e124400780c902de3cf46a680e5283e39c446d882b258e056c09640c980b600bc033809f0922032409084af1c92507c46d882b258e056c71190dd1bdd04866ae8373095e00c4a0f88db117611e42b188dd104a19dc3a184c30caa01e2064d57f1a11027e007805b013e05bc71c409fa41a019e01780670726016c033809f0242032409d8d7507b20dca09dc0c91aee35d409d8d668243027c02d812100ce03260648df482d71b9c20c409f805e019c00780c9039238ea033c05b095e027c684402f805e02cc033413b8d060dca091d20d1e2d019e6bc802f00b603240338df50243012425796351c95019e02d802f00ce032400784af1bea595492b8e3b0246378a033cdc900b612bc0338049005e032475496351e9d019e02d802f00ce003c23a8f3b030a3d42033c121039a372414182d3006212bc90584c300d2019c862849d0cee1aec23d88bb1f62060a090cdc91dbe003c3418f3b070e044c26181aa805f00bc0b5805b024204ec25780bd2b3237d209dcf51017a003c79d813b001e061c79d413b8e76149c29d86810586318421384c3068e4d341b1828b0db2162409d81c6830f12bc39d82f70a761a041618c61037a07048f4827d050a24c48c983f0824300bc0b5805b024235840c38d23095e18e40078d4f00621cec0cd8dff1abe495481b88d90cee130c44c86d9064e09020cdc00f241a353a0c3c0bd005d04866ac873b017a34740078d4b0a4e019401884af12c6482c26186b70d66355c9a694990b22162433b86f71f62054c7ce93650fda4a1a017c05b095e027c0b5805b19e235840178d2f001e04846a7402f9ab6003c6a78475005e357c0c2d20b00ce163426191a30a4a1cec32581871f62203c13a8f9d091a11ca0c1c049104620dc98093c9265505ae02d816b02df55fc2d1416b82d6016c0b7957f1ab6019401884af0506482c2618d5f22ee40da0b7c05b2afe05ac01884af1ab633c414184c30dee19dc1c39037022606ac6af416b80b655fc2d1805b02d655fc01884af1ab634bc34190372a1d05ae02d957f095e356c6788d2f005e1a0c7cd8d5f070e3eac261858d02262374880922d1a4505961e582288143162422b867c80b7028402d8e0a82c7058c95c405b80b6028400782191df5016e050805b1c2102860b280a119310596050816f0142016c10c8c9e8143028402d8165069a47d40e641658142016c718804123f6391a099c50b0a4e17241f5841902664632096d0dd1c450456252934c814338c402d80a1022a073405e84cf0ae61d0c0c186550b5616d42c5812d06c20a2c72741158142016c08a852707824ae425c934d02c74d1c2c4869d2151045608a8163287a0cc4a3b4163a1ce058c9028f4d017a3a9c0728e790e8612e4ae386b7269a0bdc29d81b903760a2c22d9141067a167c15f8ddc82c7453c6ac41159ab64814a548f4f022a3b7c15c928f106220a441590451132236c25c934d0b2215f4ae386b705ee14ec05e81811d5218dc07293890c2a186473d872b09c61f840dc8fb110120a2c88a41158086019417b853b017a08342b596788143016c08a80a1039a066c0b2816b0b92190c845814d20de20a47bf95c505ce15cc28291f321de133c0b1416b801e05aa0b2c00f0b4605948738ed282cb14145b588291efe571417390ef099e15cc8f981638d3a120c00b80192372435c3d08e528143045402d80a102c653cc8a78dc682c7016c08a94f30142058c0c6914f1d4e08249f58181030a474c73c40a1814253cc6e440a1a9e6439c024851702c63b7c5b588291efe02840c0818d1d5247f48e98e7a82c753cc68141158b2e016c08a82191ae6058c6ad8f4f21ce3b7c5b588291efe50e499e8ea902ca39ea0b1c6ed096e356c01681631b923d3c83b8049105220b47bf8825287207cc7544163a1ce0ae415d8ebc822b045410c93a51c89045610c914f1c4635646e38f4d005a012425c90e71dba4494414882d1efe2094a1c81f31d4d016e08a805b1929038e26790db0901016e08a805b01c5054e39b833480b7016c08a8e0a80b7045402d84b92b8e054c2848f6d26da1a7435d839482a714b407084b9269a162490295c70d6e1acc05882050426081c0a9940302c5054e0d481531c121984a9e87cf29b2498a0b1c21302c5054e109815302c7058c9c58f0c840f149c032852d05b63e149c681f10b6a158ca0181d11c25))))) (q (q (q (ReplayFast.packedGroup 6 0x14b44b186bb01e1010603585970082015c25c849d241a2cf4359804723c653cc017805b000e356c0c6912f1a462f4c44a8d40808f001c017805b0e5a01ac0208597241a2cf402b84b91236011c00f801529e633c46978d5b031a05dc156826d1a4621fc3cc889505ce344c0e98d408083015c020859709721424242868d09060254897409b912a057c3224079800e00bc02d872d25e6236c47e9031044101ae0478597005e016c181852d01b600bc02d83030a5a038402b8079005e016c003806b0e5a12e4a2a8fe11056236c4178f9f1062411404d938b1c8d026e0218f4f07360d0c710407980d6015c2938007005e016c7f0882b11b620c4828872d060614b403c826d1f524f0c173840b05b603847c284b92b8e1adc0328527227a07c40d981cf08620acc37683030a5a446c07885730d8610fc0d78b0316264fc417283f7074e4a6c58a40798e5a3b849c582191dbd01ae9028057805e38c2003c0070b2d006e2ea8418800f006c0038ca28037001c0fa802f19a5001e726801b000d00fe06c9188803700bcb0a8e30800f00bc02d801b00ae38bc6838219015e00fc7228007005a145c0db88190a7251fc15388d9029a055c7bf95c505ce0a74740403f807e53cc0168517013500fe01f82ab097253cc016804906124cac41b882b00f23b74ab0806a80f3499c03c40af9ac2017483b882b11b600fc10c80071ea24e2c7a9403f805a41dc4148f7f105a2094ae280490a2e53cc01f809b9ea2167403cc18d1d5900fe25c830d007d015e0fa8e30807f01cc2c6864b27b1006e01f801b1aee015c01f801b1ac212e4ae386b3269a149c906806b01ca00bc02d80072a523d447a98ee30c663fb2035cbd30d42151202bc03f003600bc717401b803656cc34c9427003255740a1912e803700bc6b6802f1a8e149c00d82cd18c21b9c17f8079005e016c016806b01be02bc46d882b0122026c02b40af805e413c057853880af00b402b907681bf129c293904f0e5614c47948f2d068e100c3e985b908a63a6c168819280d70b34035405785563b1c93395cd00ae2f3203cc02f00b60c0c90680792415026e9c8960e80d7268c33b869b1d9609b415582d8807f00bc02d803f00d6026ca94800701be129c07982191b6103ce9a68527005e38bc072c3c102c5037e1818f2f01be515425c8cef1a6e0b9469695c717d609b43618bae813700fc04d802f285635b204dc6e70a4e107c99083b880d700fca799461013500fe01f806b005e016c68380072a52017483b882b11b614e40db8e4481bf00b402e94a280d700fc0fa802f1a8e01ac017802d01be043c04840df805a00bc29684a700b60c0c41588db1b663cb47948f132b8e4d342dc8633271605842c886b701c244a4395853280d71b9c06f86992aba01ac67584b901ca509a035c4b9284e158c03580e581ca15a2035cda91b9201ac6e640e58ef2141c293934d22fa10a42aa91610bb5037e017805b19fa00b406f82af1c31037e8279033015f0ec4794403f807e48346e7409b805e48346d8403f8a4a00fc9648699284e174cb26403f805e48346d9402f994a14b40178303007e5a740e7802f01be12bc0248517007e39343969291015e026c29b82e904e223647bf8fd32035037e01f802f0a5a0c0c4428d78800f0c0c296872b000d01e61668078807f00fc65240ab8fa219f41f687370d2e1a2c1538fa301f9008e9c8802280f31b9c00f8069054646aca12403f8b2e02ac01783030a5a037c03c803f02e23f1203cc0ab007e01e40178cf117fa48242b186b0815700fc25780ab01ca13a47d588dd01e61caca8040f382ea0b8c3ee872101e61fa2072c0e5015600fc03c8d5f020e348c3448372820f05cc7e240e588c600fa055c0e50a4e00fc35e80aa81e7019429384570aaa0452072c03f0a4e039499d8fbd083e10948b540e580f2350401f802f095e34bc13682a90d46318a055c5270a161b9c16787272aba0f6a01fc079005e00fc15380ab01ca03cc287808c81e700c42578cf117fa13bc23d40e5815600fc296802f01ca01e41818d091c0e469c0c480de81cb09b415480e51b520c2405740e5977a0aa46d440ab9c8e02ac20180e4815700fc01780f30156381c1548e24807f00fc08385171af1041e079802f095e041c29b845511ba19dc4128d79015e4c0c132905d1c0d041e01780f30e56152401884af0cee1a6c23d8bfd046a366a079c0791a1100fe03c802f007e041c6ad82e301e64834a5440f381e612bc39587d313460fcc33b82351dbd041e01f812101cb01bc03283ef026100fe0328079005e04840728d5b1e323aa4091803f241652a201fc437095e14dc4709051064209941368edf007e0b8408341238242039439580791ab63aa4032920b1e9e16141b940e5805e04cc0908065001e12bc0728515262a411c31c88e111c64144432813b02463882072c121026604b425784550cee039209dc43721b10396017853711c24144181852d01ca2f2c1739075063a09b476084371d0504b6096802e82670484017872b025a01bc0328585026300c42578cf508f63eac46e9255262904b6181852d01c1048603c951881e713bc22a40e58a4e3e1407082cf08da0504115407980f2165a059c25300c101e6017807901ca04b401884af20ee20a4416882b1efe209446d80f301663624a0f86471b99) (ReplayFast.packedGroup 6 0x26000809d011e001c2968009001b007406e4009800e00242cb803b01ee0a0415e93ad2126020ca43400980020024006803501b6381c15c804d042600ac786400d8a5a001c004801d0b2e00040018e851d624a3c41588db2cda4e2403e4009800e165c00085170136015425380091c0e0ae494786831056236c90a803d0a721cac0088007051a000c37b86550c5e0032008d28f0a2e20a47bf8051105e218c34182b9000e01b41018e4b031e463c988801103d100f6003828d0002015425380030c6214c47bd87430dee1eb4006c80705de5b32004c0011f86026a000c0071a12000402b8009000e14b400680748013001c00082890a5a025400e805b0426342401e80091bea010402b818f271223647bf931105ce003c1639081212a09241ef80ae808337d4003804100af00e407b84c700be0a244ae905d210203fca43810923464f8c09f84f307324342020c00f1e6e0104259403d812a385a004c09d00020254003803d1a11000629680071a12000400495bb1af1003600795bb1b79002600380030c09000602d809504263424003806d0132002402b80cf0c6e063cb189389001e003400088db11b2238c818886711763dfc44c88652622028c06f80e5055a0382072d08f075a3b7a06fcd09012a016c109800900ae033c001908f1e52430c73540a3819e423c0518f08819f14b4067800681b7001c296801d1d19015e00480070c3a3422004c0070012122c02d80950426026404d851700da036c31b818f2c6214e4006800111b62364471903110ce22ec7bf889910ca4c4406f80571c0e038634194b90452089c91184e3061609a41db81ea81bf3ae47048683023e08a438583cb077e07a206dc007012a14b4067c01d1be9002604a800f001202be2968007003a37d479d8f1700823bea004c52d000e025400e8df50132063c02d82130a2e18dc29c88e310ca236c43390312c620004006800f1a12026c01c80091da63c5c77d8683214a0594385409b800638c204cc05b1c95020e01d80f7041a513c8f782f31a1501e635b82f304c501d6001834c80d7093c48940418c721cb4020405b826e001a02bc2ad05623b02026c151000d00f69e88039058e4f3c0b44011801a0042015c6371031000e0038d87000500261608eb305623aea001c597000e454c02680030a5a015c0268047000614b40044003800e454c015804700063912015c00722a600ac02380031be500ae003915300b6057431c80070172013401580470006017c25d806d2c460a348318113007a372c041803324ce1674598882f0e561eb44318f9f03da44b421885632842139c9a5880e807b001c25d805f051a418c026962300b6057431c80b900560314023800300d601e401e81c502f209646c18af6807b001c25d805f051a418c39584e50d6e0494095836b00ea00f42ec817705ea0e8415088d122fe3d8203cc0070b3e16942bc93e280d716740198e0480b7001c062804700060682023c0070a5a033c00e400380d60134376852d0006002602d80dc800701ac003805f097614b40628003008e002476f4047800601347a78ea900d637240c78637000e03146ad802b00be12ec036928f057220a44178f7f10c601448de9311051a0034831811300ea07ac33b8011879221a2004d1c100ea0af403c4003800e01ac0269623000e12ec02f809500063aac31985b903de3a4c1469063057e1bbc17a82f323dd000e31c815d000e017c25d828d20c6044c00482b926663b8447785b9000600040ef4009800e12ec02f828d20c6044c03a8677005603ac31c815d011201b49e980470d5220c4414882f211a1cac3d686f110d63dfc7be886303ce07b40c08431081a02642dc818f11ae36a42ef801100120afc43482292802282a04ccdcd1c42196415f8e7f067a17641ce82f505e6532c81283fe80f30a0401e820d2126521c5e98079032e1a5204ac007018a342203cc4bb00be465c14f82f523de0c9c831407580be12ec8834047a7a620ac46d86390a72137426f804680d71bb4003852d0172013402b405b81e2001c25d936d1eda017c04c86bb20c6166cab1405781e2001c25d95c70362017c36186bb28ad013690a8006808f001c01e93d302ba4bc2003c00719490106158809a805f1eb4a714007800e01ac684400780ae165c8fa8041008e392c0268e47039e011c020802b09724db42b18f6d246600bc02d80070e5a0c0c376852d0c664e2c0e8807911b623840a688fd20a2410c08b82a701e21b24330807504da0c8418d8c23179d01d60818ec0809b00bc27d805a808f011c026802f0699013602689630082001c017805b06061bb429680f10d762dda026c9630d66130c0238041015e02c49a6857d005e413c04a8075005e016c00392f311b6238446c903120a2013444c82e71f0a060430a84e30b8a170c2e080db2976374206dc5dd005e016c003872d01b60ab413687070e0a4efc33d40db805e52ec72b40af8986011c02080b1015d0366b2c93f0815f00bc82780951d3600bc02d80070e5a18dc9c488e111b2226402682e704823ca2026d051005e016c003872d009902560178f2c808f01048fa84cf008e4db42b180b1001e37d404a84f50c6e3cda04ac8b7001e001c017805b0e5a4bcc46d88fd206212b40e6822103a2053482182cb1c35011e2678f6d000e00bc02d83030dda)) (q (ReplayFast.packedGroup 6 0x5c03982311c9501ce652801700aa392c723933d2c5215cc41b8e0710564a3c8e18e4c802f378c00b80551c96391c27e942d0ca658a42b985cf1bea381c2ff943902da20dc712882b056a486200bc02d009201540378e4b09fa13240138df50cbe005c2a580d51c2e01cc41b882b23421cf470391711c9901ce395804900de00b40138df50b720154264921322f6060417380ff1c4a0584050831e802f0124016806f1c96009c6fa805509e2024441188371102484c8bd80170996381a00bc2e703020124016805500de392c0138df50cbe13f406a8e1704da0ba4039810f017244349e180170e5605140a581fb07424502048c055005a20ac04881611c4a14d470391a101aa385a08ecb81178a076c5e0411b89d61c348da411789fe17f208ac4fd099224d2088c56f2961038604780e08007000c797410f8ea61d641d184508213158c3a0927903ee07fc0898267067502867f0882f1f3e20c482282b300da1ecc1cd80a0820f044c93c402f89fe1484a2685c923e61064395802e820742a4b3240ff873a546c0a4403982ae00e207ec2af243103ce28e818f01e650e2050c0a1106220bc8228f9f04021c2a050d28f014103e603980b90641022e28d803508ca022c159873d260e205c0e188290ee219e417488c52682181c2a78f55216e248c82a88450f22241207bd2e1045d0076068801c81db12ac28d8031203648e499388390cee099446480ed0da503ce31a883e81e31bd4a1b40ef813a2cda076c6ad166903ae132957681cb444c2da40e1813a035a06fc757221d037629e841881b7356c06d81011e75036e7a882b31ab5033e0ae8cf88037148400d40c981de1f22062c521084100fe37382c926763ef410691ad084a00fa061c6e70842006c05540a38e72140429086e70592599c5e880a2817303d410540af856e03e2055c2c9291902962e8839e80ff04bc03f4037899e00da051c3dd1f21028683b8c92813f17540b5409b982e2ed418b8c0e8003000406140998002046a04ac001068902360008e1c8107000439a4081800218fa03ec0011e6501e600084b480eb0004774405f80023c8202dc0011e35015e0008f1e80ab0004721405180023272026c0011a01011e0008e0e80830004791403d80023d1a01cc0011ced00ce0008d4880570004798401980023bca008c0011d89003e0008d28801b00046a14009800234d2003c0011ae1000e2e48521083d0006008800d0136000c970882b11b620bc7cf8863105222644189051211a18e40ae800f006a0004232800709b2002404486ed00da165c9a6857d00320b9c04c85150b722cc4a4e938b164e235c30987ad0eda1cac0c581910f1e1e540c9884712c210c401587b703da381c1578135023900662cb800700124854008800d0136000c97081fd1c95000e0018e46801f004404d803500021194006800f000e136400480b90112000c3768f091df64b8431c934d242a20a4846857d013e3c3444c859d0b722c9c30988d703221e5449d4009801235e2008c007296e000c0048cf1001e00646de40038006010402a40038002003c0198003000e004478e403380aa002400180411b6500ae00080ed000d0066003852d0002031400e87370055004629380a127c50026000800722460274296800d039e0064004808f01b9002600681cf00221cac00485dd1a1200ac2968001001a003c02b80191e7e3bec04e852b1a12143c00482cf011a11b4a9a8f170bae09cc739400980221cac02b800d001e073c04e8033001200ac6ad40098012027400680190a5a073c06e40338a5a00043958f3b0a561894023867c8033004400680010dda0c0c04a80190066016c398893d11e6392c28b92e110523dfc0288899001e063caf881dd0aca160a019c095001a006400080110e56003c00180071e3a3b2c90a80331e5a0b0c1264019812a00e401a8019001e00040039215048a3cea01cc001000646ec794402b8002143c0038039098a017c16791a50a920234a9a86970d1616248d184a30d7e04fc0bd83a101de08ac215902080330004003828d2cc21a2c008872b2c3a145c37382c30056013402f86b7007a04fc8f788b9002e00647bf916705460b9c195913b014a054c404818102221f4c6ee836a808f15bc22b4011801a145c008804700ea01f403c8e171fda381a03cc00d008e01d403e85170002001c03c8d090a72236447188650102430c725818f272e389411e8de28103001c01c807d00023d3c0c791a5029a24748528e7b03963c6203ec6390c6e3d3a03cc0111c2d01d60238011001a003c28b800700ae023c90a84670c723cea02bc00f0002001c90a80811a9d01560048d08808f00440068009039e027429680dc802300340078517000e011c04a80350b3a004479d92151e9e18dc101947e8023011c0088094807b001c146805f007a000416186e70e76131490a961d28c600ac3598677027e11f400c856322ce0a8c2b0832b024d013600384d9051a000439d84f8808f001c00080c5001a003c28b80031a8e3c7476580330b3a3ca490a8f2d0c6e2064a3f82b5029e3c4c3208e6a8083000439b926d0d624c84064403d842201e2015c44b05ea0cf2008c0010a16001c146873b28c6519c32a8711015500360238df4801316a4000ce4d000e14b404d95bb1af2000404780070a5a027400483030019) (q (ReplayFast.packedGroup 6 0x10c2aa857d006e091ca7f949b041e1ab435a872b0ff60a9c1b58caf011a00640278057118e20ac83b804c803300cc00c802b012601f202bc49905e2011a01ecbe3017a1b1c01e80a71f7900f605e8041110a06d4328803d2d161fac02b84030155015e05e80b1008222149b9803d0a5213ac9d380390b1e02dc028951f2a620bf41e9933b059201cc04690570722091c9f8835d067e1eb402b804d055e011a02bc3d1114e20c4aed804c807b02f402088850a5201a404f83f9015500e60da86510a52189c27585d30ba202f401c9335017e010444283f9018500e605081b50ca2492405e803d017e02dca8f82e7016214a431385d10ba616dc27592dd00ae00e41fc95e900f6017c00691130af659ac15987811f4e09949e34057809a158c02880990a52025c061807b2bd2015a04bc02d011a0abc04b882f1f3e17cc3d980ab2bd201ec02f40a1817a02fc023403d8ca206d42948629003e410496e80a704b60a9201cc04d007200f204ec4fd2cd10256280963d0045024649c80f6811f0154045c523004501ee35080432b6901ce11d809480df1cdca9f40078a52148400340698a52039a02ccad9188207645cb40538956014a009c65d0069002e2df847b0026002c45c4053809e004a024c75d01d100fe481949c80130e9c0df82a90011000e00181a28077000c0cf402f80060692011c0031af1003e157800e800f001c001c03f00aa136c0018e4a800b135401d4003800634240028e17019a0152002c055000a00bc01f8023287210dc41b88bb00923894afd865327a205d43ea8e312a42381a017c02f00a900d63a0880c8047008c72380031a12015402980cb2c5238c46fa818f09aa1d040638349006a3292029d5fb1c0e033471880491c2e0ab40028053005d001600280cb1be9014e02480231c8e01541369439245220f471d905129ae0d22024c03f00aa001472685030e720b3ca32403f8046391a01dc7410dad008e0028055019a008a01ac0ed1c75008e70b802300aa001428196271c95008e01d8035004616e431a818f01e650e441d8863272e00fc6f188a300b100fe01180350c6a063ca1c883b10c64e5c712908f000900ee71d805516e2001201ac055000a00be0638ca4804f174c3d18418804700146fa80cb00a900762c789252831006e03486b71665005e255847a800b3424001c01d0006005c02a80050046192400d802d009201bc71d87452b2212fc101811a804700140e78003002e0154047809d0046506c08a40238036027400e8b371c61007600281cf0006038200dc003194900160018ca51bea0014016804900aa000c00b80d50c9e385c718806f1c9a3f841598115099620c4414882d0e56381c4af90511efe209413682e901f2406a002c0050006005c6fa956b013a015400d85dd0c92023c037843f222e060480584eb2d1d006e047807301ae0f1c723400580aa001407780d51d45001602a8003002e385c71d9159000a381c0518e4c800b12ac04582b300f5000e02a80d3000a000c01a801d004e0154280802f004637d470391b705561b9c6f1952d0036392a011c035013a379c8db8dd50046193c10d952d1c2500be02a80a10009009e02a8005013a140401d86e7004e0834086933b059200fc0ac86a50d26424caaf842d071e0372002c003006a015426b80d1000a147c26092150afa393470b8df51c964d3c8398de31c8e173c32984ff0692596c855872b0db61bac803905b0f5a045a002c003006a135c002865309fe02446f38e151c1a46dc0298dd5005e0ae47738df722f255240648842805f173c27f932d231e20c47099045005d024627f80351c9a37d471d901d056646dca9688311bc6392c82285d5005f0444290802f0aea11c2002c003006a385c726806f1bea080c71d901d056646dc029952d105204046f18e4b118a060432e83fd0e821754290862b0c4e1fbc2be8d0d2c3e1262001c055012202e42808003254a06b472580c50d21000e05c85010dda034426b80911e5a3a6c90a89351e3a00140018f28800b001473586e70baa11ba05cce3101a2024426684fd1c96385c6fa8e4d0a42485415988ff1c7607e42ea8de28123015430480d1012202e420a8dea817318240688017012202e406d95f10ac6133471840db8a8e391205ccd871c61024600b80911bea38c40c786ed002e023c11284cd1b0e158caf8820301b502466f38e0b099a361c2b195f11c21009e7de820d2d6e00a412e8300802f005c65280271c96391c71880910172385c02a865301fe378c0818181031e41ac6fa8e2502ce125c15a8e4d1c0e456cac141038b9e015432984ff00de406c88b8837029a19a430185ff09561de42b781031c7503fe037805503324d3c88b8df502aa125c71295711c9902e602a865300de024415982ab055e39347038e250c821b9c08c8de322b606640a691168123015432984ff005a012483b8447231e20b40cc8df51f56378ca2f92730ef2158c2b78479215212acb328e3a804f005c652802d009201540378e4b1c6216e4013936908ca37d46f180911c9a125c70b873d056620a4416882f088e257c60d88251f3e060417386db029238940b087b3021217ca048c02d26d2378c024806f004e015404e8091004638940b0935f095602865ba8e3a81230154024806f005a009c039c0d51be9005e652802d0092) (ReplayFast.packedGroup 6 0x22400c805a811349a44178f9f10520224078942e8007000c023403d808e00e401e408d8116011a02bc0570052011a045c4ff00bb022c4964023886e017408580fc801b003401140118022008a010c02120cd021e01080ce810306e4011407d80423b9a03dc02107d101e611b802280eb00849d94073ac4a008a038d5c7004501be9a6802280d7483401140699f0a008a033c0ad00450196053802280c7008470a40618042384202fc0211bcd016e0108e12808f0084023405780423bc2028c02108c1013601082e4808b008470640438176008a020c0bf004500fe0548022807b008467c403b8042345a01cc0b5004500de293802280670194011402f906250c4416402b87a6008a014c09d0045009e0108e85179a346a010c02100a9009674c84ab1d4100860608022803f00b401f40198046135432496250a52000493c892d0e8213ac00e8086802b0c2c5e340118a4207043f79488801f0d841c48e4e801b13b4224845306d60f4c83883d72af1002602a80038e72135432e80948003008c00680bf003206d432880b70a52073c304858f017a00442cd859901620004001800f0f12255c4a8895912b6233c4448911116a02045cf8ac100121cdc442807900e22e0cb2b86c9174a00847fe8b99003e0e145c78f5b17120b941d383e30029007e059836a80130034008859b036a00043288609039e14a405b8019017e163c05e85990006003c3c48959122202045608b9f12b622d44ab88cf0012221403c80711706595c00f802188ba0c94030401f8ca206d40e78ffd173254fc40787eb25ea0e9c1f38015887a10245c94009800218240e78529036a02dc3288019017e00342c780bd0022166c2cc8003001e1e244ac891101022e9c5608b9f12ae24fc05880a50dda100c041808d00a200240388b891706595c731836108ba428ca9f87790e3a187c238400f8c1214a40da80b70ca2006405f800d0b1e02f42c680110b3616640008003016202940e78ba9158a020448789151116233445a801f20ae3ff45ce800f05220e145c880152a7e203c3f5861f0ef217ec010808d0fbe0eec8c68139171900861d383e7087a10245ca4015839e1cdc3648bab1eb62e34172802107c62eb430d8b94801f2e8c7278b870e6e01c444280788007073c1b680030102243c4a9800f158a007c1be837920ae0a445e1400f86fe4c34394878507020dec561876315722aec55e9013158d000e5608381175100060da86510a520034008859b0b1e073c304800106da0d541ab802f10ba24540408003089a398a001c003189a0e0456d400386f20dec5734001802a06d43288529001a1634008859b0162163c2cc80bd017e006405b81cf0c1200043c4894f12b2256c42b8911116a0204015800315a62b6c20692a708820e9c0048acb05ca0a4c1e9873715ae0ed41d48ad48013002400740038b1e1664294860901ea00bc01d841b082610340978c11189e30dc57680a70c3e000a000c015036a1944294800d0022166c2c78019039e18240008c1f004a00ac626402595ce03d4206802f10b622cc95383a7282630cc1d483bb187a0a4c5fb4001836a14a4006858f003e415c000401f86c20d947314001801a00442cd86511ffa18240e78081121a215c00a85290162163c00c80b7000200bc20d8413081a304c6288c39014e187c09e800385320a6c014841908fe0112000c00d0022166c3288ffd0c12073c0408915116a243442b80b1017a02fc00c835b01ea000c56e812f11ee11041d3800108c605f2000c3a700020b9456740158ca20034008859b0162163c2cc80bd003202dc0e7860905ce105ca8f806320ae00541ab80f5003e1e245738add0102245445a88f708820e9c187830715d20654567401f882e25644ad8911116a020456d92a708820e9c187830715ca06545654015882e005442c885d10b6254c438891511660204012801f280a092c5738c4d18aa0c2c1d9402592a60a441b68789189a01ac2208c69061e1b0c635401f979e00945644015882e00ba008c015017a00342c780bf036a14a40088041110a007c30f802b00dd007e39b8403001a16842c780a5003206d43288529226a4e9c3f58e63201e0d8422e90a30f961d7c8cf86c505b9004600680110c3e19442da8015017a02fc0da85290e06113403786c6802319442da8129002a02f405280bf036a14a489a93a70fd6498c030825304be004436a4015814a194429484cf0b6a005407185d3004e44d200ac129099e02940da86510a5213acb4593a70fd6498c03090db04a6097c36a400da41a003405f81b50ca2492401986290fde14a403085b308ba547c0318067003e005431385d10ba613ac05e9041244a004406c86c50d9a19d4197880e801b00cc0da86510c5214a431385d1003202dc00683252456440436286cd0d96203c8cf832e8023403c363400d806602c405f8651036a14a431385d1249202dc02880bd003248ac88084a7099e01248898f690da21cdc4428075001a016c8ab8010806706d432886290fde14a43814019817e00cc01b803d007200642aa84630af500ae226802a806f00cc328803d00721de43be858f0b321cdc40786d904f6415a019c0bd00321b1a015c45d1cc5006601e8573036a194403d968b0fd614a427593a709da1a84a1a803d007216648b8859b017a163c2c680b700a2)))) (q (q (ReplayFast.packedGroup 6 0x20e93c805480ff0f8402a407b804e153202ec05d00a9004e00983ce80f3004c0f44077804e356a030c02700c101ce0138d5680db00940138e2a80cf00947184065804e3cea031c0251e59017e0138d3c80a3009c78c404b80260c72024c0130641010e0138d4a8083009c76f403f804e3b3a01dc74100a900b626a8054803712f402a40178cba0152007c0270086006c0248e45001b01542458003008200b401f80f704ca20b41f08fab002d002e25580550c921354020805d001e13ac00580070019006e02a802700920104021801b1d423ce40ae865d0e820174275801f1e7a004401d85631a6619dc02b403b804e015400d804300823a8479c805d09d6007c79e801109aa19740008741000649e42d5803b0226161c33b954b1dd63b4200dc02700260154020804300e63ab47a8801b1ea500de009808f022607940c08067270a164a00fc0550026006e00f86350ac6041c858401580aa006c25e80150892114c01b4049804a38ba021cd07007300e402a402980aa00c446388cb1176209c23d80eb00ed003e02a80730e82017426a84eb0016003c0088050804b00a402a401380aa011c218802300721d04025865d00ba004c005880f0f36009402192870b2601a2021c027008e008c01c804b0862004c02e800b0cba1d04407802509aa00a40e7804300920cbc2aa85b322820d9c1af8b188087011c0118039009610c4009805d001619743a0880f004a14043cd84d5008613b401481cf24f216ac9ae81050eba4dac4aa80051ed24e52012c05d0a0213ac26a865d0e8200a40e780730fde001c02b8677004a158c93c936b00b3021458c4025800612ac01881cf08fa230c84680251fc233fa02bc02709aa00a401d80490ab5012e0148e30808f37d4022c04100a9010e01387df1f6a087a00ac06f0b1219743a08015257500fe048953a806b009c7544025806a0094934803e806b009c01a403f9a8a12ac6a640359e7212ac79340278116015200ac6b300e1002e2a0853f09fe150c27580390082002c0218019002a00fc0258035004e01145e08b9706262f9c02f8293169e30d40a39230808b0c5c18a8baf1702017c1498b09028e48c45dd4035978a0c5c62040278082140429f804b0046010c00c80270a86002c00a803f09fe00e4014804504e20c5c1368be7189600d45a785e91d2a3a9c68e86fb232100d601a8b96808b14fc27f8501007201040148bc9008e3a9c69080451d31012e29f85430016010c00c8015007e150427f84eb007201046298c47178e2e841bb831117d6012c62c805711ee22bc4a993fd18ad015e149913080972fac5d0805f05262d4c0a392311875010e00585410a7e150c0218c53188e076c0f181e117422b845a9803f002a305c2058c57101e4b6c9518c3b2e0630ba021c0410072008c2a184ff0a7e15040058043101a14fc011800300de15042a1804b0c4610bc89f880e8097008c00185410a8613ac034880f21be110a021c015007e0474138831704da0c4c6208b9717ce07545a7805f189600d6149817f186a0e9c1fa841318561dbc1a08887113a565c9f7400b805201040258e9b0052010401c80230a02150c29f8265008613b427f8541007e0194005804b003237cc02b8035179a464202bc6fd0b26348c74d8b2524163a8a025c0430a861504406804b007e14fc27580230082015c1c68b19000e110a02bc05700b22afc0ed8ade80af044c02c81e303ae2e7a025c5430a82203a023c04100521bec01a88171d3500d601c80411a45009e18a8df30dfe312a005c2e704ca314c6238ba1081a076c00c8337008e316402583c3179a37cc01380351a3234744218701219e17a46e883910015012e19b80190636220441588bb20ee346ca898d1c808f0cdc00c82e704ca011c5f5831b05264b144418c3b185e20941d4836f00ee012c21e404780320a9c5e680352d86083468c82a310860f9c6e8807f16a5010e2a0853f09fe150c28084ed09d6008c01c80410052010c6298c47182e203c02383070032000c0f1807100d22b8438c880c808f2fac023821517d64b1461796cb18ad011e02683e507f6234403c8b52808715042a18043101d01162f29306808714fc0218029004614046248c0f008a311435f8c43008e2f9c18486fd01064cfc49e4047808614fc01c84ed0a0213fc62492c51856011c1ba8fef0041011e021853f0052008c2808c49181e011462282570eaa1ae42a18541008e2032022c6ad049e01c4001830917ce4b14615930d129e2484a0786af1886198c11994ce8087150429f84ff0a86140401180410052010c022807100060c545ec8b790d9e037c03a80e4808b010c29f80231832095c2a08c1509fe150c01c8041101e2034022831517b24b146058057165e017e1fd817e80af0ef44a3936f042a01ec56840478f3614fc037954d00d1011600c800303c601a438c8ad08087150429f854300460c3c001806f00d2203c406879b2a99005604d8043002a311a021c30d061e2f02011c043194900761d38022800f001c00e4037806e0d1a01dc5b50db20e3436785ab020a3dc201ac03b1a420ab468a4001800e24b4275801109aa1d0403980010fd60bb401a87c3001e014200cc0470082017a00bc677002d000e001803d011a011c020803900da015c022805f00c2018c2558087128225348d785630aca) (ReplayFast.packedGroup 4 0x742dc863517ea0134005888111fa17c46a0401d80d6357a00dc06b001e000c0048fe102ba20c482290510092012c13282e700d2060403c8635002a01fc07d8e20801f000c007815f02ba004e01c80151a81003e01c8d0900123f844178f9f003601c435b872b0066000c376806b001e018c00b8015006e388404187b30ac6069c05785f30cee3b842df807f1cfe099414380130039003e00f8003808a00d4030803900ee003c001806b002a00cc004806d1fc220bc431801700760114020807b251a00dc2b18082800700243768039010a01b40188003007e010c946928f04da1a0c01785630226020a007c003001e0192009c2e70101003e00d806f006600ec01c806d008a00243768015002e0174035859109da003c03b807b00a23f84418882f20a2229c431800b006e020c2b181a70cee1bec03f8013050e0e440158020801f01f4158805e80170174276801b00de16242c8806b0092012c13282e700fe01a4832954b084e0e8c0e3400380da002402784ab0916000c01c800b00e60acc40b800f1649013e0368519007600a6255804f005a00a459a86ad000a1b3c132867700a5003e33b826500fd0026004800e80ab015c02a402380460152000c00100a900460088054800b001402a4025804a037a013c025004e444a042c02715fd)) (q (ReplayFast.packedGroup 2 0x1fc727866d06c22c64130400980ba13ac008802d002e001c01d8045001600243768055004a009c041807500b1002e005806b00b6002c00c8003003e00f4005c047007201ac004800b10c220ac7f088fd0006004c95e8d5e8017002c00482b10566004a005c00f003600e40e7800300121bb401d8015002e) (q (ReplayFast.packedGroup 1 0xc67f8003007600e400080290a32357a001c001008a002c001800d1d46007c79f4001808a005c005802d007601742758001000e00440048247000a) (ReplayFast.packedGroup 0 0x8c033800b0072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34773 : (runProg 6 (evenMask 217) (s34773,get4 s34773 0) p34773).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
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
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h38 h55 h72 h74 h85 h108 h116 h119 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u25 := (R (R (R (R Z6225 u10 10) u55 55) u74 74) u119 119)
  have u89 := (R (R (R (R Z6226 u10 10) u55 55) u74 74) u119 119)
  have u59 := (R (R (R (R Z6227 u10 10) u55 55) u74 74) u119 119)
  have u123 := (R (R (R (R Z6228 u10 10) u55 55) u74 74) u119 119)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s34773 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 Z3305 128),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u72 Z821 72),Z4340,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1549,(R Z5503 u124 124),Z1549,Z1549⟩,⟨Z2378,(R (R Z7209 u10 10) u74 74),Z2378,Z2378⟩⟩,⟨⟨(R u72 Z184 72),Z3546,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1027,(R Z4612 u124 124),Z1027,Z1027⟩,⟨Z1759,Z6737,Z1759,Z1759⟩,⟨Z2559,(R (R Z7395 u55 55) u119 119),Z2559,Z2559⟩⟩,⟨⟨(R u91 Z544 91),Z3747,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1199 u119 119),Z5072,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u101 Z1934 101),(R (R Z6909 u10 10) u74 74),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2771,Z7664,Z2771,Z2771⟩⟩,⟨⟨Z724,Z4068,Z724,Z724⟩,⟨(R u27 Z1404 27),Z5198,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R Z2193 u44 44) u59 59),Z7058,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R u121 Z2982 121)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3351,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z898,Z4404,Z898,Z898⟩,⟨(R u91 Z1585 91),Z5570,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2424,(R (R Z7243 u10 10) u74 74),Z2424,Z2424⟩⟩,⟨⟨(R Z322 u8 8),Z3595,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4680,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1814,(R (R Z6759 u10 10) u74 74),Z1814,Z1814⟩,⟨(R u116 Z2583 116),Z7458,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z3784,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R Z1227 u8 8),Z5096,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z1986 101),Z6943,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2801,Z7745,Z2801,Z2801⟩⟩,⟨⟨Z747,Z4148,Z747,Z747⟩,⟨(R u85 Z1487 85),Z5273,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u108 Z2258 108),Z7115,(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3403,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z932,Z4476,Z932,Z932⟩,⟨(R Z1631 u64 64),Z5710,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R (R Z2461 u44 44) u64 64),(R (R Z7269 u10 10) u74 74),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩⟩,⟨⟨(R u72 Z389 72),Z3639,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u85 Z1124 85),Z4930,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1851,Z6823,Z1851,Z1851⟩,⟨(R u116 Z2679 116),(R (R Z7520 u55 55) u119 119),(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨Z660,Z3830,Z660,Z660⟩,⟨(R Z1329 u25 25),Z5129,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u72 Z2052 72),(R (R Z6990 u55 55) u119 119),(R u72 Z2052 72),(R u72 Z2052 72)⟩,⟨(R u128 (R u116 Z2902 116) 128),(R (R Z7794 u55 55) u119 119),(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩,⟨⟨Z770,Z4216,Z770,Z770⟩,⟨Z1514,Z5363,Z1514,Z1514⟩,⟨(R u37 Z2287 37),Z7149,(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u128 Z3187 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3470,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z982 91),Z4540,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1653,Z5805,Z1653,Z1653⟩,⟨(R u128 (R u108 Z2480 108) 128),(R (R Z7341 u55 55) u119 119),(R u128 (R u108 Z2480 108) 128),(R u128 (R u108 Z2480 108) 128)⟩⟩,⟨⟨(R u72 Z405 72),Z3694,(R u72 Z405 72),(R u72 Z405 72)⟩,⟨Z1140,Z5017,Z1140,Z1140⟩,⟨(R u37 Z1881 37),Z6871,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R (R Z2722 u21 21) u55 55),(R (R Z7559 u55 55) u119 119),(R (R Z2722 u21 21) u55 55),(R (R Z2722 u21 21) u55 55)⟩⟩,⟨⟨Z691,Z3873,Z691,Z691⟩,⟨(R u91 Z1380 91),Z5165,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2112,(R (R Z7034 u55 55) u119 119),Z2112,Z2112⟩,Z2946⟩,⟨⟨Z793,Z4280,Z793,Z793⟩,⟨Z1533,Z5450,Z1533,Z1533⟩,⟨Z2333,(R (R Z7185 u10 10) u74 74),Z2333,Z2333⟩,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u128 (R Z3312 u124 124) 128),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z830,Z4356,Z830,Z830⟩,⟨(R u27 Z1554 27),(R Z5507 u124 124),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2382,(R (R Z7227 u10 10) u74 74),Z2382,Z2382⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3564,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u116 Z1031 116),Z4628,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1763,Z6743,Z1763,Z1763⟩,⟨(R Z2565 u52 52),Z7429,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨(R u91 Z554 91),Z3756,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1205,Z5078,Z1205,Z1205⟩,⟨(R u101 Z1938 101),(R (R (R (R Z6915 u10 10) u55 55) u74 74) u119 119),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R Z2778 u38 38),(R (R Z7676 u55 55) u119 119),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z729,Z4096,Z729,Z729⟩,⟨(R u91 Z1425 91),Z5215,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2198 108),(R (R Z7080 u55 55) u119 119),(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3372,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z908,Z4424,Z908,Z908⟩,⟨(R u91 Z1592 91),Z5596,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2431,(R (R Z7249 u10 10) u74 74),Z2431,Z2431⟩⟩,⟨⟨(R u72 Z334 72),Z3613,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1106,(R Z4700 u124 124),Z1106,Z1106⟩,⟨Z1819,Z6776,Z1819,Z1819⟩,⟨Z2587,(R (R Z7477 u55 55) u119 119),Z2587,Z2587⟩⟩,⟨⟨(R u108 Z610 108),Z3791,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1234,Z5101,Z1234,Z1234⟩,⟨(R u101 Z1999 101),Z6951,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2805,(R (R Z7757 u55 55) u119 119),Z2805,Z2805⟩⟩,⟨⟨Z752,Z4168,Z752,Z752⟩,⟨Z1501,(R Z5295 u124 124),Z1501,Z1501⟩,⟨(R u108 Z2267 108),(R (R Z7126 u55 55) u119 119),(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3433,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z936,Z4492,Z936,Z936⟩,⟨(R u128 Z1636 128),(R Z5714 u124 124),(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R u108 Z2466 108),(R (R Z7284 u10 10) u74 74),(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R u72 Z393 72),Z3645,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨(R u85 Z1128 85),Z4945,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u108 Z1855 108),Z6830,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u116 Z2686 116),Z7528,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R Z669 u69 69),Z3839,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1351,(R Z5135 u124 124),Z1351,Z1351⟩,⟨(R u72 Z2057 72),Z7001,(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨(R u57 Z2917 57),Z7809,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z774,Z4232,Z774,Z774⟩,⟨Z1518,Z5380,Z1518,Z1518⟩,⟨(R u101 Z2304 101),(R (R Z7161 u55 55) u119 119),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3194⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3491,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z995,Z4556,Z995,Z995⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5844 u124 124),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u57 Z2497 57),Z7357,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨(R (R Z429 u10 10) u25 25),Z3712,(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,⟨Z1154,(R Z5051 u124 124),Z1154,Z1154⟩,⟨(R u101 Z1890 101),(R (R Z6881 u55 55) u119 119),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7644,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z705,Z3879,Z705,Z705⟩,⟨(R u91 Z1390 91),(R Z5175 u124 124),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2138 u44 44),(R (R Z7041 u10 10) u74 74),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z801 u8 8),Z4299,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1537,Z5460,Z1537,Z1537⟩,⟨Z2345,(R (R Z7191 u10 10) u74 74),Z2345,Z2345⟩,(R (R Z3237 u55 55) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3317,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4368,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1564 27),Z5535,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2401,(R (R Z7232 u10 10) u74 74),Z2401,Z2401⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3570,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1036,Z4648,Z1036,Z1036⟩,⟨Z1786,(R (R Z6749 u10 10) u74 74),Z1786,Z1786⟩,⟨Z2573,Z7438,Z2573,Z2573⟩⟩,⟨⟨Z560,Z3762,Z560,Z560⟩,⟨Z1212,Z5084,Z1212,Z1212⟩,⟨Z1958,Z6926,Z1958,Z1958⟩,⟨Z2786,Z7688,Z2786,Z2786⟩⟩,⟨⟨Z734,Z4116,Z734,Z734⟩,⟨Z1447,(R Z5244 u124 124),Z1447,Z1447⟩,⟨(R u108 Z2205 108),Z7086,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3378,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z920,Z4444,Z920,Z920⟩,⟨Z1606,Z5634,Z1606,Z1606⟩,⟨Z2435,(R (R (R (R Z7255 u10 10) u55 55) u74 74) u119 119),Z2435,Z2435⟩⟩,⟨⟨(R u72 Z381 72),Z3617,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1110,Z4720,Z1110,Z1110⟩,⟨(R (R Z1842 u44 44) u52 52),Z6795,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R (R Z2618 u52 52) u59 59),Z7502,(R (R Z2618 u52 52) u59 59),(R (R Z2618 u52 52) u59 59)⟩⟩,⟨⟨Z619,Z3811,Z619,Z619⟩,⟨(R u72 Z1239 72),Z5106,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z2028,Z6971,Z2028,Z2028⟩,⟨(R (R (R Z2881 u52 52) u55 55) u64 64),Z7770,(R (R (R Z2881 u52 52) u55 55) u64 64),(R (R (R Z2881 u52 52) u55 55) u64 64)⟩⟩,⟨⟨Z757,Z4184,Z757,Z757⟩,⟨Z1505,Z5321,Z1505,Z1505⟩,⟨(R (R u108 Z2273 108) u124 124),Z7134,(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,Z3175⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3441,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z964 91),Z4512,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1644,(R Z5751 u124 124),Z1644,Z1644⟩,⟨(R u128 Z2471 128),Z7301,(R u128 Z2471 128),(R u128 Z2471 128)⟩⟩,⟨⟨(R u72 Z397 72),Z3658,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1132,Z4969,Z1132,Z1132⟩,⟨(R u108 Z1859 108),Z6845,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R u116 Z2695 116) u124 124),Z7536,(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨Z674,Z3859,Z674,Z674⟩,⟨(R (R Z1357 u74 74) u89 89),Z5144,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u57 Z2070 57),Z7010,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7840 u55 55) u119 119),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z778,Z4248,Z778,Z778⟩,⟨Z1525,Z5401,Z1525,Z1525⟩,⟨(R u101 Z2313 101),(R (R Z7173 u10 10) u74 74),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u128 Z3198 128)⟩⟩,⟨⟨⟨Z161,Z3510,Z161,Z161⟩,⟨Z1006,Z4572,Z1006,Z1006⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5861 u124 124),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u121 Z2525 121),Z7367,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3718,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R (R Z1174 u21 21) u55 55),Z5063,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨(R u101 Z1895 101),(R (R Z6899 u55 55) u119 119),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2755,(R (R Z7650 u55 55) u119 119),Z2755,Z2755⟩⟩,⟨⟨Z712,Z3883,Z712,Z712⟩,⟨(R u27 Z1396 27),Z5181,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2145 108),(R (R Z7045 u10 10) u74 74),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u72 Z808 72),Z4312,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1541,Z5475,Z1541,Z1541⟩,⟨(R Z2353 u38 38),(R (R Z7196 u10 10) u74 74),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R (R Z3263 u119 119) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3327,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z887,Z4384,Z887,Z887⟩,⟨(R u27 Z1571 27),(R Z5548 u124 124),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2407,(R (R Z7238 u10 10) u74 74),Z2407,Z2407⟩⟩,⟨⟨(R u72 Z287 72),Z3578,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u85 Z1079 85),Z4660,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1791,(R (R Z6754 u10 10) u74 74),Z1791,Z1791⟩,⟨(R u116 Z2579 116),Z7450,(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z3776,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R Z1222 u8 8),Z5088,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z1969 37),Z6935,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2796,(R (R Z7721 u55 55) u119 119),Z2796,Z2796⟩⟩,⟨⟨Z739,Z4132,Z739,Z739⟩,⟨(R u85 Z1475 85),Z5261,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u108 Z2251 108),Z7092,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3385,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z927,(R Z4460 u124 124),Z927,Z927⟩,⟨Z1623,(R Z5660 u124 124),Z1623,Z1623⟩,⟨Z2450,(R (R Z7262 u10 10) u74 74),Z2450,Z2450⟩⟩,⟨⟨(R u72 Z385 72),Z3632,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1114,Z4921,Z1114,Z1114⟩,⟨(R u116 Z1847 116),(R (R Z6804 u55 55) u119 119),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R Z2646 u119 119) u123 123),(R (R Z7510 u55 55) u119 119),(R (R Z2646 u119 119) u123 123),(R (R Z2646 u119 119) u123 123)⟩⟩,⟨⟨Z643,Z3823,Z643,Z643⟩,⟨(R u72 Z1246 72),Z5111,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z6980 u55 55) u119 119),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u116 Z2897 116),Z7784,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z761,Z4200,Z761,Z761⟩,⟨Z1510,Z5348,Z1510,Z1510⟩,⟨(R u37 Z2278 37),Z7140,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3463,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z973 91),Z4528,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u128 Z1648 128),Z5784,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R u128 Z2475 128),Z7311,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R u72 Z401 72),Z3689,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨Z1136,Z5002,Z1136,Z1136⟩,⟨(R u116 (R u108 Z1864 108) 116),(R (R Z6854 u55 55) u119 119),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R (R u116 Z2699 116) u124 124),(R (R Z7544 u55 55) u119 119),(R (R u116 Z2699 116) u124 124),(R (R u116 Z2699 116) u124 124)⟩⟩,⟨⟨Z681,Z3863,Z681,Z681⟩,⟨(R u27 Z1371 27),Z5159,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u121 Z2100 121),Z7024,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2939 121)⟩,⟨⟨Z784,Z4264,Z784,Z784⟩,⟨Z1529,Z5421,Z1529,Z1529⟩,⟨(R u101 Z2322 101),(R (R Z7178 u10 10) u74 74),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3202⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3536,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1018,Z4588,Z1018,Z1018⟩,⟨(R Z1734 u38 38),(R (R Z6731 u10 10) u74 74),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2547,Z7385,Z2547,Z2547⟩⟩,⟨⟨(R u27 Z524 27),Z3724,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1180,Z5067,Z1180,Z1180⟩,⟨(R u101 Z1901 101),(R (R Z6905 u10 10) u74 74),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2762,Z7657,Z2762,Z2762⟩⟩,⟨⟨(R Z719 u74 74),Z3902,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u27 Z1400 27),Z5189,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2160,(R (R (R (R Z7051 u10 10) u55 55) u74 74) u119 119),Z2160,Z2160⟩,(R u121 Z2978 121)⟩,⟨⟨Z815,Z4327,Z815,Z815⟩,⟨Z1545,Z5492,Z1545,Z1545⟩,⟨Z2371,(R (R Z7204 u10 10) u74 74),Z2371,Z2371⟩,(R u128 Z3298 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u128 Z3306 128),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z822,Z4344,Z822,Z822⟩,⟨Z1550,Z5504,Z1550,Z1550⟩,⟨Z2379,(R (R Z7210 u10 10) u74 74),Z2379,Z2379⟩⟩,⟨⟨(R u72 Z185 72),Z3547,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u116 Z1028 116),Z4616,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1760,Z6738,Z1760,Z1760⟩,⟨Z2560,(R (R Z7409 u55 55) u119 119),Z2560,Z2560⟩⟩,⟨⟨(R u91 Z546 91),Z3749,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1201,Z5073,Z1201,Z1201⟩,⟨(R u101 Z1935 101),(R (R Z6911 u10 10) u74 74),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R Z2774 u38 38),(R (R Z7665 u55 55) u119 119),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z725,Z4072,Z725,Z725⟩,⟨(R u91 Z1421 91),Z5201,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2194 u44 44) u59 59),Z7065,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,(R Z2998 u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3352,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z901,Z4408,Z901,Z901⟩,⟨(R u91 Z1586 91),Z5575,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2427,(R (R Z7245 u10 10) u74 74),Z2427,Z2427⟩⟩,⟨⟨(R Z323 u8 8),Z3596,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4684 u124 124),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1815,(R (R Z6761 u10 10) u74 74),Z1815,Z1815⟩,⟨Z2584,(R (R Z7459 u55 55) u119 119),Z2584,Z2584⟩⟩,⟨⟨(R u108 Z598 108),Z3786,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u72 Z1230 72),Z5098,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u101 Z1988 101),(R (R Z6944 u55 55) u119 119),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2802,(R (R Z7746 u55 55) u119 119),Z2802,Z2802⟩⟩,⟨⟨Z748,Z4152,Z748,Z748⟩,⟨(R u85 Z1493 85),(R Z5274 u124 124),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u108 Z2260 108),(R (R Z7116 u55 55) u119 119),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3408,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z933,Z4480,Z933,Z933⟩,⟨(R Z1632 u64 64),Z5711,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u108 Z2462 108),(R (R (R (R Z7270 u10 10) u55 55) u74 74) u119 119),(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨(R u72 Z390 72),Z3641,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u85 Z1125 85),Z4931,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6824,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u116 Z2680 116),Z7522,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R Z665 u69 69),Z3832,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R (R Z1330 u10 10) u25 25),Z5131,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u72 Z2053 72),Z6993,(R u72 Z2053 72),(R u72 Z2053 72)⟩,⟨(R u128 (R u116 Z2903 116) 128),Z7803,(R u128 (R u116 Z2903 116) 128),(R u128 (R u116 Z2903 116) 128)⟩⟩,⟨⟨Z771,Z4220,Z771,Z771⟩,⟨Z1515,(R Z5370 u124 124),Z1515,Z1515⟩,⟨(R u37 Z2290 37),(R (R Z7150 u55 55) u119 119),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u128 Z3188 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3472,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z985,(R Z4544 u124 124),Z985,Z985⟩,⟨Z1659,(R Z5814 u124 124),Z1659,Z1659⟩,⟨Z2488,Z7347,Z2488,Z2488⟩⟩,⟨⟨Z406,Z3696,Z406,Z406⟩,⟨Z1141,(R Z5018 u124 124),Z1141,Z1141⟩,⟨(R u37 Z1885 37),(R (R Z6872 u55 55) u119 119),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2732 101),(R (R Z7564 u55 55) u119 119),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z699,Z3874,Z699,Z699⟩,⟨(R u91 Z1381 91),Z5171,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2117,(R (R Z7037 u10 10) u74 74),Z2117,Z2117⟩,(R u57 Z2947 57)⟩,⟨⟨Z796,Z4284,Z796,Z796⟩,⟨Z1534,(R Z5451 u124 124),Z1534,Z1534⟩,⟨Z2336,(R (R (R (R Z7186 u10 10) u55 55) u74 74) u119 119),Z2336,Z2336⟩,(R (R (R Z3232 u55 55) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u128 (R Z3313 u124 124) 128),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z859 65),(R Z4359 u124 124),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1558 27),Z5511,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2388,(R (R Z7228 u10 10) u74 74),Z2388,Z2388⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3566,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u116 Z1033 116),Z4636,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1765,Z6745,Z1765,Z1765⟩,⟨(R u116 Z2568 116),Z7431,(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨(R u91 Z555 91),Z3757,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1206,Z5079,Z1206,Z1206⟩,⟨(R u101 Z1939 101),Z6917,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2779 u38 38),Z7679,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z731,Z4100,Z731,Z731⟩,⟨(R u91 Z1426 91),Z5218,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2200 108),Z7083,(R u108 Z2200 108),(R u108 Z2200 108)⟩,Z3105⟩⟩,⟨⟨⟨Z35,Z3373,Z35,Z35⟩,⟨Z909,Z4428,Z909,Z909⟩,⟨(R u91 Z1596 91),Z5598,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2432,(R (R Z7251 u10 10) u74 74),Z2432,Z2432⟩⟩,⟨⟨(R u72 Z336 72),Z3614,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨Z1107,Z4704,Z1107,Z1107⟩,⟨Z1822,(R (R Z6777 u55 55) u119 119),Z1822,Z1822⟩,⟨Z2592,(R (R Z7481 u55 55) u119 119),Z2592,Z2592⟩⟩,⟨⟨(R u108 Z611 108),Z3792,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u72 Z1235 72),Z5103,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R Z2009 u119 119),Z6953,(R Z2009 u119 119),(R Z2009 u119 119)⟩,⟨Z2859,Z7760,Z2859,Z2859⟩⟩,⟨⟨Z753,Z4172,Z753,Z753⟩,⟨Z1502,(R Z5300 u124 124),Z1502,Z1502⟩,⟨(R (R u108 Z2270 108) u124 124),Z7128,(R (R u108 Z2270 108) u124 124),(R (R u108 Z2270 108) u124 124)⟩,Z3155⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3434,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u27 Z941 27),Z4500,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u128 Z1641 128),Z5715,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u128 (R u108 Z2467 108) 128),(R (R (R (R Z7285 u10 10) u55 55) u74 74) u119 119),(R u128 (R u108 Z2467 108) 128),(R u128 (R u108 Z2467 108) 128)⟩⟩,⟨⟨(R u72 Z394 72),Z3651,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R u85 Z1129 85),Z4959,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u116 Z1856 116),(R (R Z6837 u55 55) u119 119),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2689 116),(R (R Z7529 u55 55) u119 119),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R Z670 u69 69),Z3840,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5136,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2058,Z7003,Z2058,Z2058⟩,⟨(R u57 Z2923 57),(R (R Z7815 u55 55) u119 119),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z775,Z4236,Z775,Z775⟩,⟨Z1519,Z5383,Z1519,Z1519⟩,⟨(R u101 Z2307 101),Z7164,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u128 Z3195 128)⟩⟩,⟨⟨⟨Z139,Z3495,Z139,Z139⟩,⟨Z1000,Z4560,Z1000,Z1000⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5847 u124 124),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u57 Z2499 57),(R (R Z7360 u55 55) u119 119),(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R u65 Z443 65),Z3713,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1156,Z5057,Z1156,Z1156⟩,⟨(R u101 Z1891 101),(R (R Z6884 u10 10) u74 74),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7646,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z706,Z3880,Z706,Z706⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5176,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R (R Z2140 u10 10) u44 44),(R (R Z7042 u10 10) u74 74),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z802 u8 8),Z4300,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1538,Z5469,Z1538,Z1538⟩,⟨Z2348,(R (R Z7192 u10 10) u74 74),Z2348,Z2348⟩,(R u128 Z3240 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3319,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4372,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1565 27),(R Z5539 u124 124),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2403,(R (R Z7233 u10 10) u74 74),Z2403,Z2403⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3572,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1070 85),Z4652,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1787,(R (R Z6750 u10 10) u74 74),Z1787,Z1787⟩,⟨Z2574,(R (R Z7442 u55 55) u119 119),Z2574,Z2574⟩⟩,⟨⟨Z565,Z3763,Z565,Z565⟩,⟨Z1214,(R Z5085 u124 124),Z1214,Z1214⟩,⟨(R u37 Z1959 37),(R (R Z6930 u55 55) u119 119),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2790,(R (R Z7695 u55 55) u119 119),Z2790,Z2790⟩⟩,⟨⟨Z735,Z4120,Z735,Z735⟩,⟨(R (R Z1469 u21 21) u25 25),Z5251,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2211,Z7087,Z2211,Z2211⟩,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3380,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z922,Z4448,Z922,Z922⟩,⟨Z1614,(R Z5635 u124 124),Z1614,Z1614⟩,⟨Z2437,(R (R Z7257 u10 10) u74 74),Z2437,Z2437⟩⟩,⟨⟨(R u72 Z382 72),Z3618,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1111,(R Z4724 u124 124),Z1111,Z1111⟩,⟨(R (R Z1843 u44 44) u52 52),Z6797,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u116 Z2623 116),Z7503,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z621,Z3813,Z621,Z621⟩,⟨(R u72 Z1241 72),Z5107,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R Z2032 u38 38),Z6972,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R (R (R Z2884 u52 52) u55 55) u64 64),Z7773,(R (R (R Z2884 u52 52) u55 55) u64 64),(R (R (R Z2884 u52 52) u55 55) u64 64)⟩⟩,⟨⟨Z758,Z4188,Z758,Z758⟩,⟨Z1507,Z5323,Z1507,Z1507⟩,⟨(R (R u108 Z2274 108) u124 124),(R (R Z7135 u55 55) u119 119),(R (R u108 Z2274 108) u124 124),(R (R u108 Z2274 108) u124 124)⟩,Z3178⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3443,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z967 91),Z4516,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u128 Z1645 128),Z5770,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u108 Z2472 108),Z7304,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R u72 Z398 72),Z3661,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1133,Z4972,Z1133,Z1133⟩,⟨(R u116 Z1860 116),(R (R Z6846 u55 55) u119 119),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2696 116),(R (R Z7537 u55 55) u119 119),(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z675,Z3860,Z675,Z675⟩,⟨(R (R Z1358 u74 74) u89 89),Z5153,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u57 Z2074 57),Z7013,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2931 121),(R (R Z7846 u55 55) u119 119),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z780,Z4252,Z780,Z780⟩,⟨Z1526,Z5406,Z1526,Z1526⟩,⟨(R u101 Z2316 101),(R (R Z7174 u10 10) u74 74),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3512,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1011 u52 52),Z4576,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6714 u10 10) u74 74),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u121 Z2529 121),(R (R Z7368 u55 55) u119 119),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z512,Z3719,Z512,Z512⟩,⟨(R u85 Z1175 85),Z5064,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1896 101),(R (R Z6901 u10 10) u74 74),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2757,Z7652,Z2757,Z2757⟩⟩,⟨⟨Z713,Z3884,Z713,Z713⟩,⟨(R u27 Z1397 27),Z5182,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2154 108),(R (R Z7047 u10 10) u74 74),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u72 Z811 72),Z4316,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1542,Z5479,Z1542,Z1542⟩,⟨(R Z2354 u38 38),(R (R Z7199 u10 10) u74 74),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3337,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z890,Z4388,Z890,Z890⟩,⟨(R u27 Z1572 27),Z5549,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2412,(R (R Z7239 u10 10) u74 74),Z2412,Z2412⟩⟩,⟨⟨(R Z298 u69 69),Z3579,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1083 85),(R Z4664 u124 124),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1799,(R (R Z6755 u10 10) u74 74),Z1799,Z1799⟩,⟨(R u116 Z2580 116),(R (R Z7451 u55 55) u119 119),(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z3778,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R Z1224 u8 8),Z5090,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u37 Z1971 37),Z6936,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2797,Z7733,Z2797,Z2797⟩⟩,⟨⟨Z742,Z4136,Z742,Z742⟩,⟨Z1476,Z5264,Z1476,Z1476⟩,⟨(R u108 Z2253 108),(R (R Z7093 u55 55) u119 119),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3386,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z929,Z4464,Z929,Z929⟩,⟨(R Z1628 u64 64),Z5668,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R (R (R Z7263 u10 10) u55 55) u74 74) u119 119),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨(R u72 Z386 72),Z3633,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1115,Z4924,Z1115,Z1115⟩,⟨Z1848,Z6819,Z1848,Z1848⟩,⟨(R u116 Z2674 116),Z7513,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z647,Z3826,Z647,Z647⟩,⟨(R u72 Z1247 72),(R Z5112 u124 124),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6983,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u116 Z2898 116),(R (R Z7785 u55 55) u119 119),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z764,Z4204,Z764,Z764⟩,⟨Z1511,Z5353,Z1511,Z1511⟩,⟨(R u37 Z2281 37),Z7142,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3465,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z977 91),Z4532,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u128 Z1650 128),(R Z5786 u124 124),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u128 Z2477 128),Z7314,(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨(R u72 Z402 72),Z3690,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨Z1137,Z5005,Z1137,Z1137⟩,⟨(R u37 Z1878 37),Z6857,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2700,Z7552,Z2700,Z2700⟩⟩,⟨⟨Z685,Z3864,Z685,Z685⟩,⟨(R u27 Z1372 27),(R Z5162 u124 124),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u121 Z2102 121),(R (R Z7025 u55 55) u119 119),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2940 121)⟩,⟨⟨Z787,Z4268,Z787,Z787⟩,⟨Z1530,Z5439,Z1530,Z1530⟩,⟨Z2325,(R (R Z7180 u10 10) u74 74),Z2325,Z2325⟩,Z3203⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3539,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u116 Z1019 116),Z4596,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1735 u38 38),Z6732,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2548,(R (R Z7386 u55 55) u119 119),Z2548,Z2548⟩⟩,⟨⟨(R u27 Z528 27),Z3742,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1182,Z5069,Z1182,Z1182⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6906 u10 10) u74 74),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2764,(R (R Z7658 u55 55) u119 119),Z2764,Z2764⟩⟩,⟨⟨(R Z720 u74 74),Z4052,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u27 Z1401 27),(R Z5190 u124 124),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2168 u74 74),Z7054,(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u72 Z817 72),Z4328,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1546,Z5495,Z1546,Z1546⟩,⟨Z2374,(R (R Z7205 u10 10) u74 74),Z2374,Z2374⟩,(R u128 Z3299 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 Z3310 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u72 Z823 72),Z4348,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1552,Z5505,Z1552,Z1552⟩,⟨Z2380,(R (R Z7212 u10 10) u74 74),Z2380,Z2380⟩⟩,⟨⟨(R u72 Z186 72),Z3550,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1029,Z4620,Z1029,Z1029⟩,⟨Z1761,Z6740,Z1761,Z1761⟩,⟨Z2561,Z7424,Z2561,Z2561⟩⟩,⟨⟨(R u91 Z548 91),Z3750,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1202,Z5074,Z1202,Z1202⟩,⟨(R u101 Z1936 101),(R (R Z6912 u10 10) u74 74),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2776 u38 38),Z7673,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z726,Z4080,Z726,Z726⟩,⟨(R u91 Z1422 91),Z5204,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2195 u44 44) u59 59),Z7072,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,(R (R (R (R Z3073 u44 44) u52 52) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3353,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z905,(R Z4412 u124 124),Z905,Z905⟩,⟨(R u91 Z1590 91),(R Z5584 u124 124),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2429,(R (R (R (R Z7246 u10 10) u55 55) u74 74) u119 119),Z2429,Z2429⟩⟩,⟨⟨(R Z324 u8 8),Z3602,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4688,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1817,(R (R (R (R Z6762 u10 10) u55 55) u74 74) u119 119),Z1817,Z1817⟩,⟨Z2585,Z7465,Z2585,Z2585⟩⟩,⟨⟨(R u108 Z600 108),Z3787,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1232,(R Z5099 u124 124),Z1232,Z1232⟩,⟨(R u101 Z1995 101),Z6948,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2803,Z7754,Z2803,Z2803⟩⟩,⟨⟨Z749,Z4156,Z749,Z749⟩,⟨(R Z1496 u89 89),Z5292,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R u108 Z2262 108),Z7118,(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3410,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z934,Z4484,Z934,Z934⟩,⟨Z1634,Z5712,Z1634,Z1634⟩,⟨Z2463,(R (R Z7280 u10 10) u74 74),Z2463,Z2463⟩⟩,⟨⟨(R u72 Z391 72),Z3642,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u85 Z1126 85),(R Z4934 u124 124),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u108 Z1853 108),Z6826,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u116 Z2683 116),Z7523,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R Z666 u69 69),Z3833,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R (R Z1331 u10 10) u25 25),Z5132,(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨(R u72 Z2055 72),Z6998,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u116 Z2904 116),Z7805,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z772,Z4224,Z772,Z772⟩,⟨Z1516,Z5375,Z1516,Z1516⟩,⟨(R u37 Z2291 37),Z7158,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3192⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3475,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z989,Z4548,Z989,Z989⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5839,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u57 Z2490 57),(R (R Z7351 u55 55) u119 119),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u1 Z417 1),Z3707,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1147,Z5038,Z1147,Z1147⟩,⟨(R (R u37 Z1888 37) u38 38),Z6875,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u101 Z2734 101),Z7640,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z700,Z3875,Z700,Z700⟩,⟨(R u91 Z1387 91),Z5172,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2122,(R (R Z7038 u10 10) u74 74),Z2122,Z2122⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z798 u8 8),Z4288,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1535,Z5453,Z1535,Z1535⟩,⟨Z2341,(R (R Z7188 u10 10) u74 74),Z2341,Z2341⟩,(R (R (R Z3233 u55 55) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u128 (R Z3315 u124 124) 128),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z4360 u124 124),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u27 Z1559 27),Z5526,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2389,(R (R Z7229 u10 10) u74 74),Z2389,Z2389⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3568,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u116 Z1034 116),(R Z4640 u124 124),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1771,(R (R Z6746 u55 55) u119 119),Z1771,Z1771⟩,⟨(R u116 Z2570 116),(R (R Z7432 u55 55) u119 119),(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R u91 Z557 91),Z3758,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1208,Z5081,Z1208,Z1208⟩,⟨(R u101 Z1940 101),Z6921,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2781,(R (R Z7680 u55 55) u119 119),Z2781,Z2781⟩⟩,⟨⟨Z732,Z4108,Z732,Z732⟩,⟨(R u91 Z1428 91),(R Z5219 u124 124),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2201 108),Z7084,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3375,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z914,Z4432,Z914,Z914⟩,⟨(R u91 Z1597 91),Z5602,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2433,(R (R Z7252 u10 10) u74 74),Z2433,Z2433⟩⟩,⟨⟨(R Z352 u69 69),Z3615,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1108,(R Z4712 u124 124),Z1108,Z1108⟩,⟨Z1825,Z6790,Z1825,Z1825⟩,⟨Z2594,(R (R Z7486 u55 55) u119 119),Z2594,Z2594⟩⟩,⟨⟨(R Z612 u74 74),Z3803,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u72 Z1237 72),Z5104,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2011,Z6956,Z2011,Z2011⟩,⟨Z2875,(R (R Z7761 u55 55) u119 119),Z2875,Z2875⟩⟩,⟨⟨Z754,Z4176,Z754,Z754⟩,⟨Z1503,(R Z5310 u124 124),Z1503,Z1503⟩,⟨(R u108 Z2271 108),Z7129,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3437,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u27 Z945 27),(R Z4504 u124 124),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u128 Z1642 128),(R Z5735 u124 124),(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R u108 Z2468 108),(R (R (R (R Z7290 u10 10) u55 55) u74 74) u119 119),(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨(R u72 Z395 72),Z3654,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u85 Z1130 85),Z4962,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1857,Z6839,Z1857,Z1857⟩,⟨(R u116 Z2692 116),Z7531,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨Z671,Z3854,Z671,Z671⟩,⟨(R Z1355 u89 89),Z5137,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2064,Z7006,Z2064,Z2064⟩,⟨(R u57 Z2924 57),Z7834,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z776,Z4240,Z776,Z776⟩,⟨Z1521,Z5388,Z1521,Z1521⟩,⟨(R u101 Z2310 101),(R (R Z7165 u55 55) u119 119),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u128 Z3196 128)⟩⟩,⟨⟨⟨Z141,Z3508,Z141,Z141⟩,⟨Z1001,Z4564,Z1001,Z1001⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5850 u124 124),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u121 Z2516 121),Z7364,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u65 Z447 65),Z3715,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1170 u21 21) u55 55),Z5058,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u101 Z1892 101),Z6896,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2753,Z7647,Z2753,Z2753⟩⟩,⟨⟨Z707,Z3881,Z707,Z707⟩,⟨Z1394,Z5177,Z1394,Z1394⟩,⟨(R (R Z2141 u10 10) u44 44),(R (R Z7043 u10 10) u74 74),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z803 u8 8),(R Z4304 u124 124),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1539,Z5471,Z1539,Z1539⟩,⟨(R Z2350 u38 38),(R (R Z7193 u10 10) u74 74),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3321,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z883,Z4376,Z883,Z883⟩,⟨(R u27 Z1566 27),Z5544,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2404,(R (R Z7235 u10 10) u74 74),Z2404,Z2404⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3574,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1073 85),Z4656,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1788,(R (R Z6752 u10 10) u74 74),Z1788,Z1788⟩,⟨Z2577,Z7447,Z2577,Z2577⟩⟩,⟨⟨Z570,Z3764,Z570,Z570⟩,⟨Z1216,Z5086,Z1216,Z1216⟩,⟨(R u37 Z1960 37),Z6932,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2792,Z7699,Z2792,Z2792⟩⟩,⟨⟨Z737,Z4124,Z737,Z737⟩,⟨(R Z1470 u25 25),(R Z5255 u124 124),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R Z2222 u123 123),Z7089,(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3382,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z924,Z4452,Z924,Z924⟩,⟨Z1617,Z5653,Z1617,Z1617⟩,⟨Z2439,(R (R Z7259 u10 10) u74 74),Z2439,Z2439⟩⟩,⟨⟨(R u72 Z383 72),Z3619,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1112,(R Z4728 u124 124),Z1112,Z1112⟩,⟨(R (R Z1844 u44 44) u52 52),Z6801,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u116 Z2624 116),Z7504,(R u116 Z2624 116),(R u116 Z2624 116)⟩⟩,⟨⟨Z640,Z3814,Z640,Z640⟩,⟨(R u72 Z1243 72),Z5108,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6974,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R (R Z2885 u52 52) u64 64),(R (R Z7774 u55 55) u119 119),(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨Z759,Z4192,Z759,Z759⟩,⟨Z1508,Z5330,Z1508,Z1508⟩,⟨(R (R u108 Z2275 108) u124 124),Z7137,(R (R u108 Z2275 108) u124 124),(R (R u108 Z2275 108) u124 124)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3446,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u91 Z970 91),Z4520,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1646,(R Z5771 u124 124),Z1646,Z1646⟩,⟨(R u128 (R u108 Z2473 108) 128),(R (R Z7305 u55 55) u119 119),(R u128 (R u108 Z2473 108) 128),(R u128 (R u108 Z2473 108) 128)⟩⟩,⟨⟨(R u72 Z399 72),Z3663,(R u72 Z399 72),(R u72 Z399 72)⟩,⟨Z1134,Z4984,Z1134,Z1134⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6850,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R (R u116 Z2697 116) u124 124),Z7541,(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩⟩,⟨⟨Z679,Z3861,Z679,Z679⟩,⟨(R u27 Z1363 27),(R Z5154 u124 124),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u121 Z2093 121),(R (R Z7014 u55 55) u119 119),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2932 121)⟩,⟨⟨Z781,Z4256,Z781,Z781⟩,⟨Z1527,(R Z5415 u124 124),Z1527,Z1527⟩,⟨(R u101 Z2317 101),(R (R Z7176 u10 10) u74 74),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3514,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1013 u52 52),(R Z4580 u124 124),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1712,Z6725,Z1712,Z1712⟩,⟨Z2537,Z7371,Z2537,Z2537⟩⟩,⟨⟨(R u27 Z518 27),Z3721,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u85 Z1176 85),Z5065,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1898 101),(R (R Z6902 u10 10) u74 74),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2758,Z7654,Z2758,Z2758⟩⟩,⟨⟨Z717,Z3885,Z717,Z717⟩,⟨(R u27 Z1398 27),(R Z5187 u124 124),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2155 108),(R (R Z7048 u10 10) u74 74),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u72 Z812 72),Z4320,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1543,Z5490,Z1543,Z1543⟩,⟨(R Z2355 u38 38),(R (R (R (R Z7200 u10 10) u55 55) u74 74) u119 119),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3339,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z894,Z4396,Z894,Z894⟩,⟨(R u91 Z1580 91),Z5557,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2418,(R (R Z7240 u10 10) u74 74),Z2418,Z2418⟩⟩,⟨⟨Z300,Z3589,Z300,Z300⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4668,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1812,(R (R Z6756 u10 10) u74 74),Z1812,Z1812⟩,⟨(R u116 Z2581 116),Z7453,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z3780,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R Z1225 u8 8),Z5093,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u37 Z1973 37),Z6940,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2799,(R (R Z7739 u55 55) u119 119),Z2799,Z2799⟩⟩,⟨⟨Z744,Z4140,Z744,Z744⟩,⟨(R u85 Z1481 85),(R Z5265 u124 124),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u108 Z2254 108),Z7112,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3388,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z930,Z4468,Z930,Z930⟩,⟨(R Z1629 u64 64),(R Z5690 u124 124),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R (R Z2458 u44 44) u64 64),(R (R Z7266 u10 10) u74 74),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩⟩,⟨⟨(R u72 Z387 72),Z3635,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨(R u85 Z1122 85),Z4926,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u108 Z1849 108),Z6820,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u116 Z2676 116),Z7516,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨Z650,Z3828,Z650,Z650⟩,⟨Z1249,Z5113,Z1249,Z1249⟩,⟨(R u72 Z2047 72),Z6986,(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨(R u128 Z2899 128),Z7788,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z765,Z4208,Z765,Z765⟩,⟨Z1512,Z5357,Z1512,Z1512⟩,⟨(R u37 Z2284 37),(R (R Z7143 u55 55) u119 119),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R Z3184 u64 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3467,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z979 91),Z4536,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u128 Z1651 128),Z5796,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R u128 (R u108 Z2478 108) 128),(R (R Z7318 u55 55) u119 119),(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩⟩,⟨⟨(R u72 Z403 72),Z3691,(R u72 Z403 72),(R u72 Z403 72)⟩,⟨Z1138,(R Z5009 u124 124),Z1138,Z1138⟩,⟨(R u37 Z1879 37),Z6858,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 Z2706 37),Z7554,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z686,Z3866,Z686,Z686⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5163,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u121 Z2106 121),Z7028,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2942 121)⟩,⟨⟨Z789,Z4272,Z789,Z789⟩,⟨Z1531,Z5445,Z1531,Z1531⟩,⟨Z2329,(R (R Z7182 u10 10) u74 74),Z2329,Z2329⟩,Z3204⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3543,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u116 Z1022 116),Z4600,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1737 u38 38),Z6734,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2551,Z7389,Z2551,Z2551⟩⟩,⟨⟨(R u27 Z531 27),Z3743,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u85 Z1186 85),(R Z5070 u124 124),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1932 101),(R (R Z6907 u10 10) u74 74),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2766,Z7661,Z2766,Z2766⟩⟩,⟨⟨(R Z722 u74 74),Z4056,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u27 Z1402 27),(R Z5191 u124 124),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2170,Z7056,Z2170,Z2170⟩,(R u121 Z2980 121)⟩,⟨⟨(R u72 Z818 72),Z4332,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1547,(R Z5496 u124 124),Z1547,Z1547⟩,⟨Z2376,(R (R Z7206 u10 10) u74 74),Z2376,Z2376⟩,(R u128 Z3300 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u128 (R Z3311 u124 124) 128),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z826,Z4355,Z826,Z826⟩,⟨Z1553,(R Z5506 u124 124),Z1553,Z1553⟩,⟨Z2381,(R (R (R (R Z7213 u10 10) u55 55) u74 74) u119 119),Z2381,Z2381⟩⟩,⟨⟨Z191,Z3563,Z191,Z191⟩,⟨(R u116 Z1030 116),Z4624,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1762,Z6742,Z1762,Z1762⟩,⟨(R Z2563 u52 52),Z7425,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨(R u91 Z550 91),Z3752,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1203,Z5077,Z1203,Z1203⟩,⟨(R u101 Z1937 101),(R (R Z6914 u10 10) u74 74),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2777 u38 38),Z7675,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z728,Z4084,Z728,Z728⟩,⟨(R u91 Z1423 91),(R Z5205 u124 124),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2197 108),Z7077,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R (R (R Z3076 u44 44) u52 52) u59 59)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3359,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z906,Z4416,Z906,Z906⟩,⟨(R u91 Z1591 91),Z5594,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2430,(R (R Z7248 u10 10) u74 74),Z2430,Z2430⟩⟩,⟨⟨(R u72 Z332 72),Z3603,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1095,Z4692,Z1095,Z1095⟩,⟨Z1818,Z6767,Z1818,Z1818⟩,⟨Z2586,Z7476,Z2586,Z2586⟩⟩,⟨⟨(R u108 Z609 108),Z3789,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u72 Z1233 72),Z5100,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u101 Z1997 101),Z6949,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2804,Z7756,Z2804,Z2804⟩⟩,⟨⟨Z751,Z4164,Z751,Z751⟩,⟨Z1500,Z5294,Z1500,Z1500⟩,⟨(R u108 Z2264 108),Z7119,(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u121 Z3144 121)⟩⟩,⟨⟨⟨Z88,Z3432,Z88,Z88⟩,⟨Z935,Z4488,Z935,Z935⟩,⟨Z1635,Z5713,Z1635,Z1635⟩,⟨(R u128 Z2464 128),(R (R (R (R Z7281 u10 10) u55 55) u74 74) u119 119),(R u128 Z2464 128),(R u128 Z2464 128)⟩⟩,⟨⟨(R u72 Z392 72),Z3644,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u85 Z1127 85),Z4935,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u116 Z1854 116),(R (R Z6827 u55 55) u119 119),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2685 116),Z7525,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R Z668 u69 69),Z3835,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1344,Z5134,Z1344,Z1344⟩,⟨(R u72 Z2056 72),(R (R Z6999 u55 55) u119 119),(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨(R u57 Z2915 57),(R (R Z7806 u55 55) u119 119),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z773,Z4228,Z773,Z773⟩,⟨Z1517,Z5378,Z1517,Z1517⟩,⟨(R u37 Z2296 37),Z7160,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3193⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3489,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z992,Z4552,Z992,Z992⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5841,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u57 Z2493 57),Z7353,(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R u1 Z424 1),Z3708,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1148,(R Z5039 u124 124),Z1148,Z1148⟩,⟨(R u101 Z1889 101),(R (R Z6876 u55 55) u119 119),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z7641 u55 55) u119 119),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z701,Z3876,Z701,Z701⟩,⟨(R u91 Z1388 91),Z5174,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2134,(R (R Z7039 u10 10) u74 74),Z2134,Z2134⟩,(R u57 Z2949 57)⟩,⟨⟨(R Z799 u8 8),Z4292,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1536,Z5454,Z1536,Z1536⟩,⟨Z2342,(R (R Z7190 u10 10) u74 74),Z2342,Z2342⟩,(R (R (R Z3236 u55 55) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u128 (R Z3316 u124 124) 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z866 65),Z4364,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1560 27),Z5532,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2392,(R (R Z7230 u10 10) u74 74),Z2392,Z2392⟩⟩,⟨⟨Z247,Z3569,Z247,Z247⟩,⟨(R u116 Z1035 116),Z4644,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1773,(R (R Z6748 u10 10) u74 74),Z1773,Z1773⟩,⟨(R u116 Z2571 116),Z7435,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R u91 Z558 91),Z3760,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1210,Z5082,Z1210,Z1210⟩,⟨(R u101 Z1941 101),Z6924,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2784,(R (R Z7685 u55 55) u119 119),Z2784,Z2784⟩⟩,⟨⟨Z733,(R Z4112 u124 124),Z733,Z733⟩,⟨(R Z1446 u124 124),Z5240,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R u108 Z2203 108),Z7085,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3376,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z918,Z4436,Z918,Z918⟩,⟨(R u91 Z1598 91),Z5613,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2434,(R (R Z7254 u10 10) u74 74),Z2434,Z2434⟩⟩,⟨⟨(R u72 Z380 72),Z3616,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1109,Z4716,Z1109,Z1109⟩,⟨Z1831,(R (R Z6791 u55 55) u119 119),Z1831,Z1831⟩,⟨(R (R (R Z2616 u52 52) u55 55) u59 59),Z7501,(R (R (R Z2616 u52 52) u55 55) u59 59),(R (R (R Z2616 u52 52) u55 55) u59 59)⟩⟩,⟨⟨Z618,Z3810,Z618,Z618⟩,⟨Z1238,Z5105,Z1238,Z1238⟩,⟨Z2016,(R (R Z6957 u55 55) u119 119),Z2016,Z2016⟩,⟨(R (R (R Z2880 u52 52) u55 55) u64 64),(R (R Z7766 u55 55) u119 119),(R (R (R Z2880 u52 52) u55 55) u64 64),(R (R (R Z2880 u52 52) u55 55) u64 64)⟩⟩,⟨⟨Z755,(R Z4180 u124 124),Z755,Z755⟩,⟨Z1504,Z5317,Z1504,Z1504⟩,⟨(R (R u108 Z2272 108) u124 124),Z7132,(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,Z3166⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3439,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 Z954 27),Z4508,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1643,Z5737,Z1643,Z1643⟩,⟨(R u128 Z2469 128),Z7296,(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨(R u72 Z396 72),Z3656,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨(R u85 Z1131 85),(R Z4963 u124 124),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6842,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R (R u116 Z2694 116) u124 124),Z7533,(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩⟩,⟨⟨Z673,Z3858,Z673,Z673⟩,⟨(R (R Z1356 u74 74) u89 89),Z5138,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u57 Z2067 57),(R (R Z7007 u55 55) u119 119),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2926 57),(R (R Z7835 u55 55) u119 119),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z777,(R Z4244 u124 124),Z777,Z777⟩,⟨Z1524,(R Z5400 u124 124),Z1524,Z1524⟩,⟨(R u101 Z2311 101),(R (R Z7170 u55 55) u119 119),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u128 Z3197 128)⟩⟩,⟨⟨⟨Z149,Z3509,Z149,Z149⟩,⟨Z1003,Z4568,Z1003,Z1003⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5860 u124 124),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u121 Z2523 121),Z7365,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u65 Z450 65),Z3716,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1172 u21 21) u55 55),Z5059,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u101 Z1894 101),Z6898,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2754,Z7649,Z2754,Z2754⟩⟩,⟨⟨Z711,Z3882,Z711,Z711⟩,⟨(R u27 Z1395 27),(R Z5180 u124 124),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2144 108),(R (R Z7044 u10 10) u74 74),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u72 Z805 72),Z4308,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1540,Z5474,Z1540,Z1540⟩,⟨(R Z2351 u38 38),(R (R Z7194 u10 10) u74 74),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3322,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z884,Z4380,Z884,Z884⟩,⟨(R u27 Z1570 27),Z5547,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2406,(R (R (R (R Z7236 u10 10) u55 55) u74 74) u119 119),Z2406,Z2406⟩⟩,⟨⟨(R Z272 u38 38),Z3575,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 Z1077 85),Z4659,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1789,(R (R Z6753 u10 10) u74 74),Z1789,Z1789⟩,⟨(R u116 Z2578 116),Z7448,(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨Z582,Z3775,Z582,Z582⟩,⟨Z1219,Z5087,Z1219,Z1219⟩,⟨(R u37 Z1962 37),Z6934,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2794,(R (R Z7703 u55 55) u119 119),Z2794,Z2794⟩⟩,⟨⟨Z738,Z4128,Z738,Z738⟩,⟨(R (R Z1473 u21 21) u25 25),Z5258,(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,⟨(R u108 Z2250 108),Z7090,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3384,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z926,Z4456,Z926,Z926⟩,⟨Z1620,Z5656,Z1620,Z1620⟩,⟨Z2444,(R (R Z7260 u10 10) u74 74),Z2444,Z2444⟩⟩,⟨⟨(R u72 Z384 72),Z3620,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1113,Z4732,Z1113,Z1113⟩,⟨(R u108 Z1846 108),Z6803,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u116 Z2630 116),Z7509,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z642,Z3816,Z642,Z642⟩,⟨(R u72 Z1244 72),Z5109,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R (R Z2034 u8 8) u38 38),Z6979,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u128 (R u116 Z2896 116) 128),Z7782,(R u128 (R u116 Z2896 116) 128),(R u128 (R u116 Z2896 116) 128)⟩⟩,⟨⟨Z760,Z4196,Z760,Z760⟩,⟨Z1509,Z5341,Z1509,Z1509⟩,⟨Z2276,Z7139,Z2276,Z2276⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3460,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u91 Z971 91),Z4524,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u128 Z1647 128),(R Z5783 u124 124),(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u108 Z2474 108),Z7310,(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨(R u72 Z400 72),Z3670,(R u72 Z400 72),(R u72 Z400 72)⟩,⟨Z1135,Z4995,Z1135,Z1135⟩,⟨(R u108 Z1862 108),Z6853,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R u116 Z2698 116) u124 124),Z7543,(R (R u116 Z2698 116) u124 124),(R (R u116 Z2698 116) u124 124)⟩⟩,⟨⟨Z680,Z3862,Z680,Z680⟩,⟨(R u27 Z1365 27),Z5158,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u121 Z2096 121),Z7022,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2933 121)⟩,⟨⟨Z783,Z4260,Z783,Z783⟩,⟨Z1528,Z5417,Z1528,Z1528⟩,⟨(R u101 Z2320 101),(R (R Z7177 u10 10) u74 74),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3201⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3515,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1014 u52 52),Z4584,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1726,(R (R Z6729 u55 55) u119 119),Z1726,Z1726⟩,⟨Z2541,(R (R Z7375 u55 55) u119 119),Z2541,Z2541⟩⟩,⟨⟨(R u27 Z522 27),Z3722,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u85 Z1177 85),Z5066,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1899 101),(R (R Z6903 u10 10) u74 74),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2760,Z7655,Z2760,Z2760⟩⟩,⟨⟨(R Z718 u74 74),Z3886,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u27 Z1399 27),Z5188,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2157 108),(R (R Z7050 u10 10) u74 74),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u72 Z814 72),Z4324,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1544,(R Z5491 u124 124),Z1544,Z1544⟩,⟨Z2368,(R (R Z7203 u10 10) u74 74),Z2368,Z2368⟩,(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3341,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z896,Z4400,Z896,Z896⟩,⟨(R u91 Z1584 91),(R Z5569 u124 124),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2420,(R (R Z7242 u10 10) u74 74),Z2420,Z2420⟩⟩,⟨⟨(R Z321 u8 8),Z3591,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4672,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1813,(R (R Z6758 u10 10) u74 74),Z1813,Z1813⟩,⟨(R u116 Z2582 116),Z7455,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R Z590 u44 44),Z3783,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1226 u8 8),Z5095,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u101 Z1985 101),Z6941,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2800,Z7742,Z2800,Z2800⟩⟩,⟨⟨Z746,Z4144,Z746,Z746⟩,⟨(R u85 Z1482 85),Z5270,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u108 Z2256 108),Z7113,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3390,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z931,Z4472,Z931,Z931⟩,⟨(R Z1630 u64 64),(R Z5695 u124 124),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R (R Z2460 u44 44) u64 64),(R (R Z7267 u10 10) u74 74),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩⟩,⟨⟨(R u72 Z388 72),Z3637,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R u85 Z1123 85),Z4927,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u116 Z1850 116),Z6821,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2677 116),Z7519,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z656,Z3829,Z656,Z656⟩,⟨Z1307,Z5114,Z1307,Z1307⟩,⟨(R u72 Z2050 72),Z6989,(R u72 Z2050 72),(R u72 Z2050 72)⟩,⟨(R u128 Z2900 128),(R (R Z7789 u55 55) u119 119),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z768,Z4212,Z768,Z768⟩,⟨Z1513,Z5361,Z1513,Z1513⟩,⟨(R u37 Z2285 37),Z7146,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u128 Z3186 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3469,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z980 91),Z4539,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u128 Z1652 128),(R Z5804 u124 124),(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨(R u108 Z2479 108),Z7338,(R u108 Z2479 108),(R u108 Z2479 108)⟩⟩,⟨⟨(R u72 Z404 72),Z3692,(R u72 Z404 72),(R u72 Z404 72)⟩,⟨Z1139,Z5014,Z1139,Z1139⟩,⟨(R u37 Z1880 37),Z6860,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 Z2708 37),(R (R Z7555 u55 55) u119 119),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z687,Z3868,Z687,Z687⟩,⟨(R u91 Z1379 91),Z5164,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u121 Z2109 121),(R (R Z7029 u55 55) u119 119),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨Z790,Z4276,Z790,Z790⟩,⟨Z1532,Z5448,Z1532,Z1532⟩,⟨Z2330,(R (R Z7183 u10 10) u74 74),Z2330,Z2330⟩,Z3209⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3545,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u116 Z1025 116),Z4608,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1756,Z6736,Z1756,Z1756⟩,⟨Z2558,(R (R Z7390 u55 55) u119 119),Z2558,Z2558⟩⟩,⟨⟨(R u91 Z541 91),Z3746,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u85 Z1188 85),Z5071,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1933 101),(R (R Z6908 u10 10) u74 74),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2768,Z7662,Z2768,Z2768⟩⟩,⟨⟨(R Z723 u74 74),Z4064,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u27 Z1403 27),Z5192,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2181,Z7057,Z2181,Z2181⟩,(R u121 Z2981 121)⟩,⟨⟨(R u72 Z820 72),Z4336,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1548,Z5497,Z1548,Z1548⟩,⟨Z2377,(R (R Z7207 u10 10) u74 74),Z2377,Z2377⟩,(R u128 Z3304 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34773 ok34773)
