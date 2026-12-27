import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s29699 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116557561364504) (lf 753744) (lf 57349)) (node (lf 59926403964941) (lf 837764092583575580) (lf 59926403964941) (lf 59926403964941)) (node (lf 7449862223) (lf 130853897093200) (lf 7449862223) (lf 7449862223)) (node (lf 2089207) (lf 78071634460686) (lf 2089207) (lf 2089207))) (node (node (lf 1122313) (lf 783718703467708456) (lf 1122313) (lf 1122313)) (node (lf 93091568007182266614972436) (lf 9298239969427482083368) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6376087579) (lf 74772965048328) (lf 6376087579) (lf 6376087579)) (node (lf 3187075) (lf 891794098670321684) (lf 3187075) (lf 3187075))) (node (node (lf 1677910035) (lf 900827139937992756) (lf 1677910035) (lf 1677910035)) (node (lf 35738222026781) (lf 1135032458745249856) (lf 35738222026781) (lf 35738222026781)) (node (lf 9076870067985174806694) (lf 666609719254876172) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391797) (lf 7231970443788607258660) (lf 3391797) (lf 3391797))) (node (node (lf 95119098552483) (lf 1144030866671910996) (lf 95119098552483) (lf 95119098552483)) (node (lf 7822338331541218279556) (lf 81369229582356) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9372026984762097385646) (lf 76974404648972) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3342687) (lf 15838576682) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1138823) (lf 92368305192988) (lf 15838576732) (lf 1138823)) (node (lf 129754989961356) (lf 837768490630152220) (lf 129754989961356) (lf 129754989961356)) (node (lf 14295916691) (lf 630578717441228808) (lf 14295916691) (lf 14295916691)) (node (lf 8523833403) (lf 9530507278) (lf 8523833403) (lf 8523833403))) (node (node (lf 1155211) (lf 1116985075893731368) (lf 1155211) (lf 1155211)) (node (lf 1564857) (lf 1144008871808335916) (lf 1564857) (lf 1564857)) (node (lf 69825364451359) (lf 8781532959386884407304) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244301) (lf 1062930884510711828) (lf 3244301) (lf 3244301))) (node (node (lf 50031738724379) (lf 1080966174479351866) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723570810909) (lf 9298276037806919712880) (lf 68723570810909) (lf 68723570810909)) (node (lf 16846282987) (lf 90169349013516) (lf 16846282987) (lf 16846282987)) (node (lf 3309885) (lf 8781541981979301953572) (lf 3309885) (lf 3309885))) (node (node (lf 8412526040113757855906) (lf 1117019160754192486) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1646665) (lf 84670985691162) (lf 1646665) (lf 1646665)) (node (lf 958563) (lf 6051225688587089690638) (lf 958563) (lf 958563)) (node (lf 3195245) (lf 12617220156) (lf 3195245) (lf 3195245)))) (node (node (node (lf 1409392645) (lf 131950724382748) (lf 1409392645) (lf 1409392645)) (node (lf 130853629116558) (lf 136347495432220) (lf 130853629116558) (lf 130853629116558)) (node (lf 14295916693) (lf 8707502788712033533960) (lf 14295916693) (lf 14295916693)) (node (lf 68727329366109) (lf 738671708923527188) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1171593) (lf 954870334929666092) (lf 1171593) (lf 1171593)) (node (lf 3825639449) (lf 9372026949020989390894) (lf 3825639449) (lf 3825639449)) (node (lf 1876069) (lf 74775381377032) (lf 1876069) (lf 1876069)) (node (lf 3375385) (lf 103364428267546) (lf 3375385) (lf 3375385))) (node (node (lf 51129237020685) (lf 126456924258368) (lf 51129237020685) (lf 51129237020685)) (node (lf 4362592315) (lf 74774777298952) (lf 4362592315) (lf 4362592315)) (node (lf 139104396091565) (lf 846753701934104588) (lf 139104396091565) (lf 139104396091565)) (node (lf 3457353) (lf 129753378816036) (lf 3457353) (lf 3457353))) (node (node (lf 1384489) (lf 98959536390168) (lf 1384489) (lf 1384489)) (node (lf 647179) (lf 7986610218) (lf 647179) (lf 647179)) (node (lf 2056403) (lf 738668410522861582) (lf 2056403) (lf 2056403)) (node (lf 3375481) (lf 1062957271447371844) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1105927) (lf 109964249595934) (lf 1105927) (lf 1105927)) (node (lf 1369155863667130408) (lf 1144008871808172062) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 14430150857) (lf 693629115579973640) (lf 14430150857) (lf 14430150857)) (node (lf 140204511772910) (lf 7231970434992514236436) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 46731190509587) (lf 900815592314437678) (lf 46731190509587) (lf 46731190509587)) (node (lf 67623924883483) (lf 1135009369000771642) (lf 67623924883483) (lf 67623924883483)) (node (lf 1099008066820260036) (lf 639588119208902668) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3178789) (lf 84668704325658) (lf 3178789) (lf 3178789))) (node (node (lf 11208532131) (lf 1080973874818842696) (lf 11208532131) (lf 11208532131)) (node (lf 11806492703664705601592) (lf 891811141905858572) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 61030076833839) (lf 8781541968785162420236) (lf 61030076833839) (lf 61030076833839)) (node (lf 3539285) (lf 13288128554) (lf 3539285) (lf 3539285))) (node (node (lf 32438747504683) (lf 1144046255204073496) (lf 32438747504683) (lf 32438747504683)) (node (lf 1925339) (lf 135802974240838) (lf 1925339) (lf 1925339)) (node (lf 16980582645) (lf 7305793436785970806798) (lf 16980582645) (lf 16980582645)) (node (lf 3309953) (lf 13288210502) (lf 3309953) (lf 3309953))))) (node (node (node (node (lf 90119) (lf 126453166161944) (lf 770128) (lf 90119)) (node (lf 4094009357) (lf 1026915279751708700) (lf 4094009357) (lf 4094009357)) (node (lf 13893165199) (lf 753715) (lf 13893165199) (lf 13893165199)) (node (lf 13872528070710259515448) (lf 78073916162062) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 9740205152082650513412) (lf 837761898996252712) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 134702591025301) (lf 8855247897879028072492) (lf 134702591025301) (lf 134702591025301)) (node (lf 16846119067) (lf 1071931485487185928) (lf 16846119067) (lf 16846119067)) (node (lf 3318163) (lf 1062930883168305172) (lf 3318163) (lf 3318163))) (node (node (lf 5838725143) (lf 1080962875944468532) (lf 5838725143) (lf 5838725143)) (node (lf 68723570860085) (lf 1144046255204073536) (lf 68723570860085) (lf 68723570860085)) (node (lf 8255283307) (lf 693631314603229196) (lf 8255283307) (lf 8255283307)) (node (lf 3359031) (lf 7305793448880598712356) (lf 3359031) (lf 3359031))) (node (node (lf 125905692565667) (lf 1117010368419266646) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630279) (lf 9932529684) (lf 1630279) (lf 1630279)) (node (lf 7584211053) (lf 8781713105571002810380) (lf 7584211053) (lf 7584211053)) (node (lf 3457381) (lf 129750962896938) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1204363) (lf 95666840125468) (lf 15972810846) (lf 1204363)) (node (lf 3154468879) (lf 1026919677798285340) (lf 3154468879) (lf 3154468879)) (node (lf 8043744303020015894674) (lf 630578720796672008) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980599003) (lf 693635711844433940) (lf 16980599003) (lf 16980599003))) (node (node (lf 24740957888517) (lf 1144006673658003496) (lf 24740957888517) (lf 24740957888517)) (node (lf 1564851) (lf 9150539918246993887276) (lf 1564851) (lf 1564851)) (node (lf 12913148743045081579550) (lf 8707754990291166740488) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3162383) (lf 738675006653104154) (lf 3162383) (lf 3162383))) (node (node (lf 120409073868947) (lf 1135009370007896122) (lf 120409073868947) (lf 120409073868947)) (node (lf 95509714830349899516968988) (lf 16576307242) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 68726792478821) (lf 846753699786473484) (lf 68726792478821) (lf 68726792478821)) (node (lf 3440961) (lf 11006509092) (lf 3440961) (lf 3440961))) (node (node (lf 8412526040113757855876) (lf 1117024662070427760) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 44535120437257) (lf 891811143516471332) (lf 44535120437257) (lf 44535120437257)) (node (lf 1007715) (lf 693632413309550606) (lf 1007715) (lf 1007715)) (node (lf 3342701) (lf 129754989428796) (lf 3342701) (lf 3342701)))) (node (node (node (lf 4630683653) (lf 138547794247708) (lf 4630683653) (lf 4630683653)) (node (lf 4362461229) (lf 1117002666804314140) (lf 4362461229) (lf 4362461229)) (node (lf 16443416725) (lf 666607514460258312) (lf 16443416725) (lf 16443416725)) (node (lf 139105067180221) (lf 8781388850795878055956) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1812111379) (lf 1080971124496269356) (lf 1812111379) (lf 1812111379)) (node (lf 8120705081) (lf 837768491032854580) (lf 8120705081) (lf 8120705081)) (node (lf 13134604257418382426180) (lf 130851011411976) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3490073) (lf 882790195534528538) (lf 3490073) (lf 3490073))) (node (node (lf 10478164998020038606860) (lf 136348770959424) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4228341807) (lf 16577003528) (lf 4228341807) (lf 4228341807)) (node (lf 130307497500845) (lf 882782498147827724) (lf 130307497500845) (lf 130307497500845)) (node (lf 3195211) (lf 103360267517994) (lf 3195211) (lf 3195211))) (node (node (lf 3825541157) (lf 138546786828312) (lf 3825541157) (lf 3825541157)) (node (lf 12175328519692063621130) (lf 417834) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 9224480056518695862450) (lf 882783596853936142) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 3473785) (lf 13154091076) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1543626759) (lf 125353654517790) (lf 1543626759) (lf 1543626759)) (node (lf 483379) (lf 1144046255204073502) (lf 483379) (lf 483379)) (node (lf 1745097) (lf 738665108498317320) (lf 1745097) (lf 1745097)) (node (lf 70927023841401) (lf 7305793440084505690132) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 46732801155093) (lf 1026927929101942830) (lf 46732801155093) (lf 46732801155093)) (node (lf 105016045559963) (lf 954873077803057216) (lf 105016045559963) (lf 105016045559963)) (node (lf 1099008066820014244) (lf 639588121490604044) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3326245) (lf 10335535130) (lf 3326245) (lf 3326245))) (node (node (lf 1351717) (lf 1144024265844047944) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 9395658764) (lf 1614019) (lf 1614019)) (node (lf 110621361578709332299202606) (lf 9395896332) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3473751) (lf 6308888618) (lf 3473751) (lf 3473751))) (node (node (lf 90068884532267570048622602) (lf 131948911771676) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15906480325) (lf 1112519963132674118) (lf 15906480325) (lf 15906480325)) (node (lf 16980549861) (lf 107761669537806) (lf 16980549861) (lf 16980549861)) (node (lf 9328377880) (lf 13288308806) (lf 9328377880) (lf 9328377880))))) (node (node (node (node (lf 286739) (lf 136348770959384) (lf 15838576720) (lf 286739)) (node (lf 59926403915789) (lf 1144008871808172060) (lf 59926403915789) (lf 59926403915789)) (node (lf 184723389923400) (lf 1466462) (lf 184723389923400) (lf 184723389923400)) (node (lf 16712114361) (lf 1071934784022478862) (lf 16712114361) (lf 16712114361))) (node (node (lf 13490004103) (lf 954855489308098600) (lf 13490004103) (lf 13490004103)) (node (lf 6936804533563976614036) (lf 837764092986343468) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 68725718605853) (lf 846751502910849032) (lf 68725718605853) (lf 68725718605853)) (node (lf 3547567) (lf 9932865556) (lf 3547567) (lf 3547567))) (node (node (lf 31337759285257) (lf 1135006071473012788) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738221977645) (lf 9150666034429723279432) (lf 35738221977645) (lf 35738221977645)) (node (lf 7449960491) (lf 8781343810401557757964) (lf 7449960491) (lf 7449960491)) (node (lf 3522871) (lf 107763145932836) (lf 3522871) (lf 3522871))) (node (node (lf 125905692598437) (lf 1080989267981631588) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217785703672605851654) (lf 738675004706947098) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8657969261) (lf 6936642382528994508814) (lf 8657969261) (lf 8657969261)) (node (lf 3408231) (lf 8707746011679214305340) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1597587) (lf 107214866432028) (lf 15838740588) (lf 1597587)) (node (lf 7449468943) (lf 102258876825628) (lf 7449468943) (lf 7449468943)) (node (lf 46734814781461) (lf 5460875831733246869512) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114816699) (lf 8707556838504631844884) (lf 17114816699) (lf 17114816699))) (node (node (lf 9887652997285959254020) (lf 878300894926897196) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1564823) (lf 9372026947921477763116) (lf 1564823) (lf 1564823)) (node (lf 6778806307) (lf 9127460872) (lf 6778806307) (lf 6778806307)) (node (lf 3293455) (lf 738675009874329626) (lf 3293455) (lf 3293455))) (node (node (lf 981886983751221386) (lf 109964249595968) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 139100905971885) (lf 666607519627640840) (lf 139100905971885) (lf 139100905971885)) (node (lf 13429788193594314407980) (lf 76971988303884) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3195205) (lf 90166262464548) (lf 3195205) (lf 3195205))) (node (node (lf 6912532515) (lf 1144046259834699888) (lf 6912532515) (lf 6912532515)) (node (lf 13490512069) (lf 1071946879254511652) (lf 13490512069) (lf 13490512069)) (node (lf 111830139851395718072385586) (lf 8781343811501069385742) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3309935) (lf 891820484533469252) (lf 3309935) (lf 3309935)))) (node (node (node (lf 11074084997) (lf 92368305192990) (lf 11074084997) (lf 11074084997)) (node (lf 7583834159) (lf 1080989262411497500) (lf 7583834159) (lf 7583834159)) (node (lf 52232641470535) (lf 666607517949919240) (lf 52232641470535) (lf 52232641470535)) (node (lf 139105000128700) (lf 891794094777778196) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 14161191059) (lf 1135001673426501676) (lf 14161191059) (lf 14161191059)) (node (lf 94300641436780481642561560) (lf 900818886352961588) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 13134604257418382180388) (lf 5682236762817187397644) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3277083) (lf 8781532969282489057306) (lf 3277083) (lf 3277083))) (node (node (lf 52231030431759) (lf 139647305891904) (lf 52231030431759) (lf 52231030431759)) (node (lf 12819325103) (lf 806222408020246540) (lf 12819325103) (lf 12819325103)) (node (lf 8855504637150434525356) (lf 8707745985290935238668) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3211601) (lf 107757508788266) (lf 3211601) (lf 3211601))) (node (node (lf 10920724715757726105608) (lf 98960341893144) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1925325) (lf 12617932860) (lf 1925325) (lf 1925325)) (node (lf 8121131093) (lf 78071634149390) (lf 8121131093) (lf 8121131093)) (node (lf 3219847) (lf 1062957271447486532) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134560903) (lf 131954482479134) (lf 10134560903) (lf 10134560903)) (node (lf 1532083) (lf 8855211866882985787432) (lf 1532083) (lf 1532083)) (node (lf 136353804878024) (lf 738665111987978248) (lf 136353804878024) (lf 136353804878024)) (node (lf 70927023808577) (lf 8707745989688981749780) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 83418980840616371454885892) (lf 1116999921649516590) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 855787295844221082) (lf 1144024264971190336) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 13208400238163494748198) (lf 6936642381429482881036) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3162411) (lf 882795691481841700) (lf 3162411) (lf 3162411))) (node (node (lf 55528357437477) (lf 1035944475614822484) (lf 55528357437477) (lf 55528357437477)) (node (lf 1613893) (lf 98415820800014) (lf 1613893) (lf 1613893)) (node (lf 140203907735759) (lf 76972122931212) (lf 140203907735759) (lf 140203907735759)) (node (lf 3195229) (lf 8590589994) (lf 3195229) (lf 3195229))) (node (node (lf 4094009387) (lf 92363272028188) (lf 4094009387) (lf 4094009387)) (node (lf 1695823) (lf 655411) (lf 1695823) (lf 1695823)) (node (lf 16443547829) (lf 891790796914212878) (lf 16443547829) (lf 16443547829)) (node (lf 107213926793240) (lf 13288325190) (lf 107213926793240) (lf 107213926793240))))) (node (node (node (node (lf 1138821) (lf 139647305891864) (lf 130850474541136) (lf 1138821)) (node (lf 130303739076749) (lf 954858784151683100) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 15838666860) (lf 5839167571) (lf 5839167571)) (node (lf 8389615723) (lf 1071934784022495246) (lf 8389615723) (lf 8389615723))) (node (node (lf 106507) (lf 1035920282600914984) (lf 106507) (lf 106507)) (node (lf 9002857884217955877012) (lf 954857684640202796) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1567320846287716380) (lf 882780299929878536) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3227913) (lf 1071938082557378580) (lf 3227913) (lf 3227913))) (node (node (lf 1261038683667218440) (lf 107214866481210) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 68723839311917) (lf 9372026969911710318676) (lf 68723839311917) (lf 68723839311917)) (node (lf 16040960235) (lf 7305649320498383061004) (lf 16040960235) (lf 16040960235)) (node (lf 3440955) (lf 891802892347424804) (lf 3440955) (lf 3440955))) (node (node (lf 125906229502117) (lf 1135032463510175844) (lf 125906229502117) (lf 125906229502117)) (node (lf 7896134315035445444742) (lf 84667764465690) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175186156) (lf 666610816484802574) (lf 16175186156) (lf 16175186156)) (node (lf 3539303) (lf 108864268189756) (lf 3539303) (lf 3539303)))) (node (node (node (lf 872488965) (lf 109964249595932) (lf 872488965) (lf 872488965)) (node (lf 131403384938639) (lf 109955995140124) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135043605) (lf 7231763262812585050120) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926889607277) (lf 6936714443421567451156) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 9961593105863866925062) (lf 94562496806956) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 9076653869361316282518) (lf 8855274920576303972398) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15504023779) (lf 74773099675656) (lf 15504023779) (lf 15504023779)) (node (lf 3490067) (lf 10335109146) (lf 3490067) (lf 3490067))) (node (node (lf 33537051025421) (lf 117660831105088) (lf 33537051025421) (lf 33537051025421)) (node (lf 138551150198956) (lf 135798813179912) (lf 138551150198956) (lf 138551150198956)) (node (lf 139104396091621) (lf 1071933684510441484) (lf 139104396091621) (lf 139104396091621)) (node (lf 3342661) (lf 90168544165924) (lf 3342661) (lf 3342661))) (node (node (lf 15503532199) (lf 1144050657881211000) (lf 15503532199) (lf 15503532199)) (node (lf 110514207752328) (lf 107756703342634) (lf 110514207752328) (lf 110514207752328)) (node (lf 2007251) (lf 7231862345302922264590) (lf 2007251) (lf 2007251)) (node (lf 3473779) (lf 891820486949388356) (lf 3473779) (lf 3473779)))) (node (node (node (lf 13221601413) (lf 102263909990430) (lf 13221601413) (lf 13221601413)) (node (lf 7583834153) (lf 1135043453861691420) (lf 7583834153) (lf 7583834153)) (node (lf 14430134471) (lf 666607520231620616) (lf 14430134471) (lf 14430134471)) (node (lf 70927023726687) (lf 9932455956) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1220629) (lf 878300895061114926) (lf 1220629) (lf 1220629)) (node (lf 136351858458792) (lf 9298059832039456702516) (lf 136351858458792) (lf 136351858458792)) (node (lf 134706081079493) (lf 7231763265011608305676) (lf 134706081079493) (lf 134706081079493)) (node (lf 3359011) (lf 10335420442) (lf 3359011) (lf 3359011))) (node (node (lf 2885984291) (lf 1026930675532202056) (lf 2885984291) (lf 2885984291)) (node (lf 8657575999) (lf 806234502648332300) (lf 8657575999) (lf 8657575999)) (node (lf 1957999) (lf 891789698207891468) (lf 1957999) (lf 1957999)) (node (lf 3342673) (lf 1062957271447273514) (lf 3342673) (lf 3342673))) (node (node (lf 101166412513444) (lf 131948912050200) (lf 101166412513444) (lf 101166412513444)) (node (lf 1925327) (lf 13154803780) (lf 1925327) (lf 1925327)) (node (lf 8389566517) (lf 7231970431693979353102) (lf 8389566517) (lf 8389566517)) (node (lf 3359103) (lf 130855037943876) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11208351879) (lf 138551552344094) (lf 11208351879) (lf 11208351879)) (node (lf 33538661720085) (lf 8855247895680004816936) (lf 33538661720085) (lf 33538661720085)) (node (lf 8255152219) (lf 846751500763217928) (lf 8255152219) (lf 8255152219)) (node (lf 70926889525313) (lf 891794096254402580) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 116560313360530) (lf 878304193998700596) (lf 116560313360530) (lf 116560313360530)) (node (lf 1126004372998078618) (lf 1144030862041055296) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1108016365720846534) (lf 666609716838957068) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3178801) (lf 90166262054948) (lf 3178801) (lf 3178801))) (node (node (lf 88255274414894044227608610) (lf 1117009268907638868) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 11953868501719538221060) (lf 1112473780288176148) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9372026984762366017742) (lf 76974404632588) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3162463) (lf 130849266434090) (lf 3162463) (lf 3162463))) (node (node (lf 24741897609229) (lf 1116985074618007580) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465167) (lf 129749620490291) (lf 5436465167) (lf 5436465167)) (node (lf 1040503) (lf 8707754993589701623822) (lf 1040503) (lf 1040503)) (node (lf 9328656408) (lf 129755660517446) (lf 9328656408) (lf 9328656408)))))) (node (node (node (node (node (lf 90117) (lf 116561319460888) (lf 129749620588624) (lf 90117)) (node (lf 4094009381) (lf 94562295316508) (lf 4094009381) (lf 4094009381)) (node (lf 6375989263) (lf 8590590003) (lf 6375989263) (lf 6375989263)) (node (lf 2023655) (lf 9530114062) (lf 2023655) (lf 2023655))) (node (node (lf 40134926082057) (lf 878297596123529256) (lf 40134926082057) (lf 40134926082057)) (node (lf 103916265447589) (lf 9372026945722454507560) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107586587) (lf 74773099266056) (lf 6107586587) (lf 6107586587)) (node (lf 3195139) (lf 81370035126292) (lf 3195139) (lf 3195139))) (node (node (lf 2080579607) (lf 954870335466537012) (lf 2080579607) (lf 2080579607)) (node (lf 68723839311931) (lf 1080990361923141696) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925227) (lf 7231817308207136849932) (lf 1925227) (lf 1925227)) (node (lf 3473717) (lf 846766896073637924) (lf 3473717) (lf 3473717))) (node (node (lf 99517145063587) (lf 1026938372113596502) (lf 99517145063587) (lf 99517145063587)) (node (lf 8412634141899923931268) (lf 98416223453204) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9372022478413690945710) (lf 129751768203276) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3514795) (lf 15972810794) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204359) (lf 92363473354780) (lf 15972810844) (lf 1204359)) (node (lf 1062952877763625100) (lf 98960341893148) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14698602707) (lf 7231754255613330292744) (lf 14698602707) (lf 14698602707)) (node (lf 8255266875) (lf 6051225691885624573972) (lf 8255266875) (lf 8255266875))) (node (node (lf 1171595) (lf 1116999921246863400) (lf 1171595) (lf 1171595)) (node (lf 1515687) (lf 8855337969871575646252) (lf 1515687) (lf 1515687)) (node (lf 52232641437727) (lf 891787498379329544) (lf 52232641437727) (lf 52232641437727)) (node (lf 3260685) (lf 6936714446720102334490) (lf 3260685) (lf 3260685))) (node (node (lf 85232590831888008332066826) (lf 1080971125435793466) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 68723570745373) (lf 9372063014101892137072) (lf 68723570745373) (lf 68723570745373)) (node (lf 1941613) (lf 8707601870102859120652) (lf 1941613) (lf 1941613)) (node (lf 3326269) (lf 891802894763343908) (lf 3326269) (lf 3326269))) (node (node (lf 8412490009117514285188) (lf 1117019164512288870) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535120453701) (lf 90163376373796) (lf 44535120453701) (lf 44535120453701)) (node (lf 958547) (lf 693632410759413774) (lf 958547) (lf 958547)) (node (lf 3244397) (lf 1062952873400959036) (lf 3244397) (lf 3244397)))) (node (node (node (lf 2483134469) (lf 131954482479132) (lf 2483134469) (lf 2483134469)) (node (lf 130854635823246) (lf 138546787123228) (lf 130854635823246) (lf 130854635823246)) (node (lf 117112149942421) (lf 8781289765007005958152) (lf 117112149942421) (lf 117112149942421)) (node (lf 68726792364093) (lf 738671709057744916) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1155209) (lf 1026915282369413164) (lf 1155209) (lf 1155209)) (node (lf 8120639541) (lf 9298276001523035996206) (lf 8120639541) (lf 8120639541)) (node (lf 59930162520133) (lf 9127575560) (lf 59930162520133) (lf 59930162520133)) (node (lf 3408153) (lf 8707709964190497603610) (lf 3408153) (lf 3408153))) (node (node (lf 51131384569877) (lf 131950724382784) (lf 51131384569877) (lf 51131384569877)) (node (lf 4362592303) (lf 74772965122056) (lf 4362592303) (lf 4362592303)) (node (lf 132507057627309) (lf 103363488743436) (lf 132507057627309) (lf 132507057627309)) (node (lf 3490121) (lf 11006902308) (lf 3490121) (lf 3490121))) (node (node (lf 2751782949) (lf 102258473926680) (lf 2751782949) (lf 2751782949)) (node (lf 745539) (lf 6174433322) (lf 745539) (lf 745539)) (node (lf 2056371) (lf 90169483231246) (lf 2056371) (lf 2056371)) (node (lf 3408249) (lf 1071964470836330564) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1006706695) (lf 116557561364510) (lf 1006706695) (lf 1006706695)) (node (lf 1369155863667114024) (lf 95661806960670) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 16711868629) (lf 693629115714191368) (lf 16711868629) (lf 16711868629)) (node (lf 1148555360443678910) (lf 7305757411287486660628) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 46732801122323) (lf 900827139535339566) (lf 46732801122323) (lf 46732801122323)) (node (lf 94902964506261946789871642) (lf 8855337977568157040698) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1099008066820260004) (lf 78074720927756) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3195173) (lf 10335518746) (lf 3195173) (lf 3195173))) (node (node (lf 15235063971) (lf 1117002668079775816) (lf 15235063971) (lf 15235063971)) (node (lf 565315) (lf 1112497969007476748) (lf 565315) (lf 565315)) (node (lf 110621361578709332567834702) (lf 891789700623810572) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (node (lf 3359063) (lf 1062958370958917674) (lf 3359063) (lf 3359063))) (node (node (lf 58827831861283) (lf 94560953024540) (lf 58827831861283) (lf 58827831861283)) (node (lf 1794187) (lf 135802974355526) (lf 1794187) (lf 1794187)) (node (lf 16712114405) (lf 882783597659455502) (lf 16712114405) (lf 16712114405)) (node (lf 131950724382787) (lf 1062958370958999622) (lf 131950724382787) (lf 131950724382787))))) (node (node (node (node (lf 155655) (lf 131950724382744) (lf 129749620605008) (lf 155655)) (node (lf 7315365933) (lf 1080958476085461020) (lf 7315365933) (lf 7315365933)) (node (lf 16040714383) (lf 1466460) (lf 16040714383) (lf 16040714383)) (node (lf 13872528070710259515448) (lf 78071634558990) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 9740205152083657170950) (lf 92368305389608) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 103915996881045) (lf 9150395803058917769260) (lf 103915996881045) (lf 103915996881045)) (node (lf 137453652033690) (lf 74775380967432) (lf 137453652033690) (lf 137453652033690)) (node (lf 3326211) (lf 1071938082557263892) (lf 3326211) (lf 3326211))) (node (node (lf 14429642899) (lf 1080971125033140276) (lf 14429642899) (lf 14429642899)) (node (lf 33539064438813) (lf 1135043453861691456) (lf 33539064438813) (lf 33539064438813)) (node (lf 7315742763) (lf 693631314737446924) (lf 7315742763) (lf 7315742763)) (node (lf 3408183) (lf 882795692287361060) (lf 3408183) (lf 3408183))) (node (node (lf 125906229436579) (lf 1035953267949748324) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687899719) (lf 12013699092) (lf 56630687899719) (lf 56630687899719)) (node (lf 70926084202577) (lf 5682263785514463297550) (lf 70926084202577) (lf 70926084202577)) (node (lf 3506533) (lf 7305793462074738245692) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1335435) (lf 98965375057948) (lf 1048670) (lf 1335435)) (node (lf 7449468971) (lf 1080962874132037660) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 76974940848136) (lf 1744981) (lf 1744981)) (node (lf 16980598971) (lf 693635712649740308) (lf 16980598971) (lf 16980598971))) (node (node (lf 1206980094170578948) (lf 1144021519011135528) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1466535) (lf 9371900847131911159852) (lf 1466535) (lf 1466535)) (node (lf 12913288357382577569822) (lf 891787501600555016) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3211535) (lf 738675007592628250) (lf 3211535) (lf 3211535))) (node (node (lf 102264984453258) (lf 1135014320964337722) (lf 102264984453258) (lf 102264984453258)) (node (lf 103916399665325) (lf 16576544819) (lf 103916399665325) (lf 103916399665325)) (node (lf 68727060930661) (lf 882782497342308364) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522881) (lf 1062939679261327396) (lf 3522881) (lf 3522881))) (node (node (lf 1368103) (lf 1135039056821846128) (lf 1368103) (lf 1368103)) (node (lf 12101424440460528091144) (lf 90165322604580) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1007667) (lf 693632414114856974) (lf 1007667) (lf 1007667)) (node (lf 3162479) (lf 130854501072956) (lf 3162479) (lf 3162479)))) (node (node (node (lf 4630814725) (lf 138551552344092) (lf 4630814725) (lf 4630814725)) (node (lf 7583686701) (lf 1135017065582231580) (lf 7583686701) (lf 7583686701)) (node (lf 134704470204565) (lf 6936642379230459625480) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664527037) (lf 738671711339446292) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 82814444134824463330082835) (lf 1116987274916986924) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3825541145) (lf 7379535397975390371892) (lf 3825541145) (lf 3825541145)) (node (lf 13134604257418382426148) (lf 9127854088) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3522841) (lf 882790195668746266) (lf 3522841) (lf 3522841))) (node (node (lf 52228882915351) (lf 136352529055808) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228341791) (lf 1112518859460280328) (lf 4228341791) (lf 4228341791)) (node (lf 139104127393965) (lf 882782498953134092) (lf 139104127393965) (lf 139104127393965)) (node (lf 3293515) (lf 12616957994) (lf 3293515) (lf 3293515))) (node (node (lf 2751766537) (lf 1080956277062172696) (lf 2751766537) (lf 2751766537)) (node (lf 1695949) (lf 1466410) (lf 1695949) (lf 1695949)) (node (lf 2007157) (lf 891790796242894862) (lf 2007157) (lf 2007157)) (node (lf 3506553) (lf 1062957271447470148) (lf 3506553) (lf 3506553)))) (node (node (node (lf 2617368583) (lf 125357412614174) (lf 2617368583) (lf 2617368583)) (node (lf 417827) (lf 6420241649148895789096) (lf 417827) (lf 417827)) (node (lf 2040021) (lf 6936714436824497684488) (lf 2040021) (lf 2040021)) (node (lf 70927023841393) (lf 882786896194338836) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 46731190509573) (lf 1080959577409585198) (lf 46731190509573) (lf 46731190509573)) (node (lf 138001528627387) (lf 1080973869248479296) (lf 138001528627387) (lf 138001528627387)) (node (lf 1892455) (lf 5682263784414951669772) (lf 1892455) (lf 1892455)) (node (lf 3375401) (lf 84670986043418) (lf 3375401) (lf 3375401))) (node (node (lf 55528088969251) (lf 1144024269602144328) (lf 55528088969251) (lf 55528088969251)) (node (lf 1630403) (lf 12013633548) (lf 1630403) (lf 1630403)) (node (lf 140203907735787) (lf 1062926485121794060) (lf 140203907735787) (lf 140203907735787)) (node (lf 3490135) (lf 655402) (lf 3490135) (lf 3490135))) (node (node (lf 90068884532266470469812234) (lf 774711497837576220) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13758931085) (lf 6174670899) (lf 13758931085) (lf 13758931085)) (node (lf 16980549845) (lf 8707745986390446866446) (lf 16980549845) (lf 16980549845)) (node (lf 92368305192984) (lf 1062958370959097926) (lf 92368305192984) (lf 92368305192984))))) (node (node (node (node (lf 548899) (lf 136352529055768) (lf 15972810832) (lf 548899)) (node (lf 59927477723149) (lf 810743593928343580) (lf 59927477723149) (lf 59927477723149)) (node (lf 1513271052884099144) (lf 974942) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 136905708437688) (lf 78073916260366) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 13490266249) (lf 954870334661230632) (lf 13490266249) (lf 13490266249)) (node (lf 9002857885867424759972) (lf 8855274919476792344620) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 68725718556701) (lf 103363220307976) (lf 68725718556701) (lf 68725718556701)) (node (lf 3383707) (lf 1071938082557362196) (lf 3383707) (lf 3383707))) (node (node (lf 1261021641035644936) (lf 1135014320561684532) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 35738221977629) (lf 9298239987019668127816) (lf 35738221977629) (lf 35738221977629)) (node (lf 7181459499) (lf 693631317019148300) (lf 7181459499) (lf 7181459499)) (node (lf 3227961) (lf 8707745998485074772004) (lf 3227961) (lf 3227961))) (node (node (lf 125906229469349) (lf 1117018061242564708) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821732469624815622) (lf 84665818234906) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584194641) (lf 7231790287708884205582) (lf 7584194641) (lf 7584194641)) (node (lf 3424615) (lf 8781532987974186729532) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1597603) (lf 9328656412) (lf 15972958318) (lf 1597603)) (node (lf 25841409253391) (lf 900822184887795740) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327672045637) (lf 6051171642093026263048) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846119099) (lf 8781343814799604269076) (lf 16846119099) (lf 16846119099))) (node (node (lf 918828891447050372) (lf 837764098019508268) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 2023615) (lf 9298276000423524368428) (lf 2023615) (lf 2023615)) (node (lf 7181492323) (lf 1062924286098538504) (lf 7181492323) (lf 7181492323)) (node (lf 3326223) (lf 882790193923702810) (lf 3326223) (lf 3326223))) (node (node (lf 15944730714125) (lf 116557561364544) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916332548268) (lf 693629112828510216) (lf 103916332548268) (lf 103916332548268)) (node (lf 13429788191944845590572) (lf 76972122521612) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3227973) (lf 11006607396) (lf 3227973) (lf 3227973))) (node (node (lf 6912598055) (lf 1135043454868357240) (lf 6912598055) (lf 6912598055)) (node (lf 110514274869385) (lf 98417297588260) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023669) (lf 693632416530776078) (lf 2023669) (lf 2023669)) (node (lf 3342703) (lf 108864805060676) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13221568645) (lf 94567328481310) (lf 13221568645) (lf 13221568645)) (node (lf 4362444841) (lf 1117024657037197340) (lf 4362444841) (lf 4362444841)) (node (lf 12618104422856248672278) (lf 81372987424776) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139105000063164) (lf 81369229508628) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 10403111059) (lf 1135014320024813612) (lf 10403111059) (lf 10403111059)) (node (lf 12416622761) (lf 954862082686713908) (lf 12416622761) (lf 12416622761)) (node (lf 130307497681093) (lf 6051171644292049518604) (lf 130307497681093) (lf 130307497681093)) (node (lf 3490077) (lf 108861986488346) (lf 3490077) (lf 3490077))) (node (node (lf 10551816850382935736334) (lf 139651063988288) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 17114325179) (lf 806225706555179020) (lf 17114325179) (lf 17114325179)) (node (lf 9298240007368015970476) (lf 8781532961585907662860) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3244369) (lf 107758314094634) (lf 3244369) (lf 3244369))) (node (node (lf 92919941079177) (lf 1116991671687872536) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679499) (lf 1071960073394044988) (lf 1679499) (lf 1679499)) (node (lf 8121131061) (lf 9529802766) (lf 8121131061) (lf 8121131061)) (node (lf 3391869) (lf 1071964470836445252) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11208302727) (lf 136348770959390) (lf 11208302727) (lf 11208302727)) (node (lf 1466531) (lf 6641611585233067819048) (lf 1466531) (lf 1466531)) (node (lf 1794139) (lf 90169080578056) (lf 1794139) (lf 1794139)) (node (lf 70927023743041) (lf 8781532965983954173972) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 117110136283283) (lf 1135002772938129454) (lf 117110136283283) (lf 117110136283283)) (node (lf 1126004373065261234) (lf 1080980466318344256) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 131407143526599) (lf 7231790286609372577804) (lf 131407143526599) (lf 131407143526599)) (node (lf 3195179) (lf 891802890870800420) (lf 3195179) (lf 3195179))) (node (node (lf 55528894308389) (lf 1080980468130512980) (lf 55528894308389) (lf 55528894308389)) (node (lf 55531042054213) (lf 9529876494) (lf 55531042054213) (lf 55531042054213)) (node (lf 140203907735727) (lf 9395994636) (lf 140203907735727) (lf 140203907735727)) (node (lf 3277149) (lf 6308986922) (lf 3277149) (lf 3277149))) (node (node (lf 3020251149) (lf 900812289282998300) (lf 3020251149) (lf 3020251149)) (node (lf 5436465223) (lf 1466448) (lf 5436465223) (lf 5436465223)) (node (lf 16443416757) (lf 891790797719519246) (lf 16443416757) (lf 16443416757)) (node (lf 95666840125464) (lf 1062958370959114310) (lf 95666840125464) (lf 95666840125464))))) (node (node (node (node (lf 1204357) (lf 139651063988248) (lf 770140) (lf 1204357)) (node (lf 130304812884109) (lf 1080959575597105180) (lf 130304812884109) (lf 130304812884109)) (node (lf 6107603027) (lf 15972810803) (lf 6107603027) (lf 6107603027)) (node (lf 8389615707) (lf 78073916276750) (lf 8389615707) (lf 8389615707))) (node (node (lf 122891) (lf 1035935127954047016) (lf 122891) (lf 122891)) (node (lf 466967) (lf 1080958476085624876) (lf 466967) (lf 466967)) (node (lf 12839492372788973043740) (lf 882780300064096264) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3326217) (lf 129752305074196) (lf 3326217) (lf 3326217))) (node (node (lf 1261038683667202056) (lf 900822189384204346) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 68723839311901) (lf 9372081013107238862932) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906726115) (lf 738667310071709708) (lf 15906726115) (lf 15906726115)) (node (lf 3506491) (lf 891802892481642532) (lf 3506491) (lf 3506491))) (node (node (lf 125905692565637) (lf 1144039659006836836) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486430125394151096454) (lf 84668569772058) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1974510) (lf 81373390077966) (lf 1974510) (lf 1974510)) (node (lf 3441003) (lf 8707755018878469062716) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1409359877) (lf 116561319460892) (lf 1409359877) (lf 1409359877)) (node (lf 131404458745999) (lf 116553870213148) (lf 131404458745999) (lf 131404458745999)) (node (lf 12544308438262509879316) (lf 639585920051429384) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 70926889492573) (lf 7231862348601457147924) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 9961593105864873598986) (lf 107213926957100) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1515577) (lf 1080959575597252654) (lf 1515577) (lf 1515577)) (node (lf 15504007331) (lf 9127559176) (lf 15504007331) (lf 15504007331)) (node (lf 3195157) (lf 84670985617434) (lf 3195157) (lf 3195157))) (node (node (lf 51129237069837) (lf 125353654517824) (lf 51129237069837) (lf 51129237069837)) (node (lf 1135011022429913260) (lf 846751500763291656) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 132507057823949) (lf 76974404222988) (lf 132507057823949) (lf 132507057823949)) (node (lf 3162439) (lf 11006623780) (lf 3162439) (lf 3162439))) (node (node (lf 15503515811) (lf 1144052853146370172) (lf 15503515811) (lf 15503515811)) (node (lf 647235) (lf 107760126033962) (lf 647235) (lf 647235)) (node (lf 2007219) (lf 7305649321597894688782) (lf 2007219) (lf 2007219)) (node (lf 3506547) (lf 107758314192964) (lf 3506547) (lf 3506547)))) (node (node (node (lf 11074183301) (lf 9328656414) (lf 11074183301) (lf 11074183301)) (node (lf 1369129474180087848) (lf 783718697226534942) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 14430036119) (lf 693629112224530440) (lf 14430036119) (lf 14430036119)) (node (lf 70927023595583) (lf 1062930883167993876) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 15944596496403) (lf 837765197531136046) (lf 15944596496403) (lf 15944596496403)) (node (lf 1531963) (lf 9298239976024551850036) (lf 1531963) (lf 1531963)) (node (lf 134706081079461) (lf 7305550241306580729868) (lf 134706081079461) (lf 134706081079461)) (node (lf 3391779) (lf 1062934181703188506) (lf 3391779) (lf 3391779))) (node (node (lf 2886000675) (lf 1026930679290298440) (lf 2886000675) (lf 2886000675)) (node (lf 4362575929) (lf 98415686270988) (lf 4362575929) (lf 4362575929)) (node (lf 62129856929895) (lf 891789698342109196) (lf 62129856929895) (lf 62129856929895)) (node (lf 3342675) (lf 1071964470836232234) (lf 3342675) (lf 3342675))) (node (node (lf 92919873962120) (lf 136347495432216) (lf 92919873962120) (lf 92919873962120)) (node (lf 1695883) (lf 16577495108) (lf 1695883) (lf 1695883)) (node (lf 7852564565) (lf 846754801445732366) (lf 7852564565) (lf 7852564565)) (node (lf 3383707) (lf 13154385988) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355835527) (lf 139647305891870) (lf 13355835527) (lf 13355835527)) (node (lf 93089501971846011145191444) (lf 1080956277062369320) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6241869851) (lf 882780298319052808) (lf 6241869851) (lf 6241869851)) (node (lf 70926621089857) (lf 108861583835156) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 954862087049461892) (lf 98965375156276) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548349) (lf 1080981565829988416) (lf 1548349) (lf 1548349)) (node (lf 1108016365720846502) (lf 81373255860236) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3211569) (lf 11006197796) (lf 3211569) (lf 3211569))) (node (node (lf 88255274378863047984037892) (lf 1135023663659057236) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940559313576148996) (lf 81367283351572) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9372026984762366017710) (lf 9396011020) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3211615) (lf 770090) (lf 3211615) (lf 3211615))) (node (node (lf 59926403964965) (lf 1134999473395925020) (lf 59926403964965) (lf 59926403964965)) (node (lf 6375989319) (lf 129754385449040) (lf 6375989319) (lf 6375989319)) (node (lf 974951) (lf 8781541969884674048014) (lf 974951) (lf 974951)) (node (lf 13086752792) (lf 130855172161606) (lf 13086752792) (lf 13086752792)))))) (node (node (node (node (node (lf 286725) (lf 125353654517784) (lf 130849266434128) (lf 286725)) (node (lf 3020201997) (lf 900814488306286620) (lf 3020201997) (lf 3020201997)) (node (lf 7449731087) (lf 12013535312) (lf 7449731087) (lf 7449731087)) (node (lf 2023639) (lf 1062927584633421838) (lf 2023639) (lf 2023639))) (node (node (lf 9740061028098481635332) (lf 810740301231980584) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 103916265447573) (lf 6862999537914772619308) (lf 103916265447573) (lf 103916265447573)) (node (lf 8255135771) (lf 9127149576) (lf 8255135771) (lf 8255135771)) (node (lf 3227907) (lf 81370169344020) (lf 3227907) (lf 3227907))) (node (node (lf 5838675991) (lf 1026919680415924276) (lf 5838675991) (lf 5838675991)) (node (lf 33539064504365) (lf 1117024657037197376) (lf 33539064504365) (lf 33539064504365)) (node (lf 7449976939) (lf 7305604284502109274124) (lf 7449976939) (lf 7449976939)) (node (lf 3506485) (lf 103365099356196) (lf 3506485) (lf 3506485))) (node (node (lf 125905424130211) (lf 1080981571400237142) (lf 125905424130211) (lf 125905424130211)) (node (lf 8412670170696942895236) (lf 81370034888724) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1974385) (lf 130851279847436) (lf 1974385) (lf 1974385)) (node (lf 3375461) (lf 1048618) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1335431) (lf 107213658325020) (lf 1048668) (lf 1335431)) (node (lf 1433647) (lf 900818886352863260) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 7305541231908302716936) (lf 14430134419) (lf 14430134419)) (node (lf 17114833147) (lf 6936669407425293664276) (lf 17114833147) (lf 17114833147))) (node (node (lf 1269899) (lf 1134999474403246120) (lf 1269899) (lf 1269899)) (node (lf 1515671) (lf 9150485875051465343020) (lf 1515671) (lf 1515671)) (node (lf 69825364418591) (lf 891787499184635912) (lf 69825364418591) (lf 69825364418591)) (node (lf 3293453) (lf 7231862351899992031258) (lf 3293453) (lf 3293453))) (node (node (lf 85232590957988797898440714) (lf 1116994971498381370) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 95509714830349899919622172) (lf 9372081028500401651824) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 68727060930667) (lf 8781388846397831544844) (lf 68727060930667) (lf 68727060930667)) (node (lf 3350935) (lf 90166128148516) (lf 3350935) (lf 3350935))) (node (node (lf 8412526037914533249156) (lf 1135033563021803622) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 40136939708425) (lf 98417296883748) (lf 40136939708425) (lf 40136939708425)) (node (lf 958515) (lf 6936669404126758780942) (lf 958515) (lf 958515)) (node (lf 3260781) (lf 1071960072789917756) (lf 3260781) (lf 3260781)))) (node (node (node (lf 4630618117) (lf 136348770959388) (lf 4630618117) (lf 4630618117)) (node (lf 1071961176664227982) (lf 139646432968732) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443416773) (lf 639585922467348488) (lf 16443416773) (lf 16443416773)) (node (lf 114852675792889672658419804) (lf 90169885884436) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 9530605704) (lf 1026927928967725100) (lf 9530605704) (lf 9530605704)) (node (lf 4362543145) (lf 9372062977818008420398) (lf 4362543145) (lf 4362543145)) (node (lf 64328745918533) (lf 1071931485487611912) (lf 64328745918533) (lf 64328745918533)) (node (lf 3424537) (lf 7305793443383040573466) (lf 3424537) (lf 3424537))) (node (node (lf 51131384569869) (lf 131948912074816) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362592287) (lf 9127223304) (lf 4362592287) (lf 4362592287)) (node (lf 139104127590605) (lf 8781496932788888633356) (lf 139104127590605) (lf 139104127590605)) (node (lf 3539273) (lf 882808885621522474) (lf 3539273) (lf 3539273))) (node (node (lf 22542605918217) (lf 4295196696) (lf 22542605918217) (lf 22542605918217)) (node (lf 876611) (lf 6308651050) (lf 876611) (lf 876611)) (node (lf 1859795) (lf 8781388847497343172622) (lf 1859795) (lf 1859795)) (node (lf 3424633) (lf 107760730112068) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1543577607) (lf 116561319460894) (lf 1543577607) (lf 1543577607)) (node (lf 1466419) (lf 1080959575597105182) (lf 1466419) (lf 1466419)) (node (lf 1761481) (lf 84671522357256) (lf 1761481) (lf 1761481)) (node (lf 140204511772862) (lf 846758099980615700) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 29139004497941) (lf 954870335063883822) (lf 29139004497941) (lf 29139004497941)) (node (lf 94905178124558541550665770) (lf 9298059835337991585850) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1062975421309026468) (lf 8707502790911056789516) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3227941) (lf 1062934181703286810) (lf 3227941) (lf 3227941))) (node (node (lf 15235080355) (lf 1117002671837872200) (lf 15235080355) (lf 15235080355)) (node (lf 581699) (lf 98415686582284) (lf 581699) (lf 581699)) (node (lf 110620845065368920025317422) (lf 76971988615180) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3408215) (lf 1071965570347876394) (lf 3408215) (lf 3408215))) (node (node (lf 90067113590792198824411146) (lf 95660598870044) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1925259) (lf 13289021510) (lf 1925259) (lf 1925259)) (node (lf 16712114389) (lf 882783598464761870) (lf 16712114389) (lf 16712114389)) (node (lf 9328361496) (lf 1071965570347958342) (lf 9328361496) (lf 9328361496))))) (node (node (node (node (lf 286727) (lf 131948912074776) (lf 130849266450512) (lf 286727)) (node (lf 7315234829) (lf 1116987273641295900) (lf 7315234829) (lf 7315234829)) (node (lf 130855776862350) (lf 130849266434099) (lf 130855776862350) (lf 130855776862350)) (node (lf 1693419988264583224) (lf 9530212366) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 9740205152083657170948) (lf 107213658521640) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 134702859460773) (lf 9297969755648862617644) (lf 134702859460773) (lf 134702859460773)) (node (lf 68725718605909) (lf 7231970428395444469768) (lf 68725718605909) (lf 68725718605909)) (node (lf 3416479) (lf 81372451045396) (lf 3416479) (lf 3416479))) (node (node (lf 14429642887) (lf 1116991672963498036) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860077) (lf 1144050653250650176) (lf 68723570860077) (lf 68723570860077)) (node (lf 7449960547) (lf 84671790792716) (lf 7449960547) (lf 7449960547)) (node (lf 3424567) (lf 882795693092667428) (lf 3424567) (lf 3424567))) (node (node (lf 99517413531813) (lf 1035953271707844708) (lf 99517413531813) (lf 99517413531813)) (node (lf 47833655336967) (lf 1071938082557026324) (lf 47833655336967) (lf 47833655336967)) (node (lf 8657969263) (lf 6051198666989325418510) (lf 8657969263) (lf 8657969263)) (node (lf 3539301) (lf 882808887232200764) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1597579) (lf 107214463729692) (lf 1071986461069115486) (lf 1597579)) (node (lf 3154436111) (lf 1116991671687872540) (lf 3154436111) (lf 3154436111)) (node (lf 51132995625029) (lf 8781280757807751200776) (lf 51132995625029) (lf 51132995625029)) (node (lf 17114816747) (lf 693635712783958036) (lf 17114816747) (lf 17114816747))) (node (node (lf 1206988890263601156) (lf 878297596391964716) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1466519) (lf 9150666019036560490540) (lf 1466519) (lf 1466519)) (node (lf 6913040483) (lf 74772965359624) (lf 6913040483) (lf 6913040483)) (node (lf 3244303) (lf 90170288537626) (lf 3244303) (lf 3244303))) (node (node (lf 119857170497674) (lf 1144021520219095098) (lf 119857170497674) (lf 119857170497674)) (node (lf 139100906021045) (lf 806221308240166920) (lf 139100906021045) (lf 139100906021045)) (node (lf 68726792429613) (lf 891789696731267084) (lf 68726792429613) (lf 68726792429613)) (node (lf 3547567) (lf 1071946878650286116) (lf 3547567) (lf 3547567))) (node (node (lf 3154452519) (lf 1135039060579942512) (lf 3154452519) (lf 3154452519)) (node (lf 1477220814650114056) (lf 90166127910948) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 811091) (lf 84671925010446) (lf 811091) (lf 811091)) (node (lf 3211631) (lf 12617515068) (lf 3211631) (lf 3211631)))) (node (node (node (lf 9463472261) (lf 139647305891868) (lf 9463472261) (lf 9463472261)) (node (lf 4362461225) (lf 1080980466318344220) (lf 4362461225) (lf 4362461225)) (node (lf 1098995421161226388) (lf 7231790284410349322248) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139105000128748) (lf 846758097832984596) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 10134659219) (lf 1116987273641484332) (lf 10134659219) (lf 10134659219)) (node (lf 8120639529) (lf 8855274923874838855732) (lf 8120639529) (lf 8120639529)) (node (lf 13134568224772871192612) (lf 1062924287440945160) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3162395) (lf 107762474844186) (lf 3162395) (lf 3162395))) (node (node (lf 52228882915343) (lf 138547794247744) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341883) (lf 98415418540040) (lf 8523341883) (lf 8523341883)) (node (lf 9298240007368016167116) (lf 882782499087351820) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3342667) (lf 1071960072789655594) (lf 3342667) (lf 3342667))) (node (node (lf 31338833158153) (lf 1080958476085461016) (lf 31338833158153) (lf 31338833158153)) (node (lf 1679555) (lf 103360267518003) (lf 1679555) (lf 1679555)) (node (lf 8389599349) (lf 78070694625294) (lf 8389599349) (lf 8389599349)) (node (lf 3539321) (lf 107760730210372) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4764852231) (lf 131950724382750) (lf 4764852231) (lf 4764852231)) (node (lf 417811) (lf 6641602578033813061672) (lf 417811) (lf 417811)) (node (lf 16711852233) (lf 738665111048454152) (lf 16711852233) (lf 16711852233)) (node (lf 70927023841345) (lf 882786896999645204) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 46732801187861) (lf 1080971124630487086) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001394393243) (lf 1117002666804314176) (lf 138001394393243) (lf 138001394393243)) (node (lf 13208400242012121219142) (lf 6051198665889813790732) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3457321) (lf 129752707727386) (lf 3457321) (lf 3457321))) (node (node (lf 55528357404707) (lf 1026937272601968724) (lf 55528357404707) (lf 55528357404707)) (node (lf 1728707) (lf 9396215820) (lf 1728707) (lf 1728707)) (node (lf 140203907735783) (lf 1071933684510752780) (lf 140203907735783) (lf 140203907735783)) (node (lf 3539287) (lf 129749620490282) (lf 3539287) (lf 3539287))) (node (node (lf 1417261) (lf 783718697226534940) (lf 1417261) (lf 1417261)) (node (lf 15906480269) (lf 12013240400) (lf 15906480269) (lf 15906480269)) (node (lf 16980549813) (lf 8781532962685419290638) (lf 16980549813) (lf 16980549813)) (node (lf 107213658325016) (lf 1071965570348056646) (lf 107213658325016) (lf 107213658325016))))) (node (node (node (node (lf 77978150488493595035746308) (lf 138547794247704) (lf 1048656) (lf 77978150488493595035746308)) (node (lf 103915460010125) (lf 95661806960668) (lf 103915460010125) (lf 103915460010125)) (node (lf 184725470322766) (lf 15838576691) (lf 184725470322766) (lf 184725470322766)) (node (lf 2056315) (lf 9530228750) (lf 2056315) (lf 2056315))) (node (node (lf 900812293645844612) (lf 1026913083346157608) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 9002857885867424759956) (lf 9297996777246626889772) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1567320846287716436) (lf 8781496930589865377800) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 3178761) (lf 81372451143700) (lf 3178761) (lf 3178761))) (node (node (lf 1261038683667218452) (lf 1144021519816441908) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 68723839311925) (lf 9372026963314640552008) (lf 68723839311925) (lf 68723839311925)) (node (lf 8255266859) (lf 738667307521572876) (lf 8255266859) (lf 8255266859)) (node (lf 3359035) (lf 8781532974780047196196) (lf 3359035) (lf 3359035))) (node (node (lf 125905424130181) (lf 1117018065000661092) (lf 125905424130181) (lf 125905424130181)) (node (lf 127007083520135) (lf 846761396367941658) (lf 127007083520135) (lf 127007083520135)) (node (lf 8657969233) (lf 7305577264003856629774) (lf 8657969233) (lf 8657969233)) (node (lf 3457383) (lf 882808889648119868) (lf 3457383) (lf 3457383)))) (node (node (node (lf 7158066364012550996100) (lf 13086752796) (lf 1071986462277091436) (lf 7158066364012550996100)) (node (lf 61026049810447) (lf 1080966172666970140) (lf 61026049810447) (lf 61026049810447)) (node (lf 51132995510293) (lf 639585916695986184) (lf 51132995510293) (lf 51132995510293)) (node (lf 9372081034554964132026) (lf 693635715065659412) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1171471) (lf 878304193461829676) (lf 1171471) (lf 1171471)) (node (lf 1368215) (lf 9372062976718496792620) (lf 1368215) (lf 1368215)) (node (lf 6913024035) (lf 1071931485487497224) (lf 6913024035) (lf 6913024035)) (node (lf 3358995) (lf 84667764391962) (lf 3358995) (lf 3358995))) (node (node (lf 33537051025429) (lf 116561319460928) (lf 33537051025429) (lf 33537051025429)) (node (lf 1135011022429913260) (lf 74770213584904) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 13429788193594314358828) (lf 9395585036) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3260741) (lf 1062939679261425700) (lf 3260741) (lf 3260741))) (node (node (lf 11342766243) (lf 1135043458626453624) (lf 11342766243) (lf 11342766243)) (node (lf 13490512009) (lf 135800692932644) (lf 13490512009) (lf 13490512009)) (node (lf 2056437) (lf 738668407033200654) (lf 2056437) (lf 2056437)) (node (lf 3482023) (lf 8707755023276515573828) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000375941) (lf 95666840125470) (lf 10000375941) (lf 10000375941)) (node (lf 7583670313) (lf 1135039055815114780) (lf 7583670313) (lf 7583670313)) (node (lf 12618104419007622332438) (lf 8707529810309797806088) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 139104597409980) (lf 81370034814996) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 14161240211) (lf 1144021519279570988) (lf 14161240211) (lf 14161240211)) (node (lf 16711622837) (lf 1080962874132135988) (lf 16711622837) (lf 16711622837)) (node (lf 130307497681061) (lf 639588115719241740) (lf 130307497681061) (lf 130307497681061)) (node (lf 3359007) (lf 84668570009626) (lf 3359007) (lf 3359007))) (node (node (lf 10551960982613777399830) (lf 954873085252239432) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325167) (lf 1112470481216372748) (lf 17114325167) (lf 17114325167)) (node (lf 9298226494919463764140) (lf 882782501369053196) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3260753) (lf 107758448312362) (lf 3260753) (lf 3260753))) (node (node (lf 101716168319113) (lf 109955995140120) (lf 101716168319113) (lf 101716168319113)) (node (lf 1695939) (lf 1112497972765573188) (lf 1695939) (lf 1695939)) (node (lf 8389566565) (lf 1062927584633110542) (lf 8389566565) (lf 8389566565)) (node (lf 3416479) (lf 107760730226756) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13355786375) (lf 136352529055774) (lf 13355786375) (lf 13355786375)) (node (lf 1466515) (lf 6862972514117985091624) (lf 1466515) (lf 1466515)) (node (lf 6376104027) (lf 8781388844198808289288) (lf 6376104027) (lf 6376104027)) (node (lf 70926889590897) (lf 882786899415564308) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 98966046916740) (lf 1135014320159031342) (lf 98966046916740) (lf 98966046916740)) (node (lf 9224227824150620029082) (lf 1117009263874179136) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 131407143526567) (lf 7305577262904345001996) (lf 131407143526567) (lf 131407143526567)) (node (lf 3309867) (lf 90165322530852) (lf 3309867) (lf 3309867))) (node (node (lf 55528894341157) (lf 1080980471888609364) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530236715013) (lf 12013649934) (lf 55530236715013) (lf 55530236715013)) (node (lf 132507191861423) (lf 1062926485121892364) (lf 132507191861423) (lf 132507191861423)) (node (lf 3293533) (lf 753706) (lf 3293533) (lf 3293533))) (node (node (lf 7315234859) (lf 954855485616750620) (lf 7315234859) (lf 7315234859)) (node (lf 6376005711) (lf 974928) (lf 6376005711) (lf 6376005711)) (node (lf 9298276040562678857908) (lf 891790797853736974) (lf 9298276040562678857908) (lf 9298276040562678857908)) (node (lf 107214463729688) (lf 1071965570348073030) (lf 107214463729688) (lf 107214463729688))))) (node (node (node (node (lf 1335429) (lf 9328377884) (lf 129749620605020) (lf 1335429)) (node (lf 103365704188044) (lf 1116988373152940060) (lf 103365704188044) (lf 103365704188044)) (node (lf 102157552558725185994768402) (lf 1466496) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8389615675) (lf 129751902421006) (lf 8389615675) (lf 8389615675))) (node (node (lf 221195) (lf 1080956278874701864) (lf 221195) (lf 221195)) (node (lf 93696104730989123072213014) (lf 1116987273641459756) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1567320846287667228) (lf 107761266884616) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 3178765) (lf 130851816718356) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 954865384912748602) (lf 1269787) (lf 1269787)) (node (lf 33538661785629) (lf 9372026971011221946454) (lf 33538661785629) (lf 33538661785629)) (node (lf 16846266603) (lf 738667310877016076) (lf 16846266603) (lf 16846266603)) (node (lf 3178813) (lf 108862657576996) (lf 3178813) (lf 3178813))) (node (node (lf 125906229436549) (lf 1144039662764933220) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486466154191170060422) (lf 10335182874) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1974508) (lf 8707529813608332689422) (lf 1974508) (lf 1974508)) (node (lf 3539307) (lf 8781541995173441486908) (lf 3539307) (lf 3539307)))) (node (node (node (lf 2483101701) (lf 125353654517788) (lf 2483101701) (lf 2483101701)) (node (lf 104465350049934) (lf 125351036977180) (lf 104465350049934) (lf 104465350049934)) (node (lf 12544308434414017740820) (lf 639585920185647112) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 70926889492541) (lf 7305649324896429572116) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 927837190347636870) (lf 900814492802809900) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 4362543157) (lf 9371846805035894243374) (lf 4362543157) (lf 4362543157)) (node (lf 15772442787) (lf 1062924286098636808) (lf 15772442787) (lf 15772442787)) (node (lf 3227925) (lf 7231970438291049119770) (lf 3227925) (lf 3227925))) (node (node (lf 51131384569883) (lf 125357412614208) (lf 51131384569883) (lf 51131384569883)) (node (lf 138551150149804) (lf 891811141637423112) (lf 138551150149804) (lf 138551150149804)) (node (lf 132507057823917) (lf 7231970430594467725324) (lf 132507057823917) (lf 132507057823917)) (node (lf 3227975) (lf 1071946878650400804) (lf 3227975) (lf 3227975))) (node (node (lf 15503581351) (lf 1144052856904466556) (lf 15503581351) (lf 15503581351)) (node (lf 745551) (lf 5369126954) (lf 745551) (lf 745551)) (node (lf 2056439) (lf 738668409583337486) (lf 2056439) (lf 2056439)) (node (lf 3539315) (lf 107758448410692) (lf 3539315) (lf 3539315)))) (node (node (node (lf 13221666949) (lf 13086752798) (lf 13221666949) (lf 13221666949)) (node (lf 1369155862459154472) (lf 92363272028190) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 1108003719927611542) (lf 7231817306008113594376) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 115457138711704186634616894) (lf 1071938082556952596) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 29138736029715) (lf 95666840272942) (lf 29138736029715) (lf 29138736029715)) (node (lf 33539064422427) (lf 9372026952319524274228) (lf 33539064422427) (lf 33539064422427)) (node (lf 130307497435301) (lf 639588118269378572) (lf 130307497435301) (lf 130307497435301)) (node (lf 3457315) (lf 1071941381092147226) (lf 3457315) (lf 3457315))) (node (node (lf 6644129827) (lf 1035937874786959432) (lf 6644129827) (lf 6644129827)) (node (lf 8657575997) (lf 135799081615372) (lf 8657575997) (lf 8657575997)) (node (lf 69826572574823) (lf 108861046964236) (lf 69826572574823) (lf 69826572574823)) (node (lf 3391829) (lf 108857020432426) (lf 3391829) (lf 3391829))) (node (node (lf 101166412513416) (lf 139646432968728) (lf 101166412513416) (lf 101166412513416)) (node (lf 1794243) (lf 1062957276212330564) (lf 1794243) (lf 1794243)) (node (lf 7852564533) (lf 103363622961166) (lf 7852564533) (lf 7852564533)) (node (lf 3211649) (lf 108857825820742) (lf 3211649) (lf 3211649)))) (node (node (node (lf 13355901063) (lf 139651063988254) (lf 13355901063) (lf 13355901063)) (node (lf 93091568025198314593337380) (lf 8855337967672552390696) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6376087635) (lf 891787497708011528) (lf 6376087635) (lf 6376087635)) (node (lf 14167680482238421401664) (lf 8707754996888236507156) (lf 14167680482238421401664) (lf 14167680482238421401664))) (node (node (lf 954862087049461892) (lf 107214463828020) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35738222026805) (lf 1080989262411497536) (lf 35738222026805) (lf 35738222026805)) (node (lf 1108012517094375590) (lf 8707529812508821061644) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3309873) (lf 1062939679261016100) (lf 3309873) (lf 3309873))) (node (node (lf 88255274414894044026257412) (lf 1135023667417153620) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11953940565910645915652) (lf 98416223141908) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8855513644349823500462) (lf 1062926485121908748) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3277151) (lf 129749620604970) (lf 3277151) (lf 3277151))) (node (node (lf 33538124898317) (lf 783720896249823260) (lf 33538124898317) (lf 33538124898317)) (node (lf 7449731143) (lf 129750358917200) (lf 7449731143) (lf 7449731143)) (node (lf 974935) (lf 891790800135438350) (lf 974935) (lf 974935)) (node (lf 109960491499544) (lf 13288603718) (lf 109960491499544) (lf 109960491499544)))))) (node (node (node (node (node (lf 548869) (lf 125357412614168) (lf 8590688336) (lf 548869)) (node (lf 7315234853) (lf 954857684640038940) (lf 7315234853) (lf 7315234853)) (node (lf 16040714439) (lf 16576938064) (lf 16040714439) (lf 16040714439)) (node (lf 1693423836756623476) (lf 1071934784022380558) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 9740205143286557491204) (lf 878300894658461736) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 101716973625493) (lf 810742495222071340) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698569883) (lf 1062924286098227208) (lf 14698569883) (lf 14698569883)) (node (lf 3252619) (lf 9932767252) (lf 3252619) (lf 3252619))) (node (node (lf 5838659603) (lf 1026927929504596020) (lf 5838659603) (lf 5838659603)) (node (lf 33539064504349) (lf 1135039055815114816) (lf 33539064504349) (lf 33539064504349)) (node (lf 7315742819) (lf 693631313797922828) (lf 7315742819) (lf 7315742819)) (node (lf 3522869) (lf 8781496945983028166692) (lf 3522869) (lf 3522869))) (node (node (lf 99517413499043) (lf 1117010364661170262) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412670172895966150788) (lf 135799618895892) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129856946257) (lf 9396289548) (lf 62129856946257) (lf 62129856946257)) (node (lf 3391845) (lf 1071986461069115434) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597575) (lf 107213926793244) (lf 15838576734) (lf 1597575)) (node (lf 4228243499) (lf 954862082686615580) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 630578719991365640) (lf 14698569875) (lf 14698569875)) (node (lf 16980599019) (lf 7231817312605183361044) (lf 16980599019) (lf 16980599019))) (node (node (lf 1155085) (lf 1135014319756378152) (lf 1155085) (lf 1155085)) (node (lf 2023609) (lf 9371846803936382615596) (lf 2023609) (lf 2023609)) (node (lf 12913288357382577635406) (lf 108860778528776) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3326221) (lf 7305649328194964455450) (lf 3326221) (lf 3326221))) (node (node (lf 85232590957989897410068490) (lf 1116999922454822970) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 95509714816837451367415836) (lf 9372081032898448162936) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 62129722712109) (lf 738667313292935180) (lf 62129722712109) (lf 62129722712109)) (node (lf 3375425) (lf 90166262366244) (lf 3375425) (lf 3375425))) (node (node (lf 8412526040113556504708) (lf 1117024658312331376) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453641) (lf 846766893926080548) (lf 44535120453641) (lf 44535120453641)) (node (lf 974947) (lf 7231817309306648477710) (lf 974947) (lf 974947)) (node (lf 3309933) (lf 12617236540) (lf 3309933) (lf 3309933)))) (node (node (node (lf 2483200005) (lf 136352529055772) (lf 2483200005) (lf 2483200005)) (node (lf 3154485289) (lf 1080973869248479260) (lf 3154485289) (lf 3154485289)) (node (lf 14295802005) (lf 6051198663690790535176) (lf 14295802005) (lf 14295802005)) (node (lf 114852675792889672658419772) (lf 8707601874500905631764) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1204243) (lf 1080958477897957420) (lf 1204243) (lf 1204243)) (node (lf 4362543129) (lf 9372080992216517935150) (lf 4362543129) (lf 4362543129)) (node (lf 59930162274341) (lf 129751499767816) (lf 59930162274341) (lf 59930162274341)) (node (lf 3473689) (lf 882790194729222170) (lf 3473689) (lf 3473689))) (node (node (lf 10478164998020038606868) (lf 131954482479168) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8523358271) (lf 12013600776) (lf 8523358271) (lf 8523358271)) (node (lf 139104127590573) (lf 7305793435686459179020) (lf 139104127590573) (lf 139104127590573)) (node (lf 3162443) (lf 891816085010481194) (lf 3162443) (lf 3162443))) (node (node (lf 2751782921) (lf 131948911755288) (lf 2751782921) (lf 2751782921)) (node (lf 876635) (lf 7986724906) (lf 876635) (lf 876635)) (node (lf 1859763) (lf 846754799298101262) (lf 1859763) (lf 1859763)) (node (lf 3449251) (lf 107758448508996) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764803079) (lf 117657073008670) (lf 4764803079) (lf 4764803079)) (node (lf 434227) (lf 131948912050206) (lf 434227) (lf 434227)) (node (lf 2040023) (lf 693629117995892744) (lf 2040023) (lf 2040023)) (node (lf 140204243271870) (lf 103364025614356) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 46731190542357) (lf 1026916381881040942) (lf 46731190542357) (lf 46731190542357)) (node (lf 94905178124558541550665754) (lf 9298239979323086733370) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1099004218327990436) (lf 8781289767206029213708) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3309861) (lf 84670986027034) (lf 3309861) (lf 3309861))) (node (node (lf 1017911383462019235) (lf 1135017070347386952) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 680003) (lf 98415686696972) (lf 680003) (lf 680003)) (node (lf 110621361578709332567638062) (lf 76972122832908) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3424599) (lf 6174670890) (lf 3424599) (lf 3424599))) (node (node (lf 90068884478223274941366282) (lf 98959536406556) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058124478226382986) (lf 16577511494) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 16712114357) (lf 882783598598979598) (lf 16712114357) (lf 16712114357)) (node (lf 13086457880) (lf 108860241739846) (lf 13086457880) (lf 13086457880))))) (node (node (node (node (lf 548871) (lf 131954482479128) (lf 8590704720) (lf 548871)) (node (lf 33538124849165) (lf 1135001672419213340) (lf 33538124849165) (lf 33538124849165)) (node (lf 1513271052884099144) (lf 8590688307) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 1693423836756623416) (lf 1062927584633520142) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 11342520455) (lf 900827139132686376) (lf 11342520455) (lf 11342520455)) (node (lf 134702322458773) (lf 9371756731943835041836) (lf 134702322458773) (lf 134702322458773)) (node (lf 51133398294557) (lf 7305757404690416893960) (lf 51133398294557) (lf 51133398294557)) (node (lf 3514795) (lf 81370169442324) (lf 3514795) (lf 3514795))) (node (node (lf 117657878806662) (lf 1116999922052169780) (lf 117657878806662) (lf 117657878806662)) (node (lf 68723570860061) (lf 1144052852273938496) (lf 68723570860061) (lf 68723570860061)) (node (lf 8255299691) (lf 8707556834106585333772) (lf 8255299691) (lf 8255299691)) (node (lf 3473719) (lf 882795693226885156) (lf 3473719) (lf 3473719))) (node (node (lf 95119098552453) (lf 1080989264223535204) (lf 95119098552453) (lf 95119098552453)) (node (lf 98530627489893313900199942) (lf 81372450807828) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584211025) (lf 666610812995141646) (lf 7584211025) (lf 7584211025)) (node (lf 3359079) (lf 107764756545596) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1335443) (lf 102263909990428) (lf 130857722298476) (lf 1335443)) (node (lf 4228243471) (lf 1135006070465789980) (lf 4228243471) (lf 4228243471)) (node (lf 51132995624981) (lf 630578723212591112) (lf 51132995624981) (lf 51132995624981)) (node (lf 17114816731) (lf 84672327663636) (lf 17114816731) (lf 17114816731))) (node (node (lf 1206988891270258698) (lf 810742500255236140) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1564839) (lf 9298239971626505338924) (lf 1564839) (lf 1564839)) (node (lf 7181475939) (lf 74773099577352) (lf 7181475939) (lf 7181475939)) (node (lf 3260687) (lf 8781388854094412939290) (lf 3260687) (lf 3260687))) (node (node (lf 119859250946186) (lf 109960491499584) (lf 119859250946186) (lf 119859250946186)) (node (lf 139100906021037) (lf 666607515064238088) (lf 139100906021037) (lf 139100906021037)) (node (lf 13429734148749317144620) (lf 76971182997516) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3178821) (lf 90168544067620) (lf 3178821) (lf 3178821))) (node (node (lf 6912548903) (lf 1144046256076603504) (lf 6912548903) (lf 6912548903)) (node (lf 1477224663142137864) (lf 12013830180) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 679987) (lf 8707556835206096961550) (lf 679987) (lf 679987)) (node (lf 3285391) (lf 891820483728162884) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000343173) (lf 139651063988252) (lf 10000343173) (lf 10000343173)) (node (lf 7583686697) (lf 1135023662652096540) (lf 7583686697) (lf 7583686697)) (node (lf 1761367) (lf 666607517815701512) (lf 1761367) (lf 1761367)) (node (lf 1139548161054703804) (lf 882786895388819476) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10403094675) (lf 1116999921515298860) (lf 10403094675) (lf 10403094675)) (node (lf 8120639513) (lf 9297996781644673400884) (lf 8120639513) (lf 8120639513)) (node (lf 13134604253569890156580) (lf 5460875833932270125068) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3195163) (lf 8707745992987516633114) (lf 3195163) (lf 3195163))) (node (node (lf 52228882882575) (lf 138551552344128) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228243487) (lf 135798813884424) (lf 4228243487) (lf 4228243487)) (node (lf 9298240007368016167084) (lf 107761535320076) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3178833) (lf 891820483057057834) (lf 3178833) (lf 3178833))) (node (node (lf 3825541129) (lf 1144008871808172056) (lf 3825541129) (lf 3825541129)) (node (lf 1794253) (lf 103360401735731) (lf 1794253) (lf 1794253)) (node (lf 8121131109) (lf 78071499931662) (lf 8121131109) (lf 8121131109)) (node (lf 3187075) (lf 13154107460) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9597689991) (lf 131948912074782) (lf 9597689991) (lf 9597689991)) (node (lf 1482931) (lf 6862963506918730334248) (lf 1482931) (lf 1482931)) (node (lf 2040009) (lf 738665111853760520) (lf 2040009) (lf 2040009)) (node (lf 70927023808625) (lf 107762072190996) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 83418980732527781374738436) (lf 1116988374428614702) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 138001528610971) (lf 1135017065582231616) (lf 138001528610971) (lf 138001528610971)) (node (lf 13208400242012121219110) (lf 666609713483513868) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3522857) (lf 10335813658) (lf 3522857) (lf 3522857))) (node (node (lf 29140078370853) (lf 1026937276360065108) (lf 29140078370853) (lf 29140078370853)) (node (lf 1859779) (lf 16577036300) (lf 1859779) (lf 1859779)) (node (lf 132507192058031) (lf 76974404534284) (lf 132507192058031) (lf 132507192058031)) (node (lf 3178845) (lf 130849266335786) (lf 3178845) (lf 3178845))) (node (node (lf 3020251173) (lf 837761893560287260) (lf 3020251173) (lf 3020251173)) (node (lf 129756131000460) (lf 12013256784) (lf 129756131000460) (lf 129756131000460)) (node (lf 16443547861) (lf 882783600880680974) (lf 16443547861) (lf 16443547861)) (node (lf 94567328481304) (lf 108860241838150) (lf 94567328481304) (lf 94567328481304))))) (node (node (node (node (lf 1106053) (lf 138551552344088) (lf 1071986461069115472) (lf 1106053)) (node (lf 130304812884133) (lf 900815587817930780) (lf 130304812884133) (lf 130304812884133)) (node (lf 184725470322760) (lf 15839158380) (lf 184725470322760) (lf 184725470322760)) (node (lf 8523849851) (lf 1062927584633536526) (lf 8523849851) (lf 8523849851))) (node (node (lf 1138699) (lf 1026927928699289640) (lf 1138699) (lf 1138699)) (node (lf 9002839869819446395028) (lf 900814488306450476) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1567303803656110108) (lf 882780299124572168) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 3211529) (lf 9932881940) (lf 3211529) (lf 3211529))) (node (node (lf 10330428896601853558792) (lf 102263910039610) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738221912093) (lf 9298239993616737894484) (lf 35738221912093) (lf 35738221912093)) (node (lf 109412288176133265261609002) (lf 7231862344203410636812) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3391803) (lf 882795695508586532) (lf 3391803) (lf 3391803))) (node (node (lf 99517413499013) (lf 1135032459752079460) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486466157489772093634) (lf 882803943590625306) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175186156) (lf 666610815545278478) (lf 16175186156) (lf 16175186156)) (node (lf 3506535) (lf 891816086486958140) (lf 3506535) (lf 3506535)))) (node (node (node (lf 1089541) (lf 109960491499548) (lf 1089541) (lf 1089541)) (node (lf 61027123585039) (lf 1135009369000722460) (lf 61027123585039) (lf 61027123585039)) (node (lf 64327672045589) (lf 6936615357632695353352) (lf 64327672045589) (lf 64327672045589)) (node (lf 2072701) (lf 738671705568083988) (lf 2072701) (lf 2072701))) (node (node (lf 9961593097067773902854) (lf 94567328645164) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 2023591) (lf 9372080991117006307372) (lf 2023591) (lf 2023591)) (node (lf 7181459491) (lf 74775381278728) (lf 7181459491) (lf 7181459491)) (node (lf 3391763) (lf 84668569698330) (lf 3391763) (lf 3391763))) (node (node (lf 51129237069845) (lf 117657073008704) (lf 51129237069845) (lf 51129237069845)) (node (lf 138551150198964) (lf 98415417835528) (lf 138551150198964) (lf 138551150198964)) (node (lf 139104127639781) (lf 1062926485121482764) (lf 139104127639781) (lf 139104127639781)) (node (lf 3293509) (lf 1071946878650384420) (lf 3293509) (lf 3293509))) (node (node (lf 11745435815) (lf 1144050654123114616) (lf 11745435815) (lf 11745435815)) (node (lf 13490495625) (lf 103366105989162) (lf 13490495625) (lf 13490495625)) (node (lf 2007267) (lf 6936714440123032567822) (lf 2007267) (lf 2007267)) (node (lf 3391859) (lf 8781541999571487998020) (lf 3391859) (lf 3391859)))) (node (node (node (lf 11074117765) (lf 98965375057950) (lf 11074117765) (lf 11074117765)) (node (lf 7583834157) (lf 1144046255204073500) (lf 7583834157) (lf 7583834157)) (node (lf 12618104422856248573974) (lf 8781316786604770230280) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2089087) (lf 81370169032724) (lf 2089087) (lf 2089087))) (node (node (lf 7748434236364146507923) (lf 810743599766863918) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622825) (lf 1135006070465888308) (lf 16711622825) (lf 16711622825)) (node (lf 125909316706469) (lf 6936615359831718608908) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440927) (lf 84668704227354) (lf 3440927) (lf 3440927))) (node (node (lf 1335331) (lf 963880284506996808) (lf 1335331) (lf 1335331)) (node (lf 139650796044462) (lf 806229005090111500) (lf 139650796044462) (lf 139650796044462)) (node (lf 9298240007367613317292) (lf 891789697402585100) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3293521) (lf 13153894442) (lf 3293521) (lf 3293521))) (node (node (lf 828755251310133384) (lf 116553870213144) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1794255) (lf 107764152664132) (lf 1794255) (lf 1794255)) (node (lf 8389566549) (lf 1071934784022069262) (lf 8389566549) (lf 8389566549)) (node (lf 3539325) (lf 129755526299716) (lf 3539325) (lf 3539325)))) (node (node (node (lf 10134610055) (lf 138547794247710) (lf 10134610055) (lf 10134610055)) (node (lf 1482805) (lf 8855220874082240544808) (lf 1482805) (lf 1482805)) (node (lf 6241869907) (lf 738665114269679624) (lf 6241869907) (lf 6241869907)) (node (lf 70926889590849) (lf 891794095449096212) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 116558232961156) (lf 837768496066019380) (lf 116558232961156) (lf 116558232961156)) (node (lf 1126003273486450842) (lf 1135023662652096576) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 131407143297191) (lf 666609716033650700) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326251) (lf 90166127837220) (lf 3326251) (lf 3326251))) (node (node (lf 88253503491431971867082756) (lf 1117009265149542484) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953940565910847266882) (lf 806229005626982420) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 140203773452463) (lf 1071933684510851084) (lf 140203773452463) (lf 140203773452463)) (node (lf 3342685) (lf 129749620588586) (lf 3342685) (lf 3342685))) (node (node (lf 33538124898341) (lf 1080956277062172700) (lf 33538124898341) (lf 33538124898341)) (node (lf 7449747535) (lf 2023504) (lf 7449747535) (lf 7449747535)) (node (lf 991351) (lf 108861181181966) (lf 991351) (lf 991351)) (node (lf 102263909990424) (lf 108860241854534) (lf 102263909990424) (lf 102263909990424))))) (node (node (node (node (lf 1597573) (lf 13086474268) (lf 130849266450524) (lf 1597573)) (node (lf 129753983254668) (lf 1135002771930857500) (lf 129753983254668) (lf 129753983254668)) (node (lf 14698586323) (lf 6051162634893771505672) (lf 14698586323) (lf 14698586323)) (node (lf 8523833435) (lf 130851414065166) (lf 8523833435) (lf 8523833435))) (node (node (lf 352267) (lf 1080971124227833896) (lf 352267) (lf 352267)) (node (lf 1515699) (lf 1135001672419377196) (lf 1515699) (lf 1515699)) (node (lf 69825364451415) (lf 8707745983091911983112) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195149) (lf 9933160468) (lf 3195149) (lf 3195149))) (node (node (lf 32437673631771) (lf 1026922978950807610) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570810925) (lf 9298240002412830916708) (lf 68723570810925) (lf 68723570810925)) (node (lf 16040943843) (lf 738667311011233804) (lf 16040943843) (lf 16040943843)) (node (lf 3277117) (lf 8707755005684329529380) (lf 3277117) (lf 3277117))) (node (node (lf 6641602578041397330052) (lf 1080990367493259366) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466157489704943750) (lf 12013748250) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1007733) (lf 8781316789903305113614) (lf 1007733) (lf 1007733)) (node (lf 3178861) (lf 12617121852) (lf 3178861) (lf 3178861)))) (node (node (node (lf 4630585349) (lf 125357412614172) (lf 4630585349) (lf 4630585349)) (node (lf 130854635823270) (lf 131948912050204) (lf 130854635823270) (lf 130854635823270)) (node (lf 14295916741) (lf 78074452492296) (lf 14295916741) (lf 14295916741)) (node (lf 70926889361469) (lf 738671708118220820) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1171597) (lf 900827139401121836) (lf 1171597) (lf 1171597)) (node (lf 3825639465) (lf 9298239972726016966702) (lf 3825639465) (lf 3825639465)) (node (lf 8634112179769926238370) (lf 1071931485487595528) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3277077) (lf 7305757414586021543962) (lf 3277077) (lf 3277077))) (node (node (lf 33537050976269) (lf 126453166161984) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564735) (lf 74772159815688) (lf 1564735) (lf 1564735)) (node (lf 139104396091597) (lf 7305757406889440149516) (lf 139104396091597) (lf 139104396091597)) (node (lf 3342663) (lf 90168544182308) (lf 3342663) (lf 3342663))) (node (node (lf 15503515783) (lf 94560953008152) (lf 15503515783) (lf 15503515783)) (node (lf 876623) (lf 12013142058) (lf 876623) (lf 876623)) (node (lf 2056419) (lf 738668410388643854) (lf 2056419) (lf 2056419)) (node (lf 3252619) (lf 13153992772) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221798021) (lf 109960491499550) (lf 13221798021) (lf 13221798021)) (node (lf 1369155863667130412) (lf 1080956277062172702) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 1761493) (lf 693629114774667272) (lf 1761493) (lf 1761493)) (node (lf 140204578824383) (lf 81372450734100) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 46730922074131) (lf 107214061174830) (lf 46730922074131) (lf 46730922074131)) (node (lf 34638576050203) (lf 1080966172667019322) (lf 34638576050203) (lf 34638576050203)) (node (lf 134705543946405) (lf 639588119074684940) (lf 134705543946405) (lf 134705543946405)) (node (lf 3522851) (lf 84670985928730) (lf 3522851) (lf 3522851))) (node (node (lf 87650737709102135901454371) (lf 1035937878545055816) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8657575993) (lf 846775145632071692) (lf 8657575993) (lf 8657575993)) (node (lf 62129856897071) (lf 8707754992490189996044) (lf 62129856897071) (lf 62129856897071)) (node (lf 3490133) (lf 108857825738794) (lf 3490133) (lf 3490133))) (node (node (lf 101166412497032) (lf 1135039055815114776) (lf 101166412497032) (lf 101166412497032)) (node (lf 1925315) (lf 108863664291910) (lf 1925315) (lf 1925315)) (node (lf 7852433461) (lf 8781496933888400261134) (lf 7852433461) (lf 7852433461)) (node (lf 3277185) (lf 108857960038470) (lf 3277185) (lf 3277185)))) (node (node (node (lf 13356032135) (lf 878296496611885096) (lf 13356032135) (lf 13356032135)) (node (lf 93091568025198314593337364) (lf 9150666016837537234984) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8255168603) (lf 74772159741960) (lf 8255168603) (lf 8255168603)) (node (lf 3162371) (lf 8781541973183208931348) (lf 3162371) (lf 3162371))) (node (node (lf 116560313360516) (lf 900818890849321012) (lf 116560313360516) (lf 116560313360516)) (node (lf 35738222026797) (lf 1117018059967332416) (lf 35738222026797) (lf 35738222026797)) (node (lf 1108016365720617126) (lf 8781316788803793485836) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3375413) (lf 1071946878649974820) (lf 3375413) (lf 3375413))) (node (node (lf 88255274414894044227608580) (lf 1144030862913814612) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8412670172896167502018) (lf 846758097833058324) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9372026984762365821102) (lf 1071933684510867468) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 3318163) (lf 130849266450474) (lf 3318163) (lf 3318163))) (node (node (lf 59927477723179) (lf 810742494416699420) (lf 59927477723179) (lf 59927477723179)) (node (lf 5302181903) (lf 130849266335795) (lf 5302181903) (lf 5302181903)) (node (lf 2040055) (lf 78071500242958) (lf 2040055) (lf 2040055)) (node (lf 109964249595928) (lf 6308986960) (lf 109964249595928) (lf 109964249595928)))))))
set_option maxRecDepth 524288 in
private def p29699 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20406245a5869209ec2fb89510ff2222c16785a512664354429808321ae24bc36084650d26216c49b88670ec6129482248538ba20b3c2fb811b0cb71b2434787cb0c19169616785f707b600b4010846908be0e6449789370106041408c86c10d921a4c34787090ec61f2c30685a30b4a173c22984551276196c1c5829d127e06ac3f5c6032159194e014801901ed0d2613d90c3069218943008665067e0d4c1aa865310a61fac3fc867b1015214e445867b11391fae08182cf0fd617a4326854710a619ec12688ea90a7237412388b68fd717dc429867b122e23743f5893a90a717dc49088eb131e1fae13481ad0b9e4342329c85b0cf621b21a4c6250c0200ac01480190cca1984154833f06a60d542b690dd0ca6436c1a485ed0bd2214442d885910c6215c07d8869034a0bf4074890d02e6214c71c854111ad194e3f590a30ff10d2686e85590bee00a400c82cf0206436c2f685e901f60d2444088911132225444280e9036612b408a908909dd0d2601585ed003217a40d285cb059e0d24457865311af028410f8332915f099c2f485ed0b96150445788d701ca33b286dd0dd07ca0f8c05180a1005a00ac01480210032193429c84bf0b9210a423290daa1bb028c0508021003211a486dc0950189235e16685f7105206b486843498bee235c47b81ad069209a486850d98fb61f02867c5f7219d430e13d90c3135726ac33b8675128526ae4d5867b1299435e041892f08d211944998937020a045486ac0e710651bb63da86eca18709ec05180a10052008400c80c5012a166c234857301ee430c45288f3049a2532861c6771066430c49950d3814a09c431882f8a1a30a743848693219f1f043064867820a040c43350cd820621da865c7290f8e1f12486c3111219431605190c499db02940508e411c4604ec67650c98bd21942863d0910f950a661378298a18b15cc120509d843a151c0d2508f8a820882678c5390c9d243616685f704ce174c0b788a18c1a09f4380d0a90f8513fe20c868f0ebe10ea13dc4ff213a09ec45042bf8bd214e427085bf0c9909ee48682bf04ce211440880e519e20bec84786c30d1a1c0413d827f02d205bc0b985cb0bb2232c4c989b30a8e420c326508f82360454041810512c611944c34cf1908a24340528cf106420c1c8474cf1908a243405280a10052006440880f501ca33c4712ce250276399227fd09d09fe2112860c5ed0ca142fe348872a89ff13fc014801901ee427485f896309fe25dc45090c108ca20444c382cb01ce041408a86c10d261d8c24989b308ca17b44c388730bfa041482284a5136e180431286510cca0cc41aa88cb048e23ba85fd09d114242fc40850c38926430605280a11d223b8c0998d72a17f00641d080210106025485588448d8b1b1408c50ab814a02846328c2b027632ea27fd09d1142117c4c3846912c60f6c010802d0732006404a8811010642ac4d08603129213fc4db8673134e427c85f44ffa13a228422f898708d2258c1ed8021005a0e6400c80951022020c85589a10c0613fc860856d0cc616fc27c50c191424274408846912c6117c1ed8021005a0e644c38019012a020c85589a1129213fc30189a70cf226cc312866489ff180c157835509fe23bc12789a6a17f093447750bd8ed21e563da8794a17717fc2f190ad0546184a85cc5ff0bce0b5430950b7a15e045285ac7d50d8542ce3608114a163421c36050afa1521b0a856c4b909f913fe2b684fea1570e2c65350a98faa1c02853c6310cc9429634987090539428e12687f2a1431f6c3c748a1a13a228282dc115053a416c360509d8042006423780952139427e0de856f09fd4276051909b81420312362c6c50f8e1ca284cc2a10cc9425e2f086128b87170c15c50958be20a5a849c10f0571424634786c8a11f26cc8428924a11b09c430086310b9122be457817102de2412457c8c302e622ba149c26f05250a5e1378296a11726cc4db866d12910b9613482e4a1131e3c3ed86c0a10f1f6c3b142438c4a198a120c241055e090a35fc7af0d7d0a4613782908cab19542da8652a10b09c431582f6a10716fc27142f184e20bc2274c603037612ec27d44e589ca16dc2745081960a2c843368b22a07f17bc27047a38f461cce3df873288af17f422b439b80b240fa0efc36b0735076e0ed82a303bd41fe0de84b909f541f60218205015a097483dc69f0fa21bea0f3c09f03cd41e63e786f08d0f02b435086870e660dea83bc49920eb1a8c839c7af0ee51bd61b184c700960dea344c6890de941c628c83e68dcf1dfc37346f38fa21bca837c23101711b8682886e0a0db02e4825d04b0de5411e0219047015b0264056506b8096072c1d2906980ce0222833c5110456079a05cc09b01711d9622985b10eca41963ea87b68e771f3c39d50638dc61f4434b50618b1214ba82fc50b0a5d417614e86ff20b71f6c38450598de21f3c34e505780da02e282ac09f01720efc0f350538d3a41463e786a8a09f1f3c366504d8d9e412e3e886aaa0931e9c3bf86a4a08f05ec35086e58f7e1b92822c41908a5410e30181b90571078613481e105fe0b8a820c40b017906560c28195006940fe1f58382a07b06f4280503b837213ea81cc4ad099540de15e826702ea0c4413e418f895a13ba0c0c181031e00d2303c5f70c0d274e15e82c713a5) (ReplayFast.packedGroup 6 0x1f4439846138246183e827869c8c1702ac1bc85a38d4e1c9439c41e18ef21f3c3a74097812e09ec86285a30e0e078430588db110209a4181861d058a0d8439387db0e2a0b9c414811f10a9182e126888910a2182c08f88208c1702940518db304523aea2d1c8a5049a23ca22bc72b0e5a1f5a1f1c0a10146024c06242e384523e1213fc3731fb5025e04b860105ae184c2f185e50b9642e438380a3211e07841f283d30142006401480c50b3a03ec04080930aaa09fc171860b0fed0b8e18182e284ff00a400c80fb0e0e168c163860b04d20f8c22b81190c3a1b24488897b0f0603a4382827e8c1700b41e98019070e246c47b891d21a2247a2d1c02d07a600641c387fd100220141b983371f1d115e1348707058e0f8c08c86c10d921f6c3c187150e0a115c17344ed81d2224222bc26901420cdc10e816904fa215c08f882a87c7119c43340978e0e028c84781e10142025c49289b304d20c0c30e80c5102202041638873108a040c08f88fb02310afe3ed8714812f0b242fb87070146423c0f08097057e24a417183610e521f1c3e2860e85c7028417d82fd05fe244411988d0857f0b242fb80a10b9a182c3e287c70e520d8417d8303062a0c6447b88b30467063410e41e186820d0c46d41538bee183a04bc2c90bee028c8478707014219dc49488f304d20d04062881510ee212404090cd023e0c0408c86c10fb61c2436a8715053a054c11982e2804309ec1e980a3014200b400c809719da078401080c50102024c1c0896310be24bc3fe82bf0bee19c4164810312b225a408c908f110a15b436088e10ab2257434981b30f1e063a010c1e100320f4c01683a1070209ec04b8ced057e00844bb899306e600641e9802d07420e044bb88450ca60f8c073881087c702940508e6d19e60ac609d8e268043008416782c90ff100860f0801907a600b41d08381012e0294050802112660afc49d83731f923b346a7813b10650086010845703c200641e9802d07420e0404b827b0ce20ac442c80a501460afc43d90d513350d2604081dc85631814312866505420abc1a487cb0d1e1b240ee808102360464081881d01ce218a010c4570c0a07841d0809707b6008440085d10ff219c440c86250cca2214158856d03be202422e83490b721f0c32683e30d1a148c402878706e612b426444578742078413d8ced08e10d262fb83490c4a18342e585cf0ba2193429c896c869317dc1a4897e83c309ec04b8ced014617ac1f184570ff21fa440288110fca19c416483450b9e17dc40c860d0c4a423c38387c10c9a1fcc3fb86930a82047c38a81e10fdd115e05180a104f6025c67685eb08d2117c062808110ce115c497896310be20dc33882c9068a25a408c8625211e1c1c360864d11c2246c3498541023e1c540f088bc88af09ec04b8ced08d2117c1ed8021005a0e641f1886701460284062808107a600641c185a3130e25244c985fd058e046436086930ec61e3c34089a1071612b427684570ab2196444289b68d0333b4301909f0b3a23bc2a088ca8b4717ac16781190d821b24349868f0ec61f2c2d18603037213f42df85c50ca2113485182d3051607622d1c5f70c1a168c2e7898b1116260a220c1b909f90f8e29c859c812f09ec1f189430d0211ac4d38671135e202c4a1886d0e0e24841a085eb0c4a194417d864d0c0211ac4d382cf07ca0f4c420811f0882199404b82a101ca242445483310fc511062f586250c9a194430083e507a600a400c844101ea09bc19885c90aa212e44a647e383261542340c3e31082250c05286530d0224841389085065e18ac46382f906a20924475468187c625cc42d894306820c0440582c7012e047c436409784d21f8c05280a3012e38b47148d8b1c560fd423a84150e9e1a044368747029e0f2408a862311f71b24173868f0e35216e073880a87c726ec13d83d3005a00a400c8ced129217dc33789510c02189442d83e30b6e172c2f585ed0bd224cc47d838712760b0c30687c10d261d8c332894d055e13f41c49099126e119449787f901f643461b990ad81d239ba84cc109083211521f1c6250c024264312860107ca0f4c1f18665129a0aa415790ad21ad0f8e234802d00520f8c23284290c4a18041f283d30cca43644a649bb84f619ec86886010c4a26ec332835504a223ba86cc2a9055e172425c90d78c4a19443268551042e0762856c3db005a008425c90ad0b9211641cc50d586e63b346f4814d1f9d2536312860107ca0f6c4a650d381ca42de85b8890a1a319cc33d827b19da26da861c5950b22163480b50978bfe425a450c2670ba62282465c249119542ae2f485390c9922862fb82c31141428e014801901e9423e1aa8573048b06dc1224cf18b821942676c5ff13770b5c84b494d8cca221449fc3550af9245e2f48cf0921b0abc15081dc91bb028484748d78bfe0b5c30948b78bfe184a457c5f70ba2411430690d90ec522a62f68296913b0514733489982863422383c35321a51a4634887069123099c13f488b87161152442c6010c4a198242cc97f0ce224ca426c7d50eb9196e419867b108116962d289bb0cee25422d2c6710cd225321a4c5d10c1909ee1a4827b004200642d286711152206432d897f08d202544b480832156213232dc2c90ba2216432d811b01ce213232dc5f70cb5216605180a110a7)) (q (ReplayFast.packedGroup 6 0x1f3e118898a8f8f0534346800b016d1efe01780f48f7b141411885668f7702e400681e682bf057c387460b8132182a343c0450d0d184e02086128f730fcc49b47b787e624ba3dac20b11ed1ebe10688508f5717f484c468d813a1a323cec5fb0fc5079604f81e483d7027c0f5418f8bf6063a278c5fb09e113be2fd84ee86f30d8c1bc41e9813e07a23cdc09f20cd0df61b1837c86ef0d8c1bb437b86c60dea229c5fd08a51e0e2fe90448c1317dc304460d8bee183222ac5fd08a919762fc865c824f02740934125813a04921c9c36507250e461b283908247027409140bb813602ea13ec26704f90a061338280816f026c05b438f86ca0e3a055c099015502be04c80ae81630264058472d84e2218a392c87307e621b235cc72d0d711bbe39686ee8d971cb436546dd8f8e1b72345c7250d151c8e39287228def1c9437b46e98e4a1ba2359c7250d650f263e883c8802b1f4400a46e38fa21b8a35bc7830d6d1dae3c1876a8ebf1e0c3af47438f061d0a369c7830da5057e3da815e8f131ed43c447418f6a1d023c3c7d50f6d1ad63ea86b48d071f54341477f8faa1f4a3bcc7d50f0d1c5e3ea87168db31f6c36c40cb8fb6032a3adc77f0fc11c863bf87208e971ebc3ef42d18f7e0b42342c7bf0d091cf63df873c8dbf1f3c36f467f8f9e19fa3a4c7cf0f551d1e3e787788b631ef42d847138f7616c2387c7b90b61145e3ce85168e1b1e6c28b441d8eb610721e4c74907911c2e3a583c88dbf1d1c1e442d18e260b4214ec70f05391b76386829c8db71c2c14e415f8dba057a36cc6d902bd1ae636f815e8d6b1b6c0af40cb8d6a032a35bc6b901951a0e35b80ca802b1a0c00a468b8d160052342c685002919fe33f801493170ffc04d9056930f014c1c1478f86d21e3a3ebc0a10fad1106301844084871804121457186d215c24c1c603213d25fe301907e825f0294097412b814a04aa098c0a502610e7e1b5839e872f0dac1cb497b8146410205ec0a301791986300866092ef0b244e942f984e20be217bc27105ed198e3008662825b0294096442986da10a2059c0a101650e061b483808ccf180433340d784ea035a14ac26f052913f630184fc92e7180c81e45018c06140227cc60309f117762ee903692db180c81d44fb8c0613ea1cec36b07390e661b58398897f0dbc25f437f86d20dfa1c3c369070d0e161b4838487070da41c1416784e6059a22ec60508b90e6e1b4839a8efb1ebc3be4613813204cc0648613016125a6329869692c7101c1f347b18efe1ec24aec6590acd256602d81a292a301c44a84937813224da4a8c0730571253628285669293130429a49438f4614ba499c3a3008a24cc2094937807224da34dc7250d3524de49789338ea21a7c055492f874e104a494c64309312496033881483530a742d890650e1506860d4801d03410f061e08925117a24947f0487390e60fec1fe900c924b0fcc1fa85931fe51c4614e872d0e211b3e3e886ce924300bc07d48f7841a23da48ec6970d3f1f4434f491b8322076a488c63b160d24261b4805f070523ee7c6863b1f2923de0fa8d28877701241de83bb086a126c1bc87738ee61ebc39a48f391e635c409e8d0a91e704e40a28ee091df18bc33248eb8c8614c246dd07b04c5231e32a88ad84422aba3d2c24d11591aee1df83bd0c861e9217ac27105e90f0635d83f31f3e1aec1e083f307fe380a1e0c0bf07811e4e3e387928783030435d83f307820efc4638c27195a084c65948c78d760fcc46388db20221aec1f988511ad1236e1f988db0c86404246dc3f32001231e10588c68f4b1e9429847b78f6e16c2468c055019e03f2465c0250345231e0f88f6c917b0fec80448b3892e22263b887508f431e843e8875090af1c1c20b46bb90ae3e62046c7d10d75022e04680010115215e7fc888910ad1af607887bf0d79229602080491a8d1b3636687cf0e5d1d9e3e38766911706dc11f42f384e20bca444c6431fd122061f385210a3e172243dc36900a60edc1c14877834a0a1c15c487390da3f942008fde90db0fdc1fa8ff48ebb42d43ae485790ae3f82433c03107cd218e31582f290b70dbc2e4485984ee05fa38fc7af0e3d1a9e39286a68df71bec12f46f18de21f3c37c47718fa21dc242bc3f91bee215c42c8f9b0182323c42880bf1a7d21661e083bf018221646548ca5042602fc612485990ae02fc7fc88511ab91e963d290730931215e42b8f9b03ea3d1a42bc20b03e23d8a42ac3f907ea37d2428c0391039210601c80ac906f105c13188218dfa1d5a40ec3bf101120662a1853f0679205601c80888da31ebc368481180ea0ecc0ef480b847a160a404c7e90159200622380f68427190c10947f9888e033c02e80f68427084c0a28531209202ba3fbc7d90ee91fce1e683d30fdf09d413980348fd3412429847e5839605da3d3c77f0f4e14c237ec77f0df9182e022860a8fc706bc0c747d98efe1e9a3ebc3eb016515c602f83848ad715c42b583e68f8b18041a990a68ccb1804332478f80a60edc1c2476385ae07722d2c5a521151d364d58949136619e44d346a98d521f3c34a47318e9a0f22395c6530ea11ca60228715815a1c2620887078d4e1c943ac46998f7e1a6236ac6ab0d931f443d042e784d2047c173469384d20b9a347c7db0fb11a36240814d02451a062d180ac8ca7) (ReplayFast.packedGroup 6 0x472447b8eac8a5347d4329877106c60fb402a8f410a52125421580f7019e3ab404e91cf079114a62498379000614a28fac7710d3e471c24c8d2107da3d048f9c63b1e8547c622d9042a3df11d41fa83c8a2ab027c8aa51ed8b261052231c463073147ae0368390a38b471405644ab8cb212aa3f4c7e9016147a6036838ea3cf24bc078830909354796321849a824711ec09151e38752439a391c7230eed47861bc91df8ee6125a8eec7070829476e03187e3048e20528ecc3cf11ed475e0f981e4a3ab142c0f551d3841a02b28e8c041028202aa8e7c50b1df54736033838ea3971cac1bc51c98276471e02280aaa38b080477d46ed8dda1c3a8e1c3b5012947060d781d08aaf42e40cf454f8a9e0f442ab51bf836e07628dec1030231189e313862907cd46ee27384e3226701741d89132a373005c01281a6a36f08ac0f451b5874610428d9c6250c9946c62e9860ca35f175c163831509d9090e1aa8573048546b62e88115218e18228d5c66d068e0d828d4c34506c1469e08191a581d204528d1c3f5081e078425350cb8cee0b2430490cb06c114a61bb83630a521b7a1dfc3bf0ea6104a8d0c5930f6d467e1fc8413230e02e28cec5190aa5466e3128664a33311d424c5197a30a1eda8cac79f0a6116b63c9876709de16b4229519382b606cc0f3515780ce11d48ab5191822a42243ce518f87c215424d7c44b135d463636d8410a0af415c34a41218de61a7c04c850b04020f2405780ad024200140f550e3813207e40ac90e2a317056400a5189a0ae1d3a8c3c6b30eb11ea636f874e8dd31ba43d446db8d361d62341c0150d061b6a726ce4d03f238e20bdc15902f5461639e8752a3071f643ab8412a3031c1c056517f88f60f228bec04101591be682886f8a2f71bf413151798452414483c906f22ef00348a8488186d622028bac02301291f4e0fa83ff0fa545ce28c857ea2e30f5c47b516f83aa074c0c0916d819a0ae239bc37b0e6e1ce4373869b02f600340444ee1874a00fc770516b898245a631b85548e17081c3855167a0c605ea8b2c4c107351c2e282870b228d458e34d80889dc341ac2638ee08e171f6438551618096131c1be515f8a161b7a8aec06d07fe02da8adc45b0731456601f915906f1455e23c8477007e0e941c78087020a455a8acc42b01ed455e1bc837b071e0e4421984ad0ec9455628583c89103101c4405153846202ea8a8c50b03ea079a8a7c50b03cd41be202906e81df0b0c304400b81de002c04350e78092439a8a6c489090e452e26984d90b9145260dd84bb02cd451e26390618a0a41828a2c4010dbd450e21485c8a28312241a882f2a27f0dcc49e513d847208ec15c513b831600d289cc07700f20ae2242c05f079e122424389a7070d120e241848508761d7e3af8712a26f0fa481b513580ba44ce1f48447070144c601281a4a2530dac894512f809e0252896c07f0571414e05b905301554156031808685c3447405542df8452056482a41a985be0b840d440dd82b207bc0bb80dd0d0944ae1f6821900ae02ca894c51912c5449e2d18992a24b0814056511ba236262a891c403029a02ea890c0a5019e03d40c18034a23f03d42f980f6a23b168c1bd511b8d561a7c05651198a3a146c2e4511781ea03dc2f98292a22b18dc239849aa2270e4411284eb0af944460fc8c278a220564613485988560dcc42c80f8a21f02640f9851110821a9c398510d86d20fa41f3510b83820222400c05d100124261f48908a21332a43548084a1e7100c87950f9805e068a484c4dd1211256610281cb21f2249207fc959052903e607f801b01f1441e10281cb220b210448e8814a207121c2e4510180ce00e434e86a10e761a643998391124a0dec1bc90ff895a06bc27785db0f221de426550fd86a21cb287dc20520d643e648e8840a1ef050421a860aa1eb194c34c908fa11e2102879c14d016d43c634e90efa0a2435a3ddc6a50d3a1a2482887baa1db003405c50eb87d20ecc26e8986a1d341643cd50e7886a0de2872d0d70d561a7c05750e38cfe438634e80b0a1bf017c26e8386a1bb42d41bf435386a618c433150cd86f6161486650db897213ea86cc4cb0f121c3a86bc229131543561e583d90aa10a763ca829ca1a3111c1c34ca9880a32a2866c4c10aa143161b18067074a1a2c39c8378a17f147428d90b5887e11142e450a788f6049284fc6a70155426622d810ea11f01141d28925211705c41bd507f8e760e4281bc053088e40da83dc5eb0ca141b600281e6a0cf1304832c3b10735048e06481370245415e82880b6a09317bc22650458c76164429a504182b2079a81ec72f08f61b7a81dc5ef09c540de1db83809fe7130421583869f3701d401a4f958c7616442984f6384523d8c35580b89ec71bcc04d850b04520f2400981e69dc325a41bd47d3845241b43e94ebb83ce32b637b87309953018c8374c8f827602ba3c3c7870f21309e11a81e693a711d439849bb881201ec4dbc225017926ce0b08034935f110c2e449ab8282010405849a789ae137c2e449a1829e1c424c9c43506f924de85f85b0925f11ec064812491ef033c0964873807202aa309c4810c2521b603180b690c708344204851880e0e623f1c06301711f8620487df80f602f23edc0cf01ed1f56056800101711f4e285822903d11f46318835305e5))) (q (q (ReplayFast.packedGroup 6 0x1a2c3ac47d780b21f5a95fc3b3130d1f9613582670fc9487e033921ea57b0fcc1d39244a28f081c8a352bb85d204aa95cc47523b14a8e118907ca4a7168c4d5517780ea02528b1c74f20a21d44379822922ee49b287ec91d0115437e1fa841090b70db442d50d1819e4562831c2190aa936ce92987b693a31b840bd49b387ee161c209499b86ca11d41fd86de932f0174868498f892e0fd483989d092770fa486f491f80a60ecc1c049058e5e1ce439990510d361d4c05c808911cf093c20948dda0c605da461c1cb03de018c01e885301112256873811490d3015405948538d2a414434b86f305bd20f68b18738900b11d48a24581865e43f22bdc58107b215ea362c3ed0165191e067812a8c130dac03f89b28b9b1f1419c4233859e182204bc2330042265c04b899b0cda24ea04bc2330042265c49d8679012e263a119cf850466239c11488048467191c46186c505f64a8c48f893b05f617341818905132e08cc46e889504b2263a402c83d014602946d980a119d204ec70946c58142028c4298869100a24ec08182c70d8a46a295bc10502294abe15f86fe8c8f3e1405081f31b0d173617e92ae88af1764448436185921734181861d06c2115c32352b58ba609f2959c5ed05254abe18a891f255e265a951c0a525451a4e30e86928cbb0d5433346178cda185c32e52b186a215fa957c0a5065e4212092d079209e07a40f283c700220492956d1872245432e2e690caa5570d548cd52a985a617c40c98296a54f0b5414a511385aa179c149484587fe444a38fc2170aa91bae05883270e3e1a8a32dc65b108908ce05082328d1f1a3c37552a58d320212951c35105e14a860f9822924da02ec006811f03c94a7e00780b8a1cb07cc872529d86ba18fc33e529ba1ae3d6294cc051050607540cf529784ba0b1412f4f919f2208246a8529584120514057529382b21e6a948c04322494a3e03d8034a51b32a4118928aa43349b48289218a453100c914528b8df2097293fc05724fd4a26114825ca50f0f7c2c1527f842a02ca192c35d064946de28891b6a4cf019c1d3927f0f6d037604f80dc8ac701ec3ab92670f620f1c2b14889911212623d4c7a9081d415e82b80869197005c46544e9804a13a40ef528587fa49123d9c6f70f654a0e03a81dea5030fe4031841324ff1b6c044527d874e1edc36d8924864b18fc192527b9aa207cc7ac52798d1207aa93bc2dd027a049293ac0d302590a461698290a4e70a2c0cf527183a605840cf526fa0ea02ba936c229017149ae26d84d50b9149a68ee91d0a4cf10243ab874f0f621d1c253844f017a0e7c11284eb0ad149961fa8414a4c70fdc1fa8fd2a31f0f3c8c7526180a60e1292fc26906961c4292ec1af095a13c292dc40b00f613cc0ef525987ee161c20a4867814a12241768866a4af07cc05652558a0a143c86c511380da414439d911301710cee13b82db0c6e0cea929c7a10a5d494601f83a906f1493e02283788f0f12b42848787031d464e8c9818ea48b019c1c8481d841a20728d2c97f06fd427e24c909f0eed0a6e16091a4823704243c1411382360a6c089512d8072491203ec07d225949361f58380856b0ad40ee524b8f8e1a72924d01107463fe2923c059070d491603183f924874634043524180ce0e94043523f87fa0e3a00ec02f003a03ea91ec05b124324840d3522f883210ea4e8c7550821271691789c501ce2742569c7090155275e2ca841693a3039456949c593a227124b1c36b12c527464e880ed13ad48ee03d8409073128f61d48cc6947728e451d83731479219e4338130a4730ea42085131802e44c291bc3f70b1e104a380c701050148d602d80fb246700bc0d2523180a60e1a8f4c3ff23d148be4e28a2301d228ea916c3f9082148ae0068176a45305344365227827e02aa304c5d10c1148962f5864ca447370c6f484c71c392d9e2fb82cf02061b72185c317063a0c2c5644a85950a2a444ff82fd14052a465428301060e2a1a542ca01150a0c4c5484b5196ae2d9c0a68b50952b488c54f8a8d05fa2a52911d22315220c24543522386060c545424be797ee0e8c5f352219bee0534769521f875200fc043521d808a02b290dc3f9017148663a78412a42f1d3c20a47c7a09e414420187c6a42b1a7c909c75108250b8602282e0a423042c01a4ae586420c1c572520f80920de2906c4130092472a077c5d301dd482e022868106f148261f98412a40f180c3008578a40b00f4901c063011147fe5e88b9f16ea30448ff8b8aa403016c07a468786c61a1a8ffc0c9026a47ea8fed051131547ee89191f9a09a1a328b6c05b01f203dc137916ca3e7254404a45298a0a0fdc36f45279e7614a478883eb1a423ccc2938141027639143fc8eac8a4f14a47888f3308ea3ca41fa83e91e820fac690852723e61262293c0990ede1ddc83986a70eaa02ac0578415000e149c36f51f7841a162429845299e523cec2948e451e6610d48e7847523b234841f68f410b2610543a8865321ce0ea48fac0c318e547660a091d120ea125a3bdc65321cd14a67998529075231cc79d84750ef6030c69091f502764764756477b8a520e8c78e83a918e63cec23a83a100ea0f2c1cc844f07ea1dec25483cf018223dc6e1814d1d5914a629491cf87ea3cea294cf3b1e660f3c20884750ea21d3c34f85291a42) (ReplayFast.packedGroup 6 0x14c297cc4c106ed4bde11581f104bd4bd601781a6a357037c33f47958f2a1f221dfc593077d24de282809f03ea08ac8db86df0a62097c94b85670c3a0c0c20d893723554bce1459234a19f428486752f18382068a977c5db207340e40c790a10f094bb632b8582a5d711ec29452e98f3e001483cd07922a14b9e0698034a58309bc13981a4a4f3208412e525384de09cc2dd85c709c206928efc04f019a03da8ebc1d503a60ae28b8c4c1227545160fa868f0f3613040ab913b834606941458220a0ff1d3c000907e821f033408749438a1607ec82043bf8dea012c26382070e660efc4a151258b1e40ba11fc351047d2fae2888beaa21700bc0cf510384761f825d3c409174d43e610588eaa0bf00fc0fa81cb098e05ea82ccf29228e404a631c17b1ed51a3e0fa905e868f162428287b10dfa1f640fa822b0a62159c2b2825d04be4a5c1a3868f2381303e1d18d5c981b08ac2b34c099fc60e94659470b86c61c2a601c21524e52ffe0679200965302745944beb845615925e7cfe1074a32c25e6c0a300de01443f7419d833a44ea5e2c01b21f12f0e1378273034d2ef6030910b11952eb683a80b097570f3c1f08552974f180c302807b073d2e8e21a91df21cd2e86022813905ba49e40584b95972a3c1c0fe8efe973b11ec23a8c629737439c366812297330fdc1fa901e972b083c0fc8f4c97273ccc21a8e449723494c8734b8d808a2dce8c084129677180c1cf4b3587964b02599c3fd23992cae64281fd19252ca624086de8fcb11d428891448e4311ec23a8ed6893b126424e83bd06e61042375c3f71d3909961328b728d7b0e8c209460f87464822132c7e504ca2fac7cf86eb0c7e300a132c04504ca07b405686a50e4209a4599860f16521af45ca832517412ca60228363013209ac13680ad0d3a19fc030869f0ea21a94344826901822cac59a83a916512cce0228363013209ac136826503da02b434e867f00c21a94344826917861e6c0f28b9118191f9613281ed042e2ccc0228363013209ac13680ad0d3a19fc03086a50d121b9c13480c10fca2cae0f28b8d044a45c405e47e597461f9459a426584ca2dca35ec6bd0c1e05145ca46bd979a04e45cd4327819e016c14580fc84cb0c9c2608b3b224a2eac26d84d517d62cac132860f0d7a2e645c08b8991ee2d16244910296772cec1d480c116892cee19384c1008a0dec39c87330d4e1d4c92b8b29a1be2f12193cb29064e3e7c5f586eb0c1e1af431b8b9917022dfc47b432796520c9c604860f173a1af42c28b89008a23dc06783cf07c203042aa86370dd62f3c59d926507521d445c2869f08564a4407b805b174d2e161bc872b8e56105a594c3270b0a09b4134826b008a0d8c04c8b29177a07cc92b8b850d4a1a7428886890cfe2e4c5ff4b2996522e345e186bd16f52e36136826904d601141b1809903e6495c5c286a50d3a1444344867f171a2e4e0f28061172308944bd4b2996522ccc02d828b171f069c5a1c02f24012cce5a1860f1722081494886a50dce1f940608b3296872eb410292910d4a1b9c3f280c116852ca6051826d04d209ac0228363013223dc067864707ae0f741e783e10912121c2aa864b065a2ca4352869d0d3e1a2433f875100c2499405e8bc5044a475a594c265008a495c9488b291746172402d8163237200d25c2c26904d601140f9905924ad2dfe1e783e10aa92a263a89264864f463c2a7863715120c9c30786bd0dd62dfc47b8b948dd709a4133804504120514375432784d2099c0228bcd041202b43528721064e04fc09c8b8511ee2e6a544d18f15122fac30786bd173223dc5c04a898a9e463c607860f0d7a2e3c5d08595151207cc5c94b8f84ce23dc0978b8f16f60cb42ca92e8981f153c607859525ce2a26134826715120cb454952e983e62a22973c1f317854b9683991988eb31bdc3ac52e3a3ba02aa970c4590b914b7e00f8033033d4b761e583d90aa90a4e2f88292a5b716d42df84e6a5b30be41994b8d981a1af45c6495d88022572961c04507464b0c90452d793361d3a5e4c37b0e56437a5b9cbc916e54b5614581a0a1c7010c87150c5807e4312429c1ef10a52a4644285cc8fab0fe43ea43618cee0d82185c30b15214ad603a91c2a35b0b3c8d651a78582469a3e9c06d0fa51ef62c487bc8427026410947e5807a1f9293bc47b24ed489e0249226a1ef173c30646d986c643da065c26d01951ade13686b68d7309ac35c46b584d61b6220ec26b0d690d9e1b3841c932701244c9527185864ad230bc05124e10d1e1a38616a3d70ffc8f551b1858646c2497c137125d250e4a1837aa49b0164926524787d6491a969c5e311ad4b061ec855297934b045e452d184d209ac28881eaa24b011489252cfa586104a966c67f0d2a022207fc0ff0341416682c81eaa5871cac1bd52798d4a144493c52c1808a4b0482c9256a24b449410286a50dce4b0a890c475095106d603a83b5225e0dac02780a5019e00d40da90a7809e033c04a80f505a644840ec460f8276472430790a6a597013c3ed50a784da09a4853493f927e15e2964c4b912d94b1e1da912e8d7b0114136826723a210d435e527380b649ca893c045224e4742962c28b24014b0e1358267008605f2960c26904d608a48eb46bd82821af4350468b87f20d8c04d826d04d6018c1d4803f0826)) (q (ReplayFast.packedGroup 6 0xfcc91c83f3008a02643a8874f0ea61a7c3298699211e43d41bd83792616451e2ed842d2625416e18a8a248fc70b2c03187e3016e06b482d4bad808a05145d6913a893b18fc24e51458d96045289dc63f233144061fb8e18a1fb0114056869f0ea248b2251c5110945416e081834f20b51d763ae8114a1db033c07a50e1851641863df92728e571cac1bd487780ea4b1a251c045094501de02d92c1004a01dc43b4fe7a0c23f9c1d28cb6a0c30e8c1d48caaa0bf2fcc1d18be4a0b3051409c8ed4a0af122c1f3503d956219c4556501787ea2e322d1c9ab0b46264a454c33911520cca770d2e50d45302620186de97ff41cc24d4bfd80ea0e725c0d03d21cd2d265a48b4705712d0651f867714a52cfe09f8fa0913b22747484b2980c6415a51ec6010af524de23a84948f7736a40998d968ddb0a2c37647a384de09c4199478b827e051474a4713878e1252376cb4324e51b0e3348aec8d6f10ac3ed461b87463c72309c3f916e5143e28285870a6112c628285870a5d128e202823509071eec056447d968a04c2218c0ad0d4a1a74344905121da453a1fec42b06cf472c209412585ba04e409290e0868f315c21a8cbe83d30a2c5ff41a9839643f4948414b85ba0492080c1b70ec5037e3d180452672474c35287d9035208342c4855902961a2437e80df147a029c82c8e8700b61f84112825d038204020d4d3390f4601148e986a1147a030406f814b19621a6435286890dce08345d3840900f60dac0518bf320263a1c3f08225047608e47b5850b20be079c794800d02ae016c5fe8035074203341cc82b9050e057e22f80f882971e8c022933923a61a940a58589147a037c3d885050fc20894804895d2029052e51e901326721e8c02291d3147a030406f8cb10d4a1b9c5d387e1044a08ec11c8f6b20be3ca40a585912029057621a847523c9052e804804523a61a94344820d0a1607a416d81e702ba056c0088bf117ea2fcc06c86fd0fb21a9c34e83630a5e14c412f9297098a18dc1818f9f02be3b643098b290902128c0a581a908620d9a0afc12b066e034c2874101a28a3daa06fca3d1fc20d1c3d1804501be474c35086990d3a28f4258820d01320d8c1d28ee100ce2fe4343920b010e073c0e384c50986057c06c847d07fa0404796447d8e7649148e68419020a045436086c32142421c42684ef0f064c3c21d415f81be1e8c1068347074a1a1c26184c5008a474c350869917f2071c9058ee1147a12c41b1847d23a61a8434c8067010e1a7439d86a50d121ec437e87d9013214142c483fd261247dc9428b33091a106c30d85fb020a24dc0af87690cfe2e0424184ff8d6e1c4a0afc26b02bd11f63d183a5147a3a2c5c89004868f12c451e80c101be1e8c02291d30d4a1f641068cb5228e2d0459f836319461a7404c850507fa4c2483091f70c3613142618c7f0b121ec437e822b17d60d1c12e9297238211f437644b189fe1e8c06f80c1147a083425844ff81be13fc3c58559147a04047f04bfd80b6029c3439171102904063d1804523a61a8434c869d0e76016c06c820d014e02641b183a500ce2fe4343920b010e07040e784c1085648d489d828b02ae0f0433f8391020246423f4c1410c761fa25fcc3a512491e2e0608a3d179e28f474387a301be083451e8b9120011da68d580868c273a1c80486131db113fe0608a3d196112c65e7933d0d0d037e0608a3d0f4630246598fe301be405c99b8bfd17f212c45c89002896301141fe90fb01322104905869d0d421cec34c8733250a2ccc1bd84ad0832176c26592550f164c2c27f40df9fc643ec7958067008a02641b18559266e4cc4905869d0d4210ac39d86990e662494043837b220207040e384c10bb60fec1e090390726106408284530ed21e2426584b10cfe037c97953418d4a1ec45f5533f86de058c01a533d898e3ca299dc50b1ed5143e14182b888ff143c23f86dea67328f4808533783e63db2979d2f31d114cc692b8f6c947b4cc41d48a3d0b2603046634a3d8f464cc41d48045018228f48e9869f0ea24cd69328cc2947b030451e532787ee4c9a999c3a30752329a87fd181241143d63a8875321ea43fa998c7a32662164c022885723a54cc63d19329265a011442b80aca65f07cc643532d83e63e02995c44d08e140b61fa902ca65316548184efd840a07cc77e47a3817e1e8a142c28501f146de16e91b6a2e307048b847a38f4635a2993c5050ac94c963fb85348ee7439c3b99320a647040c8d6532188f610d409b8496a63f0a1c07c47a3817e1e8a98ec20b0c8614d298ac22b0a22056475d47a3a62a0ea43d1531b87921eb28afc09f22bd4c663b686cb11294c5698a83f51af54c5698a8d82a62f190c09e8498a1131e748448894a62b35ec2c984130ea20d8c6b9847522aa34d285ec067007e02248e68391243e041485e53138a1a4952988c3f5081d1e8e0608c2a8a670dec3d18532a61f1414402530d85d20ae2985c3630e76455c36f4c0385162d0c60153098a0a0ff436f53078a0a0ff41e44765886610b43b25305851603e2981c089038248d2980c4f7073d43fe03383f3007e1d443a787530ca61cec34c925106f6491487f8088926f07d49688936a17b1e0c85e879ca5ff058c25f52fd8a1607d429847e5813e1f92975c09d25d51d7e20c875f245d4bee10586430a0a) (ReplayFast.packedGroup 6 0x12249a24527995a3ab45cf8c7316fa149c5c990371e22370c6908045259606d42158f1d0c36472c8da4b93973e31cc5c980c31a412e4e7228f3b1e662df429392b902822b4c2158b9307424d3c7884cad973e31cc79d85271b8634847998cad00a60edc81b83811c8a10ac95c4cad9e763ccc6e18d2102762e7c6398f1123921a743e38cac9b8747d45cfcf051e8244143a8869f1df62e7c6e14f438982491a0aec14302b92e7e5be8b9e9df702fc77d8d209e0b44143a8869f1e8634844398f051d5a04ec7994f05a20a1d4434f8f431a4221cc01c80ad03da02643298f3b0a4e3ccc8e881451c8a3c1406788011e220d8c1d4924f06f647bc21584c10a0603e42aa832d0c8d3d0e882874f20a21d443298f431e220ea401f837908562e4c02a8f3b017e1f6c6e192291d593d0e79991050ea21dc47a19197238a3c127a1c059238a3c148c58f42a38b086c3eb4f439e7644143a8877122763d0a3b4c03b0ed1462e0a1813d231639128cbcf3b08ea10ac2238497028639128c5c7db1d5944165be8f43202f165420a4efb80724712656c0c11b8510c610682290861307606f80c4982341448374c0b8dfa097a5a4c04506c6026423d86df0d3a2d225d7c5050b1243e25cfd1631df52df68e78f2896c3163c1fb841496b700e405844bb837612ec27e4b5983de4c52542c891028e1b4c3824281858203a41404a3184120814780430b950a0c2c5188a2105fe288a518c311060a28c25abc05b0516069a5a9c51b097d118e23684628c4318841724b5180a2068c16991d712a24b9a5a4c13b0155042e212810b01ad2cf68cb92bc82431a7c98580070241217e03d840903bd07ae65681ea83f3072c42f41d783ae07e45ec4b2d84ea03d247fd2370b1e1d445b986f311c300143cd41f9905207e242fc06310a6480a3fec3a9246e184e8c38ca88c1707cc25141f983f2182c9a583a916d602fc5e58b7507f2018c90c4439887240e2305d36126960ea480b8c10855b028c139827506d64a3a0fcc1f9009e0ab45c59365086a302a156c0c316d507e60fc80c116e907e6137827501ea305c06182ad16d6182c155829f03b21ff402281f90c2620a62ca8c1c8ffb0e848bb905e8c17030c139826f042e069c2608b6b1716449c60542ad81860ab45b58b8b26da2f44913869d20a2262c5f242ad855a0aac05a82a9047a030c1b1826f1f36029441488e1076a23fc3fe80e910be03943058b5091c308a45be48299f360ed447042ad816a417c5e58f9b045202948ff41d7982e4d9c1568829016a03145e582ab016a0a7c596816903ae0aa411e934b00c60fe4138826f03de08a40e5926d14d629d453986b104361bf45e882fd04b52cb65d782ab053e07745964829a6ce20a45d7890901262cb2414c0c316d60aac15683f9016a4d9c15492910d4a1a743449051167a2f947cd80a5047a2f2c5cf8229254220a259ed0d717950ab65ba936706d209cc13a80a325ca00d4030807b182e0ab49a58b4916ae44140e08b2d16a62cf25abc1ed269a07e25a9c3a7007202b4350869926d52cb6139826f09ba0692156c2ad26ae0ab413992e505560a7c1378b5909ba4d62156c3e906d209cc13a80a3006a01ec03092e505560aa414f82ad017e2cb45b08b5b074e00f40e58365013e07bc04486970dc605ec5ab84c1132e2d4a5abc2ab05520a7c156936916ae2d6c064918aa6db08a45e55367a6ce014c9a5536984e209d40955367a6ce01745c55367982e4d9c02c8b6a8de31bc412e536780be07e402f8037015a1a8434c936926ce4dae5f28baf039624929b3c3b126cd4da61d0936780be00dc05686a50dce0fa49b3837f175e13040e5817b17954d9e215936598224ae460552e581464b923eac7510e9e1a7c82887d4a6c7085c19a4b4981460aac154829f055a417c5f28bd9074e4b945a446f98df2096a5dbc06324d92d7e5af81f304122eda5afc2ab05520a7c1568b5b03e22d7a9b0c1f317954d7e02f821726994d761d183bea6b70ea41df4943a096250a5d4c59324cd2cf659e81cb17514d5e9ab8baea6b307740d24acd862a0c0c566535780b208649a6535381424d4a3f7c0a106d201643f75355888e4932942c159008e4a129a9c04d1f354d463a79258a69f014c1c0534d84e609bc26e81a6a6970aac154829f055a2d22569c04115a53e6e139827506d63e6a972c06f25c94d26521830914614d1e10d86c4974301140fe80b117421a74008904f24ed4d1606782ed02614d0e16e8f50a67b27fc4508a0ca6731a649845337a10e114a975d2eb0e9d36ce28285871b654cc62278470a61f13741f48996a617080405653098516016c49281c120c11d2e3a58754a5e71d443a9869f0ca61a64439925101ce487a3b2c3a71f7d041e083876489ff041c27f52e586d2014c3f742119a9e084478852c794a227dc0b98a2a918b22c40b988c4a50b09e40be4b5d8086010471d44b18f4212c20fdc1fb02f5186e30d8f2896b72d745ad82b8a4ab33ec21a8d72981f303c6b451f787ee0fd46bf4cf18b7233c2712ce250272051471541f9979607e45d745c38b7a170a8e0c315141d46ae8ee80aca323168c5c14fa385160cca490c28b00b62482761cec3027205147724ec39d8604ec7d1492186f60de4260842b124145c61f991b49c9b39340fe820f1c6d43d6017812ca11f)))) (q (q (q (ReplayFast.packedGroup 6 0x479e064847b086a439c3978735209e1afc83991e6a6e30d74101825ea6df19644ae8569078e13ac253844f17f94db623a87a8931f11d44c7536b840e072c92c4959874e25628a0c8f72282191a482c06307f200fc1d48904a6d31874166536785d60cca366c92f0d9a264a9b2c77123313cce1d480631e661ab490d5361880608c432c8568a6a701fc27b81de881f22cc2075341a46e40e495e52a7a682495a378c6f116a549662c4928c91d71f643ab925883ff142c0ff88ea91c307cc4709256a3c3011409d847b23c1469e32485c89813026c604427d84ce0d1482e827ca15f0b242e891a7215e13b213ec5d9062a09f2140c281215e0a6a08cc1050231179e2f392a6a423179c16a8296821b043490850b1820a106407484552162045a9a5c62d110a154a960c3f70b1610527a1c42b1e85497600d812c982f1414202873097972d949a98bde974b11d484f4b0f84e209d409842ad961632b45874273855a09cc0f78bca84e70ab45e88c1703ea08345b582ad03da0aac14f8ba504e6030c0ee42738b8e16ec139826f033e068402f84e0a08319a44a9491d807202b448e8bf898230ea49404be5a4ba12b45bac7910ef2133a5a3c35d04bd12a60368c10855b2f4460b8be5055a1614155829f03ba2d1c5f980bf16ea018c1fc84a925824db45c944a989522f2c26086d58d1e1b549364be581860ab61568b7516d62f2c5f9822903ae0fe42858431000a00040f3904b24350ab61568bd18a462e2e0eb8bf294db1bcc82042ad8b0a305c060829f0556077406f827104de2d1c5b58bf317962f6401c88410a161a7c40487510c6e46845f282ad00be0174960821f0a4e2e2c5368279066a2f42960cbfb269512a602b92c083c30fd420a81e109514d6601c8b72a6af2dc41148bbe8f431e848f649438452250c86b5351869e040c8524f4187523d029a7c1f5041a34aa340c0450d020df2943d287040a07cc77b4d039a06352c09b8cf282c301440b04b2987f20ea45944a51892629429a2c20726894d361068d729e830fe47a0534583ea3452999cc0f1a9d05860e981609d2b3a5409d81371a013a566bc81331d294a1e68e81ef1a610f961e983e50aa92e361e683df0aa90e1e1f483868e87108422642e787522e32166c34b05cd025e41f8097006907461ea9286835b0b340d681d0875b1d0c1d6532787da1532614c1630b9123ce6308c29027232420fec8f31f4d04960fe8124a60301fc2039300a63334346a1813d1ae505860b081a2a62b04e40a28ee291332264973ce671a8605047d04e25828239ba67cccf911f63ea267cc63f0c7a3f2a3b2cb5d25ce1d947d94ceb86d214e427048999c4a2264675813d19f1226609a88989c4b04fc71252e796ba3272966c55309c13e467c8820b041a34f22afc55f20714ace23a928a8a4b11d421a90e70e5e1cd4399899b20e61d4c24a8525262114861cb8399097206fc2e490db091214844b14ad3874e2b4a78ec3f3007e0e9403391711e3a1d443a787530ca61cec34c8379239a0224216810505964c64229511d807e447442052a587f2458c8f652a18de64554115801322a14a4e1fc87330ea610428dac18d236918b63168660a51f0d8c3f2528b886a4762838c0a3081641c20bfc03d010905e60bf800502f1490e0e58cbaa1073d5c16e8ecc9d4b3c0475282dd1de1415e2da9082897b17142df848a82cf00cc0b385c50b7e12f482b52278e820eba910cfad1dde0b747c246e982e6149a0fcc03d03f107ee0fd86e90d1d486609e82dd13dd47d634f91f4a40b45748ffd18722e147d63a89170a39f06f427e45298a524d428e5c14115a512c62589258951b08ec4bd486987da086c434431d951a472c191831d15ad472e5468a9f06422a1a546c31706360c4c54651b585a64aca8cbc26f05a60ae2564c31f061a2b22840c6710ce629fa567c2ff06320c445674b25961642045928b08a3170d9403383a7259941a601e81cb20d145de02983b322ed44966498bfb8396149a263c4c70a4d2c2e32b8b0a979f164c8924b5da6662f3a1b0c34106c11ef620287bc96a707bc949462189aa2d4a140c5df05010d361a68620821f01145ae407180e2043a3c3c1d717f51316262878690b3012c42c4ebb813e3aea2b1c4010ac5002e01d800a9ec707d47b146e18c5a0f9a0fcd0d70dc207e28c4c0c9026e47ea823c1cb00724a4482386a1001a4a928b2c0550fb5454e1fc8063231248e2882c587264d43f60f98c78a1170e8c87e5077808a0e8c87f5055807a072c0444b5382c613cc5a941f983f2072c0f783a122ca05ea826c1cb24093d0620986db20a93cee1d889089e6700fc34c87332116480a794c03d22ce480a5d4c1cb17513c761f983a72485138e2e284e29e2308642a84f05927e08f277ec46724753bee22f923a87b30f642a64b1b880a454a58bcb171df62be433c8b1a9df719ac3398af6962f2c5c579866d16313ab61068efc9c8b2c2c6568af09b87050483b89aa8cc715cc1aa86629a4348847f84cad964a4204593cb25164d2c2e5859081164a32b2585c66f0ce619ac5854b278cf22c9a592c67b0ce22c92656c66f0cd22c1a592c677164931ce337867315392e7e54d8aaf0cda2ac23a1c7430f9522a6150835111512e4e94580b88df308a437c926c8a4f149c7944b7d829a048c826915c8c37) (ReplayFast.packedGroup 6 0x229a2abc36f06d200cc00f85571fcf178c27349a59fb23d5c11a8de88b770f7c1e69097116e178c2a6429f853e16ec45b49a3934626927c4c88d0cee228a4d1c9a30cee2502791c66f136226a433889469bfb06a486091130c4a19ba65bccb7135a26a433b89468cdf19bc339867b1371333666686730cf226f2666c9b10cda26b2337c9530cde252a65bccb7129e19d44a54cb78cf619e44da4cab82763af2603c1f3008a08a488d4c0583e234ea5dac4351d3d2ece14e84ee969f163c5b948b18bda0692405c5f305310c3689f893485ff0c3417f830311a50c3645d830d129d1cfe39f88bb060a23f239fc2ff05fa22c234ac60305660adc300880a83530dac8e081a90e7e1a545a780bf1c412d3e0d48d868e7f3f9c0618d6f0746358a34ac1a91b0e470480a80c317661a54665803f120a0dec2608527007e0f7c1e68033003e086497890cc8d2b030c80a8695199a4dd46454695a74a2ecc8e09015169e0f7c1ea803f0e7e480c94086950b0a164c42290348e7f00fc482837906f6176c03683f9038e268481c92bd1f121cfc359926c9343071c0e7803f120a0de41bd806d07f2164c8d0868b167a467c3a787530bf61e7411790510e761a6485e8799134221b25d9c0c302d20da41b58ccb07722fec0ed888e969f2d3c65490510e9e48dc80a4b4f880a06a48e091e70f9e41443a786bd196e030c6b746bd8b1e1af23f8c01102ed06a63f881a9274a2d3c8728f70969f1fc41ee8031169e3a340968132969f1fc45a78f9f180a301c00f8031223e401c42d813b0c363b7a5a7c7f1028a401a3f8c031238206a49d28b4d003e2d3c21580f7014e02d406283a30fe21fd474a8e348feb0f74018812c8fe30f740188133027e03b407381311f5a1fd43ff832b01261fec3f882530fd92d3e1d183ff008a0de490583670e5e092c8fe4b4da3ea471a0d4d1c1008a007c018836b26922d347918dfd2522081406086a50d423f9c65586e70d32482c0e581a920aa10ac006817704ee03a407d8e80969b4d248e0804507be0f341b58e210182037c7f38523169a3cbc5da8bb318ee0fcc99081ed27324ddc2a98b8d0b0a13049674b4d86d6470471080c11fce037c9a480a707be0f3487d8205196e2d3c5a6868720ee13042c285510a9a4ddc10e5349a02a38849a493a586d63ff29a4d1c101be0dac8e080c11fce332c2918169264207cc7c25321a43a1a1c905891d0d3a1a7c2ed81c70e761d449a051e786d6358c0618caaa317072c8c550618b1e40ca09ac13520c147061b48fdaa0eb41d424d50618092479a5b5c83512320c3c4a74a37830e065c01a47819a0e33dc09b8d648d9b4d2417e8315146d14764ff91c1140502ee6bd84dd1a9e0d8c26080bb19f635cc4c9872f16d634d43f28d85086a1cd483990610e661d4c28e821716de1b341e793210f01418623a863709291b368ce858524ca35a228ecd4f19f619243668d7313261cd4839851d20c218d424493211a1941863179321025e3432366ccfb1a9e0b6c1768d0d0d9a35ca5b5cd7b098213746a780bb19f6350c5b58d728f031e046864b6b93261cd48398143086a11d424b4781a74204b23aac05b0516085c830439d8b2a361a05dc4dd1a9e02ec61584c11af635a41bbc03f07522f2205dc0c119c635ec6b98d6909ba016c6a784c1073a02ec6ae9205252605341bb86b71a1902ee43b8075076a02ea1cec3a109ba35ec0608ce31ad24ccc43b8075017706d40e98d0d029a02ec1ce8399080e436a05dc40316de2dac227845b08b244848eb926b0f021df43598755163602ec20a8d85044a1614203865f22e54e8e9478d34a74309d406a926a856304cc1588e6ca73f4e3c3f58578a73b35a48008e87224e3efa9cdccbb185632748938c52a73308247d6539785c23eca9cac2af09fa24fa9c9c075037e13f2992c40308ea3d8a92fd24d073610ac26093250935485636487710c761c4c7ca48f5842a1f5a478c8f50cee23c2836c20120da4c2a85bc5d10c190d16081834521490c8616080e50bb20c8485b455f8366157a8dac10505351b4e19891b4852306341484693a42a02ba0a3c693028e1b4c38d477f85821dfa715ce2b026634220a4c6d3028e04cc0a45139a27202f28d6c0ed01ce1fd2412c825105a05cc41f50d38f8646c23cac79509dd1f2604081da8eff174c86946458206497a2d4d1b1218e0452268c04b06cd08ce33a852b046646b43e487c30f121dfc26584d10b5210d432253918c0606f415c538f8af206f42bf538d87d213742a84ae395d62c4c1818ae2a7170fa41c0481d897613f41b780348b43164c31d881c8863083411484310a16001400081e7209649b2266c4cd0b4213429a2c2291ead3ab67569344a6f73ab49a28d8295672acc9bd47a18f424112956d2ad24c90076145801d16ad30a6324864b127613742218c2916ad46ae1fc91aa903b20748e95389a3ba4a429c3c3f523a7474c38391eca70b1eb44ae5383a0a2141436f800f20dd4e06114907ca6ff18143018396826704cc0a08ee2a08f0814823537d81da224229bc5370a8a0f9a559cab3153e19a454e4ab38ce219b4559537b956e2a8433b8ab496af085c5ab5379a19e063a820c21922261f44820894aa6ef1924325885aa6eb164c1fc916308251cde1d4803f0e6d43361d48905219a4a029b9c5ed0529)) (q (ReplayFast.packedGroup 6 0x174c32a82fb23621f0c854937d035a24d2425c36904e62f742c889468fa706a41b4836d0ce219ec0d6834d02e619543e98775103f0d340b983dd00621edc3e281308f6f0f341b481d124fe030c05f881f0f6e3f2c09b8ece903f3d4c09b8eb28f6f0da41b587b71f623c344a18de48f6f0da41b581371d8a369c62e8ec707fe458c3db47d382e619541a683cd06d20dac7348e710fa6074493f80bf1c9e38ec4a18d928fa705cc1b48e710caa0f741e6801f006204c4174832f1c9e02cc6798201233623523d3c36906d639a40e880bf1c9e1f4c6c947a5860223123cec871023e248a3bac98101da2452327c5ed0c560cb43274663879a0da400f8331051602cc33146e992f2007c018890f01fa03b4374470392f205cc32a834d06d200cc00f80310c9a42ac2f68995121e03f407686e9065e069c46786ef82ea38ea374c36907ba00c409889271c4e047c43a469181da39b2270c36f06d21382331c211119d133e49e816906de00cc00f836b11fa069493884410e0625043c484ad099d16a6467887f0ce219ec46a88c904861e922c0c3550ae6222a270c5e309c10d362c08847069a42e4416434d8b02211c41a817303520f7c1e68369003e0db41ea803104ee0af43f380f50b52212c32a85e105f6113432691b31076219c315884f0bbe03a42768333106219cc7388e6d1c4e1bfc0f6847b057e12641a687750a161e9a2d4c2770b02211c41a817303520dbc1b4836d0c6e19b467c884f066e3f5c846863b0bca39b4074883a8b0320d40b981a90cee19c4425884f0caa46cc17d85eb0bda207c41d882d215e1f9a2abc103058603a42d444cda69e49ea195c033003e17a4458428182060a02158c01f006203d2108c2111fad07461588d02835b17ac2264173835a133410b869103a206a41b48bdb17b2149c9bb832b11fa05cc49e853d11b232da195c69106d206b426683dd00620cac48c883502623b3408f885c899b06b434881d1038206a41b488bb048e095446f894704e62f6c9bb8b8d129e155c4a586690c6a254a0d6c691035a22ec1b48662835b160410e86910dd216040e88523004e0f540b48199127a13343c686ef0f3a237c449894b035a020405e80c4912742e4374479d82d2148c34886e9033224f4266878521420f7c44983cd0a9a074446989410f3a15642cd48d386de0dac2b7897291271ba434881d10a4606a41b7836b0a8e150449e8947049e163446988df02d213343c290a10f3a473c4a046e98b0207440e08033003e427434881a906d2253c4498f8e8b031a440e881a907be0f341b7836904321ba44a3824f11be234c47e85810a9a3f9c65b458187ba0da401885470b0204b449e891902e63a92469c1a9222637f465b46e98d22074437488d311f926c67cf93431d8d1ba629e893d04321ba2469c6910a82253c0d4904112320f741b4803110ba04c45b58835118b047c75e416f918a05bc0b889068d2306a40e8824d13621a4446988f1137318d465b48d38d220da40d4835d1f1e074412689b111a623661ef83cd06de0da42a9854d042e3f9a469d0b911a618d446c48d3a17211ac1b4801f006203ec73788d30c6a2392469c0e901da1f9a348c1a906ba0da47c781d104b2094c4d8801f0062333434887ed2172234c336891508d603ec4c090ad1035234e46989130a7a085c3748998936306a41b48bdb17b24ddc1ae8f8e8d2319c434888d491370b3c87b47ed937219b44da46918cee19c44de854113610aee0eb8bd683a3074415d81a9196e447c44f888d0cf2229a15dc1d123820da45ec8bdb03520f7c00f83d500624ddc7c7835d128e16347ec85790c4a430483d88fd126a1fec07d90ac83a30da45ec8bdb035207449bb85411f1e46fc1ae88ba83a30aec5c681d1063f4b4c2ab41d183520da40e887ed1f120b4c348894b11fa22ec334831f12a63e3c3e283348d230da434847ed86d2229c4a782d30d230d7419e8f8e857707448e08523035214f415d82d705a6268c34889b51332244c2e984ad0fd91a460d4889b0d21434e40986770ff5226e1b488938c7e3f22348c1a92382074429e82bb05ae268c169858506d2148c7c782170436149c7ab8d4f270237a4348893d095a23f44a585d90fdb13243bc90d28d2306a401383d50cee19b44dc80bd0c6b15cc2cd42bb83a20aec8e085230352226c7c4888d114e225c85c835d095a175444387ed099211ac3c688930d2213b20e8c36917b22f6c0d481d126ee3e3c1ae86350a8222ec8dfc36917b22f6c9bb86639f1e07c47ab463583520da45ec8bdb26ee3e3c1ae89470b7716547df41d1835207442dd8cb684c303046f441d18cc6166c0e8857306d20dac7d98fbf07e616140d482611bd201b49a28b9311e207b49698b8c84c3009c1ea80bc83a30da4331859b1f7e16148e081a903a246fc0db81dd018208941b4836b1f660fcc5ec8bdb07be0f741b68de900da486c5c986b103da1bf45c6826124d60d7431a8f8f05d608f289fd0e51ead220e1aa888a8cc70da40d4802707aa3e2444688b7227e16d43318883238e02f44d251c786d2009c441897b268a37a28e0c36f06d6110427e81bd11060da401383d5268a02f46f4513f914e19b4455511f85ae16ea85ec6010c4a216a81acf4f03e6351a69ec36906d6024c1dc4a31946234f41018d1691e323c446f4f899f12) (ReplayFast.packedGroup 6 0xb401383d500620dac9c7881d0af11606118822b1b990ad615282b48a030b0c38080ee89db0b3c163894a812f025c0b9894e822b05cc08a89bc89c30f7c1e6836f06d213842f18191259913861b783691fcd0b1604c82c4899f00fc92044c583e246da23fc2c109d910ee1f6906288330b3c95b434d86322b22134c67304d10d0e16790b68683101c9a941738c6e05ca190c3bd22ad0c7e1d1908e863709bc5a840dd8dca0372181c50509890bfe04f8b5880f301043f4407780f201da162c3f312650af65858cac84d31614593426782722e820d5c40108fd05d61b2930682df05bc44b888702ea21fa0b9c09702e611ac49a85d708ce24e407e8835092620d449a8419003e00c41b587fb01ee039c73c843b0ec211bc3658931074a044a0b9c115012e254c3e281ab012e217448c861d106a2dac16687190ff60d2c1348115012e254c0d48cb702e62d9a0d5c0971295045604b81a9022a06ac334894a8357025c4a74115812e03f40d4894f0cd611ac4a3893504ce11bc49e83731261025e07e81a9012e195c33687ed199a11bc235826712ce25f41b98998812f025c4de81a9022a26d416481ab1332173c16290cf05790b1608a81a90b3632da15eccb70ab215cc2b688f1134606cc0c741ab812e04544da82c9035226f40d58f89057a093447842bd8352045404b89b9137906ae0d48cb706de0dac22089a3035606cc2c088f0835726d40d48cb70bee205c0d5897d216e1f343e288790c8a24aa0d5c36f06d20db42f7903f211a139c29e892b02d2064c17f88a11225045604b811525a6099c45382591359045604b80fd133211bc4b3837308d625f204bc097022a06ac07e846b057a0b14237863504f90b1615e81a90cf203f422b8320857b06a433c836f06da0dac96985e32176099c6668975113e203c4cf8467211a175c16285fb035e2614491810504d20d0418190a50dfe13b485c890a84fb25ac4ce83731301099e18d831e812f04540d580fd06de0dac1a6846f012e07b418f8b8d08d6133c85c844104ce14b492488e310c2257c48087ff0bf606cc15e8175020609f2133c96f11d221ac4c68907100e0d0c2fd81b304ce0af48d7810320b9133e08a834d012e06ac23780fd003e009c1b5809516ba223c12388e2869b06ac0d4867911da11ac4ba834d13224b4c126889e869b06a433c80fd06e60c862378960812f04540d580fd0066007c013803108de209c41c831b012e0dcc235883a863714f427042bf90d60dcc432421186de0dac4af8441111d06ae0d48677108d05ce0b9856d0ae6268c0d988f082e706ac0d4836f06d614044d181b3035e23c44418f88822b05cc00f8031022a42e407a41158422036418d81a90cee0dbc1b687ed0892117c84688131312249c1638105022a1b0415f936910e9084600f803101ed05ce0d4867702e60d34108897909263a42108c1a90cee084422f890f1312204c082832088af26441b98974869b0d340b990b908d60c6c07e81a9003e0dac23784571d22399c67d863b268e49221a6c173069a3a4222bc31b1202255415e845708ce1ffc3828957212246d21a6c13b0fea38ba0b9c173217206a433b821112f2039c869421186d20db42f9844c82e706a40b9846b029105ce33b890f01ca434a0a4d1ad1206039440140fd83520da40b9834d01fa08440a484cf0c723f5c33189bd0c7639b423587748cc705cc0d486390cc60da47eb834d099e05241ee80310cda244c189881701ca398419b82db025a1e9a331c34d0c72133c0a4817303520da44a788fd1fae18ec73680e50ff518e607e85e1099e0524108834d02e606a41ef83cd06d20db41ea86550c9a219c22681d1017e18e43ba89c50ce61eda31cce711c9e39ac9528d92899f0524158421181fa42e400f803101ea133c10888fd129e03f41a6817303520dbc1b4836d19f20cdc84685e5126a124c34844cf81fa0a7e2f0829f217908461088149003e00c407a817303520da433c8fd7035218ec1a6831b06d239b440f88fa84230d340a4801f006203d41b48817122603941898e610f8a0cda0a4d0b901fb05cc0d480fd0b3a32da07ec34d01fa052449384cf00620f74098836910ea047c5cb90bd0bda1ba20a4c149099e18e410887d304de17b485e4639829206a433b834d01fa24ac01883dd02620da4766811f10f10526018834d07ba03f4098817303520da4331894f16d63f5c31c863b02922172331c94b099e05cc0d4884b217a17b4438421184220ac2267c1a90cde133c4a381730b39133e0d480fd0fda133c338892d0cc60ac43e94663835219c4018834d07ba03f409883690f4a08440e844cf83521fb4018834d07ba03f40988173079a0da400f84cf0dd20cc4331871a8dd30da41b686e90c9f17ac158844c899f05cc32a40fd82e606a400f80310f8a19bc26787ed0c56193c91280fd0fa61c0c4d444cf83521f14337834d02e60da400f80311296251c4a98669129e18ac327922511fa03f449a85d301da195485582fb065e133c49e86ef11751c6e05981d08293246408f82cd02921c6a3f6c7ed0cee19c44de47a584de17b485e83cd06d2007c05983310f4a21f2108c17303520f341b4801f0caa0cc4145888b0166084433888ba911709bc2f690bd079a0da400f8331051602cc10888d490e30ac41a6817306d20db43e988fd0586))) (q (q (ReplayFast.packedGroup 6 0x114e31982f687bb2d4c3ac86bc87ab18dc99343cd807a019c1b2874f04220dae3a7836b0e7617ec95e436f8c0628f21b6c03d0ea21d3c3a986530d320dec1bc808902d61da2190c09b07e60d943a8874f0ea6194c828873b0d32262c95e83210ac21b7a1b5c09b007a019c1f983a706ca1d443a7875320a21cec34c898b22ba4af48e6808903660d3c08481cd0dba1c4436b879909de12cc1e491ef08f605521b4c50b013e0fcc1d3836526da3c721a2c10902aa1b5c3b38452865712b45ba9192862706ac3af431186ba098a183d2cf25de0d9a180d089259d0bd60e39340859700fc1f983a70c1e499c9678367167a1d3c3a985db086a12b439d869909964734267878d020a0b2c8a242cd87e60e9c30792cf06ce2cf43a787530bb612b40d7873b0d32132c81c8b33099e1e1408285f685931b6c86f42bf828a24a2158c6430a621aec8c1429f8b72122a13ecb57037249ca135c22b039607bc3784243834606840b185f30b9108fe288822b26362572108c26b04da19fa0dcc1b90fd506fe0a684030276414a0dec1bd14ba298c1278a66837b06f452d825114bd06f6126825914c906ee0528489110106a693483bd23b105ce215926082e30b4c0c9829282df007c0dd81bf0069052600f88ef0dc2199208fc2c7068a42ca08bc3a720d104562f1844524c103f6615814118a503ee0de823e803f007c07e40f5a41241fc87f409788d203da00fc01f012d03be1f99171230a0e42059c03f1e8100ce0db857c80634dd472a402d81d2174a013c9a124cd007e0d4802d08de007c07d85cf1e45007e013802d01f603d400f8f230351007e018801f08d203dc2f683dd006611bc33181a9048605cc69e80ef03460a6419681310166045c3388813124e233c08a8994822f24b440d88d5133a045608f80e702e2388a07ac02d08d203ec4a987fb126a11bc2768465127204144a588af094a2172077c8ab114619c44464027805a03ec01380f50c5611a441d882d106a1f9c2ef811508fe42a43e1846f108e090c07740f5805a11a40a480270c56185407d846f035205cc05980f5129623f448c87fb0ba20c1c16692af08fd03d608b897701ea19c448a90af103503d648789270bbe224495782cc816721d442e867110f9009e3fa802d003e00c401380b304e603d4234816f02922e0c5bb88290f3905be018801f01ea09cc41d882d10861f9c41480e9170502ce016836906d60ee407d821103523c8c12180270fea0f3400f803101ea05bc2a080b3066622620b7c031003e00b407a809301f608440d48f230486009c91281490b9e0ccc48b816e82e726044bc8671126905be019801f034a05cc0b78e38804f06a407d827104223c8c12187f5005a0f3400f85cf0166009c1a882f50b3a4ddc3258635056205245bc8b5502762e1a013c2710422009c1ea80bd05f20bdc06282b301264ddc96f937b0b5222ea108c5ff0bc2216a0b9c73f12320c4447c4117822a20b418088f8822b0c4c17e883081f700c43008625059200b41b4836b0772007c1d08d3d053e045430e80fb10b60cac0b986370a4e05bc0f6827d01be084426386f5022e25bc40389070e5e13ac074873b1cf647ac6cd427d82e6180431282c910b60cac2938031003e187407d9377104a052444e80c319f50846018801f01f63a6c0a48824822f149c02584c70a6625bc4ca8897100e263428284b3068606bc3ca411586d2007c5f981d70a460efc9298526805b00b41b58b5d022a007c013809505ae425c08ac21103523c8c08b8211022a17a43314243909e211c338883482a7011488d4117848609f42f5802d04220da41b6836b16ba02041b7899d132a113406c8807057e0b3c0a987cb2122045c081886a86df0dac016824304fa2f9c22b83df0bd6417c1b7836d0b9218ac5ae83dd079a0da400f80270062113489780f502621b4c0598c0f04124c54413445786d6417c2f5836906da00c49bb844d24924b1426343df9f3e0e8c7cc430d84624ab215fc671127909f61088114848700b4108827d0dca0c3433881a88423025c300836906da1894164864f0352090c15f8211005a115c33d86e485930dbc1b6864484870afc01682430c3a0c3215fc09702e6090e154919a842309cc0168097048642f430e81730b960afc372830d059208444b788e5049223042a085990ab215b44b881b326f10846016821106e619bc8578690842317b41ef83730422240a1efc66f04230c4c41d8373107d063e0db823e82e717a485e402d831e258401685dd12c900b6016896b02e60a7c4b3402d84220b5c016909712cd00b60c783df0422195c4b083cd0c6e13844ad854d0a5625844b584f9005a257c2ae902e8bbb06a433d8930842324c4447818f04b225820c7c18f0421173e2a0859c8423223c498817312ce16742a08253117d063e0c7896519da05cc4b3418f82e6259c374895b1262173c0b98967035207041088273059219c4306896b0f821f0c12190bd214242a447185ed036624040c785dd0ab222fc2a085988dd309cc2f481a9217a25ac33889308dcb25e44b2837313291a463ff8373100d19be2f485ed120d198e1b78cea8c8b09bc31cc5ed0b910c4618888b48c6b0da400f836d006203d4226461d8bd642f22fbd0870f0513e61b7836b005a13e22ebcb951a4a07dc69c45d38ba61402016c3df003e) (ReplayFast.packedGroup 6 0xfcc02480c9013a0d942c9935d02b74dd4307919f259e0d9c3a8874f045a130c00a90510e76481435c90f323d21db408d4155a6ba390209ac00b07e604d402484350b260d9a09ac0271c5e002c09a83650ba2044209ac00b0a46009c06f8135018630c209ac00b09c201b423d802707e63d8c72b41118b260c02083d15d131647ac8f4834f036604240aa85ad0dad002e0058107022202fc70681690ece3dd2088c027020e044405f80c318763184064815b190104460618c4e820f002c013912b01be041c3bd92931b5d041e23d81070092439c21a80c9026e04d439787351f52413c35f9073042a24bc078833b0935041e0138e9a8017002c7718107001606c408881e3017e36fa0d8c11103623cc40f1c09d00ce0d941b691708363032401f84392526053492880e7165104460138e908017041c005803f00ce044487387390d362fec0444111804e38ba005c03f00ce0fcc1b2809d0ba6439c21a80c9026e2e6c5c0872f0e6a1ce41b390c5209e1cec10886bf0d3612dc4978391071e002c311834b03c617ec2ad81b1020a044438885168ba7174c181c0bf0605174e2708f1c887301b42e94107817e041c0618c3e8607009c6cd41078186041a0adc04908ae01b404d836521ae1aac3568653002a1cf4907837b02b2056c21c91ea820f32ec013810706051dee71890e71dc91d9e01f890521ae49441bd86ad20a2176c34c873d0e9e0bd4901426d9eae149c4618de8820f435c08386ab0ef6311a083c159009601b404d836521ae1bd435586ad20a2144c28a8653002a1cf43a790e706f209b48f490df1662041a181c30318920f3694990e686070c0c1b5c90521cd0c0e71b8b7b08ae0dac8b84027804e030c1d0838926aa1d92013c027060602fc70640278606009c1e685272256157c3b383eb017e1f5c06181ed132e30fc6e984c11b661da21e6c3cd0abe02fc0618701187d1d9e05f8de88c2745547ab455f817e38721e6c05507da02fc36280c31bd2374c0f68997187e072c0ac84c1007a459c08b4303804e0c0c916874f0643414486b8f7a860701b486f874f20a2435c8798eb90ff23d5a165c527059601b41f984110db61d3c8778c8485973e144618cca82eb37740ff8dd2804f030c0ba83cd204232ec1b880d901be184c0138e0c835f4c7c8b64175879a0dc406f81af1c3a30fc2c98175060106be1e6837107120ee41f983650136157c01f87670b2e2f3c523860f25022cf434592cf06ce123c0d785fb085a1ea4181832105951d9e2ac83010dff16542c990308abf331c9ba8c84879b0f3489580bf187e149c3b3906a879b44ac2af83cd00da149c65d8f7510a641aa2afc52708ae1bfc66443cd8a4615641e685850c1e1d3c82882cb21ae32121e6c5192256149c8b8855901361d3c1e69051108a0f5c47b90d71906138462d42cb807e026c3a8874f079a194c828873b059649441bd898b23d610cc2af430187e6104c3a7873b239a2cf43a986990ea2194c01f921f24ce04140e783008f1b0e8c1d38c98804f4dd40134785a5ae437a3c1c6c9208a3fcc90a47138c861c4c87c4175817e0e9c06c861302ea0d941d385d113661d4432986c90a0a161c02a870121f21dd401f915924ce033c0e08da1180636923bacdb90ebb369c0f48dd88c270e9c1f989b30e9e1cec8e687530d321d4432985870c26379401f837906f6487c93385db245e04140e7875c8c270e9c30989b28ed30cac8d047678d321d4c8b84761807e2cf493381cb0e311d7e3a790510c83435c69a448d842e4b5223ec601019e11f43e8908d064e107c47b432b8b260d941f9875122aa142c364868f25fa07d4320848d0e9e1cec3a886530de64af4928832a8eb34dd47ba40279ea6009c640473f9b56037c764471b81be3f2a38cc03f074e0fcc93381af060d127e1159155093e2532382c5110d790f761ee8d348deb1bd486b470381be3872166c03f059a499a380c03d17511bfe4618f8287bb0fcc1ee46db8db6415237ac1ef045229b4355457b847a15ea378cf5901be3752377d3751ded1ba636f812c8dcb14541e44027807e164c01346e181be4d7470746df803645d2142d1df050a0ae236dc6db13ad1b762ca8e748653080c13c863f06510f5628183d48d7b02748bf4345a6260f2211bc58f204505d6282858700da026c1f98365136617448cf936d0ea21d3c11b817520a21cec23b915d068a0e3a348c21718521552337c7d90d1d007e00f8a368a6f007c29b410d803e0432331c01f20e10c6e00f831a833b007c0ce464f803e2f32322c01f214d189e00f86268c6b007c8b7456b803e15aa0cac01f03290f9e00f83e68303007c0c04035803e00d230ec74f24c918561f98b530d1218363ab91ec84870edc4844227803e15543138242828f1bcc36492fd024245548a791d50922089c0a345f78b262dca027c04f21c1177e0fb8c268bbb0c544ff45cf8b1e173a2e9d1f921e5049e11481268ba34bac4d9445787f2115a0ffd18303fd173e118919e899f4dc44108414824f0b74240814d22461aac36786f3099e049a2d4c43506c61dc432983c90936264c281916a8b33050c21a84968ac307c42aec7510e9e1bcc828879b001a41ba299c5930416190c92f452b8f8e1d3a27cc3f309db222420944e1829a4812267c01103c911fe960863f1111115e3e791870d79)) (q (ReplayFast.packedGroup 6 0x1b921e6cb531a650efe1f4887a871f07cc6344345885a0d121b4cec10ff222721a7d0510fc5038e29380e30b2a0d3c0058d8681c70da407183a3077e0d3c0058761071e30aa1c8c1ef18410e3e071860f0e9e41441a7800b0c820d3c1c6c00b0182338a1b4c00b01c60d3c1ee42f5a43a1a7c3a886a10d321a7439d83a324161a1c2ed83f3008a032417a8bf8869f038c293820507460fcc394430787460fcc307874f20a21cec4c591eb045a0c1a1a5c2050a4d0cee8f78a88822f0264402861c81c7045c29380e325221a7482887cf0d4a1a245a98959190a0cae0608dd281c7045c29380e325221a7c3a883f3202e40ca0bec69f0de6238477840eb80163612071c11701c6149c0758de912b2030464e40e3822e03ac19580e3076e014c0608e1d1c1a4e2c89a842b1b364ae470a40e38656149c4ac83f3187e32ec663817d0742038a0bec52701fb0814021871481c72564005913501fa314c66180a30a32102c886847307d24a4434f87510d3a1d1c35286e7040a256402183f306ca0e2495c926521be10ac2c2837f09824e7c32b8c85094e05641c6817d01c6438a08dc3f3074e00e4064411781d6002c6718527018230ac08b86990ea60e9c00590df1af503ae075811b0a4e4a4434e905121ae3dd2190c1452275046e075811b0a4e4a44190869c86570fcc293804323a50c06102804305a316548d5422fa4d2391a08dc0eb02360fcc29392910086081434e91d30e2a46ac82883a10b2a435c7ab8053206244d49c5842b25723962091c447259503ae0058d7b0016361c2ca875f24c9038623a806d01360fcc1b284110f0a1d443ab874f0ea61dc4371875b20a21cec05c915d21ae47ac8f4822d045e053c09185fb09661294228859f0b561864277849509321e443cc90a1109a1de438887c1087a132407580e701da038433f841d039205e412582490cfa181c16842e5801608469528d3482e747b43a887a1242a13040b941e38ea21d4c34f86991082095440a41b1a1be1d3c38a9051049602e20adc00b1855046e0058109816a0312064c20d0bed02de9528f54808f49749a340318d6208a460540278e36383a005c031004e002c023912b204100c600580c30191009e05f800b1c1a4dd47ba800b8186009c0058031008e02fc89587031bd5009e0058031008e009c1d383a32256327a013c0472256002c0188027016e0f3494d90510e9e437c7e840b79ce2315422b811a801702dc005410781b6005205bc03103c5002e018804702d2002c05f80b7020e056c120816907e60d942c9810908261d44364865325f6439c6ec89a51b92085416581f525fa12444fe415b8ab204261f9859308261d4432990e718720cac6e44107804e30c46c9859306d2363a05bc0bf023a0fcc04d806d0422056c05b89a50a4a439c21a80490e5e0d9c2c38106816f01b40ad811d0ab201b404d83f306ca164c9ba822f045a104c3a8874f0ea6194c828873b0d32439c05b91eb23d231ec5dd8bb9021200ec083920303624db2108c06d0b9e009c7379375022231220adc593233d00c6061815b008e00c41d083a71212331a0adc0c3008e23d4013803107420e9c6298c9302b607fe23a8cc281930e9c65d40478192011c06181e387121d920bac475111249920aac0c11b3503260618047074e084402383a107360e9c013815518a61f5c0f684c10a4e321466390d704361aac0648c9282b7050c2994155808e0e841cd806d09820e9c1f985930daa3212018c047225602fc47a80311c3a0fcc2c98174806300c4023912b1f02435c828874f21be44ac8134031808e23d4018937502aa3d2a018c0270061011e0ad80bf1c1a030c29380bf008e056c0138d9b1bd230fc8738969022d06ce5a98dc6808f056c06180bf187e009c0ad81b30a4e02fc02c8e1d268e366c6ee80471ba506ce06180bf0366149c3808c430c2a30d20d9c7d703da030c05f805907d60fcc0d9859308261d443c18c44836702fc06187010ab230cc3b48db48363073c0d8415587e6164c20987510d9206ca083d0510e76041a08dc761120a16548738ea081931b8c942404783e200ec0ac83008017011c0aa800b019244ac08d88f507e63ae4776859303fe3b0208dcecf1d664dd405f8da6819344ac06183f3019211ec1b282e502360b2c47a8fa924ee1b4435790d70abd046e08d81e285cb11ec0b483f306ca0b94064809d07e60d9463d8f5900ce00ec8d085930ba21d449338b3d0d7a00540e384b306071ae43cc84ee808f011c0ad80bf1b590c060e5811704f22372172cfd70597164c8aa9212808f05540ad80c303c6149c064809d008e05648c58211817e30fa0f1c0bf1ba506ce0a1864321f20f1c27c41b18a0e2eca0adc0c30595046e7c0813716fa11ec03685cf07e60d9408d4123a0a21cec4c591eb045a12cc27787930e19046e2c98413233e1d443a7822d045e1dc436786bd0e76048c49785090a0e47ac8f484ef0f221e5c38b876b05ca046c8f2415582aa0c0c013912b00623a6a0aac0c3004e3a5c01390df0ea61a640aa806718a505560138c5320aa149a09ac52b21bd00c69ba8e588017055409a800b0a460dc4018873f26ea3ada018c52301be3834018816907e60124064806d013a0d942c9815a8063009c0184155826a3b8c09a800b004e148c06f815503621b846df41b180da) (ReplayFast.packedGroup 6 0x19c1d383f30d3a1a8434f90510d321d444c588e71029098601d8841074e0fcc3a7875320a21a648ed412387e61c22077c209168d03ae0aa8cc68193032405a815500160312064c0c9007603ac24f803b01de0e9c1f9852a81df1494064c03b07e60e8c02280c902460984075803b01de009c0a28fa881df00ec13280ef0076038c0b4847905e9048e13080eb007605541d183f31976051487e872881d7055401d80e301d6048c18f82cd028204ec266811b0951133608d8c4c859b0b34075431f82363262166c15500760fcc1c4876502b5048e09180eb82aa00ec0718533059a0c7c2668fcb19321e3410b803926121a5c34f80ea899b055401d80e300160fcc09d84a9074e00e42ad84cd0e29156e1d3803b01c60fcc10b918d261112a60f48c5c863f3f24712803a859b14cc0aa803b01c60e8c02282cd063e009c10b89210e721a6c9848cba863f00ec02283a302aa038c1f9813b0e5207b449087390d364c240f48c64859b00ec18f802704ca12a416683138b2a4092166c067007601141d1809901c605a41f9836508260d9c9618b3d0e9e4bcc2ed85fb0e3212b439d82cd062648fa254c155007632040f984a920ed0c7e1d1803b0db20c7c06f8d9c863f00ec0aa83a30db20fcc394845704ca03be033803b074603bc2fd831e8a67098401d83f30a4a0e9c295c70910e514960aa8c9c89531654660445783e63122130cb4d0075055601d811107e6115c0aa84311ee905560aa803b0222164c106907701c6145c130445782aa038c25484570a2f0edc22388010a2e1e3c0c986de88af0fcc01d8111041a164c0a2813b20ee038c22b84310a49115e01d81110b26083483b80e301821d7207ac03b07e603d20aac03b022212a41f981550862115c0a08f7488af00ec0aa811107e610c472c415580760444106815508ae45f228dc20d0d3e02b400286f30d924bf48ea830f028d13863a891ec8953044401d820d015e115e34f875102220fcc8f6412380760fcc1d1812285cb1a7c37988e082b7164c10686928247011406441118246056c01d80e305ca40840888145058b145c1458fa88223056c088803b058a3e02195c4391f010b960ad81110076408474d851b058a474434e84a90655048e0ad81110076038c1728123058a3d62172c15b0222163c22b82e4893f3f240a28f8e82b713840ad42c583e602bc34f875116c1056e088803b01320d940ad83a31f92163c7ab851106763f3a0adc2c5093e056c08880e300760fcc21c85259ea604ec0a28eb303d23d1224fc03b008a056c08880e307e6163c1b392c30856130400e803b07e601145a7820908723d2a162c11100760fcc162849e89df10e472c449f9eae10e60f988fe82b7038c12184390076127c0a08fc90076010408883f30746056c5a7449f822200ec1f98e6f0746011424f8b4e8873038c1218438893f07cc72c443982220b1424f8fc90872098224fc2c50076393c87280c11b250b1601d858f0589048e24f8fca822313bc08884e10076149429581231d8514ae810803b01c604ec0f48eec8a4b13bc08884e10076146e74d8141204113be277811109c200ec8728f808a2f111c07c44ef8222138427744f98c3626bc19344ef81823872270c24301c5112e44e8141167d110e49d844b088644641f484dd0d2113262cd90d4896f15342aa858503da1a4a252cb5705162d0a172c03b05ca41da24fc145028204ec7d48e7103d23b3a24dc20903e63d3223cc20903e63d22183c5951fb50b960f986f082230b9408883071fb510e601d8141227d0c1e1f990170e9e414486b8f5685cb044401d908b008a038c0b48307049647fc4c5415b83e63dd2088c2610746030408885951c410446060803b008a0fcc904907706ce1d44215869f022207cc6e74111a3921b640f98d8f2596368a075d2571ea503862fc85fd234502ee4848469127500ee00580e1017600ec6b983a701d61564005815b254a0444695415b874e038c0b4800b1a9e1d9c69a40e1801635cc01d80bb001608440758371074e156400580e11af502ee05d82e5007502ee00580bb007635cc005839d001610e41f984130e9e414486b8d3707e6104c3a7873b23d241448ae90d70eae1d6c3a8865301c6002c0ad8d2b19de11e46948d3b253a1294699443987124cca0adc00b07e6104c3a8874f0ca6414487390d71a5502ee00580e31856360c05d83be8077056c01d800b1ae603ac2ac80e302d2002c3b48d34871b111c982403b8016360c0eb815b007603ac2ac800b1a9e0e743b0403b82b6002c6718d7301c60fa426e8997001633ec075840b0146038c49d8445087e0fa426e899700be1464005803b16de0e342c2938d0a9a085c3138650871b0e9c071800b167a499c27581c10872198c20580a30856146411385c9042e122444c898f1af5056e1c6815a88f30a2c90080f9005e10ac97c8b5688a311ec98b40eb801603ac6c2441185da04ba075c0eb001610441088d82882310440058ce28823002c1f983650182056c1d38d83179e46843a887570e9e1ec439d91cd1a6a127c6bd40eb81d610442288067074e002c2e78ce288a311440058ce308ae353a228c0e3001613741df8c2a887b006c91944398a364bfa208c411001636146b9800b1a6a027c1d385110f0a35ea20ec51118191046060815a82df05bc40e43dd88f2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a22207ce3d25723c6a1ffc053076e10fc9c542dd85ba052a1d3c47517450c963a88771126d052e0f8813d064a052c38e439388ea050c207436985ba29ba14cc3e9053217cc26c9230865304f4346431f8c4e430213ec67114ad03c621a82790fe203c2113c14306ba18fc8cc8723065107e602180411c7d05fe09e8d06823700f404240f58a4e010c0028f6b01d743c492b40dd819e445a042c1cb24da214c35680dd0109032625d827c809b0014800804d0192001407580f50a4e3dac00281f9018632c207ad12b01d701340648005023603ac29392910d3a414486b8f6a81d74c3c743814121ca3daa026c0c9000a013408d8fbf180e3daa026c0c90a3200141c4912b01d64004293804d1f3e03d4061876481eb00147df8bf517e23dac101804b00da0ffc04d836524da08a437a81590d561ab42898515002a1bcc329873d03ca0de487391e905ba10cc21684fe809b00147df83ed00da0e2410d93470aa201342608cb10eca055407a40eba256032400283890a4e03ac6588765020f230c7b540eb800a40542c280c900da0ffc02693471f3e080c1ae8f6b006300c493640c98192041c0028365071203ac1d08369226a24248008e031d0e149c113804123a232c40aa86a100ce1a6418f817e86d303ac002838906561d92075c0c9020e00141c48e0306d2089c658806701d6441c29340eb820e001465880391c06102c28c80a3221a11cc1f4900101924c3c26e893b01d63dac2a6842b0896495c31b9074844f014c1db83bf271610fc11343698a46041c00290010ab23efc0228369196243ec7b581f324ae482c48e911d0d3a10cc0e3873b207222f49224369800a0cae0608e02844f0fa428c840b0cc64b94903939f0c5e453424540c9820e00141b2838901920e8470182270a4e010c94886a10d320304658876502aa019c04291351d0e0c7e06e8f6a844f001470180c907420e2448480c10ec903261398107000a40047019015063e032429392910d421a640609069196103262058519014644342398bf7261e090c49d80c91d0e10ac10b814123a2089c7cf431f800a4004291855907123efc02286d91d0e030465883b900ce43ec2938f6b03e6495c905891d223a1a74350842b0866071c260873b0d324c0c81c90b926620e4a113c6a30c7e2ffa064c3e90816028c26e85190aaa189c49d843f00be42d40648226860707cc55942f5845207bc5c94261a5b609820b3c48b02ce109c01a42cd83de08a4535429f81d641ec49d4261897a122c2dc84e684ab0344067848a82473c142be4087810e23ba083c123020d08de313829f0ca107ae052914d07cd01de0b1805b014601dc99f81a501e606ba0f1c1db0a4e40046588e87202a072c0a1863f13f5056e0b3803502af109c06b415597f632c20a3c1f104063bd2091c0bf023700146b44107800a380a07ac03f107a0dea064c2b5121a058c25f84f5232e069a043c2af0fd624fa01dccd503e2335a005cdcd03e23e7a002c03b000a046c0058123010d002e0059020810f00ec002808700160e9c1f98e9101920cac81740c98016032407184dd046e00ec002803900ce0e9c07180c900be02641f9836524fa1ee42098b7303821d443a981ed03461a640ab8106810f00ec002803900160e9c1f98e91010e3e841048714810f156400580e3019203d4043858501d64082043c03b000a00e403383a70132038c0b483f306ca49f42098b3d16e6071c3a7875303e61a6404380db0cfe12d418140f5800a00ec1f98ad281d7146410b938c801700ec002811b01d603d401d80050282002c1d383f309de3a7207ac00b000a0e9c01d80670f72078c91b90df2051002e002803b023600141d383f30076002c166884104c20954209400b801603ae07180c9261e4ca401d800500720e9c07183f30f72104c5b981450ea607b499c8fa8801700ec00280eb0b0a1ee400581411cb103ae00283a707e600ec8e580e30076032400280eb074e0fcc74d893b07d21464215938d03da085c42086a30896366c83980f481d70e9c1f984dd23963a6a005c03b000a00e41d383f303e62dca002c0e302aa03240028cbb001600ec04c8c850402142c075869d1336330a075c0d9015e04ec0a2838d06d100161b283f30076055400584e10d3e07ac34f82012616056c0578005189e05142c981468017038c064800b0742242407541eb9892056e02091d126163202091c0c9261e038a07ac5190cc6445425b400b8246055401d800b07e60d9417a80f502b60834056917d000a0c7c0f58c65027623ca0f5c09911ee033c239812b05b60e8c28581ea874731e40a28c80863f055423c803a81eb0bd401d831f08ae02b48be8005093e038c0aa80c905f600ec1f983650b26482407a875109d6051c59c8c81166e0e8c09d8c64893f055401d83f306ca164c90487510a36312222bc20d00750c7e17a803b07e6056a17ac15500760c7c22b82f51f52051465e4479989605146274457965602ba18fc1d70192055401d80e3063e0bd45a58c8703e645f462a8cbd0276319447b84f9079e135c4cb43a391ee13e41f084d725fd0bd618f80c902aa00ec07184dd07d20bd48be899702aa314a17ac0a905ea474492b8c80863f03240aa803b01c602bc0558041265e0bd626e83e9132e115a083c107010d095612a824b124a1aa44c542cd8076) (ReplayFast.packedGroup 6 0xea40ed8585007a15040bc81b1a4860b7a0bcc3a9007a072c4fd92811bba18fc710416580ca148c0eb81790a320fb40d8816509820c1c2f485f10bde154c46881ed05120d3a183c06501420fb489484070a32481c29181d702ca2d1425c893f029215e20b2c0650a46075c0bc81b1080e146490380a107da44a4993817702ca2d142f59165060e0d3e7c78fc9028639ba183c03d0752072c164831305bf4a0470642c9875207340a190e7120a37720e6cd9b039a3a5a0d8c51900ca02841f69129091206c42a890c9175509b61018dda8363101c28c920700ca02841f691290a46075c10781ed02ee06c4260891b04da13cc5a285f10bde23441448bfb1f9e0fd4411803d1bd23d5c7378063010909b6203812306820e84136828997f61cda0d8c17700ca101c28c920701420fb4894852303ae083c9938165168a17ac2f6916503b64b1c1898307039616545da89f482cb101c27984bf02ca048a0bbc0bf00cb149c032804d02ee3f820bdcb45225105de0328d69041e03141078065040a32c40bb83e900ca400442086a50d461b9c839817b2012019476c813b00f6010c1078155080e14640d882890b0a26dc83e42898a9a130463141b18c6e46620bdc06517e605dc03d820f02aa101c05e822520fa16140bc417780ca05dc7df417987620fa42038519240e02940f5910d0a9a0e0c1bf80170bd6077c2798b4482ef01946b48065041e32c403281771c06081494880630d4a1a74344905105be3daa0bbc20f00ca05545d3807b080e2fcc800820510821a9435186e720e605dc1d0925b2476116422d900908ea13847cf928b1d0e21643408497092a130409d86371db2186c05e85c9227a112414486110be905de10288410d421ccc34c86a50dce012c9279055172210ac0068e8702ee09dc07c40fd98ca324c0928c8481170fe4031803907521b6491c81b1225a1d3c1a7928080cb149c1648065073a022c10783f525221a7c3a890171995022e0bc8065073a0fd45d380a30086148c0eb87e1044a03f41d083a924b648ec42f856f03964a44102907d0d4a165437384070a3211647c28fdb02f60fa488684c10116122c313854c873b083c661817900ca1f841128bfb20fa1654815429b87d21532032cd7302f2101c29181d7041e146416480a3174e11e403283a10752496c42f8d4f221a44d467d808b1a1a04dc3f08bfb03b6361c2b7859513ed022e1f481eb09124372032cd7b08f205e4164820f21be1d4c34c875107ea00f45fd81db20aa022c0068009001e01948f7829b1a9e0ec41ce853285372db45b486530dc60de41bd8433085a12bc69a81ef07ba05dc2d886cb0535156622784a68a6701ec203885f14fa15bc05e452b828644ea23cc20f1855115e31f817486db04f43e3417982f201347f44179809a083c22b836d02f20ea423c8ff082f305e40268ff082f3115c107836d009a05e223cc3f501f905e61fa80431f660fa40e59291040a1a9438a86e7074244d473d847908560dfc260904701d205e21b6c04d194d0b2610780c4839b0b2482641c5829a454a0b5c3a906c600f4031809b21be454c3a8875306da053c0a886530d3249441bd9203085a07340e2816b0d05149616981d88a2b01347f0420f8182083a24ec6570939144e22783b510a113fe1da928289eb208493244b7840a46aa24ec22522e5103e36c8e50841f030c107414b9f3e378c4d88f511f8a3eec763822902950a161fc8d8c82cf059c24584232601083e25b8075076a2144203937f06821274107840f17e60a146b4900120124acc743440f893a103c7df420f893a103c7cf8fbf1ad2083c7928f2f1e4e08245d6420f841e13868009015175a402226bceef09fe04e47d6449d8a46075c25b840700ea103c26b849d09c20ed4428834126fe13d41428e0d1c2a4acc6cd44f59b72379c6f7929107ea1c1c80b44e189ae12dc03a84e1076a214422784f50a263b8c80d9025029a12042ca81e08a27149c289929089f304ec92591c889eb01140da84f50a4e4094168c20505a113d629384f5086a4ae4180902a89c3135c20784e0850b21dc0ec82a108be0a1224ec4d7081e127428a85251c1a13e46ee8e15175a3882292c40f09ae12746f4851589c21454273921d0d3a3e84771901b262a1f1a28ac527040a4874289c69d06023bbc09d84ff9dde1f1c81544e18a4e0c047ed449d89ae12dc270849d036a38340228ddd1c2a112c710863f174913e610282091b6d127602281b5093a139c1689024893b0114293844b040a02ac351869f20e61d4427a85a3086a4ae47d3849d205513d61808e9e89df051497144e7840a082478144e189ae12dc20781b509c237946dc8dd91bce364c6f7820f08ea18fc6e144e1821e28c47e480ad0d4641cc8d586dd02823e3c7e7913b1fb5135e25b8075081e0ed4428844f09ae338c6b98d0d1b0e35ec23d8595029a078226bc1b51a9e149c67183f91ae6361c6bd8cfb0b2a11d421a90170ea21d5c3a787710dfa1d1c69a8495094e07bc114866d04bd13362ca83f90f8e485a25ec21d0a9d12de0268fe1009a3574293804d1bee0c047fe440f881e0fa448f83b3096b01d4254c45f10a1127e23a88b324c9103e0268fe1009a3fa4026805307d2215422b83b7206e4e2c215840f25221a7c3a890171fee11e695c8e7a88af01346ae443f83de)) (q (ReplayFast.packedGroup 6 0x9c613882e3137e281c4f19323141912a6093834d15660c8c18b8aee892f0eec1d34495957a09245784479942e092451c44618016063443b4453818a002c0688ba700f6101c05e91030ade08e418381ae85c73eb49cc8c04834b0b8c70d849f1c25057e005805b02be43b428c90a301a2480401781a70a86258c2298461034a101c04992830ade15b41ab446190ee057a0d2c00b02be14641ee81a482bf0344062840700f61f842b7815f073d11263028b3a87bb101c5d38694874f3e7c7d38fad1bba1334760436985de056a092c1251f590c1e03d830710bd0c662ca81259dde3e146658fdb1b0e00fc092414b9ad213847df40f3959a2b6c17e8ae681a3101c28c9207001618841b4826f051e0c64881839d21d60e9c06380cf01a203cc2e4865f0afe089443b818d0126153c31b814b07774c6498a8ec102763e820a5c3bb1f3e052c51d835d1c123b7c8fd900e87770eec1ee902506263e841ae8a3e87bb05d48cc85950ede361c26b8e2087773e9c774902b20360b747bd43a780160da428c839d00ea016c43b8183031a00d41e98550873b0c641cad10301890c660058369080e14649038395063221da0bfc17f1f3d0c66143826f00fa0c648eb439580160da4143826f018a09862038519240e002c13080cd057244f427b857c84c3028c1304033856a00cc0ee41a580b606940e981d5072a2cb415c439580ea0c620d2c05b03490dd608383259f5a09c419241a58f7e06921b4c00b240203e4011846909510d361388fac865311a41cc4033a08600ca138c32904e235e2194c14502723b9a192c6cd145a288c517836114410c660669098860b35bc8038e8d224e3f1209fc13f1aca050c67b413f828a04fc741417fa0b205fc6b242cd968a04b2156ccfb1af635cc1d38d4e81fb226401882ad273630ac64e837501f90ab61d480832106270a018c03119250aae5238a390cf62922138c13d1a2509a602d8b8e84c3016c304820f857201f484c41e38f1634040a18d7880cb019454a834d15ae0c14570417782ee0b847ea8fcd1cea07361fa91ca82ef36046aa8c2f007e2f22093ca4b140a0c6451c410796160ab459282690cea2c32032cacf152900c61d48f8e8017002c01885148017083c0188cb10a4e00c40bb810700ca002c9a38059002e049c10d80a107da44a420383a110a2108c130848b0c4e2dfa093c0650016086c4348031041e05540ed9347003601640bb90092576041c1d083950682378c7a8823d0599002e293806501420fb489481cd08a6083c1388177024e00c40aa81db080e4194260800b0742493420f848b0c4e00c47cf820f03c5004615088b6801700f47cf82ab0016480c34b86cf0022051c794400b9f3e36a46e6800b06d10aae01e81ed0556480c79486970d9e004600881591ece3ad41948f68855737fc6d492191b9909c6093803102ee3e7c107815503b60e748044107820e380a093c065039a05dc14481ed00623e7c8048e031ed6049c76c41cd8062083c0aa81db02ee0c9403287d703da00c47cf81cd04de09c415482ab26ae1fbc5b88bbf17de08f403084030df229d417e8a72839b146420380650d2a02841f681cd22510c96018817720123e7c107815503b60c941cec03d072a3eec6f18f511cd6018c2018143104602121cac03d06c6380c7b58e8700c6100c042432580ca02841f691290912015432382f305420372183c461073d0b7e1ae8595106d0b26325855484db18cc17941cda29a4192018c0310a4d06c603186da8063083c02681b1194e083c0d88cbb041e019401881b1238a02841f6912908e6086c43485191996165466192650ea21dc43298c9d18a6264c21a84c122d212520d8c06500624714032820f03620c4c92180bf1f9200f41d482de8363019401883ed043621a428c80bf03622fec6f483f900c63f6c2ca82f51ead06c601e83a9039643340d884c106ee1cac2ca8e1a8363155431b8e151b3610d40b54167886a3962018c03102ce01341078ca682cf05dc0188065041e01340b38f9882d70c9486f41679fd2059c42a803d07da1f5c0f68f6102d613046fb806303962744936416b807a265c923839b08560e840b590df131e1d4c5fd81430d32480c6ca416b918637d20b3c7651ec2230c6fb4165838a05aa018c20f006205dc6498c3f07f2332c2ca84cf045232120adc7d125620bca03fc07b10be11941cf403180ca00c40d8806507da05940bb803100b244cc28c80a12252101c83284d902b601fc0918395249a107c245862f0afe089411e82a10c4e22dc0b385951649059e7108e9f20563bbc8c4902482b7101c0b3862f076215e49c78851229204340ad403182ee059403280a107da44a4203826d0b0a08dc1308b7f03da0734018426d82ca019405083ed2252101c28c823704c24c9a113c3b12475059e203816682f327dc4f789f113f219ec910416582ca01940bc81b18fae14f4832417982ca161403280a107da44a4107817702f2089c0d8834e844f00f41d481cd03da0a241649243250209b20e6c3a9007a072c9408e211bba0d7441b417983b616140bc8bfb036200c44f581cd04063e320e6cfdb1f1e39bc1138fce83630a24018c1ed1bd23f6c7c78f5707f2018c1ae803082f3161401e83a902f20a240d883a9007a1cac2608b7f0c6e073421a83bb24190a2602a86c482f3) (ReplayFast.packedGroup 6 0x4fc0bc8545046e14da0bcc0c51f3e01ec2038fad0b2a11bc03f80bd0aee2c9209fca39140a095c523402d8146101c28c920709b618845a2812f0a6e49d409687d1005a006c017813f0bce064c083810105c627ac5058259140504fe0cf82d7020e0404171851d1f5904a628c84070016188400c84db240e15242918b8b024a0f8c2a3819b0332062406280a300f6198c01a8427091618bc09480d7054a22dc1ba4129818a146420380190a92198c00581890146066c03d8035084e188426d92070a462e2c092848b0c5e4e3c8818199032209840d7846305b10496052817a8203078c7d640d38a8214fc18f81a0805b056c31882ef271e170a014cadf15aa0c24583401f80364bd200cc02d003e14fc2038541001600640198051005207549b981a70056189c83d809321d633b42c2863701a603f609292e681a7034c07e84af05c503f64df8a0d13fe278c2ab8a0681a73e7c7d381751f4100ce08080c4805b006400f802d012600cc03a8851089e002c028802903aa4dcc20381c101a622640528f9b06d211cc8c781ed01fa04962258cfb028635ca07ecf9f1f5a3e9c2ca83f5082a1d5c3a786fd0e8e097424e84a681a7002c028802903aa4dcc03a90eb01a6463c5e18369210a0c2c1d340d380162144676802901a6421408581810cb6488441740d3805233b40f6800b0a9621442278637080e1464052818112c6189c094847320f6034c0ab814b04e20c4c24c87770d4e02bc1ae8d8681a73e7c7d68fa704e216540f089c714a628ac8578a4c806701d40498851080e4a0c00581d50c9e440c8f8402d803e00646768029080e002c28c8523018a243415a807b0e5a034c44c802d171600cc169830b1f3e3eb42ca8a3f14a619c48cd8a5681a7002c486872d056a33b42038519240e070431b80290fbe04bc112823908e6463c314919703da0a7c83d80d3074203f4092813e82af28fc51a82fd145504fe0a582ad015e1a8c34f90730ea21264189841681a7034c0ab8031027e112c1a783a91855055e07e812583c60b7c09f40fd9f3e3eb4128859524f1034e0698031050e052c1ae8270806300c47cf40d385560a3a016c0a30a96055c0c04019803e101c005802d0a8214fc0d090c10c4e006401581a2805b002c23084070a32481c00f80290016188406291030e5a00b444c80d307d2152c0d085e70bda43042e08625089a15fc112812501fa0e841568179165600e4055869f0ea20824128c9d71f3d05e65058c73142103f644c812502f2034415580fd095e052a069c0c5003e028c203851912c6002c310920722061cb411b802d825e04ac243862904ea18e421e401f803e002c014802d01a60d8403a80510522060c04983e510a2091e0858034824f049c50a824713e1034e0528029005a179c1288585080e007c03a8449001643ac25f829105a6060c049829506364a0c42885f3067e15bc2b680d3156609cc13f8323062e0dca13fcf9f089e3e9c1fa84150e9e1d1c13f84d7092a0dce5808aef15ee0dcc1a74495892a19a424b44d7894e277457c847501ce399224bc9db15fe2bd407383731cc11256361849484ff092413f8ac30ce22b1a13fd0cb0cda2b12139c127148a290c3348a40824f092450e8677143d034e7d682e303c62824503827f024d00b6069801f0182002c1288273080e01d422490eb06c2024c94188510ade15b422d91d706ae0bdc2da88d700590c567d682e3062a060428e4315862a2122016c02910a2117c0858899001600b42d28181156612bc24b402d82d23eb4171802d062a06042ee8a02862b20ac18a883281a7007c0058251080e0d8404992830ade15b406940ff81fe2b94565830f15b1034e02880d316fe43d40d340d3814a09cc20380750892150c0c091290252034c266c35723ad0d8603a800b00a2470a128c00b0a9e007c03a805106c2007c005854f00a201d428c854d0fe60f3c1e9802906d2094425fc00b003e118602892b486d3101c03a84490a3249d4096843d23ae0da409742518302024c0858850849f093c51f89f7049a286a127c46104a2093c4f8446193da096450a43e38fa24ac41784361831a470a00fc0c50202007a0abc1570cc50c965078a01141a0d84501410180f6101c05e856f00fd007e00580c500f6028c01485190a9a153c1e783e903da04042f3801f00f6101c05e8325020e1f442bb812f02160e7a192cfdb199640541d4828f9d3e3f6c6c38b9120490a1e0a5815f9fb60ea466541018a9e002c062807b014600a42038523017a2a340af818102020a1c178810b064a0e7c2bb8106850f14642a683e9079e002c0b4812f01aa1f440ad81070b6a3eb422681e3046700b411982870bb227142808a40805b28bc5278a59005a2722143c315046509c64e28a3f14761b72119ca2b138228a44f38a27145a17540818232841f292c82d8a3882bf10f45c5807b08a642649c882d908de3bf207fca4b14660c2451240d19f3e00c44f98a3904b2291a014c0d102be002c143828f080e09c42a0853f2182189c01580ff0a7e101c86086270052028c3158625001616f4139828707c6031494183410ade0d5c1074453873e11940ef4271801603441398453080e01d422480c121d6057c85c828f0c422e24230840700ea03641da928310a215b422f849704e22acc1dd84af86ba07c41048a3b1a55))) (q (q (ReplayFast.packedGroup 6 0x136c26a80510a3204a493981dd15660ce436f809523e60d4416680612726160c1f880a91472292c33b8a48815307440af92cf114a02a467a41dd9fde358c7dc91271d0101c6005801909ba01347fe807103da085c03b4071809a006400584dd00b601bc0c384db09aa46742c281e1011e064c0c281dd1ffa014455985a5032a0cf40f184710842412403891d7046e019418e835104e508de1ef8f8a83c7109408641e18982065c0c581dd1ffa1b7c16681e11fc23fa47f88f990776115a0f0d2731aba3fa47d991271cf507765f38bd4832f01440cf80250129061e28c83cb0a764e7a037c4db00a242ec85c92d3116e0a8c1508095004a01bc0cf853d0af5016e00c805b001602ec1dc405b8016242428c818908760064026805b02b707b410b80ff9ffa01de6ae8fe91fe23ecc5d68f9880b7016c300800b0a32062421d80c50816153c2b9807701fe2434169913881ff232c05e4077881646e405e405b801614640c4843b018a102c051890900ee00640d7804d01fe056c092805b03da065c0c38ffd1c8a150c33181dd085611c4211810c83bb3ecc9058d5c824b0b4c018405b96fe002c20580a31212146421d8019009a2f14465812500b623dc0b785831fd23ff47b08f991da6089416e415b81fe002c28c81890876242400c804d051604966ae8fe91fe23ecc9598e7a81ff002c28c81890876031400c81af009a04940ee815b01fe3e620eec125001614640c4843b121201dc00c804d16fe068448682b503ba01947d68d3f06063d1a0eec2f105e623dc2e085b5037f117499540778032002c03b83b901a311b449d4077801614640c4843b018a42e403b80d103ba23ba068c00b01a2146421d80c5081600643318543037e16d42db93950cc906fe00580d10a3210ec06286630a8642e43e293630816242400c81af009a235c45b843d05460a8433285bf09fa15f41128f9902622b8c18c8fe081a342e409f81a10b6a243433240778a32002c0c4843b018a102c0f181bf2172085c00c815b00ee150c33180d10b7216d40f0848a83c70b5c01841e1887a04aa068c00b0a32062421d80c5081606fc85c82170032056c03b88d72262034497f89830179034646b800b0a32062421d80c5081606fc85c82170032056c03b85430cc624242ff81af009a2d14235923501fe3afc7cb8f8b0ee6398a03bc00b0a3210ec062840b121217fc00c81af0a9a15e49c7857f079e13f43b1823b00ee10f4098889901fe03420adc21702b6150c331863305e607764869131151906fe85c813f03421844018415b881614642a78579271e085c27e85bf02b506be1d089090ec9068e141833483372d8c5ea8be1003e2f8a0c4c04d0032130400584dd1fc2329c7f883771f65060619a806501ad05ee7cf8d3f1f4e3e2c02283df17910436086845c82f342e403240d79f3e34fc7d38f8b003f01145e44019803e002c0bd81d500a2006410b8179178605842038075089218840c08453076a01f4428845f08b2035c2b7856d06ae0bac2e4828d0c9617d20c0c01f001605ec0ea8019042e42e484b833c82f7002c230801e80fb01d422483b500f905e60058019042e101c00f8075089201441da8851012a116c22c87a30326475c9b3926a8253075414182d881af1464903854f0c96469a019c2ed274100b6203834126fe01f200fc00b0032085c00f8519225600b40198550805b002c00c8217003e02ec89580d7098205e4094802d1f464b14319825482f3002c26d8019042e007c8958bd101ae1884203851902f2192429c8021240e44a42e48427018a01ec881819d25b105e60058019042e007c8958033233905de64d88731a9904a600f851912c6198c84d40d78016006410b86210a32029489483dd090e12245e88b4524d60b22016c12901ad007e01683ed003e0e548cd415f8f0204cc3dd80451d0a38a40df8e82803f101c28c802d0a7e481c00c85450c92192c1e7800b042e18849c78bd10b9211640af82b5121a465c8dc839908d2007c214415f879e2f144658329085104fe85c88d7034104a60af9014805b00b41f680328063243415a81dd208606dc2c1402d8a3200640058217079e0fb41f4802d0a9e130409482830b9a101c903938f0afe09bc85c810700623a5419c830506a20ae493a81d118ce0ddc77540d781ae074474a8e2b1a26449c71a4129803204960058217067900c6083803080fb01f48ad82b8805b002c00c828b042e0cf400c800b0516085c2a2826880330064895800a803300b403a800b00a20064092819323850496094802d0016014400c84db0c4204fc29d81251132101c02881770c42136c29d81250a7201d41da928310a202542b6810b030a00d42d2831482ef4b4c95a413f8252101c01680750892002c028801909ba13040268519076a214404a845b08b2064409f91d724d64b4c32f857f06a20c2c7d681070a8a0084313413f8a46075c5e582bb17da2d7c8c84129825200b40058019032621da094c02d01f211a425a4125880e01d422480a51f360492016c0330059035e0bb830480630c140af81768037006c885402d8252002c00c84db080e146429180c5014601ec881839d17a200b41f188990062179c14a819d054a035c2e084270a6e0c941718665020d00c61ce800b003204a40628bd1005a226428c840707c6028c26e830b0062) (ReplayFast.packedGroup 6 0x6340b1800b033643ac0b48093250625b42e285b70b7e19840838fad00fa067407c81010465067622681b505ee0d5a0c4c15f031203120cdc18902c6118446b83b50b6e25b4941418980a2064495a41798cce198415085b5116d0346068890882df119c237839882c70f2c1ec415f80162cd42a784d5018a11844b684fe809f085c2a78163042e44ac0af80c50016153c26d84dd0982148c0b782a1116e013c0bc8a91020d05be10b912b02be03142a784dd0982002c291866702de041c3aa817983ba0444182416f842e153c26d88b705aa0cf20afd12b042e153c0af816383260cf20afc4610189056e5fd8cc8826b0bec2eb412587ee2d3a08ad35f088501fe204807e821b0fcc42a40ff876e0452071c16901c5034e0528520819310049b7409181364e0a043c5231d590136285906c80670b0485840318b1a4d82015c09b182d006615b8018803f21547ef84031be10066159823d06dd002e005912b0016007c026801901a5007e02680190016056c291804d003206740198087001600ac7fe801f00de030467681af077224345528a97233619c4553401f80560304291804d0032067401986490c96002c015840b010e33b400f851907720ad4486919b0062049415391b9019214fc33180bd13064bfc04840c980320ee40058523009a0674019864b19da14642bc8441019217140df402b809a0064015806f01fd00ae291804d00320674019802b0016021c0c1828b0c9603140288ced1ffa008401ac08f012600d2015c523009a00640ce803305f6002c043810d018a0144676801f02d2069c01784a500560f5c2ba8123812604b4091815f00b611e2091d33d015302a40998e7a80571464026800b0032148c0ce8033010e043429f80c5003e01440d38163005619243258ced0d2a0f9c2e4841f084605ba086c087003e148c0268019033a00cc005851921aa15441e980c500a2074c09a810d0bda19442df862509fa15e2086c00b010e060c02680190a46067401980c503a6014467685190c960a2c09184410b8a0434226816f812611c209ad0d50a32069c25d8122810f002c895800b009a006404380d392120e84987816e810f002c895800b026a102c051801f0a46013400c819d0066021c069800b009a006424680c1035e05be7f08ff11aba3fa40e68e7a826b002c00f8523009a00640ce8033010e1504062816f02f201bc09a417980160064291804d033a00cc0438541003e03140b781a1178a1234196812b026a057c0bc82ac82df0e840c54087803e002c28c816f010e148c0268019033a00cc005863712120e8449d842b1fd23f840b58ff082df0fb47884087809a006404380c11fc2329c7f88ffd1f663d846ae859507ea07cc1734087803e0064005804d018a056c04341359fc23ecc6ae88550e51021e028851921aa15445e288cb07a605840b7812280b7016c81a40718a8e136c26e84d50982148c0ce8649018604a43aa81dd033601c45a293a124ea4aec09882b9065a185a038c13501520744099804500e21cac73b401f80160064291804d033a00cc29c81890a8a021c26e84c101863f847fe8fb31bee007c6ae804500e2016c8d540878a32102c3318087273d06760eb8bde832f07544a88634831701444658094830f4cfc8a1401f9fc235747f8801f1f6504d69cb8d5b1aae336c09a8d0480e316547f0405b82f2303a019c05b018601c4019805b077e013400c815b001506065838a3f061e2b7a038c05b018201c20bcc1f31ec1057e0af80a99ab233d409b8d0480e300cc28c855507d2006402680710f8a02a20afc1f30266394206bc06526c63e62054cffd067201ce037807680e3013400c8ffd00b6002c028803302c201cc96e8019009a146406b80a90b6e13f42c1815f06a201c20afc161047902a6559800b0a32155400c804d02be01be054806e82bf023c04983e907ca0144252815f030600d601a81e30e8611c20afc8190a9d035e02680190a3215541f492dd001642e409f81a70bca12ec91e8583047a0d4403293631f1634fc7cb8fa72566398a039c51925ba0f9400c800b009a06845e288cb217205bc2c1823d06a23ff4038cab301520ce4037cd3f03e63d1a019c00b09ba0064026815b006500a61ae80288067016c060804d0016006426084dd09b600cc3e2806f00b601c4005804d0032137426087c50672035c05480fe80e3002c26d84dd09aa014400c804d07423ff40af807103264d8c032823680e3025413d8073272601c42b5919c82bf180431780918b92108c20f847080e314641e5853b024501be85c88b702f2068c11b8180806700640268071006614f40838ffc8067016c060804d0032002c26e81871ffa01c4260806f0742016c049809109b613542d28ab308ca11a40af818b033a00cc06b80a983e208246964033a33a161402680190982002c26e819b09b6135428c92730672065c1f383f10aea049c01981d1015200043958d57026639da0cbc633084e17220afc19b0c2e006c16c8181067a03e4166909311320d44093407188de01be00c800b00b6013403880c100dd01c626e815a80df01c4005801909ba1304026806f03260cf406b831d041d01be02680190982002c26e80710336016c03784db09aa057c06b84a9168a1ba20afc00b00b6006403781970316061c8ce8585009a130426e80710336)) (q (ReplayFast.packedGroup 6 0x2d4c6e84077808612da039c52303ae0084005807300ee022c2c583f7012e02a49c48ce081530c0496087510de60f3204bcd1f1b82182c77c408b9e7a35fc1808e1880ef0fd429181d7004201cc03b858b0116025c9c4836319be11d417f8cd4812f022c039804b0a46075c01080770cb2162c1fa8231096e001420a87510eae1d3c3b886f30ca61bf43d890510e8e2d4c018895d163641bc2fd84b3078e05440a7806b094e13c43cb87990ed634c4049c0050f56115449b837d0b5e18dc26087110a9e07b494b408b8a46075c010807300ee162c1b1808b19a636fc08b85111b69022e29181d7004201cc03b858b07ea002c0628231082a1d5c3a787b120a21d1c4ae8b1b20de448c288800100d634540a7858b006217ec118865907ea09948d581ed04124a1c934808b01260d4c54886471d45024e4f0811f1611022e002858b07ea49a471e83b5019101de1fa800b00ee022c67385952711022e0058d8500960b4203ec3a9036101de60d83f51a4a3cdc6e28bb10b2a022c022926918ea00149718e491e4204ec0da8eae80e7148c0eb80210016498c039858b082a1d4434f80771a9a4a4478740778016148c0eb802100e6162c93184150ea21a7c3ab87b100ee002c4d2895d0a224a44695407782fa345a039cd531bda0c0478a40718016404a032cf510a2208d4888805b8f66159a017c40502b2144411a81f71d75009653d908115050046005801107da086c9a5802f020d00460088021004a013e00581070e9a0314333862d0cc2014c15782a10c5e07640af910c804b0314029846b08de4e2a008c0210022002c12080c5020e199c1a98661055e0a842da862f03b204bc29381bd066e0a5c43b8d2101c635a407a8e028023002c0178025048207b485c8179018a11ac2378467162e03e419b804f134a00442c09005086a3a2a008d0b901f2008400580050022052c969808f082a058c0b787511aba1a7c08780ac809f2afc560866d1575004636f90b901f217fc010800b000a004409683d7079e0f84243854d0bc6034c3928d5d082a043c8c04011a17203e40088163009e02a403a816e809f4b1c02d4011a5b6178c00882f8805f42e419e4021a2560084062804f00ca00bc171800b04824c3c0c4819d036a21dc830908500e2063407c834d210a418421581a524422ae2038d221152500be028802e80cb013c062802100ca0404678805102d2002c1218189033a06b495a906103aa4dcc02d4065809e0314010807300ca085c86a821702c201cc094864b0016090402888850486035c1da807d09d2069c0c0835680cb014400584c109ba0c140329061256a01c40c9862b0c923eb4080815680e3136c02892b5076a01c496483db250501ce039819b042e014467680d1256a0622039c05109ba4b4c95a80d680b7271c4f48a4d050228aa012c5951f7e3dac8098e030c1635a2010c04f00162214062802500a200bc02d8021261e090403981d503a6024c0478645210a025c1ab80cd21aa01f403b83bb01e50336369819701f216f483d4097811e002c442802100a200bc86481950b7a033426640738016008498780510a4621dc206811100e607b40c58bc5012d04462a286272191016e2f08651004218a42f0800b19da21dc206813e805f085c324817109490096005804f110a009401780fd01e600d62ca858d202500be062800b009e2214012824300420904028816905f6085c32586490252016c0e98093011e01c4264918f022201dc01a817f005e060c9998123025a03cc00281331d0d01c604981d30486014426a90db030a00d45fe860525c1016e02786490c96085c062800b110a0094121802100a24ad403b805b0342463c0c588cb178a06042328469026203cc0c3817b0151016e062805100164ad412180770e4a013c2608071273a001420a805b1ec23fec2ae8df680e313040cf807082bf4ad42064025809e17840628051001633b495a8021081a00943288629027f189c29b854b027d00960628051009e33b484b8217004a4a62088c15f02220e64085933e833f00149ce419d9ee23f146b790190c1638220cdc5e1027d0606315832d0ca105fe5758b110ce22c520bdc00517ed05c61458fa3240203e487682f908420acc935401b825a04bc196801a82bf49d40af832d025d057e8dc833308924c320a5c3bd0dd62e6494591f6824f10543a88771024e35dc67f8d7f1a2204dc8cc4127a5c604cc749813b1c65044627d844925c20e7a079ca5304fa28fa03bc5950b1a3f9403b8fc281af3ff40028d6f1ee238246038fc4812b03cc0c040779ada381c6038f6e80cb00147fe404fa25601940af804f00160254316807709ba0a6a03bc0c503da148c03b4095818a057c2918095020e3ff40889014812b019406281ed02be013c29180d100ef0624039c07300ee04440a540739f3e00147cc406582be013c06280950a9e1374260800b0a4605ec039817100ca0d4c0cd407382be013c06280950016153c26d84d509ba148c0ce866706a61974150818901ae0a5423e8073022205fc093832482f7067c0bd40d78a46019406b819f82223e7a0cec15f009e031404a854f09ba066e08381898016148c7fe82e3022240647048f711ade128c7e240958a9e4b4c85c80c500a2067c012c02508de02520afd12b009e002c0af8241018a062423081d303aa) (ReplayFast.packedGroup 6 0x2c010801b010a016c7d380971732407c2c5820905ce030465c4097808a18fc0a2859509de0ef484f405b8016008400d808500b6025c7b9405b80b60084005801b010a165404b8f7f07ee4e249348ef903d2395a042cfd3017e35347aa80cd05ca1d4202dc01b0042016c7de8ed7010a02fc6b340859ffe02147d3800b201a099c7b440859ffe02fc6b380451ed2002c80680bf1ace04ec2c681f301621a943448b531e4e085c505405b80360084005805b010a034c05f8d7081a7021406980bf1f4e07f4685847b08fd034e05f8d7e810b3e9c05381fd0412021405740cda4c6405a02dc01b004202fc6bd8021017e006c005859500b6011404b80cd07ee034c9c492e31d5604ec79840d38016025c2ca821707ee01145b092e30ea204cc34f865301a624841d480c11905034e74791c91c5903360058f7e812f011492b80858d3e1d445b0902880b73f4c7e38ecb258204ec3a8869f018205da018c22b00b5006e04280310036008405f8d651a9211d41b18d2f013e034a042c01b0b1a00c432c8021001603340428f9f06ba025c584866706a6198444282a10c8e16d414a8028810b0d8c2c686590016021404b80d71eba038c1a986610c5e04ba071cf6714ae050472980cf258a3bd406090fb18fd035e04c858d08021964005822b03e6034c02d847308ea3c94097821706a62ac204bc08506c6026404b80d31ece09942008eb517823d7409d80c118fe0e9487d91e105c2451c5a440858b1a1964005807b0812035c05e82250cba295c0428f670282394c03f80fb0c8d02162c685110109035e1b180990b1a196404b80d31ece002c204807b1d6a04ec52b865d0179034e2c68401047d0336018801b1ea2163404940a985ca1eb204bc72109023b5203ecd2d16a63462032c40900f6162c20086590eae1d3c2b187b10e8e13ac4ae839f078e1562018c07d0036162c010800b00ca18b4442865d01821f84018800516c232943a7928f18f900c63f08401007e0ea40029239259e1d3c26093270a9e07b40188d5900e74a3c696406580fa006c2c58659004201cc06086590b16019405f800516c230943a882e518f901960328b6080e7100401f83a900e60d9a049c51104560216172938480fb006c010858b0cb2001405f8b610ea201946a382e51e9d01ce58a846f08ca27845918b1d14ae039c1a190c7083101962b184eb00fd012e9a58ab0803701c4010800b00360fd402583f50b2a019405f8d8480cb10543a8869f09364872025c5951f2602fc6a98209082a1d4434f884100c9006e2ca83f50042002c05f801b2712361200dc00b00420fd42ca804b017e006c6928d7700e60304616407387ea00fc1d4837706ce130421a84a519fd006e02284150ea21a7c92b801b0182322200dc4150ea21a7c90e81ed0ca601141d4837b098243542a7918f1dfe18dc20a87510ca60ea41bd84c10ea61a6405f8921177a049c00d812f031e02f2025c0bf1aa610543a8869f009601960608ca0809700e492b8f5a80630ea4394402180e600c45f780211e4e002c806858d0096359c0618caf04d63da2025c0730062002c8068e011f7a182c7b4403180e600c4025858d0cb2160400580651f3e0d7455d865d16110196005912b0151012e0188073001630047e180211e5a002c703840300963e7c1ae8203018632d47b7806303961be2025c04b0016381c201836310d2030c7458cb500c602147b7403180e601f432c84010b1a019404980310b02016c6e6403180e601f403280930b1a100432c8231006234bc02dc51100b62d4a018c2310b1a100432c8265040a4a4495181530d4a1a740e481c30dfa1ec4828825f0062159c58d83590bf612cc278814f0539024e0498b71004236f2049c0931a36182c77a409380422d943058bbe80cb01f42c684010cb201cc29182bb1a92378c01080651e1501f6039800b1802381c6b680211e5a002c7e192910d3a41443528689040a401423a928b1d163dbc0ac822903ca448c16d86471db901ce03e80730a46075c010800b012603346e083f7202e1d443798096819b002c29181d7004201cc03e809301860fdc80b87510e9e1bcc8288ca918e22d4c64140939fa63cf470c859507f210543a980c30d3233141d4904c80fb01f432c858b00e6148c0eb80210016024c05486590b160fd420a87510eae1bcc37e875b019a0d7494e92f71b9d03360d98db681530fb410d80a926962ac41248b08812719642c583f50462001405480cd082a1d443ab874f0ee2194c37e87b10eb641443a380310ace2c6c654906f0bf612cc1e38151029e000403584a701a6133c27887970f321dac04980c31921034e069929d018631ba069c0c318d5033611886590b160fd406684cf24ca1d3c061905119523232066cf0d1e0249943a5929c81530fb410d886926962ac456088a9161209141298a8280fb01cc29181d70042002c70f859518360fd405480cd082a1d5c37e807d01a60d7426782030452098c0e580c31911034e7d28bd302ca030c64a407d87ea10543a886530ee20d8c04d8869018601f462b8cbf068e264c19d893709820f52066c59507ea49943a7905101863284031926d1eb502a604d8f151e6e0d8c932833b0ea21d3c28187710ca602a4783863f06da44ec49b8eaf028610ac8b28e4881530fb410d88690aa239242608992812f)))) (q (q (q (ReplayFast.packedGroup 6 0x40ac0368095000a351a04ac59307ea08340028fb108ea4994934938923a6047c3a88e691e1200dc7c5869f051643b4057813b1d8901b600f902b0232037c09f8363000a336c04d80951a59007e08c902b0246037c0369001024640ac106921d02320d8c06f80990d3a1a9c99d801e824705c408c8135205635247d783fb018205d46f1401f88ea266c00f8730823305ec09180df02aa04620bdc123023240ac09fc3f5008a474a091c1190b2640ac09a813f1a9649943a7817b19b2048c695417b8b26352c932875107ea34ac379847522aa004c4dd9150827f04fc08c902b026a05ec2c983f527123c5a0bdc3f502ee03046f284311ea505de10680990b260fd423a926524d2474c3a8800700061a7c8aa85290a064a54057813b018205dc7398f9303d23b420bbc74f0e8e01d41fa84071b921f54112857f0cae144c253413f983a0464815813502ee352c2c992650ea211d41fa813f1a5505de8158119026a3f242c983f508ea49948e98751000e00e48aa8c7a82c305840484119826a40ac7df80df023235a20bac4311ea105c609a8c1d1f7d05be0028ff8826b04d48184163845e3cd20accd371eee49a472d4095800a164c28592a5067637ca00cc91f257e0ecc00c8094826b40540ac81630269000e00180070675058e00280bf1bee4a947b041618f7a128458d415f840e49620acc135202a40ac2c983b1073613047c2868f0fb21d5c9324153a63a3d0c389414b800a356209ad02b202a04d40a5815282af0f2c1cc41558422338a0a9c3f523da030469d916319d1052e002820d0b260fd4060814b271247b48e987510e9e000400380410d3e4144057851b02a636ec71e90f3088e4b2c7534153800a145c728414f88623d7a0a5c20d0b260fd49c491ed23a61d4400380410d3e02bc28d814b1e72392c09d81b51d61052e28b8e5e821f111c0874135a02a40ac0a7814b185e349c0e58207000a358c2c992650eae1bf409a825c8297053c80a859320560fd40a5938918ed053e6c390152056164c1fa814b198247b4934875118b21a7c1c692951f59052e1fa803923a504fe37991550026454409ac9bb018904c60a1849e81d738140758f6c82530304702812921ca3db2094c145028204ec7d48e8903d23b6a093c1f32511042e0858cb0824711d42859325001e3022085d0011c06042c7b540e38806038a08fc145023d046670184030231047e93782be823310c47b541178b72138a088c2e9025d01b666e8d5700da03ee07d8d64821f1e3c1db805307020f2c40884b9237617c407c40fb81f63372071c0e31ac9042e0319324820307b43eb40e381c637fa07dd3251a5d03d66cb80d31ca5038e2188f6681af337468d89431a5d034e2018430819b08340fa8d2e8193087c55140b7840e083468d40b1816e379a04ac9a700ea17bc42881bb00ea042c0ca917680ff38541fc84311ef501966a680df19c1013e78783a918e100ae359802a8053083428592fd04524ba440440118066006c1f48371001602ec02786590022221401a80650102014c1db8381162a2784235845f16462c741678119244e1b1a008c03300360fa4005803500223e7c03f866706a618b4150854d01a600a2008c00b006a006c05d803300fe199c0bc82a9055e0a8400881d901820554058407f801600d40278659003602ec01983e900ca014c1db838100fb11ac083406583b60554541404f806601c2025cf2127123582019c04f003600cc02585470fad012e02c838708d20e6a019c0050016013c44280d700360fa402580650cb22c2452b89e114d2040c05d807d206e00cc1ae829916461dfc56e407d80162214584801b07d202ec0ed803306ba449401240658096013c31b80d7003600141fa800b017603347fd80c92266393493484e680970014005804f110a035c00d83e905f6192405d80650cb200cc59180f31612278453481030efe2b74198804b0492094c5608025036e1492032c0050a46075c1f4800b00fa01941db86050c062ff45f4407d818a3fec03f807b08120ec43ef839912fe117c1bf406587fe452c1df404f81ae019432c800500fa013c00d800b01c644ac1f481070cce0d4c31682af0542153406981d90186025489280b194f629fc33b8a80809f006c1f4800b017612f401981070cce0d4c32e82a1009e1f8406980951f3101f600d91c5000a002c06b80650cb20fd429181d700360fa405d80110066041c33383530c5a1974150854d0fc20cdc84a91350742105c3a887570d3e1bcc3d8807d25221074779406581ae01941fa80b12256006c1f4800b01c6041c33383530c5a0a842a680d3017e030c04a8ddf224a32547838f4d00c60bd2071c46b08de4932058c00b0036035c03280b103da033605d80cc81630fa49a580b080cb001429181d700360fa4005801101463fec1d8923b0812119c032810681af002c01a40d389ba0a4a019c179217211ac23780d308ce2b744f08b19162a4b4c58e8a83010600ca069c46b08de0dfa066c3f5001603346bb8d450c7e0322066c005082a1d4434f80ad22fa010c72491331e4103260028d771a8a35840ba8143226633fa058c54f09ba2e7c09a8b951a89025e11581f305ca1bea042c03f07524b3a032c62d0cc218bc1f3405b8eae1d3c3d88747019100864dd80648037006c80480210036016c05f8d7a80b7) (ReplayFast.packedGroup 6 0x56203cc053256a07042ca80c1021e01e469180b119ca10543ab86fd087e056202dc05b1b1101e670e83f900ee058a036c0292021010e061806d022a010c01480510b2a03040028d5f1bf23fac1fc901724d21d4473e869f071a4a547d4406d818604540218029018200146af8df906023c7a021c0291fc6030c0149003008604a46b5404380523cac6b58043018203aa014c0c300a20304014806d00a6045400280790c76021c07f808111ae4ad2043c63b000a03042c88081010e4d3455686771535021e02992b500ea064405b4081829e052a03cc02900a201b408a8087071a01e40298081256a023c05b84df0322064c326862b066502de1db8053070a261c22f81568103001404081f5041a34b2040c005076e03042c8810d02e610547af91631be501e60608591016e16441db8b1313be0bec002805306e202045908079163e032455781f5041a33bc69692b514aa064c0728ada819305a40cc88a115b5021e08a85910caa1ed44564079875a226a014c051076e030408a859100da021c1c680c900f235940148dfe80f303342c8807919ba359c697840308ea03ec007818880f301e407a8e848193030408a863b01c637fa05bcb0701fe235c45b8a8105460a84126823d157d021e08a85910caa3e7c31e819480db030c036407f85621aec1e384ec80db01b408a805101820edc03f80b719a634741fc808702e502de03f8051076e03040368115040e02c40b98d7281630fe41fa8ce080ff01441db80c100da0454106807f0162043c05b8f311c8201049c340b7841a01e414281728163001478c8dbb07f205ca03fc0c10b22010c2d0938700fe45dc0e08e0b27023dca03fc0050182053a03cc591031626ac21586a524c21f64260904480db02dc08a859100a20edc064806d200100a60148f6680db014405b81150b220dc4040806d07120eac03f80d9016e0dc4040807880db04542c880b700a203041b88081075e1d14365807f0162050403640b1938e28fc1af91bd13d101fe3a286cb0102044c10f89cc80f316447438d6917e22fd41d7818b00f21d0421b842f0a0e14243874051818601fc06981150b2a02c402881351aa200147da92b51fa203040e083f51bd610543ab86fd024e3d6209ac07f1b0601fc06981150e0616549968196816301fc06981150b2a02c46a88f13026a3f42058c07f0162360a09ac3f5271102c6069807f022a1c0c2ca834b032d01fe058807f1a9d016e118805a8163034c106807f02720bec08a8595016204d40b480c11bce0fd49c3841500821d446c9869f0eea323c7064135818236e46f38043270d02c603f80d3022a02d41fc8155026a0fe421880b51ea605dc058415587f210c42ca93891de104d6002813480ff01fc06f815501a501fe06980df008a4e1c03f4139831e353c0c7813902e203046ec41718272034c0c78f91022a16541ae819b00a205c495a80c10382379c27a82628273034c002818f1f2204542ca83f9033a3e2c8d5841500821d44730869f036a04e4057419d81a60fe40c78f91022a16541ae819b00a205c495a81c104c61bf4306419b822a0d74069818f1f2216540cd418f8f6a063a0cdc2231535063e08a865501be034c0c78d730b2a38340cbc0452355063e31d818f0b2a350c0cac35d160d063e02285a08317050431d89ab00f21a8c1e38bfe81a7030c1959011022a034c6b384031a920d8c2c88d650c7611d40c540d39ed6034c80440e381c63ffa0c5cd2f0313457c0c3c79f25f906162c78e1e830700147fd41818b1e3fea0a7cdf307f2053a0bfc39909d2091a0a2c35b0392096a08ac0c30289012e20a87510d3e00145f48fed00964a5408a8f9c82fb0fe4880417b8b1e3f6204ac231080a14440f982e509061aac04a4145803e051402983e9076e090c81b938b0856361c0059015206605ec79f8e4b25723ce20bdc58f02eb0fdc9c441459b0e007c060800b1fb640cc710860b1f0904e60a28f8d02723b220a2c145195505c60028fb282030404258416fa1be1d44364816b08561f5c92381ed129105962858003261505761d084eb10bd04fe106917c826b37842188f4e824700fc60840d781be30fa006c6d50f3e003483c406d81ae355a00fc135003e3f5c00f806d20410256000906e80db40ac03680df003e04d404a8c1d0246387402b8cc7007e0ea40e2890506f23bb487386b71d35048e06f81231882488c1bb41238a4e331c60a8c1902c90256061902b00da037c00f816f1c3a11d46c18095251606d474d40959b0613e4776406da022007e09a806d1f920254036801f205604d405f859324ca1d3c82887510d9211d41fa8123078a003c87c8945101a21bc16391a90e4e37a495280b917722eec116935082470fd43094119a54a3202036c06d01be025400f80c3197638341d4875880db0254036801f023240ac2c9926508ea0d8c1fa875122aa194c091813f190a478c72c413f842a015c1458b43034e13041bb8c8a82470d8c2c9926508ea0fd43a891550d921dc47a5812302ba3962091c4510b261c4c21591651d71046606f8095023201b40918c6f1b7e0ea43774123a6b632ea08cc095205604d42c984e5098e149c93282070ea21b24329853514a2458204ac135012a3efa085cebb001a4c92015c363005632a204ad02b00da037c085406d8186007e00f8119026a)) (q (ReplayFast.packedGroup 6 0x2745ce80730676144461a830d18b501ce1b883631f4e013c641802f187901be2c783f708261d4402886f316a6134461a8c83085608c4956916518b5016e05f801c80a331ac619856118d1011601d8cc8803b002c01d8cc9007630ac06280450b1e0fdc01d801d0742217c27592a71909007602280510b1e0fdc01d8439024a4b3c1b38205098210ac6408c690db20074624405180a200ec61540518b1e0fdc01d8b2b23ba487201dc05b00a2001401f83a9017e01bc1fb858f0ffa00ec1b38df310d210d46ca406f80b6014400283a9001637ec8958f2111863d9201dc05100b602fc002803f0752148c1b183f70b1e48dc3fe803b010a0d9c3a887570f62030c6e5405b800a01440378d590752002c6b0923700e61d3a028c06f0016016c0288091015603249a38057018e38440528f37019a038a063c8690016031c0e581ef019a048c6eb40cd83de002c1258f331bad02ae048805100de163c3fe80ab19be4d1c02b8dbf04d6373a055c3f70b1e0ea401f83670ffa02440288435015621a49a380571b1a09ac6c740ab87520fdc01f858f06ce10d421592370ea21ff4048805100de0d8c66780ab064e33543828cd081571ff4028806f0b1e334c1358cd48123014402d803b01b2002c04881ed00de02ac144912b018d02460e582030122377c1258122818f0ea46e2836b1c91024679982031bbd00ee037803f07520fdc2c787fd06ce00ec21a8ddb03e2373a01dc1ed00760a246c881f11b1d014606980bf00a201bc6b94051817e0ea42c7803f07ee0d9c21a92370ea2194c048805b03da01bc028892119f5014603783a9246e1d3c3a886f300164e8c02840918122016c00580c703e23eaa063c00b1f0502ae0058d4503e234e202dc0cd00b6038406c806f0752002c0648869225602ac70f89050246439c0e58e4881570ea400580ab018d016e06680e100b60362071c3a90a46104c3a79051176e0302063c00b0309016e005805b07f2387a02dc0e3007e0ea400580eb08260d9c3a8874f0ea610ac21a86cf20a21a6402d80f5176e397202dc00b00aa44ac3ed80f7018e016c5db904d1dfd016e00585231bbe375c93b805a81d703ac07140ab920a02aa07acddf1b3e10d40a1898f1c3103ae1d4800b225606147c188c30a4d038e03780c881c30ea42c7803f07ee0d9c1b18523010a48dc3a887570f62030c3fe80cd1ba503660059022819b0334069c06f017e0322066c03f0752148c1b183f70b1e48dc04283670ea21d5c3d880c31eea0fdc2c783a9246e1d443ab83630a46021401f83670f62030c04880cd10d200fc1fb83a90b1e059c1b340cd80de34d2061c6f316a6030a048c091075248dc3a7806f1f4e02fc6a0928f1a51030e2ed809f0a22030c20d83c881871bcc04f822b25a2034a048c3a907ee00fc2c78367081201bc05f80910fbe450492a4091875248dc3a886f301860ea40489236818734242628d3080df030c002800b00de03340f98f64819b030c037800500160ea4420869f0ea2437c7fa406f800a00fc1d483f70b1e10e4092808506ce0814260842b00de3bcc7af801d081d01be053806e8187029c06280e10a46033406180eb007e0ea406c40cd81c203341d4800b0db2038c0f6820503e603d472e840900160a2c37684a501f24b2418340f580163bfa071c3a90db200fc005911d1082482c26086a50d3e10ac373875121be3a6400e80f91e7a09dc0e5922b220d03861d483f708723dd41d492370ea21a7c439858f07ee021401f8367024a08141328099091e0fdc07180e1182503ae0f980c081a7034c98983c90ace159430f84ad21b1038e2ed8363091e0d12069c5f90bf615a2066c03f0752002c06680d3093603661fa871481a7002c81440cd807e0ea491b812504123e9c0108fac813b027404f8c5a8193002c6c240c3a03e002c80e40c19eee002c7bc40b99b324a3c6c740b780aa4342055d0e71d3902961fc83f71c2101ce0398d5a81231d3c9d18d7a80db01b40bf408f87ee40b2043c3f924ca021c3a7408b8b2e007a043d0510e8e02e4253822525d902060908c6480f349943a8869f02c901d68288235253e1f92036d37f00d901c61f491a480db0fa426c911903d5016e6d8800b1b5d01466bf83cd1a3d010e10983c7023d00ce1fa817c8063374c1158e1e805b0fe4932847501221d3a014c659006100662ce800b0b35004600c800b0b36004200cc59d00230044016801900520fa495f84d309b2002c08a803521d603040618053256a46ec019817d011607046bd804304624e246e04043a0fa390c9348f308023006400881148053030400c802d0486014400c80430016045401a8005018600a2028c019005a090c028404b800a35847f6804b035239fa028c1150086030c0028d5d0602149a021c32b003200b41218019005a030c6b48071226e3f843e786ab0d3e07e494880ab1e4a050471f401180224022016c01900360452014ccdb1b7605d46fd4019822a01b4028804300521e1c06180790b2a0ecc06080811aea33940588d7d082a1d443a787710e8e016c0618d7d0182339402992b503aa0ecc03a8851005a113c22c9121029a343c05281b519fa14ac7d48111079e0062040c595018202047078e1707ea49a428b8d9c8103014c95a81c10b2a0fe420a87570dfa049c0408fa904120c42040c0c3071a) (ReplayFast.packedGroup 6 0x5bc70a4009817e00742c980310012003c0318e0d1ba6142c19d8e14806302fc1d0839b098200c401380331eea374c1fc8020806300742c9868f0fb21d5c01892651c2900c600e8593006100ce00e85931bba3d2c018c3f90da9009e05f801d0b2623d45fd8527004e00f49408dd320ce07ea013c3a1249a0e6c2f784c1004e101c9bf83eb017e028400e85930a462fec2938117207600f42e384b90a3e07ec44081df072e11cc030844f1ba6021c7bd402d803a37749ba8f4a804f0054002802d1f6600b405f8027006223d4002801d1fd200ec7cc4027800a00740138bfb0a4e057c6fb4031830600b600a80bf006201147e48015003a164c6f4802d1f9d00c605f805907d60ec41c084450066012c47a8031204600847d5404b803a148c2cb801f07d601641c1838120ae1984326807c808b00547ec403187361304080801c804f001400e85931bf63c8403183f903960bd47b24021803a164c8f687510ee21b240a9401d800a00746538005003a3fe4002801d00163fec010912b004d00860058005003a0084018893b08561c94022818100950116005801d0e4a00840188909074224ec21584dd07d200140eb858f261e01146ac8b631ab633d485f816b072618dc38f8d3e808b163c48483a1000a104c21c87510d3e39448e88f5e8063002c002801d1ff6009e00e85270b1e00141358f608043007400a80051a8e0084784800b1f6e0fdc2c781af206a4d62010c00b000a3edc2c7826b1e9d0076013804522560114010801d00ae32ec005803100a2310c63a815b198a322427a843e80a3002c0188059268e0ec4899924d085630fc02d806900a24994638406983de157499a405b990631e40988c4880af0084005801d0066005461c8ca11932326c2c792650e9e01d463d4045804200740228f3b002a002c61c8c231942025463d4045803a00840058031008a310c616807718e901160058031009e1d44379804500ae15745a98c3280af30d4610807718d1013e20a8b6107f2310a010c021004f007466340218042075c005804f003a005464e4021803a331c0058027004101160228391183d0116102838e8063163c6644021801600546118ca118f602a4022401d803a008470e83f90dfe3e045db90510e9e4994813401d803a3cec010800b04822fec0ed803100ae166c53b40578b2a4182018c031046208a47c14021817e0074010805700b5019600c801e80b71bfc6c190272042016c01c83f509de0b1202dcd83204e408474d83f524d1008600e802100ae1bfc02d83b110be15bc3f0402180ae008202dd37b043e2fec0ed8a708043165c00f808f0dfe10543a88d830d3e00e492b8f8700423df2027c059009d015e00e800b004f01ec20483b110be48ec22f8026809f0ec491d845922660fa403d8409014601b41c1402780e202f200ec015003a009c8958fd6804f031400a80271fad01161fb858f087205745f54027802a002c7ec8027002a013c02b83f70742217c0228d4e80af00541fb84391a9d013e00a8f5680071bcc04f800323de004c00781e70112094c4a2404589d600e49534027801600540bd401d802a3f5c00a800b0a4e05ec7ec826b1ead005600e8027002a00fe9528c84803b007400a8cc6804f007406b8015808a007401383f907521bfc209874f20a2018c9368123039e071c0e5803f120a0dec02784c31eea02cc1fc83a908261d3c828886d0206018c936921b0ea2048c0e781c703961a2c4829251013600fc1b18435085a225436093510d6a00540659229178d013e05983f90752104c3a7905110da040c031921b0d16494401f837b0bb6013c44a80c0809f1b0436393510f12169c2654045803a037c706801d075200fc022859301be013c6cd84351709013e00e80df008a015c0278593007e0ea402a805b051603e42158b8480b7164c01f83a91c2a016c1fa83fd0fb5016e2c98dad1bba190c105813d00fd015e9ad8dc1098e0dda027c01d0752011402780df06e20d8c03280b108ea0b2c66a404f8b260ea4023c85710c5011600e8702804f011c0138cbb008a163c013802d254a320a023c01d01be009c61f4045803a331c013c045003a0ea401f83f70b1e0d9c91b875101be1ff401380470ffa38341d4803f07ee163c1b392370ea2194c3a787fd086a02e41d480b6808f0ea401f83f70b1e0d9c3fe80471c1a0d8c2e884351b15011e9ad83a9007e0fdc2c78367085648dc3a886f30d921ff41b180471b7e36ac9828ddb098a373a023c5d1175e36849828da4804f037c1b8802708560d8c21a8d9d22ca36bc35e85111ba9011600e8c1c8077082c32188eb0a1d007601d8005194e00740058044803b00ec65d801d009e016c2c7934700ae21a410d83ed00760d8c023847524ca1d443a787710ca64a3c61a8c49181210d44c9850322d624da023c3f700760d8c6418c7105fe11cc0238b9c809f016c2c7801d0076002c0378069048244ac027847524ca1d443a78771251e31242cc8c78809f0dc47d38c51009e320c21a814304f208ac50c880b142501a62c783f700760d8c20987510eae1d3c32986fd20a2439c6258b2f18a230c45988475013608c42e78c09163606ac000806b00d214340a88367225610cc2168c470b62080c0a2871080df163c01d8363225601bc0428c85013e144419d807308e623da042c58f06c6))) (q (q (ReplayFast.packedGroup 6 0x26c05880b90ff2144465481170121003e007801d023e00860578103225632a482580fa803b003c08f8405008a036408180631ec5003e08f840508ea0074355800f004201a4950806a80430444007811f003a1abc3be8405029a0484045400f823e003c00ec2311952448c0088058801f047c0008869019a08c408880b50d561bcc007814d027a09044f2400f90d2033489580610bbe01aa000c0310182047c0088027019a0004007806303fe44ac010802f0099000608f906f0d561bcc0088027019a44ac00080fb006e008400e80e3005900de37986e3011a047c2ef804d0102072c0718049008d00c601380cd0057047c5d7879f20a21d240188ca90205009e006811f080a026c008802b043644ac01387d700fe0204042802d0a221bdc08a402b823e1014088809b016202e42888ca901e202bc359826b022a02dc47a8090804f047c20283ed043644ac9a387d7006e00ac1e184750206009c0228063023500ae008811f080a00ac35580eb195241bc026800f05fd00ae05a81110482047c118840501361bcc32980fb005600b400e804d008e072c0318ca9007a0d8c4c986ad01b60f2426086850a0615440b68585251900b608f8405013614445a980eb022e00b2015c5a913fa00b40f78046801b00ac08f936b02d21624202809b0022040c23a870b012a00fc1d8839b001a0132015c0110056008403180f68057004410a88f5023e038404c802b01f20252070c11f0b1208c408880b508ea048c022849101c100ae1b1811f0a0a08c4202802b013201340fa810a8133026401580888247090402281f513f9038e65486ab0de61f5c10c80e2824311d4255411f8222034a036c141027601b200ac04b04d60052009c1f30072100423a910f24ae004c87441198a16457c8ca41178d66045207bc0f7004d04260088108822b0d8c4e9411180160304028810d00c60442086c01100ad00fe01f80110219044e2c28591003d044605293250085043e31e86430141043601089430099040e00880988203142c100880881ff08340fa80c4801b130400640cf819e04b4136864681c7038c29340fb804e2d4c02240f980c64c9402340f7a64a0072078c5852186007a018c405006101260a1804901e103d6244841081d732a4010403d807a018c0e5910881c72d4c02140e1a2f2061a000c001028d0366000872081af00043c040d38002404a066c0011f3d032e0008b64819300046b640c7800235aa062c0011a5d030e0008d6e8183000480840b9800232ca05bc0011e5502ce0008fe2816300047b640af8002402a056c0011d1102ae0008d648153000480140a580024002050c001200d027e0008ffe813b00046b34099800232ba04ac001192d02460008fc0811f00047dd408980023ef2043c0011f7d02160008e6a81030004729407f80023a1203ec0011d1501e60008e8280ef000467b407580023f0a039c001201901c6000900480df000480c406d800238a2035c0011d6901a60008eda80c30004754405b80023b5202cc00118bd015e0008cb080a30004804404f80024052026c00118fd012e0008f66808f00047a8404580023da2021c0011ed501060008f70807f0004651403b80023f82019c0011fb900b60008f0a804f00047934021800231b200ec0011de900560008f248013000468d400780023522002c0011ad1000e70180018022000400a80031939000600083f50006330a000c003000a329c0048003003a474c8f680010082001c3fc8c4f003a00248e98041041a47b42c99389000e010c0138003004231a40f48c48804f000c00e8593086201e461e4007803a002410687510d3e000c6328c8f004d000600e8009041a47b43a8869f015e1bcc8e980410b264e240008003000e31940408c8f1901001e20587df044a01346248c6903d20e8a000c00300020fdc1fa8cc4800300040048005003a08340018593271247b401987510eae0f1c34f86c90dfa1ec42978531015e17542488cbf007608943f08ca48003002400e820d0132000c2c9804f0ea21d3c34f86c920a202b40578001000e00fc2948c4307f200b201fc3c70a62124465f906f187500b600e820d0006164c02787510d3e02b40038099005900ee00a8005003a08342c9825d17ca4412019c01d001247b43a891d3000e0264001802d8a5245546444009801200b2018d05102c100b600e8003007e000c61f400d8452003434740278006007408c8c3a8043000c00e8c37254a31e2004c003017e30aa001c01d002a002401c8003270e3f3a004c003001200546a74003803a000c00480051aba00e47f485a11ff9000e00480c5004200742c980470042002400e85931ae60ec46bd885f262213ac3a887570ea61ec434c87e1044a44146c2856f1a6a142c0014021803a008401c8027003a218c34f87510072164c2d092652055009e9c3901a80430e8442f84eb001200742c985231ae635ec93287510eae1b243d887e1044a44146c2856f1a6a007c0fa850b1f29002600a800500123ecc01383f9001200147f4802d11ea00847cc402d804e001400483f900c600742c98bfb0a4e0bd47b040278012001405f8df68013007400a8009004e018c7e48f57264a3f3a013c0bf001200546f44009817e00742c98027001200b40188f750c8605bc7bd4031817e0024013802d003a164c9ba8e0d0c86) (ReplayFast.packedGroup 6 0xdc32685cb0bd617b4242801b065e04ba006c10d000218dc01c800d004e0404025800d000218dc0868039004e0404106804510821a8c83991990282010a006c007000218dc0548047015e050477091d0800f001400c80bb00290016002810d05f60004005802d043e0034003811d01ea004c32680370b9617ac2f6801700370034016801b14c22a8455a8aab151e42bc4e7401b801a000431b8c73003a0d7c33888cd1552006c545401d801a000431b88b9150e2a7454c82c3003703b454280470022010c02084750f5e00f200bca11141a19c45014007800a002c016821f0002001c31287c50c9a17b41994007800a043401680310016003410f8001140628443388a0d19da11bc0304005821a0014003801900062fec541803b004a272c4fb90b901ca29e2002c8850003001401f80010032043400d87c9005e0fa426e80d1042e4b740244005802e0014053803f000204340098023006200d200bc019011a000408392d308de11ac2b880078f920432002c00508de001a002c001000e4b4c00b8004800f000c00c8007057a00b401f802114aa004c01840078032001a00bc39b0119001e003842b08d6015422f8003002e01640288001160e2c1457d89d9020a0074054804701660e2c58181b907362bf4010889b23b21f0423a8477266d00760e0863b003a00cc1c58b0303720e6c57e80210a5a236c09f401780f6022c04785bb1221001e0468051007e49340018b070042001c1c2837f00b6014a003c007007e0bec00092d32552041c00b8353066d005e96980072552070400b822520fa015a00bc069002e0e041e8804d0372018c0364017802e01b202cc05100f6001c0008aef15d616442dd8675008e2bb4969846b13aa15c457480e924222b42028c003160e029431d804708d22bcc4ec80e7147d00fe00081c1019a04341ae802d009e290c31f810f015602a4104800b16b601c4352858d22f500be15782a10691008e16b88d7069216d41578664802703d40114001805a000400c8013009e00c407a810700471f1433086650256008c0424013806a00060008013001605e2009c003000200fc028857300d200bc006802d021a01640108013118d0166001803f00d20004028802f0ae60894006802d021a210435286fd01de004c0664051803200fc0358023005a00043e2812b0062093a01fc179000300640004009805a027c02580ab012601c2000c001001100ae04e8045007e01ca004c46f08d6002400ac01b0119002658b802d002a0164006893b00110056016810d00a2087c10e8003002a01bc249802a80a300b405d805f2186088400983808003002c006802d011a006402c846f08ce11ac10f800100be15c41c083d100a101be4ef8b1301062a0202cc059173e2a8433c8ab680bb16cc2de864c80b3195c5cf866b0ce62a7a01dc03b0cb20102004c34b0011007e04e8659019100560058071042e0052007c0c7013a03142c8800f2331004e02d801307d2007c00383cf00ba01640188a550cda19dc52b8a530f8a11bc19c8337005606349084059803e2c3c096812f01ea03543e2800d020e2e7c237846b0bfe016410f405d80b6004c1f4801f079e01740378031025e03d43e2800d006e40f2037c3e9001a282a02ec01307d20f3c197812f0062007c02e919b25560abc1508349049d0176079846f19da00aa02dc01307d20f3c0068a9b00b60cbc51f812f0061016e00983e9001a007c583802110821a9437e825f044a0f3c1e58a3f0062016c0964021815618ec063401387de002c00d806f0142004c06140098186027406480c50042002202dc02300d900f62c8803c801b0034060405795aa2284582405380a6015a028c069273d013e00380fc8063001c018404d80d215f2023c0070159010e00380808083001c03f403b800e01f200ec00700f1004603b8007808e001c00e80110075007608980c0802300b40238067011a111c02e83b1070a130400e801100ae210435280c10cde010a009d02b00260102023c02d000a002c014c01100ae029406980510026010a003c04f009a004402b8029005a4c3c03a808f0112001c009804680530194014808700b600b40634087805a031202dc08703ea016a043c02d0155016e1b2863b00b602242dd83fb08ea00f202dc04d06ca0e243fc838d00b60f040898188805300a405280430182142c31d801100ae00e4089880880eb002c9878074809f0dc403d80190036013a026c04d010e004402b802d0a4e43ec002408d80f6021a045c07b012101360268067805a0012026c01100ae0d943fc805b009a030443180510d3a0fec8af8042809b019c89a85270742441a017c04d005d00061138000810b2a34000407b81be0002036c0bd000101ae4bd800080d3102c000406380f60002030c9eb140a020c4df405b81b2027c240805a80b3269c2b84055800211a477d404d81460002024c1070e9a052201fc58d012d00f631d8118806f178432640358032000c5a08a548063035c099806d00f10076014801c805f0d540a4402d817e0002015c9c7148e020c4fb4029841a4cb2013c52302250086200858d0051007607f80c6800700d40058591018100060008002801f1fdc97e400d83ea010a000c0a502120004015800d0199000600780010022047c010801d225621a402a80dd0542033a00ec11f080a)) (q (ReplayFast.packedGroup 2 0x14000835d019900060038005019a0824053804f00021954005810d16b61a8c839800300120c8401540098002001432a800b0011001e00080050caa18dc00580cd005a02ac064804f0b1a027400f929d26ca1f72002c0010c6e0bec002800700ba0434016808d001a032c0558011001e00c409b80f50026) (ReplayFast.packedGroup 0 0x670052000400580648003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29699 : (runProg 6 (evenMask 217) (s29699,get4 s29699 0) p29699).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3959 := (m.poolC true [55] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6431 := (m.poolC false [20, 46] [58] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h24 h38 h52 h72 h80 h85 h108 h112 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u79 := (R u112 (R u80 (R u72 Z812 72) 80) 112)
  have u78 := (R u112 (R u80 (R u72 Z818 72) 80) 112)
  have u76 := (R u112 (R u80 (R u72 Z821 72) 80) 112)
  have u96 := (R u112 (R u80 (R u72 Z823 72) 80) 112)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u111 := (R u112 (R u108 (R u80 Z2468 80) 108) 112)
  have u110 := (R u112 (R u108 (R u80 Z2474 80) 108) 112)
  have u104 := (R u112 (R u108 (R u80 Z2479 80) 108) 112)
  have u128 := (R u112 (R u108 (R u80 Z2480 80) 108) 112)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29699 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4086 u76 76),(R (R (R (R Z7804 u52 52) u104 104) u110 110) u116 116),(R u1 Z3 1)⟩,⟨Z1105,(R Z5090 u78 78),Z1105,Z1105⟩,⟨(R u37 Z1972 37),(R Z6622 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7147 u104 104) u111 111),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z141,Z4258,Z141,Z141⟩,⟨Z1331,Z5413,Z1331,Z1331⟩,⟨(R u37 Z2291 37),(R (R Z6812 u85 85) u110 110),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3318,(R Z7264 u128 128),Z3318,Z3318⟩⟩,⟨⟨(R u27 Z515 27),Z4432,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1503,(R Z5741 u96 96),Z1503,Z1503⟩,⟨Z2646,(R Z6916 u128 128),Z2646,Z2646⟩,⟨Z3564,Z7512,Z3564,Z3564⟩⟩,⟨⟨Z910,Z4620,Z910,Z910⟩,⟨Z1760,(R Z6201 u104 104),Z1760,Z1760⟩,⟨Z2857,(R (R Z7030 u111 111) u128 128),Z2857,Z2857⟩,⟨Z3757,(R (R (R Z7627 u52 52) u85 85) u116 116),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4126 u78 78),(R (R (R Z7837 u52 52) u110 110) u116 116),(R u65 Z24 65)⟩,⟨(R (R Z1145 u85 85) u88 88),(R Z5115 u78 78),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u121 Z2100 121),(R Z6718 u85 85),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z3118 57),(R (R (R Z7169 u52 52) u116 116) u128 128),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4302,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1379 91),(R Z5463 u96 96),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2398,Z6846,Z2398,Z2398⟩,⟨Z3375,(R Z7291 u128 128),Z3375,Z3375⟩⟩,⟨⟨Z628,Z4498,Z628,Z628⟩,⟨Z1519,Z5869,Z1519,Z1519⟩,⟨(R u101 Z2740 101),(R (R Z6955 u52 52) u116 116),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3603,Z7537,Z3603,Z3603⟩⟩,⟨⟨Z931,Z4698,Z931,Z931⟩,⟨Z1818,(R Z6289 u128 128),Z1818,Z1818⟩,⟨(R u57 Z2916 57),Z7054,(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3811,(R (R (R Z7719 u52 52) u110 110) u116 116),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4174 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1197 u85 85) u88 88),(R (R Z5145 u78 78) u96 96),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u108 Z2147 108),Z6745,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z3175,(R Z7209 u110 110),Z3175,Z3175⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4336,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u27 Z1397 27),Z5583,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2541,(R (R Z6873 u110 110) u128 128),Z2541,Z2541⟩,⟨Z3432,(R (R Z7349 u52 52) u116 116),Z3432,Z3432⟩⟩,⟨⟨Z689,(R Z4536 u96 96),Z689,Z689⟩,⟨(R u27 Z1554 27),(R Z5999 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2794,(R Z6986 u110 110),Z2794,Z2794⟩,⟨Z3656,(R (R Z7561 u52 52) u116 116),Z3656,Z3656⟩⟩,⟨⟨Z989,(R (R Z4908 u76 76) u78 78),Z989,Z989⟩,⟨(R u37 Z1881 37),(R (R Z6419 u85 85) u104 104),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u121 Z2940 121),(R Z7090 u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨Z3858,(R Z7745 u104 104),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z88,(R Z4216 u79 79),Z88,Z88⟩,⟨(R u24 (R Z1226 u8 8) 24),(R Z5221 u79 79),(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R u108 Z2251 108),(R Z6773 u110 110),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R (R Z3258 u111 111) u128 128),Z7238,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨Z466,Z4382,Z466,Z466⟩,⟨Z1467,(R Z5661 u96 96),Z1467,Z1467⟩,⟨(R Z2588 u116 116),(R Z6896 u111 111),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3488,(R (R Z7383 u110 110) u111 111),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z859 65),Z4576,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1629 u16 16),Z6066,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2819,Z7007,Z2819,Z2819⟩,⟨Z3715,(R (R (R Z7601 u52 52) u85 85) u116 116),Z3715,Z3715⟩⟩,⟨⟨Z1044,(R Z5053 u76 76),Z1044,Z1044⟩,⟨(R u101 Z1901 101),(R Z6572 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2973 121),Z7128,(R u121 Z2973 121),(R u121 Z2973 121)⟩,⟨Z3891,(R (R (R Z7772 u52 52) u104 104) u116 116),Z3891,Z3891⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4102 u76 76),(R (R (R (R Z7808 u52 52) u104 104) u111 111) u116 116),(R u1 Z8 1)⟩,⟨(R u24 Z1109 24),(R Z5096 u78 78),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u101 Z1997 101),(R (R (R Z6657 u52 52) u110 110) u116 116),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z3074 u52 52),(R (R Z7151 u104 104) u128 128),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R Z164 u8 8),Z4266,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1349,Z5439,Z1349,Z1349⟩,⟨(R u101 Z2322 101),(R Z6816 u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3326,(R Z7269 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u27 Z531 27),Z4454,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1507,(R Z5749 u96 96),Z1507,Z1507⟩,⟨(R u37 Z2708 37),(R Z6926 u110 110),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3572,Z7522,Z3572,Z3572⟩⟩,⟨⟨Z916,Z4640,Z916,Z916⟩,⟨Z1765,(R (R Z6217 u52 52) u116 116),Z1765,Z1765⟩,⟨(R u24 Z2863 24),Z7034,(R u24 Z2863 24),(R u24 Z2863 24)⟩,⟨Z3780,(R (R Z7631 u85 85) u128 128),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4134 u78 78),(R (R (R Z7844 u52 52) u111 111) u116 116),(R u65 Z28 65)⟩,⟨(R u24 Z1151 24),(R Z5121 u78 78),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2112,(R Z6725 u110 110),Z2112,Z2112⟩,⟨(R u121 Z3137 121),(R Z7180 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z264,Z4310,Z264,Z264⟩,⟨(R u91 Z1383 91),Z5478,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2404 u48 48),Z6853,(R Z2404 u48 48),(R Z2404 u48 48)⟩,⟨Z3382,(R Z7312 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z663,Z4506,Z663,Z663⟩,⟨Z1526,(R Z5902 u85 85),Z1526,Z1526⟩,⟨Z2758,(R Z6960 u85 85),Z2758,Z2758⟩,⟨Z3616,(R (R (R Z7542 u52 52) u104 104) u116 116),Z3616,Z3616⟩⟩,⟨⟨Z935,Z4712,Z935,Z935⟩,⟨Z1831,Z6366,Z1831,Z1831⟩,⟨(R u57 Z2923 57),(R Z7060 u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩,⟨Z3817,(R (R Z7727 u52 52) u116 116),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4182 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1203 24),(R Z5154 u78 78),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u108 Z2159 108),(R Z6751 u85 85),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z3193,Z7213,Z3193,Z3193⟩⟩,⟨⟨(R u1 Z411 1),Z4356,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1401 27),(R Z5587 u96 96),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2562 u52 52),(R (R Z6879 u52 52) u116 116),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3437,(R Z7356 u110 110),Z3437,Z3437⟩⟩,⟨⟨(R Z695 u16 16),(R Z4542 u96 96),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u27 Z1564 27),(R (R Z6016 u52 52) u116 116),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2798,(R Z6993 u104 104),Z2798,Z2798⟩,⟨Z3663,(R (R Z7582 u85 85) u110 110),Z3663,Z3663⟩⟩,⟨⟨(R u24 Z1000 24),(R (R Z4919 u76 76) u78 78),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R (R Z6433 u52 52) u85 85) u116 116),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2945 121),(R Z7097 u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩,⟨Z3862,(R (R (R Z7755 u52 52) u110 110) u116 116),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4230 u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5309 u79 79),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u112 (R u108 Z2260 108) 112),(R Z6793 u85 85),(R u112 (R u108 Z2260 108) 112),(R u112 (R u108 Z2260 108) 112)⟩,⟨Z3265,Z7248,Z3265,Z3265⟩⟩,⟨⟨Z475,Z4400,Z475,Z475⟩,⟨Z1476,(R Z5708 u96 96),Z1476,Z1476⟩,⟨(R Z2593 u116 116),(R Z6900 u128 128),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3496,(R (R (R Z7388 u52 52) u111 111) u116 116),Z3496,Z3496⟩⟩,⟨⟨Z883,Z4586,Z883,Z883⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6085 u52 52) u116 116),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2831,(R (R (R Z7012 u52 52) u104 104) u116 116),Z2831,Z2831⟩,⟨Z3721,(R (R (R Z7607 u85 85) u104 104) u111 111),Z3721,Z3721⟩⟩,⟨⟨Z1066,(R (R Z5069 u78 78) u79 79),Z1066,Z1066⟩,⟨(R u101 Z1937 101),Z6596,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z2977 121),(R (R Z7133 u52 52) u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩,⟨(R (R Z4054 u76 76) u79 79),(R (R (R Z7783 u52 52) u110 110) u116 116),(R (R Z4054 u76 76) u79 79),(R (R Z4054 u76 76) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4110 u76 76),(R (R (R Z7812 u52 52) u104 104) u116 116),(R u1 Z15 1)⟩,⟨Z1114,(R Z5101 u78 78),Z1114,Z1114⟩,⟨(R (R (R Z2033 u8 8) u38 38) u48 48),(R (R (R Z6674 u52 52) u111 111) u116 116),(R (R (R Z2033 u8 8) u38 38) u48 48),(R (R (R Z2033 u8 8) u38 38) u48 48)⟩,⟨(R u108 Z3094 108),(R Z7161 u110 110),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u72 Z174 72),Z4278,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1354,(R Z5443 u96 96),Z1354,Z1354⟩,⟨Z2339,(R Z6833 u110 110),Z2339,Z2339⟩,⟨Z3339,(R (R (R Z7279 u52 52) u110 110) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z579,Z4462,Z579,Z579⟩,⟨Z1511,Z5783,Z1511,Z1511⟩,⟨(R u37 Z2716 37),Z6930,(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3579,(R (R Z7527 u52 52) u116 116),Z3579,Z3579⟩⟩,⟨⟨Z922,Z4680,Z922,Z922⟩,⟨Z1788,Z6237,Z1788,Z1788⟩,⟨(R u24 Z2874 24),Z7042,(R u24 Z2874 24),(R u24 Z2874 24)⟩,⟨Z3786,Z7694,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4144 u78 78),(R (R (R Z7850 u52 52) u116 116) u128 128),(R u65 Z32 65)⟩,⟨(R u24 Z1158 24),(R (R Z5127 u78 78) u96 96),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2126,Z6731,Z2126,Z2126⟩,⟨(R u121 Z3144 121),Z7185,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z272 u38 38),Z4320,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u91 Z1388 91),Z5505,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u57 Z2497 57),(R (R (R Z6859 u52 52) u104 104) u116 116),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3388,(R Z7319 u128 128),Z3388,Z3388⟩⟩,⟨⟨(R Z670 u79 79),(R Z4516 u96 96),(R Z670 u79 79),(R Z670 u79 79)⟩,⟨Z1544,Z5963,Z1544,Z1544⟩,⟨(R Z2777 u38 38),(R (R Z6965 u85 85) u110 110),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3633,(R (R Z7552 u110 110) u111 111),Z3633,Z3633⟩⟩,⟨⟨(R u27 Z951 27),Z4720,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u108 Z1846 108),Z6395,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u57 Z2929 57),Z7066,(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3824,(R Z7735 u110 110),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4190 u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1210 24),(R Z5179 u78 78),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2181,(R Z6759 u111 111),Z2181,Z2181⟩,⟨(R (R Z3207 u110 110) u128 128),(R Z7218 u85 85),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨(R u65 Z441 65),Z4362,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1420,(R Z5598 u96 96),Z1420,Z1420⟩,⟨(R Z2567 u52 52),Z6885,(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3446,Z7360,Z3446,Z3446⟩⟩,⟨⟨Z744,(R Z4550 u96 96),Z744,Z744⟩,⟨(R u91 Z1590 91),Z6030,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2802,Z6998,Z2802,Z2802⟩,⟨Z3690,(R (R Z7589 u85 85) u104 104),Z3690,Z3690⟩⟩,⟨⟨(R Z1013 u52 52),(R (R Z4980 u76 76) u96 96),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1892 101),(R (R Z6518 u52 52) u116 116),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 Z2949 57),(R (R Z7102 u85 85) u111 111),(R u57 Z2949 57),(R u57 Z2949 57)⟩,⟨Z3868,(R Z7760 u111 111),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4240 u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5323,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 (R Z2273 u76 76) 108),(R Z6801 u111 111),(R u108 (R Z2273 u76 76) 108),(R u108 (R Z2273 u76 76) 108)⟩,⟨Z3271,Z7254,Z3271,Z3271⟩⟩,⟨⟨Z484,Z4412,Z484,Z484⟩,⟨(R Z1494 u85 85),(R Z5716 u96 96),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2618 u52 52),Z6906,(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3517,(R Z7491 u85 85),Z3517,Z3517⟩⟩,⟨⟨Z896,Z4604,Z896,Z896⟩,⟨Z1712,(R Z6138 u104 104),Z1712,Z1712⟩,⟨Z2840,(R (R Z7022 u110 110) u111 111),Z2840,Z2840⟩,⟨Z3743,(R (R (R Z7611 u85 85) u104 104) u128 128),Z3743,Z3743⟩⟩,⟨⟨(R u24 Z1097 24),(R (R Z5077 u78 78) u96 96),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z1958,(R (R (R Z6613 u52 52) u104 104) u116 116),Z1958,Z1958⟩,⟨(R u121 Z2981 121),(R Z7137 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩,⟨(R Z4064 u76 76),(R (R (R Z7787 u52 52) u111 111) u116 116),(R Z4064 u76 76),(R Z4064 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4118 u76 76),(R (R Z7817 u104 104) u128 128),(R u65 Z20 65)⟩,⟨Z1140,(R Z5106 u78 78),Z1140,Z1140⟩,⟨(R u57 Z2067 57),(R (R Z6691 u52 52) u116 116),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z3110 57),(R Z7165 u111 111),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4294,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1358,(R Z5455 u96 96),Z1358,Z1358⟩,⟨(R (R Z2353 u38 38) u48 48),(R Z6842 u110 110),(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,⟨Z3353,(R Z7285 u111 111),Z3353,Z3353⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4472 u96 96),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1515,Z5813,Z1515,Z1515⟩,⟨(R u101 Z2729 101),Z6950,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3593,(R Z7533 u110 110),Z3593,Z3593⟩⟩,⟨⟨Z927,Z4688,Z927,Z927⟩,⟨Z1813,(R Z6261 u104 104),Z1813,Z1813⟩,⟨(R (R (R Z2909 u88 88) u104 104) u128 128),(R Z7048 u111 111),(R (R (R Z2909 u88 88) u104 104) u128 128),(R (R (R Z2909 u88 88) u104 104) u128 128)⟩,⟨Z3792,(R (R Z7701 u52 52) u116 116),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4152 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1193,(R (R Z5138 u78 78) u96 96),Z1193,Z1193⟩,⟨Z2137,Z6738,Z2137,Z2137⟩,⟨Z3160,Z7204,Z3160,Z3160⟩⟩,⟨⟨(R Z323 u8 8),(R Z4327 u96 96),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1393 91),Z5528,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u121 Z2516 121),(R (R Z6869 u110 110) u111 111),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3408,(R (R (R Z7328 u52 52) u85 85) u116 116),Z3408,Z3408⟩⟩,⟨⟨Z679,(R Z4524 u96 96),Z679,Z679⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5980 u85 85),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2790,(R Z6969 u85 85),Z2790,Z2790⟩,⟨Z3641,(R (R Z7556 u110 110) u128 128),Z3641,Z3641⟩⟩,⟨⟨(R u91 Z971 91),Z4728,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6409 u85 85),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u121 Z2933 121),Z7085,(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨Z3839,(R Z7740 u128 128),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4206 u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1219 24),(R Z5190 u78 78),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u108 Z2198 108),(R Z6763 u128 128),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3219,(R (R (R Z7223 u52 52) u85 85) u116 116),Z3219,Z3219⟩⟩,⟨⟨Z459,Z4372,Z459,Z459⟩,⟨(R (R Z1446 u76 76) u96 96),Z5615,(R (R Z1446 u76 76) u96 96),(R (R Z1446 u76 76) u96 96)⟩,⟨Z2584,Z6891,Z2584,Z2584⟩,⟨Z3477,(R (R (R Z7373 u52 52) u104 104) u116 116),Z3477,Z3477⟩⟩,⟨⟨(R u1 Z836 1),Z4566,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u24 Z1615 24),Z6046,(R u24 Z1615 24),(R u24 Z1615 24)⟩,⟨Z2806,(R Z7003 u110 110),Z2806,Z2806⟩,⟨Z3696,(R Z7594 u85 85),Z3696,Z3696⟩⟩,⟨⟨(R (R Z1037 u88 88) u116 116),(R (R Z5008 u76 76) u96 96),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u101 Z1896 101),(R (R Z6554 u52 52) u116 116),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2953 57),Z7118,(R u57 Z2953 57),(R u57 Z2953 57)⟩,⟨Z3880,(R (R Z7764 u52 52) u116 116),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4248 u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1324,Z5348,Z1324,Z1324⟩,⟨(R u37 Z2284 37),(R Z6807 u85 85),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3279,(R Z7259 u110 110),Z3279,Z3279⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4424,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R Z1499 u85 85),(R Z5724 u96 96),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2641 u116 116),(R Z6911 u110 110),(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3545,(R (R Z7496 u85 85) u111 111),Z3545,Z3545⟩⟩,⟨⟨Z905,Z4612,Z905,Z905⟩,⟨(R Z1734 u38 38),Z6172,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2853,(R (R Z7026 u110 110) u128 128),Z2853,Z2853⟩,⟨Z3750,(R (R Z7621 u85 85) u110 110),Z3750,Z3750⟩⟩,⟨⟨Z1101,(R Z5085 u78 78),Z1101,Z1101⟩,⟨(R u37 Z1962 37),(R Z6617 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7142,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,⟨(R (R Z4078 u76 76) u96 96),(R (R Z7791 u52 52) u116 116),(R (R Z4078 u76 76) u96 96),(R (R Z4078 u76 76) u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4088 u76 76),(R (R Z7805 u104 104) u110 110),(R u1 Z4 1)⟩,⟨(R u24 Z1106 24),(R (R Z5091 u78 78) u96 96),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u37 Z1973 37),(R (R Z6625 u104 104) u128 128),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7148 u52 52) u104 104) u116 116),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z161,Z4260,Z161,Z161⟩,⟨Z1344,Z5414,Z1344,Z1344⟩,⟨(R u37 Z2294 37),(R (R Z6813 u85 85) u111 111),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3319,(R (R Z7266 u104 104) u110 110),Z3319,Z3319⟩⟩,⟨⟨(R u27 Z518 27),Z4436,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1504,(R Z5743 u96 96),Z1504,Z1504⟩,⟨Z2700,Z6922,Z2700,Z2700⟩,⟨Z3568,(R Z7516 u110 110),Z3568,Z3568⟩⟩,⟨⟨Z911,Z4626,Z911,Z911⟩,⟨Z1761,(R Z6202 u104 104),Z1761,Z1761⟩,⟨Z2858,(R (R Z7031 u52 52) u116 116),Z2858,Z2858⟩,⟨Z3763,(R (R (R Z7628 u52 52) u85 85) u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4127 u78 78),(R (R (R Z7838 u52 52) u110 110) u116 116),(R u65 Z25 65)⟩,⟨(R Z1147 u88 88),(R (R Z5116 u78 78) u96 96),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u121 Z2102 121),Z6721,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z3123 57),Z7174,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4304,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1380 91),Z5469,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2400,(R Z6848 u104 104),Z2400,Z2400⟩,⟨Z3376,Z7309,Z3376,Z3376⟩⟩,⟨⟨Z640,Z4500,Z640,Z640⟩,⟨Z1520,Z5870,Z1520,Z1520⟩,⟨Z2753,Z6956,Z2753,Z2753⟩,⟨Z3604,(R Z7538 u128 128),Z3604,Z3604⟩⟩,⟨⟨Z932,Z4700,Z932,Z932⟩,⟨Z1819,(R Z6349 u85 85),Z1819,Z1819⟩,⟨(R u57 Z2917 57),(R Z7055 u85 85),(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3813,(R Z7720 u110 110),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4176 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1198 u85 85) u88 88),(R (R Z5146 u78 78) u96 96),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2152,Z6746,Z2152,Z2152⟩,⟨Z3178,(R Z7210 u111 111),Z3178,Z3178⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4346,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u27 Z1398 27),Z5584,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2547,(R (R (R Z6874 u52 52) u111 111) u116 116),Z2547,Z2547⟩,⟨Z3433,Z7350,Z3433,Z3433⟩⟩,⟨⟨Z690,(R Z4538 u96 96),Z690,Z690⟩,⟨(R u27 Z1558 27),(R Z6005 u110 110),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2795,(R (R Z6988 u52 52) u116 116),Z2795,Z2795⟩,⟨Z3658,(R (R (R Z7563 u52 52) u116 116) u128 128),Z3658,Z3658⟩⟩,⟨⟨(R u24 Z990 24),(R (R Z4909 u76 76) u78 78),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u37 Z1882 37),(R (R Z6425 u85 85) u110 110),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u121 Z2941 121),(R (R Z7091 u52 52) u116 116),(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨Z3859,(R Z7746 u104 104),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4218 u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 (R Z1227 u8 8) 24),(R (R Z5224 u79 79) u96 96),(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R u108 Z2252 108),(R Z6774 u111 111),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R Z3259 u128 128),Z7239,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z469,Z4384,Z469,Z469⟩,⟨Z1468,Z5668,Z1468,Z1468⟩,⟨(R Z2589 u116 116),(R (R Z6897 u52 52) u116 116),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3489,(R (R (R Z7384 u52 52) u110 110) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z866 65),Z4578,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6068,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2827,(R Z7008 u128 128),Z2827,Z2827⟩,⟨Z3716,(R Z7602 u85 85),Z3716,Z3716⟩⟩,⟨⟨Z1060,(R (R Z5058 u78 78) u79 79),Z1060,Z1060⟩,⟨(R u101 Z1902 101),(R Z6584 u111 111),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2974 121),(R Z7129 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩,⟨Z3959,(R Z7773 u104 104),Z3959,Z3959⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4106 u76 76),(R (R Z7809 u104 104) u111 111),(R u1 Z9 1)⟩,⟨(R u24 Z1110 24),(R Z5098 u78 78),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u101 Z2000 101),(R (R (R Z6658 u52 52) u110 110) u116 116),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z3075 u44 44),(R (R Z7158 u110 110) u111 111),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R Z166 u8 8),(R Z4270 u96 96),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1350,Z5440,Z1350,Z1350⟩,⟨(R (R Z2325 u110 110) u111 111),(R (R Z6817 u85 85) u128 128),(R (R Z2325 u110 110) u111 111),(R (R Z2325 u110 110) u111 111)⟩,⟨Z3327,(R Z7270 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u91 Z554 91),Z4456,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1508,(R Z5750 u96 96),Z1508,Z1508⟩,⟨(R u37 Z2710 37),(R Z6927 u111 111),(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3574,(R Z7523 u104 104),Z3574,Z3574⟩⟩,⟨⟨Z918,Z4674,Z918,Z918⟩,⟨Z1773,(R (R Z6218 u52 52) u116 116),Z1773,Z1773⟩,⟨Z2867,Z7037,Z2867,Z2867⟩,⟨Z3782,Z7688,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4138 u78 78),(R (R (R (R Z7845 u52 52) u111 111) u116 116) u128 128),(R u65 Z29 65)⟩,⟨(R u24 Z1152 24),(R Z5123 u78 78),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2117,(R (R Z6727 u52 52) u116 116),Z2117,Z2117⟩,⟨(R u121 Z3138 121),(R Z7182 u110 110),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4312,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z1384 91),Z5480,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2406 u48 48),(R Z6855 u128 128),(R Z2406 u48 48),(R Z2406 u48 48)⟩,⟨Z3384,(R Z7315 u111 111),Z3384,Z3384⟩⟩,⟨⟨(R (R Z665 u78 78) u79 79),Z4508,(R (R Z665 u78 78) u79 79),(R (R Z665 u78 78) u79 79)⟩,⟨Z1531,(R Z5922 u104 104),Z1531,Z1531⟩,⟨Z2764,(R Z6961 u85 85),Z2764,Z2764⟩,⟨Z3619,(R Z7543 u104 104),Z3619,Z3619⟩⟩,⟨⟨Z936,Z4714,Z936,Z936⟩,⟨(R Z1840 u44 44),(R Z6369 u104 104),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u57 Z2925 57),(R Z7062 u110 110),(R u57 Z2925 57),(R u57 Z2925 57)⟩,⟨Z3818,(R (R Z7728 u52 52) u116 116),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4184 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1205 24),(R Z5155 u78 78),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2163,Z6753,Z2163,Z2163⟩,⟨Z3202,(R Z7214 u128 128),Z3202,Z3202⟩⟩,⟨⟨Z429,Z4358,Z429,Z429⟩,⟨(R u27 Z1402 27),Z5588,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2563 u52 52),(R (R (R Z6880 u52 52) u116 116) u128 128),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3439,(R Z7357 u111 111),Z3439,Z3439⟩⟩,⟨⟨Z737,(R Z4544 u96 96),Z737,Z737⟩,⟨(R u27 Z1565 27),Z6020,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2799,(R Z6995 u110 110),Z2799,Z2799⟩,⟨Z3668,(R (R (R Z7584 u52 52) u85 85) u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u24 Z1001 24),(R Z4948 u76 76),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u101 Z1889 101),(R (R (R Z6434 u52 52) u85 85) u116 116),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2946,(R Z7098 u85 85),Z2946,Z2946⟩,⟨Z3863,(R Z7756 u110 110),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4232 u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5313,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u112 (R u108 Z2261 108) 112),Z6795,(R u112 (R u108 Z2261 108) 112),(R u112 (R u108 Z2261 108) 112)⟩,⟨Z3266,(R Z7249 u104 104),Z3266,Z3266⟩⟩,⟨⟨Z477,Z4406,Z477,Z477⟩,⟨Z1477,(R Z5713 u96 96),Z1477,Z1477⟩,⟨Z2594,Z6901,Z2594,Z2594⟩,⟨Z3508,(R (R Z7391 u111 111) u128 128),Z3508,Z3508⟩⟩,⟨⟨Z887,Z4588,Z887,Z887⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6086 u52 52) u116 116),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2834,(R Z7013 u104 104),Z2834,Z2834⟩,⟨Z3722,(R (R (R (R Z7608 u52 52) u85 85) u104 104) u116 116),Z3722,Z3722⟩⟩,⟨⟨Z1067,(R Z5073 u78 78),Z1067,Z1067⟩,⟨(R u101 Z1938 101),(R (R Z6605 u104 104) u110 110),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2978 121),Z7134,(R u121 Z2978 121),(R u121 Z2978 121)⟩,⟨(R Z4058 u76 76),(R Z7784 u110 110),(R Z4058 u76 76),(R Z4058 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4112 u76 76),(R (R (R Z7813 u52 52) u104 104) u116 116),(R u1 Z17 1)⟩,⟨Z1115,(R Z5102 u78 78),Z1115,Z1115⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R (R Z6675 u52 52) u111 111) u116 116),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R (R Z3100 u116 116) u128 128),(R (R Z7162 u110 110) u128 128),(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩,⟨⟨(R u72 Z186 72),Z4280,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1355,Z5450,Z1355,Z1355⟩,⟨Z2348,(R (R Z6835 u52 52) u116 116),Z2348,Z2348⟩,⟨Z3341,(R Z7281 u110 110),Z3341,Z3341⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4464,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1512,Z5784,Z1512,Z1512⟩,⟨(R u37 Z2719 37),(R Z6931 u128 128),(R u37 Z2719 37),(R u37 Z2719 37)⟩,⟨Z3583,Z7528,Z3583,Z3583⟩⟩,⟨⟨Z924,Z4682,Z924,Z924⟩,⟨Z1789,(R Z6241 u85 85),Z1789,Z1789⟩,⟨(R u24 Z2875 24),Z7043,(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3787,Z7695,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4146 u78 78) u96 96),(R (R (R Z7851 u52 52) u116 116) u128 128),(R u65 Z33 65)⟩,⟨Z1160,(R Z5128 u78 78),Z1160,Z1160⟩,⟨Z2134,Z6734,Z2134,Z2134⟩,⟨(R u121 Z3150 121),Z7186,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z298 u78 78),Z4322,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u91 Z1389 91),Z5506,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u57 Z2499 57),(R Z6860 u104 104),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3390,(R Z7322 u85 85),Z3390,Z3390⟩⟩,⟨⟨Z676,(R Z4518 u96 96),Z676,Z676⟩,⟨(R (R Z1547 u78 78) u96 96),Z5965,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R Z2778 u38 38),(R (R Z6966 u85 85) u111 111),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3635,(R (R (R Z7553 u52 52) u110 110) u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u27 Z954 27),Z4722,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1848,(R Z6398 u128 128),Z1848,Z1848⟩,⟨(R u121 Z2930 121),(R Z7067 u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z3825,(R (R Z7737 u52 52) u116 116),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4194 u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1212 24),(R Z5187 u78 78),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z2193 u44 44),(R (R Z6760 u52 52) u116 116),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R (R Z3208 u110 110) u128 128),(R (R Z7219 u85 85) u104 104),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨(R u65 Z443 65),Z4364,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1422 91),(R Z5599 u96 96),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2573,Z6887,Z2573,Z2573⟩,⟨Z3456,(R (R Z7366 u52 52) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R Z745 u16 16),(R Z4552 u96 96),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u91 Z1592 91),Z6034,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2803,Z6999,Z2803,Z2803⟩,⟨Z3691,(R (R Z7591 u85 85) u110 110),Z3691,Z3691⟩⟩,⟨⟨Z1018,(R Z4988 u76 76),Z1018,Z1018⟩,⟨(R u101 Z1893 101),Z6527,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u57 Z2950 57),(R (R (R Z7103 u52 52) u85 85) u116 116),(R u57 Z2950 57),(R u57 Z2950 57)⟩,⟨Z3874,(R Z7761 u111 111),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4242 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5327,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2276,(R (R Z6802 u52 52) u116 116),Z2276,Z2276⟩,⟨Z3273,Z7255,Z3273,Z3273⟩⟩,⟨⟨Z495,Z4414,Z495,Z495⟩,⟨(R Z1495 u85 85),(R Z5721 u96 96),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2632,Z6907,Z2632,Z2632⟩,⟨Z3519,(R Z7492 u85 85),Z3519,Z3519⟩⟩,⟨⟨Z898,Z4606,Z898,Z898⟩,⟨Z1726,(R (R Z6153 u52 52) u116 116),Z1726,Z1726⟩,⟨Z2841,(R (R (R Z7023 u52 52) u110 110) u116 116),Z2841,Z2841⟩,⟨Z3746,(R (R (R Z7618 u85 85) u110 110) u111 111),Z3746,Z3746⟩⟩,⟨⟨(R u24 Z1098 24),(R Z5078 u78 78),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u37 Z1959 37),(R (R (R Z6614 u52 52) u104 104) u116 116),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2982 121),(R Z7139 u110 110),(R u121 Z2982 121),(R u121 Z2982 121)⟩,⟨(R Z4066 u76 76),(R Z7788 u111 111),(R Z4066 u76 76),(R Z4066 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4120 u76 76),(R (R (R (R Z7833 u52 52) u110 110) u111 111) u116 116),(R u65 Z21 65)⟩,⟨Z1141,(R Z5111 u78 78),Z1141,Z1141⟩,⟨(R u57 Z2070 57),(R (R Z6693 u52 52) u116 116),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z3111 57),(R (R Z7166 u111 111) u128 128),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4296,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u27 Z1365 27),(R Z5460 u96 96),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2354 u38 38),(R Z6843 u111 111),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3359,(R (R Z7287 u52 52) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4474,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1516,Z5816,Z1516,Z1516⟩,⟨(R u101 Z2732 101),(R Z6951 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3595,(R Z7534 u111 111),Z3595,Z3595⟩⟩,⟨⟨Z928,Z4690,Z928,Z928⟩,⟨Z1814,(R Z6269 u110 110),Z1814,Z1814⟩,⟨(R (R (R (R Z2910 u88 88) u104 104) u116 116) u128 128),(R (R Z7049 u52 52) u116 116),(R (R (R (R Z2910 u88 88) u104 104) u116 116) u128 128),(R (R (R (R Z2910 u88 88) u104 104) u116 116) u128 128)⟩,⟨Z3805,Z7702,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4156 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1194,(R (R Z5139 u78 78) u96 96),Z1194,Z1194⟩,⟨(R Z2140 u44 44),(R Z6742 u110 110),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z3172,Z7205,Z3172,Z3172⟩⟩,⟨⟨(R Z324 u8 8),(R Z4328 u96 96),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1394,(R Z5538 u96 96),Z1394,Z1394⟩,⟨(R u121 Z2529 121),(R (R (R Z6870 u52 52) u110 110) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3413,(R (R Z7331 u85 85) u128 128),Z3413,Z3413⟩⟩,⟨⟨Z680,(R Z4530 u96 96),Z680,Z680⟩,⟨(R Z1551 u78 78),Z5985,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2791,(R (R Z6970 u85 85) u128 128),Z2791,Z2791⟩,⟨Z3642,(R (R (R Z7557 u52 52) u111 111) u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u91 Z977 91),Z4730,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1878 37),(R Z6411 u85 85),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u121 Z2934 121),Z7086,(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z3840,(R (R Z7742 u104 104) u110 110),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4210 u79 79) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R Z5194 u79 79),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u108 Z2205 108),(R Z6766 u85 85),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3221,(R Z7224 u85 85),Z3221,Z3221⟩⟩,⟨⟨Z460,Z4374,Z460,Z460⟩,⟨Z1447,Z5648,Z1447,Z1447⟩,⟨Z2585,Z6892,Z2585,Z2585⟩,⟨Z3479,(R Z7374 u104 104),Z3479,Z3479⟩⟩,⟨⟨(R u1 Z842 1),Z4568,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u24 Z1617 24),(R Z6050 u85 85),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2807,(R Z7004 u111 111),Z2807,Z2807⟩,⟨Z3706,(R Z7595 u85 85),Z3706,Z3706⟩⟩,⟨⟨(R (R Z1038 u88 88) u116 116),(R (R Z5009 u76 76) u96 96),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u101 Z1897 101),(R (R Z6556 u52 52) u116 116),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u57 Z2954 57),(R Z7122 u110 110),(R u57 Z2954 57),(R u57 Z2954 57)⟩,⟨Z3881,(R (R (R Z7765 u52 52) u116 116) u128 128),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4250 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1328,(R Z5369 u96 96),Z1328,Z1328⟩,⟨(R u37 Z2285 37),(R Z6808 u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3282,(R (R Z7261 u52 52) u116 116),Z3282,Z3282⟩⟩,⟨⟨(R Z509 u76 76),(R Z4426 u96 96),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1500,(R Z5728 u96 96),Z1500,Z1500⟩,⟨(R Z2642 u116 116),(R (R Z6913 u52 52) u116 116),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3546,(R (R (R Z7497 u52 52) u85 85) u116 116),Z3546,Z3546⟩⟩,⟨⟨Z906,Z4614,Z906,Z906⟩,⟨(R Z1735 u38 38),(R Z6181 u85 85),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2854,(R (R (R Z7027 u52 52) u111 111) u116 116),Z2854,Z2854⟩,⟨Z3752,(R (R (R (R Z7623 u52 52) u85 85) u111 111) u116 116),Z3752,Z3752⟩⟩,⟨⟨Z1102,(R Z5086 u78 78),Z1102,Z1102⟩,⟨(R u37 Z1969 37),(R Z6618 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7143,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,⟨(R (R Z4080 u76 76) u96 96),(R (R Z7792 u52 52) u116 116),(R (R Z4080 u76 76) u96 96),(R (R Z4080 u76 76) u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4098 u76 76),(R (R Z7806 u104 104) u110 110),(R u1 Z6 1)⟩,⟨(R u24 Z1107 24),(R Z5092 u78 78),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u37 Z1974 37),(R (R Z6626 u104 104) u128 128),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7149 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z162 u8 8),Z4262,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1345,Z5431,Z1345,Z1345⟩,⟨(R u37 Z2296 37),(R (R (R Z6814 u52 52) u85 85) u116 116),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3321,(R (R Z7267 u104 104) u111 111),Z3321,Z3321⟩⟩,⟨⟨(R u27 Z522 27),Z4446,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1505,(R Z5747 u96 96),Z1505,Z1505⟩,⟨(R u37 Z2703 37),Z6923,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3569,(R (R Z7518 u52 52) u116 116),Z3569,Z3569⟩⟩,⟨⟨Z913,Z4636,Z913,Z913⟩,⟨Z1762,(R Z6209 u110 110),Z1762,Z1762⟩,⟨Z2859,(R (R Z7032 u52 52) u116 116),Z2859,Z2859⟩,⟨Z3775,(R (R (R (R Z7629 u52 52) u85 85) u116 116) u128 128),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4128 u78 78),(R (R (R (R Z7839 u52 52) u110 110) u116 116) u128 128),(R u65 Z26 65)⟩,⟨Z1148,(R Z5117 u78 78),Z1148,Z1148⟩,⟨(R u121 Z2106 121),Z6722,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z3132 121),Z7177,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4306,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1381 91),Z5470,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2401,(R Z6850 u110 110),Z2401,Z2401⟩,⟨Z3378,Z7310,Z3378,Z3378⟩⟩,⟨⟨Z643,Z4502,Z643,Z643⟩,⟨Z1524,Z5871,Z1524,Z1524⟩,⟨Z2755,Z6957,Z2755,Z2755⟩,⟨Z3613,(R (R Z7540 u104 104) u110 110),Z3613,Z3613⟩⟩,⟨⟨Z933,Z4704,Z933,Z933⟩,⟨Z1822,(R Z6350 u85 85),Z1822,Z1822⟩,⟨(R u57 Z2918 57),Z7057,(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3814,(R Z7721 u110 110),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4178 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1200 u85 85),(R (R Z5147 u78 78) u96 96),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2157 108),(R Z6747 u128 128),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z3179,(R (R Z7211 u52 52) u116 116),Z3179,Z3179⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4348,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u27 Z1399 27),Z5585,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2558,(R Z6876 u111 111),Z2558,Z2558⟩,⟨Z3434,Z7353,Z3434,Z3434⟩⟩,⟨⟨Z691,(R Z4539 u96 96),Z691,Z691⟩,⟨(R u27 Z1559 27),(R (R Z6013 u52 52) u116 116),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2796,Z6990,Z2796,Z2796⟩,⟨Z3660,(R Z7578 u85 85),Z3660,Z3660⟩⟩,⟨⟨Z992,(R (R (R Z4910 u76 76) u78 78) u96 96),Z992,Z992⟩,⟨(R u37 Z1883 37),(R (R Z6429 u85 85) u111 111),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2942 121),Z7093,(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨Z3860,(R (R Z7747 u104 104) u128 128),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4220 u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1254,(R Z5231 u79 79),Z1254,Z1254⟩,⟨(R u112 (R u108 Z2254 108) 112),(R (R Z6775 u52 52) u116 116),(R u112 (R u108 Z2254 108) 112),(R u112 (R u108 Z2254 108) 112)⟩,⟨(R (R Z3260 u111 111) u128 128),(R Z7242 u110 110),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨Z471,Z4388,Z471,Z471⟩,⟨Z1469,Z5670,Z1469,Z1469⟩,⟨(R Z2590 u116 116),Z6898,(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3491,(R Z7385 u110 110),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z872 65),Z4580,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6070 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2829,(R (R Z7010 u104 104) u110 110),Z2829,Z2829⟩,⟨Z3718,(R Z7603 u85 85),Z3718,Z3718⟩⟩,⟨⟨Z1063,(R (R Z5059 u78 78) u79 79),Z1063,Z1063⟩,⟨(R u101 Z1903 101),(R (R Z6586 u52 52) u116 116),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2975 121),(R Z7131 u110 110),(R u121 Z2975 121),(R u121 Z2975 121)⟩,⟨(R (R Z4050 u76 76) u78 78),(R Z7774 u104 104),(R (R Z4050 u76 76) u78 78),(R (R Z4050 u76 76) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4107 u76 76),(R (R Z7810 u104 104) u111 111),(R u1 Z10 1)⟩,⟨(R u24 Z1111 24),(R Z5099 u78 78),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R (R Z2009 u104 104) u111 111),(R Z6665 u110 110),(R (R Z2009 u104 104) u111 111),(R (R Z2009 u104 104) u111 111)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R (R Z7159 u52 52) u110 110) u116 116),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R Z167 u8 8),(R Z4272 u96 96),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1351,Z5441,Z1351,Z1351⟩,⟨Z2335,Z6829,Z2335,Z2335⟩,⟨Z3331,(R (R Z7271 u104 104) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u91 Z558 91),Z4458,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1509,(R Z5751 u96 96),Z1509,Z1509⟩,⟨(R u37 Z2712 37),(R (R Z6928 u52 52) u116 116),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3575,(R Z7525 u110 110),Z3575,Z3575⟩⟩,⟨⟨Z920,Z4676,Z920,Z920⟩,⟨Z1774,Z6225,Z1774,Z1774⟩,⟨(R u24 Z2868 24),Z7039,(R u24 Z2868 24),(R u24 Z2868 24)⟩,⟨Z3783,(R Z7691 u110 110),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4140 u78 78),(R Z7846 u111 111),(R u65 Z30 65)⟩,⟨(R u24 Z1154 24),(R Z5124 u78 78),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2122,Z6729,Z2122,Z2122⟩,⟨(R u121 Z3142 121),(R Z7183 u111 111),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4316,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z1385 91),Z5503,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u57 Z2490 57),(R (R Z6857 u104 104) u110 110),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3385,(R (R Z7316 u52 52) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R (R Z666 u78 78) u79 79),Z4512,(R (R Z666 u78 78) u79 79),(R (R Z666 u78 78) u79 79)⟩,⟨Z1533,Z5954,Z1533,Z1533⟩,⟨Z2771,(R Z6962 u85 85),Z2771,Z2771⟩,⟨Z3620,(R Z7544 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u27 Z941 27),Z4716,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z6377 u110 110),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u57 Z2926 57),(R (R Z7064 u52 52) u116 116),(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨Z3820,(R (R (R Z7729 u52 52) u116 116) u128 128),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4186 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1206 24),(R Z5161 u78 78),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2168 u110 110),Z6754,(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R (R Z3205 u110 110) u128 128),(R Z7216 u85 85),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R u65 Z434 65),Z4359,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1403 27),Z5594,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2564 u52 52),(R Z6882 u128 128),(R Z2564 u52 52),(R Z2564 u52 52)⟩,⟨Z3441,(R (R Z7358 u52 52) u116 116),Z3441,Z3441⟩⟩,⟨⟨Z739,(R Z4546 u96 96),Z739,Z739⟩,⟨(R u27 Z1566 27),(R Z6026 u128 128),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2800,(R Z6996 u111 111),Z2800,Z2800⟩,⟨Z3670,(R Z7586 u85 85),Z3670,Z3670⟩⟩,⟨⟨Z1003,(R Z4962 u76 76),Z1003,Z1003⟩,⟨(R u101 Z1890 101),(R Z6509 u110 110),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2947 57),(R (R Z7099 u85 85) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3864,(R (R Z7758 u110 110) u128 128),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4238 u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5314,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2263 108),(R Z6798 u104 104),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3268,(R Z7251 u110 110),Z3268,Z3268⟩⟩,⟨⟨Z478,Z4408,Z478,Z478⟩,⟨Z1483,(R Z5714 u96 96),Z1483,Z1483⟩,⟨(R Z2615 u52 52),Z6903,(R Z2615 u52 52),(R Z2615 u52 52)⟩,⟨Z3512,(R (R Z7392 u52 52) u116 116),Z3512,Z3512⟩⟩,⟨⟨Z890,Z4598,Z890,Z890⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6087 u52 52) u116 116),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2837,(R Z7014 u104 104),Z2837,Z2837⟩,⟨Z3724,(R (R Z7609 u85 85) u104 104),Z3724,Z3724⟩⟩,⟨⟨Z1095,(R Z5074 u78 78),Z1095,Z1095⟩,⟨(R u101 Z1941 101),(R (R Z6606 u104 104) u110 110),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2979 121),Z7135,(R u121 Z2979 121),(R u121 Z2979 121)⟩,⟨(R Z4060 u76 76),(R Z7785 u110 110),(R Z4060 u76 76),(R Z4060 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4114 u76 76),(R (R (R (R Z7814 u52 52) u104 104) u116 116) u128 128),(R u1 Z18 1)⟩,⟨Z1138,(R (R Z5104 u78 78) u96 96),Z1138,Z1138⟩,⟨(R (R (R Z2035 u8 8) u38 38) u48 48),(R (R Z6689 u52 52) u116 116),(R (R (R Z2035 u8 8) u38 38) u48 48),(R (R (R Z2035 u8 8) u38 38) u48 48)⟩,⟨Z3105,(R (R (R Z7163 u52 52) u111 111) u116 116),Z3105,Z3105⟩⟩,⟨⟨(R Z191 u76 76),Z4290,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1356,Z5452,Z1356,Z1356⟩,⟨(R (R Z2350 u38 38) u48 48),Z6837,(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,⟨Z3351,(R (R Z7282 u110 110) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4468,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1513,Z5785,Z1513,Z1513⟩,⟨(R u37 Z2720 37),(R Z6946 u85 85),(R u37 Z2720 37),(R u37 Z2720 37)⟩,⟨Z3589,Z7529,Z3589,Z3589⟩⟩,⟨⟨Z925,Z4684,Z925,Z925⟩,⟨Z1801,Z6249,Z1801,Z1801⟩,⟨(R u24 Z2879 24),Z7044,(R u24 Z2879 24),(R u24 Z2879 24)⟩,⟨Z3789,(R Z7696 u128 128),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4148 u78 78) u96 96),(R Z7852 u128 128),(R u65 Z34 65)⟩,⟨Z1164,(R Z5134 u78 78),Z1164,Z1164⟩,⟨Z2135,(R Z6735 u85 85),Z2135,Z2135⟩,⟨Z3155,(R Z7187 u128 128),Z3155,Z3155⟩⟩,⟨⟨Z300,Z4324,Z300,Z300⟩,⟨(R u91 Z1390 91),Z5507,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u57 Z2503 57),(R Z6861 u104 104),(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3401,(R (R Z7324 u85 85) u104 104),Z3401,Z3401⟩⟩,⟨⟨Z677,(R Z4520 u96 96),Z677,Z677⟩,⟨(R Z1548 u96 96),(R Z5977 u85 85),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R Z2779 u38 38),(R (R (R Z6967 u52 52) u85 85) u116 116),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3637,(R Z7554 u110 110),Z3637,Z3637⟩⟩,⟨⟨(R u91 Z964 91),Z4724,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u108 Z1853 108),(R Z6400 u128 128),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u121 Z2931 121),(R Z7082 u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨Z3830,Z7738,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4198 u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1214 24),(R Z5188 u78 78),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R Z2194 u44 44),Z6761,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R (R Z3210 u110 110) u128 128),(R (R Z7221 u85 85) u110 110),(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩,⟨⟨(R u65 Z450 65),Z4368,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1424 91),(R Z5604 u96 96),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2574,(R Z6888 u85 85),Z2574,Z2574⟩,⟨Z3460,(R (R Z7371 u104 104) u110 110),Z3460,Z3460⟩⟩,⟨⟨(R Z747 u16 16),Z4556,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u91 Z1597 91),Z6036,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2804,(R Z7000 u128 128),Z2804,Z2804⟩,⟨Z3692,(R (R Z7592 u85 85) u111 111),Z3692,Z3692⟩⟩,⟨⟨Z1029,(R (R Z5002 u76 76) u96 96),Z1029,Z1029⟩,⟨(R u101 Z1894 101),Z6536,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 Z2951 57),(R Z7104 u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩,⟨Z3875,(R (R Z7762 u111 111) u128 128),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4244 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5328,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2278 37),Z6804,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3275,(R Z7256 u128 128),Z3275,Z3275⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4416,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1496,(R Z5722 u96 96),Z1496,Z1496⟩,⟨Z2633,Z6908,Z2633,Z2633⟩,⟨Z3524,(R (R Z7493 u85 85) u104 104),Z3524,Z3524⟩⟩,⟨⟨Z901,Z4608,Z901,Z901⟩,⟨Z1728,(R (R Z6154 u52 52) u116 116),Z1728,Z1728⟩,⟨Z2842,(R Z7024 u110 110),Z2842,Z2842⟩,⟨Z3747,(R (R (R (R Z7619 u52 52) u85 85) u110 110) u116 116),Z3747,Z3747⟩⟩,⟨⟨(R u24 Z1099 24),(R Z5079 u78 78),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u37 Z1960 37),(R (R (R Z6615 u52 52) u104 104) u116 116),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2998,(R Z7140 u111 111),Z2998,Z2998⟩,⟨(R Z4072 u76 76),(R Z7789 u111 111),(R Z4072 u76 76),(R Z4072 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4122 u78 78) u79 79),(R (R Z7834 u110 110) u111 111),(R u65 Z22 65)⟩,⟨(R (R Z1142 u85 85) u88 88),(R Z5112 u78 78),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨Z2086,(R (R (R Z6698 u52 52) u116 116) u128 128),Z2086,Z2086⟩,⟨(R u57 Z3112 57),(R (R Z7167 u52 52) u116 116),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4298,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u27 Z1377 27),(R Z5461 u96 96),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R Z2355 u38 38) u48 48),(R (R Z6844 u52 52) u116 116),(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,⟨Z3372,(R (R Z7288 u52 52) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z618,Z4478,Z618,Z618⟩,⟨Z1517,Z5834,Z1517,Z1517⟩,⟨(R u101 Z2734 101),(R Z6953 u110 110),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3598,(R (R Z7535 u52 52) u116 116),Z3598,Z3598⟩⟩,⟨⟨Z929,Z4692,Z929,Z929⟩,⟨Z1815,(R (R Z6277 u52 52) u116 116),Z1815,Z1815⟩,⟨(R (R (R (R Z2911 u88 88) u104 104) u116 116) u128 128),Z7050,(R (R (R (R Z2911 u88 88) u104 104) u116 116) u128 128),(R (R (R (R Z2911 u88 88) u104 104) u116 116) u128 128)⟩,⟨Z3809,Z7703,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4166 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1195 u85 85) u88 88),(R (R Z5142 u78 78) u96 96),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R Z2141 u44 44),(R Z6743 u111 111),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z3173,Z7206,Z3173,Z3173⟩⟩,⟨⟨(R Z352 u79 79),Z4330,(R Z352 u79 79),(R Z352 u79 79)⟩,⟨(R u27 Z1395 27),Z5550,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u121 Z2532 121),(R Z6871 u110 110),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3415,Z7343,Z3415,Z3415⟩⟩,⟨⟨Z681,(R Z4532 u96 96),Z681,Z681⟩,⟨(R (R Z1552 u78 78) u96 96),Z5994,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2792,Z6982,Z2792,Z2792⟩,⟨Z3645,(R Z7559 u111 111),Z3645,Z3645⟩⟩,⟨⟨(R u91 Z980 91),Z4732,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1879 37),(R (R Z6417 u85 85) u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2935 121),(R Z7087 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨Z3841,(R (R Z7743 u104 104) u111 111),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4212 u79 79) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 (R Z1224 u8 8) 24),(R (R Z5197 u79 79) u96 96),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R Z2222 u111 111),Z6769,(R Z2222 u111 111),(R Z2222 u111 111)⟩,⟨Z3234,(R Z7225 u85 85),Z3234,Z3234⟩⟩,⟨⟨Z462,(R Z4378 u96 96),Z462,Z462⟩,⟨Z1455,Z5649,Z1455,Z1455⟩,⟨Z2586,(R Z6893 u104 104),Z2586,Z2586⟩,⟨Z3483,(R Z7375 u104 104),Z3483,Z3483⟩⟩,⟨⟨(R u1 Z849 1),Z4570,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R u24 Z1621 24),(R Z6052 u85 85),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2811,(R (R Z7005 u52 52) u116 116),Z2811,Z2811⟩,⟨Z3708,(R (R Z7597 u85 85) u104 104),Z3708,Z3708⟩⟩,⟨⟨(R (R Z1040 u88 88) u116 116),(R (R Z5011 u76 76) u96 96),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u101 Z1898 101),Z6558,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2955 57),(R (R Z7124 u52 52) u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩,⟨Z3888,(R (R Z7770 u104 104) u110 110),Z3888,Z3888⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4252 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1329,Z5378,Z1329,Z1329⟩,⟨(R u37 Z2287 37),(R Z6809 u85 85),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R Z3288 u48 48),Z7262,(R Z3288 u48 48),(R Z3288 u48 48)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4428 u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1501,(R Z5739 u96 96),Z1501,Z1501⟩,⟨(R Z2644 u116 116),Z6914,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3550,(R Z7498 u85 85),Z3550,Z3550⟩⟩,⟨⟨Z908,Z4616,Z908,Z908⟩,⟨(R Z1737 u38 38),(R Z6182 u85 85),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2855,(R Z7028 u111 111),Z2855,Z2855⟩,⟨Z3754,(R (R Z7624 u85 85) u111 111),Z3754,Z3754⟩⟩,⟨⟨Z1103,(R Z5088 u78 78),Z1103,Z1103⟩,⟨(R u37 Z1970 37),(R Z6619 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7144 u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,⟨(R Z4082 u76 76),(R (R (R Z7793 u52 52) u116 116) u128 128),(R Z4082 u76 76),(R Z4082 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4100 u76 76),(R (R (R Z7807 u104 104) u110 110) u128 128),(R u1 Z7 1)⟩,⟨(R u24 Z1108 24),(R Z5093 u78 78),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u101 Z1996 101),(R (R Z6628 u104 104) u128 128),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z7150 u104 104),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R Z163 u8 8),Z4264,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1347,(R Z5432 u96 96),Z1347,Z1347⟩,⟨(R u101 Z2320 101),(R Z6815 u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3322,(R (R (R Z7268 u52 52) u104 104) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u27 Z528 27),Z4448,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1506,(R Z5748 u96 96),Z1506,Z1506⟩,⟨(R u37 Z2706 37),(R Z6924 u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3570,Z7520,Z3570,Z3570⟩⟩,⟨⟨Z914,Z4638,Z914,Z914⟩,⟨Z1763,(R Z6212 u110 110),Z1763,Z1763⟩,⟨Z2862,(R (R (R Z7033 u52 52) u116 116) u128 128),Z2862,Z2862⟩,⟨Z3776,(R Z7630 u85 85),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4132 u78 78),(R (R (R Z7843 u52 52) u111 111) u116 116),(R u65 Z27 65)⟩,⟨(R u24 Z1150 24),(R Z5118 u78 78),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨(R u121 Z2109 121),(R Z6723 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z3136 121),Z7178,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z247,Z4308,Z247,Z247⟩,⟨(R u91 Z1382 91),Z5472,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2403 u48 48),(R (R Z6852 u52 52) u116 116),(R Z2403 u48 48),(R Z2403 u48 48)⟩,⟨Z3380,Z7311,Z3380,Z3380⟩⟩,⟨⟨Z644,Z4504,Z644,Z644⟩,⟨Z1525,Z5872,Z1525,Z1525⟩,⟨Z2757,(R Z6958 u128 128),Z2757,Z2757⟩,⟨Z3614,(R (R Z7541 u104 104) u111 111),Z3614,Z3614⟩⟩,⟨⟨Z934,Z4710,Z934,Z934⟩,⟨Z1825,Z6357,Z1825,Z1825⟩,⟨(R u57 Z2920 57),Z7058,(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨Z3816,(R (R (R Z7723 u52 52) u111 111) u116 116),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4180 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1202 24),(R Z5153 u78 78),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u108 Z2158 108),Z6750,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z3180,Z7212,Z3180,Z3180⟩⟩,⟨⟨Z406,Z4354,Z406,Z406⟩,⟨(R u27 Z1400 27),Z5586,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2560,(R (R Z6878 u52 52) u116 116),Z2560,Z2560⟩,⟨Z3436,(R Z7354 u104 104),Z3436,Z3436⟩⟩,⟨⟨(R Z694 u16 16),(R Z4540 u96 96),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u27 Z1560 27),(R (R Z6014 u52 52) u116 116),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2797,Z6992,Z2797,Z2797⟩,⟨Z3661,(R Z7579 u85 85),Z3661,Z3661⟩⟩,⟨⟨(R u24 Z995 24),(R (R Z4917 u76 76) u78 78),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u37 Z1885 37),(R (R Z6431 u85 85) u111 111),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2943 121),(R Z7096 u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨Z3861,(R (R Z7754 u110 110) u111 111),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4222 u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z5264 u79 79) u96 96),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u112 (R u108 Z2255 108) 112),(R Z6778 u128 128),(R u112 (R u108 Z2255 108) 112),(R u112 (R u108 Z2255 108) 112)⟩,⟨(R (R Z3262 u111 111) u128 128),(R (R Z7244 u52 52) u116 116),(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩⟩,⟨⟨Z472,Z4398,Z472,Z472⟩,⟨Z1470,Z5703,Z1470,Z1470⟩,⟨(R Z2591 u116 116),Z6899,(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3495,(R (R Z7387 u110 110) u128 128),Z3495,Z3495⟩⟩,⟨⟨(R Z878 u85 85),Z4584,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6082 u111 111),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2830,(R (R Z7011 u104 104) u111 111),Z2830,Z2830⟩,⟨Z3719,(R (R (R Z7606 u85 85) u104 104) u110 110),Z3719,Z3719⟩⟩,⟨⟨Z1065,(R (R Z5060 u78 78) u79 79),Z1065,Z1065⟩,⟨(R u101 Z1904 101),(R (R Z6588 u52 52) u116 116),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u121 Z2976 121),(R Z7132 u111 111),(R u121 Z2976 121),(R u121 Z2976 121)⟩,⟨(R (R Z4052 u76 76) u78 78),(R (R Z7775 u104 104) u128 128),(R (R Z4052 u76 76) u78 78),(R (R Z4052 u76 76) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4108 u76 76),(R (R (R Z7811 u104 104) u111 111) u128 128),(R u1 Z11 1)⟩,⟨Z1112,(R Z5100 u78 78),Z1112,Z1112⟩,⟨(R (R Z2032 u38 38) u48 48),(R (R Z6669 u110 110) u128 128),(R (R Z2032 u38 38) u48 48),(R (R Z2032 u38 38) u48 48)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z7160 u110 110),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u72 Z173 72),Z4276,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1353,Z5442,Z1353,Z1353⟩,⟨Z2336,Z6830,Z2336,Z2336⟩,⟨Z3337,(R (R Z7278 u110 110) u111 111),Z3337,Z3337⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4460,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨Z1510,(R Z5752 u96 96),Z1510,Z1510⟩,⟨(R u37 Z2714 37),Z6929,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3577,(R Z7526 u111 111),Z3577,Z3577⟩⟩,⟨⟨Z921,Z4678,Z921,Z921⟩,⟨Z1787,(R Z6229 u128 128),Z1787,Z1787⟩,⟨(R u24 Z2869 24),(R Z7040 u85 85),(R u24 Z2869 24),(R u24 Z2869 24)⟩,⟨Z3784,(R (R Z7693 u52 52) u116 116),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4142 u78 78),(R (R Z7849 u52 52) u116 116),(R u65 Z31 65)⟩,⟨(R u24 Z1156 24),(R Z5125 u78 78),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z2124,(R Z6730 u128 128),Z2124,Z2124⟩,⟨(R u121 Z3143 121),(R (R Z7184 u52 52) u116 116),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4318,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z1387 91),Z5504,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u57 Z2493 57),(R (R Z6858 u104 104) u111 111),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3386,Z7318,Z3386,Z3386⟩⟩,⟨⟨(R (R Z668 u78 78) u79 79),(R Z4514 u96 96),(R (R Z668 u78 78) u79 79),(R (R Z668 u78 78) u79 79)⟩,⟨Z1535,Z5961,Z1535,Z1535⟩,⟨(R Z2776 u38 38),(R (R Z6963 u85 85) u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3632,(R (R Z7545 u104 104) u128 128),Z3632,Z3632⟩⟩,⟨⟨(R u27 Z945 27),Z4718,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z6386 u52 52) u116 116),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u57 Z2928 57),Z7065,(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨Z3823,(R Z7733 u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4188 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1208 24),(R Z5163 u78 78),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2170,(R Z6758 u110 110),Z2170,Z2170⟩,⟨(R Z3206 u128 128),(R Z7217 u85 85),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u65 Z437 65),Z4360,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1404 27),Z5596,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2565 u52 52),Z6884,(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3443,Z7359,Z3443,Z3443⟩⟩,⟨⟨Z742,(R Z4548 u96 96),Z742,Z742⟩,⟨(R u27 Z1570 27),(R Z6028 u128 128),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2801,(R (R Z6997 u52 52) u116 116),Z2801,Z2801⟩,⟨Z3689,(R Z7588 u85 85),Z3689,Z3689⟩⟩,⟨⟨(R u24 Z1006 24),(R Z4965 u76 76),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u101 Z1891 101),(R Z6513 u111 111),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2948 57),(R (R Z7101 u85 85) u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3866,(R (R (R Z7759 u52 52) u111 111) u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4239 u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5315,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u112 (R u108 Z2266 108) 112),(R Z6800 u110 110),(R u112 (R u108 Z2266 108) 112),(R u112 (R u108 Z2266 108) 112)⟩,⟨Z3269,(R (R Z7253 u52 52) u116 116),Z3269,Z3269⟩⟩,⟨⟨Z481,Z4410,Z481,Z481⟩,⟨Z1489,(R Z5715 u96 96),Z1489,Z1489⟩,⟨(R Z2616 u52 52),(R Z6904 u85 85),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3515,(R (R (R Z7394 u52 52) u116 116) u128 128),Z3515,Z3515⟩⟩,⟨⟨Z894,Z4600,Z894,Z894⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6088 u52 52) u116 116),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2839,(R (R Z7015 u104 104) u128 128),Z2839,Z2839⟩,⟨Z3742,(R (R Z7610 u85 85) u104 104),Z3742,Z3742⟩⟩,⟨⟨(R u24 Z1096 24),(R Z5076 u78 78),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R (R Z1957 u104 104) u110 110),(R (R Z6610 u104 104) u111 111),(R (R Z1957 u104 104) u110 110),(R (R Z1957 u104 104) u110 110)⟩,⟨(R u121 Z2980 121),(R Z7136 u128 128),(R u121 Z2980 121),(R u121 Z2980 121)⟩,⟨(R Z4062 u76 76),(R (R Z7786 u110 110) u128 128),(R Z4062 u76 76),(R Z4062 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4116 u76 76),(R Z7815 u104 104),(R u65 Z19 65)⟩,⟨Z1139,(R Z5105 u78 78),Z1139,Z1139⟩,⟨(R (R (R Z2037 u8 8) u38 38) u48 48),(R (R Z6690 u52 52) u116 116),(R (R (R Z2037 u8 8) u38 38) u48 48),(R (R (R Z2037 u8 8) u38 38) u48 48)⟩,⟨(R u57 Z3106 57),(R Z7164 u111 111),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z194,Z4292,Z194,Z194⟩,⟨Z1357,(R Z5454 u96 96),Z1357,Z1357⟩,⟨(R (R Z2351 u38 38) u48 48),(R Z6840 u104 104),(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,⟨Z3352,(R (R (R Z7283 u52 52) u111 111) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R Z589 u44 44),(R Z4470 u96 96),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1514,Z5812,Z1514,Z1514⟩,⟨Z2722,Z6949,Z2722,Z2722⟩,⟨Z3591,(R Z7530 u128 128),Z3591,Z3591⟩⟩,⟨⟨Z926,Z4686,Z926,Z926⟩,⟨Z1812,Z6254,Z1812,Z1812⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z7045 u104 104),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,⟨Z3791,(R Z7699 u110 110),Z3791,Z3791⟩⟩⟩,⟨⟨⟨Z35,(R Z4150 u78 78),Z35,Z35⟩,⟨Z1168,(R Z5136 u78 78),Z1168,Z1168⟩,⟨Z2136,Z6737,Z2136,Z2136⟩,⟨Z3158,(R Z7202 u85 85),Z3158,Z3158⟩⟩,⟨⟨(R Z322 u8 8),(R Z4326 u96 96),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1391 91),Z5508,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u57 Z2506 57),(R (R Z6862 u104 104) u128 128),(R u57 Z2506 57),(R u57 Z2506 57)⟩,⟨Z3403,(R (R Z7326 u85 85) u110 110),Z3403,Z3403⟩⟩,⟨⟨Z678,(R Z4522 u96 96),Z678,Z678⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5978 u85 85),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2784,(R Z6968 u85 85),Z2784,Z2784⟩,⟨Z3639,(R Z7555 u110 110),Z3639,Z3639⟩⟩,⟨⟨(R u91 Z967 91),Z4726,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u108 Z1859 108),(R Z6406 u85 85),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2932 121),Z7084,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z3835,Z7739,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4202 u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1216 24),(R Z5189 u78 78),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R Z2195 u44 44),Z6762,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z3211,(R (R Z7222 u85 85) u111 111),Z3211,Z3211⟩⟩,⟨⟨Z455,Z4370,Z455,Z455⟩,⟨(R u91 Z1429 91),(R Z5606 u96 96),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2577,Z6890,Z2577,Z2577⟩,⟨Z3463,(R (R Z7372 u104 104) u111 111),Z3463,Z3463⟩⟩,⟨⟨Z830,Z4560,Z830,Z830⟩,⟨(R (R Z1603 u79 79) u96 96),Z6038,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2805,(R Z7001 u104 104),Z2805,Z2805⟩,⟨Z3694,(R (R (R Z7593 u52 52) u85 85) u116 116),Z3694,Z3694⟩⟩,⟨⟨(R Z1036 u88 88),(R (R Z5003 u76 76) u96 96),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1895 101),(R Z6538 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2952 57),(R Z7105 u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩,⟨Z3879,(R (R Z7763 u52 52) u116 116),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4246 u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1307,Z5336,Z1307,Z1307⟩,⟨(R u37 Z2281 37),(R Z6805 u128 128),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3277,(R Z7257 u104 104),Z3277,Z3277⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4422,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R Z1498 u85 85),(R Z5723 u96 96),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2639,(R Z6909 u104 104),Z2639,Z2639⟩,⟨Z3525,(R (R Z7495 u85 85) u110 110),Z3525,Z3525⟩⟩,⟨⟨Z904,Z4610,Z904,Z904⟩,⟨(R Z1733 u38 38),Z6170,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2850,(R Z7025 u110 110),Z2850,Z2850⟩,⟨Z3749,(R (R Z7620 u85 85) u110 110),Z3749,Z3749⟩⟩,⟨⟨Z1100,(R Z5084 u78 78),Z1100,Z1100⟩,⟨(R u37 Z1961 37),(R (R (R Z6616 u52 52) u104 104) u116 116),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7141 u52 52) u116 116),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,⟨(R Z4074 u76 76),(R (R Z7790 u111 111) u128 128),(R Z4074 u76 76),(R Z4074 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4124 u78 78) u79 79),(R (R Z7835 u110 110) u111 111),(R u65 Z23 65)⟩,⟨(R (R Z1144 u85 85) u88 88),(R Z5113 u78 78),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u121 Z2096 121),Z6717,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z3117 57),(R (R Z7168 u52 52) u116 116),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z4300,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u91 Z1378 91),(R Z5462 u96 96),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2394,Z6845,Z2394,Z2394⟩,⟨Z3373,(R (R (R Z7289 u52 52) u116 116) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z621,Z4490,Z621,Z621⟩,⟨Z1518,Z5858,Z1518,Z1518⟩,⟨(R u101 Z2738 101),(R Z6954 u111 111),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3602,Z7536,Z3602,Z3602⟩⟩,⟨⟨Z930,Z4696,Z930,Z930⟩,⟨Z1817,(R (R Z6278 u52 52) u116 116),Z1817,Z1817⟩,⟨(R u57 Z2915 57),Z7051,(R u57 Z2915 57),(R u57 Z2915 57)⟩,⟨Z3810,(R (R (R Z7708 u52 52) u104 104) u116 116),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4168 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1196 u85 85) u88 88),(R (R Z5144 u78 78) u96 96),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u108 Z2145 108),(R (R Z6744 u52 52) u116 116),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z3174,(R Z7207 u104 104),Z3174,Z3174⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4332,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u27 Z1396 27),Z5582,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2537,(R Z6872 u110 110),Z2537,Z2537⟩,⟨Z3417,Z7344,Z3417,Z3417⟩⟩,⟨⟨Z688,(R Z4534 u96 96),Z688,Z688⟩,⟨Z1553,(R Z5997 u104 104),Z1553,Z1553⟩,⟨Z2793,Z6983,Z2793,Z2793⟩,⟨Z3651,(R (R Z7560 u111 111) u128 128),Z3651,Z3651⟩⟩,⟨⟨(R u91 Z982 91),(R (R Z4906 u76 76) u78 78),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1880 37),(R (R Z6418 u85 85) u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2939 121),(R Z7089 u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨Z3854,(R (R (R Z7744 u52 52) u104 104) u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4214 u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 (R Z1225 u8 8) 24),(R Z5204 u79 79),(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨(R u112 (R u108 Z2250 108) 112),(R Z6771 u104 104),(R u112 (R u108 Z2250 108) 112),(R u112 (R u108 Z2250 108) 112)⟩,⟨Z3252,(R (R Z7226 u85 85) u128 128),Z3252,Z3252⟩⟩,⟨⟨Z463,(R Z4380 u96 96),Z463,Z463⟩,⟨Z1461,(R Z5659 u96 96),Z1461,Z1461⟩,⟨Z2587,(R Z6895 u110 110),Z2587,Z2587⟩,⟨Z3486,(R (R Z7376 u104 104) u128 128),Z3486,Z3486⟩⟩,⟨⟨Z852,Z4572,Z852,Z852⟩,⟨(R u24 Z1624 24),Z6058,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨Z2813,Z7006,Z2813,Z2813⟩,⟨Z3713,(R (R Z7599 u85 85) u110 110),Z3713,Z3713⟩⟩,⟨⟨(R (R Z1041 u88 88) u116 116),(R Z5052 u76 76),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u101 Z1899 101),(R Z6570 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2956 57),Z7126,(R u57 Z2956 57),(R u57 Z2956 57)⟩,⟨Z3890,(R (R Z7771 u104 104) u111 111),Z3890,Z3890⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4256,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1330,Z5412,Z1330,Z1330⟩,⟨(R u37 Z2290 37),(R (R Z6810 u85 85) u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3317,Z7263,Z3317,Z3317⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4430,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1502,(R Z5740 u96 96),Z1502,Z1502⟩,⟨(R Z2645 u116 116),Z6915,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3563,(R Z7499 u85 85),Z3563,Z3563⟩⟩,⟨⟨Z909,Z4618,Z909,Z909⟩,⟨Z1759,Z6189,Z1759,Z1759⟩,⟨Z2856,(R Z7029 u111 111),Z2856,Z2856⟩,⟨Z3756,(R (R Z7625 u85 85) u111 111),Z3756,Z3756⟩⟩,⟨⟨Z1104,(R Z5089 u78 78),Z1104,Z1104⟩,⟨(R u37 Z1971 37),(R Z6621 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7146 u104 104) u110 110),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,⟨(R Z4084 u76 76),(R (R (R Z7803 u104 104) u110 110) u111 111),(R Z4084 u76 76),(R Z4084 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29699 ok29699)
