import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s25316 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9297861658262689251352) (lf 57349) (lf 57349)) (node (lf 99517413531813) (lf 9298167921729048674362) (lf 99517413531813) (lf 99517413531813)) (node (lf 96718788228421268019740704) (lf 8559982881516640485388) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 140753663525040)) (node (node (lf 3288604685) (lf 9150341751067296202780) (lf 3288604685) (lf 3288604685)) (node (lf 4094009381) (lf 9371981935014948159574) (lf 4094009381) (lf 4094009381)) (node (lf 1761367) (lf 8560009907512451268628) (lf 1761367) (lf 1761367)) (lf 70926889492573)) (node (node (lf 2214797333) (lf 8486285992607378423848) (lf 2214797333) (lf 2214797333)) (node (lf 483379) (lf 806241100657721370) (lf 483379) (lf 483379)) (node (lf 8657838161) (lf 738678307201253408) (lf 8657838161) (lf 8657838161)) (lf 141303956250849)) (node (node (lf 121508719763613) (lf 9150449846254446313516) (lf 121508719763613) (lf 121508719763613)) (node (lf 1548349) (lf 666607517010395144) (lf 1548349) (lf 1548349)) (node (lf 108807751488355205487591464) (lf 1044931877553176624) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3244349))) (node (node (node (lf 2483101701) (lf 8486276976612030644248) (lf 2483101701) (lf 2483101701)) (node (lf 11342766243) (lf 8486511185782886891584) (lf 11342766243) (lf 11342766243)) (node (lf 15369674953) (lf 738667309400621068) (lf 15369674953) (lf 15369674953)) (lf 2056371)) (node (node (lf 10134659219) (lf 7084387479601361141788) (lf 10134659219) (lf 10134659219)) (node (lf 130304007577765) (lf 9150666049822886068324) (lf 130304007577765) (lf 130304007577765)) (node (lf 8120885273) (lf 1062930883168223252) (lf 8120885273) (lf 8120885273)) (lf 139104664527037)) (node (node (lf 10404224882845128286226) (lf 7379562412976084877352) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 9002857885867424759956) (lf 135800692539428) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 59930430971941) (lf 87966299504672) (lf 59930430971941) (lf 59930430971941)) (lf 3178761)) (node (node (lf 10671579287) (lf 8855473077860397006892) (lf 10671579287) (lf 10671579287)) (node (lf 68723839311901) (lf 8117288043145546956808) (lf 68723839311901) (lf 68723839311901)) (node (lf 68726792429613) (lf 1062952873400778812) (lf 68726792429613) (lf 68726792429613)) (lf 3211609))) (node (node (node (lf 1122439) (lf 9298023787849274884120) (lf 1122439) (lf 1122439)) (node (lf 89464347826477860678582308) (lf 8855401035659521736776) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 4899528713) (lf 846753701128798220) (lf 4899528713) (lf 4899528713)) (lf 16443547861)) (node (node (lf 83418980840614172431630340) (lf 9371954881531346681884) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7449468967) (lf 846775145363636232) (lf 7449468967) (lf 7449468967)) (node (lf 12839492374438441811996) (lf 720660610156855322) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 140754603131070)) (node (node (lf 51129505521691) (lf 8855401018067335692328) (lf 51129505521691) (lf 51129505521691)) (node (lf 2023615) (lf 135804450734160) (lf 2023615) (lf 2023615)) (node (lf 134706081079461) (lf 792723699739787300) (lf 134706081079461) (lf 134706081079461)) (lf 3277083)) (node (node (lf 106113677910169) (lf 8264979113515059462196) (lf 106113677910169) (lf 106113677910169)) (node (lf 139101174472877) (lf 792708308590264328) (lf 139101174472877) (lf 139101174472877)) (node (lf 1648379043718676526) (lf 140746078945350) (lf 1648379043718676526) (lf 1648379043718676526)) (lf 3309929))) (node (node (node (lf 900812293645844612) (lf 8412724187497681911832) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 128104984289417) (lf 9150548947436481200212) (lf 128104984289417) (lf 128104984289417)) (node (lf 5839151123) (lf 1152998479011381260) (lf 5839151123) (lf 5839151123)) (lf 141303956185273)) (node (node (lf 7822230220957683957892) (lf 8855446048566051340318) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 97318524526761) (lf 98415686500364) (lf 97318524526761) (lf 97318524526761)) (node (lf 1576329145255378974) (lf 1044919782925271066) (lf 1576329145255378974) (lf 1576329145255378974)) (lf 70926889525313)) (node (node (lf 85837127663781805736280076) (lf 7084333445201925619756) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953526425) (lf 5903588682303826657288) (lf 12953526425) (lf 12953526425)) (node (lf 62129454243913) (lf 8707854084876131860516) (lf 62129454243913) (lf 62129454243913)) (lf 3260715)) (node (node (lf 11208532131) (lf 8486511179185817124916) (lf 11208532131) (lf 11208532131)) (node (lf 12953575599) (lf 6051198665889813790732) (lf 12953575599) (lf 12953575599)) (node (lf 62129722695729) (lf 1062977062791118952) (lf 62129722695729) (lf 62129722695729)) (lf 3449251)))) (node (node (node (node (lf 286727) (lf 6862945483724127797272) (lf 286727) (lf 286727)) (node (lf 125905424130181) (lf 8265042170506912530496) (lf 125905424130181) (lf 125905424130181)) (node (lf 106115557171361) (lf 6051252709085342334988) (lf 106115557171361) (lf 106115557171361)) (lf 111830139851395718072385586)) (node (node (lf 5436088329) (lf 7084324429206577840156) (lf 5436088329) (lf 5436088329)) (node (lf 7315365933) (lf 8855464099248444571744) (lf 7315365933) (lf 7315365933)) (node (lf 16510542034) (lf 8117306064141126238228) (lf 16510542034) (lf 16510542034)) (lf 114852675792889672658419804)) (node (node (lf 84122774184073) (lf 6862999535715749363752) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466531) (lf 135800021450778) (lf 1466531) (lf 1466531)) (node (lf 141302345474209) (lf 8117360113933724549152) (lf 141302345474209) (lf 141302345474209)) (lf 9482770506747171700928)) (node (node (lf 121508719730829) (lf 8855337969871575646252) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311931) (lf 6493947543058389352456) (lf 68723839311931) (lf 68723839311931)) (node (lf 132506789388489) (lf 8560280138883256778800) (lf 132506789388489) (lf 132506789388489)) (lf 3350935))) (node (node (node (lf 9463472261) (lf 7084360455804573614104) (lf 9463472261) (lf 9463472261)) (node (lf 11745419427) (lf 9371954901322555981888) (lf 11745419427) (lf 11745419427)) (node (lf 125358554284164) (lf 8707601870102859120652) (lf 125358554284164) (lf 125358554284164)) (lf 9224480056518695862450)) (node (node (lf 14161207443) (lf 8486367050803601473564) (lf 14161207443) (lf 14161207443)) (node (lf 103915460010125) (lf 9298276037806919712880) (lf 103915460010125) (lf 103915460010125)) (node (lf 8120868937) (lf 81371243085844) (lf 8120868937) (lf 8120868937)) (lf 9445872513900345000124)) (node (node (lf 87421711769747) (lf 8855301938875533361192) (lf 87421711769747) (lf 87421711769747)) (node (lf 516119) (lf 135801497845808) (lf 516119) (lf 516119)) (node (lf 13134604257418583777316) (lf 990879885126402080) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 3440913)) (node (node (lf 2214846493) (lf 9298276000423524368428) (lf 2214846493) (lf 2214846493)) (node (lf 68723570745373) (lf 6493992579054663139336) (lf 68723570745373) (lf 68723570745373)) (node (lf 139104396091565) (lf 103361475641404) (lf 139104396091565) (lf 139104396091565)) (lf 3244381))) (node (node (node (lf 1368199) (lf 8855337958876459368472) (lf 1368199) (lf 1368199)) (node (lf 128104447402149) (lf 8855464086054305038408) (lf 128104447402149) (lf 128104447402149)) (node (lf 7047028745) (lf 846753703142064140) (lf 7047028745) (lf 7047028745)) (lf 1040503)) (node (node (lf 99516071190675) (lf 9298239962830412316700) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819243183) (lf 990890333439754248) (lf 12819243183) (lf 12819243183)) (node (lf 139103053717661) (lf 792718201510559770) (lf 139103053717661) (lf 139103053717661)) (lf 70927023841393)) (node (node (lf 33537051025421) (lf 9298167911833444024360) (lf 33537051025421) (lf 33537051025421)) (node (lf 9076653869361316282518) (lf 129754385449040) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1892455) (lf 846766895268331556) (lf 1892455) (lf 1892455)) (lf 3326241)) (node (node (lf 123705863938201) (lf 7896071253637961613364) (lf 123705863938201) (lf 123705863938201)) (node (lf 139100905906333) (lf 8707709954294892953608) (lf 139100905906333) (lf 139100905906333)) (node (lf 62129856946281) (lf 1044956066809086032) (lf 62129856946281) (lf 62129856946281)) (lf 3260783))) (node (node (node (lf 3020136461) (lf 9371954879332323426328) (lf 3020136461) (lf 3020136461)) (node (lf 8560118005452542083208) (lf 9150666041026793046100) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 117661972979858) (lf 9445723834631716569100) (lf 117661972979858) (lf 117661972979858)) (lf 1121531563521933496)) (node (node (lf 10268893331) (lf 6420241649148895789096) (lf 10268893331) (lf 10268893331)) (node (lf 132503030849705) (lf 76973800554508) (lf 132503030849705) (lf 132503030849705)) (node (lf 8657838173) (lf 8560280126788628873242) (lf 8657838173) (lf 8657838173)) (lf 70926620958785)) (node (node (lf 121506840682651) (lf 7896017206044386557996) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711622809) (lf 630578719320277000) (lf 16711622809) (lf 16711622809)) (node (lf 57731273269289) (lf 846773491667009584) (lf 57731273269289) (lf 57731273269289)) (lf 3178801)) (node (node (lf 29139809902627) (lf 9371954894725486215220) (lf 29139809902627) (lf 29139809902627)) (node (lf 12819325087) (lf 666609716033650700) (lf 12819325087) (lf 12819325087)) (lf 70926084153425) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 8486258962213521129496) (lf 1204357) (lf 1204357)) (node (lf 6641602578041397330052) (lf 8855392024062220468288) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115288670369) (lf 720652911562194956) (lf 106115288670369) (lf 106115288670369)) (lf 2007251)) (node (node (lf 1225023082331373576) (lf 9297933718055750565916) (lf 1225023082331373576) (lf 1225023082331373576)) (node (lf 59926672416805) (lf 9150666047623862812768) (lf 59926672416805) (lf 59926672416805)) (node (lf 6510272597) (lf 8117360107336654782484) (lf 6510272597) (lf 6510272597)) (lf 139105067180253)) (node (node (lf 101715631349897) (lf 8855247895680004816936) (lf 101715631349897) (lf 101715631349897)) (node (lf 33538661720085) (lf 98417028759584) (lf 33538661720085) (lf 33538661720085)) (node (lf 140752589652128) (lf 9445525687243228184608) (lf 140752589652128) (lf 140752589652128)) (lf 3162371)) (node (node (lf 8117414157133615890572) (lf 9150539918246993887276) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 33539064438813) (lf 8117261021547782684680) (lf 33539064438813) (lf 33539064438813)) (node (lf 136905372803273) (lf 8707908134668730171440) (lf 136905372803273) (lf 136905372803273)) (lf 3506497))) (node (node (node (lf 10000375941) (lf 8412526029114077249560) (lf 10000375941) (lf 10000375941)) (node (lf 8486285992611741450374) (lf 9298239982621621616704) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1468220762355195910) (lf 792710504929165324) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 7852433461)) (node (node (lf 29138736029715) (lf 9298059818845317169180) (lf 29138736029715) (lf 29138736029715)) (node (lf 846773498580074636) (lf 806221308240166920) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6510157849) (lf 990873289264693268) (lf 6510157849) (lf 6510157849)) (lf 2089087)) (node (node (lf 86871888846994) (lf 8412616109902717845544) (lf 86871888846994) (lf 86871888846994)) (node (lf 1515687) (lf 103366106153020) (lf 1515687) (lf 1515687)) (node (lf 130307497681061) (lf 1153009474127659040) (lf 130307497681061) (lf 130307497681061)) (lf 3195157)) (node (node (lf 6509830175) (lf 7896107279136445759534) (lf 6509830175) (lf 6509830175)) (node (lf 106115557187765) (lf 8560027915313891016712) (lf 106115557187765) (lf 106115557187765)) (node (lf 131957302001836) (lf 990895279497248828) (lf 131957302001836) (lf 131957302001836)) (lf 3244383))) (node (node (node (lf 4899282953) (lf 8486457120597125791768) (lf 4899282953) (lf 4899282953)) (node (lf 101716705222821) (lf 9150666034429723279432) (lf 101716705222821) (lf 101716705222821)) (node (lf 893009) (lf 1044912086343794700) (lf 893009) (lf 893009)) (lf 2089207)) (node (node (lf 117108525703317) (lf 9372080982320913285148) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719401) (lf 806229005090111500) (lf 3288719401) (lf 3288719401)) (node (lf 138553499295900) (lf 8707655920994969059354) (lf 138553499295900) (lf 138553499295900)) (lf 70927023808577)) (node (node (lf 33537319477269) (lf 9150611973642008690728) (lf 33537319477269) (lf 33537319477269)) (node (lf 4362543145) (lf 16576790608) (lf 4362543145) (lf 4362543145)) (node (lf 1108013067185963174) (lf 990882084149575716) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3260709)) (node (node (lf 1008894837821505688) (lf 9298023803242437673012) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 9298010295745849426076) (lf 990866690986868744) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 70926084202601) (lf 1062977062656868432) (lf 70926084202601) (lf 70926084202601)) (lf 3408241))) (node (node (node (lf 11544002701) (lf 9298239960631389061144) (lf 11544002701) (lf 11544002701)) (node (lf 163831125229612) (lf 8855446079352376918102) (lf 163831125229612) (lf 163831125229612)) (node (lf 14832804051) (lf 1062926485256241164) (lf 14832804051) (lf 14832804051)) (lf 8523833403)) (node (node (lf 10671546515) (lf 7379472340983537303592) (lf 10671546515) (lf 10671546515)) (node (lf 132504104607917) (lf 1112516660705427468) (lf 132504104607917) (lf 132504104607917)) (node (lf 794657) (lf 1062934181837635610) (lf 794657) (lf 794657)) (lf 141304358969569)) (node (node (lf 103914386186381) (lf 9297969755648862617644) (lf 103914386186381) (lf 103914386186381)) (node (lf 94905178124558541550665754) (lf 8707493781512778776584) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66527500738633) (lf 9445579739234849751088) (lf 66527500738633) (lf 66527500738633)) (lf 3408183)) (node (node (lf 88255274378863047984037892) (lf 9298239976024551850036) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325151) (lf 666609718046916620) (lf 17114325151) (lf 17114325151)) (lf 111225898279994892218925104) (lf 6346382606463792283672)))) (node (node (node (node (lf 1335443) (lf 6641602569237720039448) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 8855401031261475225664) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9445602264933595545776) (lf 720652913575460876) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 2023635)) (node (node (lf 5570207763) (lf 7896017197248293535772) (lf 5570207763) (lf 5570207763)) (node (lf 33538124849165) (lf 9372063005305799114848) (lf 33538124849165) (lf 33538124849165)) (node (lf 8120967255) (lf 846758099175309332) (lf 8120967255) (lf 8120967255)) (lf 141304224653533)) (node (node (lf 828746454143238280) (lf 8264979106917989695528) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 103915996881045) (lf 135800424349728) (lf 103915996881045) (lf 103915996881045)) (node (lf 15504007331) (lf 8560136014899087638560) (lf 15504007331) (lf 15504007331)) (lf 3293443)) (node (node (lf 88521357615255) (lf 9371909854331165917228) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738221977629) (lf 6493974564656153624584) (lf 35738221977629) (lf 35738221977629)) (node (lf 9150666052578913616040) (lf 9445795912016963928112) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3227975))) (node (node (node (lf 1220741) (lf 7896071238244798824472) (lf 1220741) (lf 1220741)) (node (lf 57727649128485) (lf 9372081002112122585152) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436416071) (lf 8707655913298387664908) (lf 5436416071) (lf 5436416071)) (lf 16712114357)) (node (node (lf 46732801187861) (lf 8855401011470265925660) (lf 46732801187861) (lf 46732801187861)) (node (lf 1062952877763625100) (lf 806232303356608520) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12691792315561036808216) (lf 720660607472500762) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 8523735103)) (node (node (lf 1286173) (lf 8855392010868080934952) (lf 1286173) (lf 1286173)) (node (lf 1466535) (lf 16576544838) (lf 1466535) (lf 1466535)) (node (lf 130307766132901) (lf 8707908125872637149216) (lf 130307766132901) (lf 130307766132901)) (lf 3490073)) (node (node (lf 6510092321) (lf 8855446057362144362542) (lf 6510092321) (lf 6510092321)) (node (lf 139100906021045) (lf 792708306576998408) (lf 139100906021045) (lf 139100906021045)) (node (lf 69826572574823) (lf 120952453726278) (lf 69826572574823) (lf 69826572574823)) (lf 3514795))) (node (node (node (lf 110511187370117) (lf 8486466127796380549144) (lf 110511187370117) (lf 110511187370117)) (node (lf 128105521160357) (lf 9372062992111659581512) (lf 128105521160357) (lf 128105521160357)) (node (lf 892941) (lf 990868890010124300) (lf 892941) (lf 892941)) (lf 8121131113)) (node (node (lf 6641530511650192507012) (lf 8855247890182446678046) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362477613) (lf 806241099718197260) (lf 4362477613) (lf 4362477613)) (node (lf 8523538463) (lf 846761399723458586) (lf 8523538463) (lf 8523538463)) (lf 70926889590897)) (node (node (lf 33537050976269) (lf 9298239969427482083368) (lf 33537050976269) (lf 33537050976269)) (node (lf 12416622761) (lf 1062977067421630568) (lf 12416622761) (lf 12416622761)) (node (lf 62129454243941) (lf 1062939679261327396) (lf 62129454243941) (lf 62129454243941)) (lf 3424553)) (node (node (lf 1008911880453062808) (lf 8486466143189543338036) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 4228341791) (lf 1152996279988125704) (lf 4228341791) (lf 4228341791)) (node (lf 70926084202545) (lf 1153051255569743952) (lf 70926084202545) (lf 70926084202545)) (lf 3539315))) (node (node (node (lf 11678236806) (lf 7084306414808068325404) (lf 11678236806) (lf 11678236806)) (node (lf 3288703013) (lf 8855464093750886432854) (lf 3288703013) (lf 3288703013)) (node (lf 14832803989) (lf 693635711844433940) (lf 14832803989) (lf 14832803989)) (lf 139654890217658)) (node (node (lf 14429642887) (lf 9150359772062875484200) (lf 14429642887) (lf 14429642887)) (node (lf 1080969475564880040) (lf 1153057303689166860) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 6510321745) (lf 738678305187987488) (lf 6510321745) (lf 6510321745)) (lf 141304224751841)) (node (node (lf 103914654638229) (lf 7896071249239915102252) (lf 103914654638229) (lf 103914654638229)) (node (lf 1126004373065261234) (lf 5903624711100845686792) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 66528037642281) (lf 1062946276331012144) (lf 66528037642281) (lf 66528037642281)) (lf 3359035)) (node (node (lf 125905424130211) (lf 9298023806540972556346) (lf 125905424130211) (lf 125905424130211)) (node (lf 70922862567457) (lf 6936669403027247153164) (lf 70922862567457) (lf 70922862567457)) (lf 141303419314353) (lf 7822122132363240767512))))) (node (node (node (node (node (lf 155653) (lf 9297870665461944008728) (lf 155653) (lf 155653)) (node (lf 95119098552453) (lf 9371954898024021098554) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115691421857) (lf 8707556834106585333772) (lf 106115691421857) (lf 106115691421857)) (lf 140753663492272)) (node (node (lf 5436088333) (lf 9297915703657241051164) (lf 5436088333) (lf 5436088333)) (node (lf 3020201997) (lf 9150666042126304673878) (lf 3020201997) (lf 3020201997)) (node (lf 712775) (lf 8707583860102396117012) (lf 712775) (lf 712775)) (lf 70926889492541)) (node (node (lf 1677893641) (lf 9150368779262130241576) (lf 1677893641) (lf 1677893641)) (node (lf 417827) (lf 84667764465690) (lf 417827) (lf 417827)) (node (lf 6510223393) (lf 6936768493214165762080) (lf 6510223393) (lf 6510223393)) (lf 141303956250817)) (node (node (lf 103914386137229) (lf 9298023798844391161900) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738222026805) (lf 8117233999950018412552) (lf 35738222026805) (lf 35738222026805)) (node (lf 128108608659657) (lf 1062946276331094064) (lf 128108608659657) (lf 128108608659657)) (lf 3277117))) (node (node (node (lf 1409392645) (lf 8855211858086892765208) (lf 1409392645) (lf 1409392645)) (node (lf 11745435815) (lf 8855446067257749012544) (lf 11745435815) (lf 11745435815)) (node (lf 15302557896) (lf 738667310071709708) (lf 15302557896) (lf 15302557896)) (lf 1859795)) (node (node (lf 10403094675) (lf 8855274910680699322396) (lf 10403094675) (lf 10403094675)) (node (lf 103915728511117) (lf 9150666050922397696102) (lf 103915728511117) (lf 103915728511117)) (node (lf 6510256201) (lf 990873288056635412) (lf 6510256201) (lf 6510256201)) (lf 139104664395965)) (node (node (lf 1270031589472165906) (lf 7822284270745919422504) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 9002839869819446395028) (lf 1062947929356861476) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64328745918501) (lf 990879885126320160) (lf 64328745918501) (lf 64328745918501)) (lf 3211529)) (node (node (lf 12819095707) (lf 9150666019036560490540) (lf 12819095707) (lf 12819095707)) (node (lf 33538661785629) (lf 8560009900915381501960) (lf 33538661785629) (lf 33538661785629)) (node (lf 13429788193594314358828) (lf 990895278289190972) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3227993))) (node (node (node (lf 10134560903) (lf 8265042148516679974936) (lf 10134560903) (lf 10134560903)) (node (lf 89464347826477860678582280) (lf 9150548940839411433544) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 57729259986953) (lf 8117414146134136815628) (lf 57729259986953) (lf 57729259986953)) (lf 16443547829)) (node (node (lf 83418980840616371454885892) (lf 8855464061865049227292) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7449600047) (lf 98415418064904) (lf 7449600047) (lf 7449600047)) (node (lf 139103322218709) (lf 6493992588950267789338) (lf 139103322218709) (lf 139103322218709)) (lf 140204511772862)) (node (node (lf 15944730714125) (lf 9150548923247225389096) (lf 15944730714125) (lf 15944730714125)) (node (lf 1368215) (lf 127555362160720) (lf 1368215) (lf 1368215)) (node (lf 15906676901) (lf 8117360116132747804708) (lf 15906676901) (lf 15906676901)) (lf 3293467)) (node (node (lf 123705863954585) (lf 8855274923874838855732) (lf 123705863954585) (lf 123705863954585)) (node (lf 139101174472861) (lf 9445525674049088651272) (lf 139101174472861) (lf 139101174472861)) (node (lf 1648386740367253550) (lf 1062970465587003462) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 3260781))) (node (node (node (lf 7379454317793297612932) (lf 8486511163792654336024) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128105521160329) (lf 8855446078252865290324) (lf 128105521160329) (lf 128105521160329)) (node (lf 14430150867) (lf 8560280119092047478796) (lf 14430150867) (lf 14430150867)) (lf 1153058410315284712)) (node (node (lf 7822230220957885309060) (lf 8855473070163815612446) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106114751783085) (lf 135799081844748) (lf 106114751783085) (lf 106114751783085)) (node (lf 192422991282206) (lf 1062934181703188506) (lf 192422991282206) (lf 192422991282206)) (lf 70926889394241)) (node (node (lf 88521223397525) (lf 8855220876281263800364) (lf 88521223397525) (lf 88521223397525)) (node (lf 16711688377) (lf 6051162634893771505672) (lf 16711688377) (lf 16711688377)) (node (lf 62129454243881) (lf 990882085357715492) (lf 62129454243881) (lf 62129454243881)) (lf 3309867)) (node (node (lf 15235063971) (lf 8855446060660679245876) (lf 15235063971) (lf 15235063971)) (node (lf 12953575583) (lf 6493920523659648335884) (lf 12953575583) (lf 12953575583)) (lf 70926084186193) (lf 3187075)))) (node (node (node (node (lf 286739) (lf 7084306412609045069848) (lf 286739) (lf 286739)) (node (lf 99517413499013) (lf 8486403099391829803072) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115557105825) (lf 6493974566855176880140) (lf 106115557105825) (lf 106115557105825)) (lf 2023669)) (node (node (lf 5436219401) (lf 7379472334386467536924) (lf 5436219401) (lf 5436219401)) (node (lf 7315234829) (lf 9371972933313251541088) (lf 7315234829) (lf 7315234829)) (node (lf 135254360342678) (lf 6936768486617095995412) (lf 135254360342678) (lf 135254360342678)) (lf 114852675792889672658288700)) (node (node (lf 88520954929289) (lf 7084360464600666636328) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466515) (lf 1062947928685772826) (lf 1466515) (lf 1466515)) (node (lf 17181712604) (lf 8560081971703559094304) (lf 17181712604) (lf 17181712604)) (lf 9482770506747171569856)) (node (node (lf 6936696433977169445004) (lf 9150485875051465343020) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 33539064504365) (lf 6936669400828223897608) (lf 33539064504365) (lf 33539064504365)) (node (lf 132506789388457) (lf 8707854091473201627184) (lf 132506789388457) (lf 132506789388457)) (lf 3375425))) (node (node (node (lf 10000343173) (lf 7379508360984463310872) (lf 10000343173) (lf 10000343173)) (node (lf 15503515811) (lf 8855464081656258527296) (lf 15503515811) (lf 15503515811)) (node (lf 15302557828) (lf 738667312084975628) (lf 15302557828) (lf 15302557828)) (lf 8121131061)) (node (node (lf 14161240211) (lf 8855301932278463594524) (lf 14161240211) (lf 14161240211)) (node (lf 130304812884133) (lf 9372063014101892137072) (lf 130304812884133) (lf 130304812884133)) (node (lf 5704851481) (lf 1153002877057892372) (lf 5704851481) (lf 5704851481)) (lf 9445872513899808129212)) (node (node (lf 102815008792731) (lf 9150449844055423057960) (lf 102815008792731) (lf 102815008792731)) (node (lf 93696104730989123072213014) (lf 990890336124108848) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 130307766132963) (lf 1044923081460154400) (lf 130307766132963) (lf 130307766132963)) (lf 3490065)) (node (node (lf 2214846489) (lf 9372062976718496792620) (lf 2214846489) (lf 2214846489)) (node (lf 95507501207548606221221916) (lf 738665110377365512) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 139104127590573) (lf 1153024867290447932) (lf 139104127590573) (lf 139104127590573)) (lf 3293533))) (node (node (node (lf 1122313) (lf 9150485864056349065240) (lf 1122313) (lf 1122313)) (node (lf 97318121824393) (lf 9150611991234194735176) (lf 97318121824393) (lf 97318121824393)) (node (lf 15638012041) (lf 9445579719443640451084) (lf 15638012041) (lf 15638012041)) (lf 974951)) (node (node (lf 117108525670547) (lf 9372026939125384740892) (lf 117108525670547) (lf 117108525670547)) (node (lf 104465417232550) (lf 1044933528968298504) (lf 104465417232550) (lf 104465417232550)) (node (lf 138553499295956) (lf 792718202181648410) (lf 138553499295956) (lf 138553499295956)) (lf 70927023841345)) (node (node (lf 51129237069837) (lf 9371954888128416448552) (lf 51129237069837) (lf 51129237069837)) (node (lf 3825639465) (lf 129750358917200) (lf 3825639465) (lf 3825639465)) (node (lf 61029942616135) (lf 8117414159328276348964) (lf 61029942616135) (lf 61029942616135)) (lf 3178789)) (node (node (lf 123708011454621) (lf 8265006135112823734324) (lf 123708011454621) (lf 123708011454621)) (node (lf 7084401006900703232156) (lf 9445579717244617195528) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 70926084202605) (lf 1062970465587003472) (lf 70926084202605) (lf 70926084202605)) (lf 3285391))) (node (node (node (lf 94568470126724) (lf 8855473066865280729112) (lf 94568470126724) (lf 94568470126724)) (node (lf 8560118009301034123400) (lf 9372026969911710318676) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1744981) (lf 8707908114877520871436) (lf 1744981) (lf 1744981)) (lf 1153058410315186360)) (node (node (lf 10671562903) (lf 6641602578033813061672) (lf 10671562903) (lf 10671562903)) (node (lf 132504104607919) (lf 135799081926668) (lf 132504104607919) (lf 132504104607919)) (node (lf 6510321697) (lf 8707854079378573721626) (lf 6510321697) (lf 6510321697)) (lf 70926084087873)) (node (node (lf 86322065875085) (lf 8264952087519248678956) (lf 86322065875085) (lf 86322065875085)) (node (lf 1531963) (lf 630578719991365640) (lf 1531963) (lf 1531963)) (node (lf 66528037642341) (lf 846773492338098224) (lf 66528037642341) (lf 66528037642341)) (lf 3391797)) (node (node (lf 55528894308389) (lf 8855473082258443518004) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325179) (lf 8117234002149041668108) (lf 17114325179) (lf 17114325179)) (lf 70926084153393) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 8855193843688383250456) (lf 1335429) (lf 1335429)) (node (lf 8412526040113757855906) (lf 9150539929242110165056) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197695649) (lf 8117288045344570212364) (lf 141300197695649) (lf 141300197695649)) (lf 2007219)) (node (node (lf 1204243) (lf 6862999529118679597084) (lf 1204243) (lf 1204243)) (node (lf 33538393350157) (lf 9298240000213807661152) (lf 33538393350157) (lf 33538393350157)) (node (lf 8120885333) (lf 8707655917696434176020) (lf 8120885333) (lf 8120885333)) (lf 139105067180221)) (node (node (lf 6789122479188201341064) (lf 9150395800859894513704) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 64325524299813) (lf 135800424103968) (lf 64325524299813) (lf 64325524299813)) (node (lf 1594330349893869602) (lf 846764695573987360) (lf 1594330349893869602) (lf 1594330349893869602)) (lf 3195139)) (node (node (lf 1302559) (lf 8265105209906579554348) (lf 1302559) (lf 1302559)) (node (lf 68723570860077) (lf 8707556831907562078216) (lf 68723570860077) (lf 68723570860077)) (node (lf 132506789159081) (lf 1044931877956026416) (lf 132506789159081) (lf 132506789159081)) (lf 3547567))) (node (node (node (lf 11074117765) (lf 8855247886883911794712) (lf 11074117765) (lf 11074117765)) (node (lf 1384489) (lf 9372026958916594040896) (lf 1384489) (lf 1384489)) (node (lf 1468229558448218118) (lf 792710505600253964) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 16980582645)) (node (node (lf 29139004497941) (lf 8265096193911231774748) (lf 29139004497941) (lf 29139004497941)) (node (lf 1062952877965025444) (lf 1112466082901360648) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 8120967193) (lf 1062930883302752276) (lf 8120967193) (lf 8120967193)) (lf 8658083951)) (node (node (lf 102265185861787) (lf 8486403086197690269736) (lf 102265185861787) (lf 102265185861787)) (node (lf 1515671) (lf 135802303152188) (lf 1515671) (lf 1515671)) (node (lf 15369789605) (lf 8560280130087163756576) (lf 15369789605) (lf 15369789605)) (lf 3227925)) (node (node (lf 6509830173) (lf 8486403089496225153070) (lf 6509830173) (lf 6509830173)) (node (lf 106115557187757) (lf 8707601867903835865096) (lf 106115557187757) (lf 106115557187757)) (node (lf 138554573168812) (lf 9445723861019995635772) (lf 138554573168812) (lf 138554573168812)) (lf 3277151))) (node (node (node (lf 79791760605869319544422404) (lf 8855392002071987912728) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 97318121808009) (lf 9298239987019668127816) (lf 97318121808009) (lf 97318121808009)) (node (lf 663565) (lf 1062926485121712140) (lf 663565) (lf 663565)) (lf 2023655)) (node (node (lf 99516071190661) (lf 9297915704756752678942) (lf 99516071190661) (lf 99516071190661)) (node (lf 62125695688745) (lf 806232303625043980) (lf 62125695688745) (lf 62125695688745)) (node (lf 138553297895580) (lf 792718204194914330) (lf 138553297895580) (lf 138553297895580)) (lf 70927023743073)) (node (node (lf 51129505521685) (lf 8855473075661373751336) (lf 51129505521685) (lf 51129505521685)) (node (lf 4362543129) (lf 140749501890640) (lf 4362543129) (lf 4362543129)) (node (lf 135255501365414) (lf 1062939679261245476) (lf 135255501365414) (lf 135255501365414)) (lf 3309861)) (node (node (lf 8265006124671624773784) (lf 8855392017465150701620) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 9298023808193998979228) (lf 1044909887320621064) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 62129856913489) (lf 127550731649104) (lf 62129856913489) (lf 62129856913489)) (lf 3441009))) (node (node (node (lf 94568470126724) (lf 9372026936926361485336) (lf 94568470126724) (lf 94568470126724)) (node (lf 163831125213218) (lf 9150593984532266614870) (lf 163831125213218) (lf 163831125213218)) (node (lf 121510330785941) (lf 9445795892225754628108) (lf 121510330785941) (lf 121510330785941)) (lf 17114833147)) (node (node (lf 14429642899) (lf 7895981175048344272936) (lf 14429642899) (lf 14429642899)) (node (lf 864788446912544936) (lf 1062947927746248716) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8657838161) (lf 6493992592248802672672) (lf 8657838161) (lf 8657838161)) (lf 141304358904001)) (node (node (lf 121506572230797) (lf 7084387488397454164012) (lf 121506572230797) (lf 121506572230797)) (node (lf 138001528627387) (lf 630578722004631560) (lf 138001528627387) (lf 138001528627387)) (node (lf 66527500738601) (lf 96762392526896) (lf 66527500738601) (lf 66527500738601)) (lf 3424567)) (node (node (lf 88255274414894044026257412) (lf 9372026952319524274228) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581121) (lf 9445399575458545303564) (lf 1581121) (lf 1581121)) (lf 141303419347177) (lf 6641530511643681980440)))) (node (node (node (node (lf 89070240841860) (lf 7822194189957278826520) (lf 89070240841860) (lf 89070240841860)) (node (lf 8412526040113757855876) (lf 9150548936441364922432) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 9445602264933595480224) (lf 9445453618654073847820) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 2023603)) (node (node (lf 1812127763) (lf 8855247889082935050268) (lf 1812127763) (lf 1812127763)) (node (lf 59927477723173) (lf 9372081019704308629600) (lf 59927477723173) (lf 59927477723173)) (node (lf 6510272537) (lf 8560136008302017871892) (lf 6510272537) (lf 6510272537)) (lf 141304224653501)) (node (node (lf 828750302635278472) (lf 9150422822457658785832) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 134702859460773) (lf 806241101328810020) (lf 134702859460773) (lf 134702859460773)) (node (lf 126459139874978) (lf 8707709967489032486944) (lf 126459139874978) (lf 126459139874978)) (lf 3318163)) (node (node (lf 10805829787) (lf 8855446056262632734764) (lf 10805829787) (lf 10805829787)) (node (lf 68723839311925) (lf 6936696422425988169736) (lf 68723839311925) (lf 68723839311925)) (node (lf 1941613) (lf 1153018270220927024) (lf 1941613) (lf 1941613)) (lf 3260743))) (node (node (node (lf 1351813) (lf 8265006119719660945432) (lf 1351813) (lf 1351813)) (node (lf 31338833158153) (lf 8855392028460266979400) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874311) (lf 792710507613519884) (lf 57729796874311) (lf 57729796874311)) (lf 16980549861)) (node (node (lf 83417800140907063963435012) (lf 8486511165991677591580) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8707709976289488437388) (lf 806234502379896840) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12691900407449786056728) (lf 720660608143589402) (lf 12691900407449786056728) (lf 12691900407449786056728)) (lf 140754603163894)) (node (node (lf 18143888236565) (lf 8265105207707556298792) (lf 18143888236565) (lf 18143888236565)) (node (lf 1466519) (lf 120952453726259) (lf 1466519) (lf 1466519)) (node (lf 16443580645) (lf 1044923081863004192) (lf 16443580645) (lf 16443580645)) (lf 3162395)) (node (node (lf 87046201075363972919820312) (lf 9371954891426951331886) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 139100906021037) (lf 8117360100739585015816) (lf 139100906021037) (lf 139100906021037)) (node (lf 69826572574767) (lf 127550328799302) (lf 69826572574767) (lf 69826572574767)) (lf 3309923))) (node (node (node (lf 110512261243017) (lf 8855401009271242670104) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447385737) (lf 9372081006510169096264) (lf 128104447385737) (lf 128104447385737)) (node (lf 794705) (lf 1044912086343876620) (lf 794705) (lf 794705)) (lf 8658034793)) (node (node (lf 7822122132367603810436) (lf 9298023791147809767454) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362477609) (lf 1112485874379390988) (lf 4362477609) (lf 4362477609)) (node (lf 192422991364182) (lf 84667764621338) (lf 192422991364182) (lf 192422991364182)) (lf 70926889590881)) (node (node (lf 51129237020685) (lf 9372026945722454507560) (lf 51129237020685) (lf 51129237020685)) (node (lf 12416622745) (lf 135805256188008) (lf 12416622745) (lf 12416622745)) (node (lf 66527500755045) (lf 90167336108068) (lf 66527500755045) (lf 66527500755045)) (lf 3162411)) (node (node (lf 1335331) (lf 8855401024664405458996) (lf 1335331) (lf 1335331)) (node (lf 8523341883) (lf 8707854069482969071624) (lf 8523341883) (lf 8523341883)) (node (lf 62129856716849) (lf 140746079191120) (lf 62129856716849) (lf 62129856716849)) (lf 3252619))) (node (node (node (lf 2214699017) (lf 7379454319987958022172) (lf 2214699017) (lf 2214699017)) (node (lf 4094042157) (lf 8855473100950141190230) (lf 4094042157) (lf 4094042157)) (node (lf 134705007206549) (lf 6493974571253223391252) (lf 134705007206549) (lf 134705007206549)) (lf 2072701)) (node (node (lf 7895918115861830975622) (lf 9297933724652820332584) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1080969475564863656) (lf 806241100255068180) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8657838173) (lf 8117306070738196004896) (lf 8657838173) (lf 8657838173)) (lf 141304224751809)) (node (node (lf 121506840682645) (lf 8265006130714777223212) (lf 121506840682645) (lf 121506840682645)) (node (lf 9224227824150620029082) (lf 6493920521460625080328) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 62129453998121) (lf 96764405792816) (lf 62129453998121) (lf 62129453998121)) (lf 3440955)) (node (node (lf 99517413499043) (lf 8265105217603160948794) (lf 99517413499043) (lf 99517413499043)) (node (lf 35737953509409) (lf 693631313126834188) (lf 35737953509409) (lf 35737953509409)) (lf 140753663525096) (lf 7895909108658213191704))))) (node (node (node (node (node (lf 286725) (lf 6420223625954293252120) (lf 286725) (lf 286725)) (node (lf 125905692598437) (lf 9298239979323086733370) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691323553) (lf 693631315811188748) (lf 106115691323553) (lf 106115691323553)) (lf 958563)) (node (node (lf 5436219405) (lf 6641602571436743295004) (lf 5436219405) (lf 5436219405)) (node (lf 7315234853) (lf 9298239994716249522262) (lf 7315234853) (lf 7315234853)) (node (lf 5839052823) (lf 720657311621971988) (lf 5839052823) (lf 5839052823)) (lf 70926889361469)) (node (node (lf 2214797321) (lf 9297942731852075089960) (lf 2214797321) (lf 2214797321)) (node (lf 1482931) (lf 98416626106394) (lf 1482931) (lf 1482931)) (node (lf 8657838113) (lf 792721500045443104) (lf 8657838113) (lf 8657838113)) (lf 141303419248833)) (node (node (lf 121506572181645) (lf 9371810775139363586092) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738222026797) (lf 8707529810309797806088) (lf 35738222026797) (lf 35738222026797)) (node (lf 128108608659625) (lf 96764405874736) (lf 128108608659625) (lf 128108608659625)) (lf 3309885))) (node (node (node (lf 2483134469) (lf 9150359763266782461976) (lf 2483134469) (lf 2483134469)) (node (lf 11342766215) (lf 9150593972437638709312) (lf 11342766215) (lf 11342766215)) (node (lf 14228717700) (lf 8117306059743079727116) (lf 14228717700) (lf 14228717700)) (lf 1859763)) (node (node (lf 14161191059) (lf 7379562406379015110684) (lf 14161191059) (lf 14161191059)) (node (lf 130304812916909) (lf 9298240003512342544486) (lf 130304812916909) (lf 130304812916909)) (node (lf 8120967253) (lf 1044916484390387732) (lf 8120967253) (lf 8120967253)) (lf 139104127525053)) (node (node (lf 1270046982769180699) (lf 7896071247040891846696) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 9002857884217955877012) (lf 846775148047990832) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 13134604257418583777378) (lf 1062937480237989920) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3227913)) (node (node (lf 855771900802187414) (lf 9298239971626505338924) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 68723570810925) (lf 8707583853505326350344) (lf 68723570810925) (lf 68723570810925)) (node (lf 139104396091621) (lf 1044938474622943292) (lf 139104396091621) (lf 139104396091621)) (lf 3277145))) (node (node (node (lf 11208302727) (lf 8412616101106624823320) (lf 11208302727) (lf 11208302727)) (node (lf 97318121824421) (lf 8855446071655795523656) (lf 97318121824421) (lf 97318121824421)) (node (lf 7047094345) (lf 8560136003903971360780) (lf 7047094345) (lf 7047094345)) (lf 16443416757)) (node (node (lf 83418980840616371656237060) (lf 8855473069064303984668) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11142328850567662002214) (lf 98415418146824) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 123709890928797) (lf 738675006653104154) (lf 123709890928797) (lf 123709890928797)) (lf 2105473)) (node (node (lf 33537051025429) (lf 8855446054063609479208) (lf 33537051025429) (lf 33537051025429)) (node (lf 2023591) (lf 135805256138832) (lf 2023591) (lf 2023591)) (node (lf 16443547813) (lf 8560081973902582349860) (lf 16443547813) (lf 16443547813)) (lf 3326235)) (node (node (lf 123708011454623) (lf 9297996781644673400884) (lf 123708011454623) (lf 123708011454623)) (node (lf 103915996946589) (lf 846751502105542664) (lf 103915996946589) (lf 103915996946589)) (node (lf 1648386740300070958) (lf 1062977062656868422) (lf 1648386740300070958) (lf 1648386740300070958)) (lf 3211631))) (node (node (node (lf 900812294652502150) (lf 8855446045267516456984) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8560118009301034123428) (lf 9150593983432754987092) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14295916691) (lf 8707854071681992327180) (lf 14295916691) (lf 14295916691)) (lf 9445854497302812360888)) (node (node (lf 5838675991) (lf 9298239963929923944478) (lf 5838675991) (lf 5838675991)) (node (lf 132503030849709) (lf 76971183071244) (lf 132503030849709) (lf 132503030849709)) (node (lf 1843297) (lf 84669777969178) (lf 1843297) (lf 1843297)) (lf 70926621089889)) (node (node (lf 88521223397517) (lf 6862999537914772619308) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416524441) (lf 6493884492663606050824) (lf 12416524441) (lf 12416524441)) (node (lf 66527500755017) (lf 8707908128071660404772) (lf 66527500755017) (lf 66527500755017)) (lf 3326251)) (node (node (lf 1017911383462019235) (lf 9150593965840568942644) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 17114341567) (lf 6936642381429482881036) (lf 17114341567) (lf 17114341567)) (lf 70926084186161) (lf 3219847)))) (node (node (node (node (lf 1161947396767268868) (lf 7379454317788934766616) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 125906229502117) (lf 7896161332227578953792) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197728433) (lf 6936696424625011425292) (lf 141300197728433) (lf 141300197728433)) (lf 2056437)) (node (node (lf 5436219425) (lf 7895981168451274506268) (lf 5436219425) (lf 5436219425)) (node (lf 33538393350181) (lf 8855473106447699329120) (lf 33538393350181) (lf 33538393350181)) (node (lf 135254360342678) (lf 792714902975676436) (lf 135254360342678) (lf 135254360342678)) (lf 141304224768237)) (node (node (lf 88520954912905) (lf 7896017203845363302440) (lf 88520954912905) (lf 88520954912905)) (node (lf 1482805) (lf 806241101060374560) (lf 1482805) (lf 1482805)) (node (lf 15101296800) (lf 8707655924293503942688) (lf 15101296800) (lf 15101296800)) (lf 9482770504547611443392)) (node (node (lf 8117414157133615939732) (lf 7896161321232462676012) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 33539064504349) (lf 693629114103578632) (lf 33539064504349) (lf 33539064504349)) (node (lf 136904835899593) (lf 990888682427482160) (lf 136904835899593) (lf 136904835899593)) (lf 3408193))) (node (node (node (lf 11074084997) (lf 7896017195049270280216) (lf 11074084997) (lf 11074084997)) (node (lf 15503581351) (lf 8855473088855513284672) (lf 15503581351) (lf 15503581351)) (node (lf 56630687899719) (lf 9445471633052583362572) (lf 56630687899719) (lf 56630687899719)) (lf 8389566565)) (node (node (lf 7748434236364146507923) (lf 8855337961075482624028) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 130303739076749) (lf 9372081028500401651824) (lf 130303739076749) (lf 130303739076749)) (node (lf 8120868889) (lf 8560280123490093989908) (lf 8120868889) (lf 8120868889)) (lf 9335178535360133824700)) (node (node (lf 102814874558611) (lf 9298023796645367906344) (lf 102814874558611) (lf 102814874558611)) (node (lf 1515699) (lf 1044933531652653104) (lf 1515699) (lf 1515699)) (node (lf 15638241507) (lf 1062937480238071840) (lf 15638241507) (lf 15638241507)) (lf 3391763)) (node (node (lf 35736342749209) (lf 9372080991117006307372) (lf 35736342749209) (lf 35736342749209)) (node (lf 95509714830349899919622172) (lf 738665111048454152) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 138554573168868) (lf 8560280145480326545468) (lf 138554573168868) (lf 138554573168868)) (lf 3162463))) (node (node (node (lf 22541666164743) (lf 7896161310237346398232) (lf 22541666164743) (lf 22541666164743)) (node (lf 128104984289447) (lf 8855473093253559795784) (lf 128104984289447) (lf 128104984289447)) (node (lf 15570903176) (lf 76971183226892) (lf 15570903176) (lf 15570903176)) (lf 974935)) (node (node (lf 86321931657349) (lf 9298275991627431346204) (lf 86321931657349) (lf 86321931657349)) (node (lf 1450033) (lf 1062947927477813256) (lf 1450033) (lf 1450033)) (node (lf 123160135106716) (lf 8117360110635189665818) (lf 123160135106716) (lf 123160135106716)) (lf 70927023808625)) (node (node (lf 51131384569883) (lf 8486529186987256873000) (lf 51131384569883) (lf 51131384569883)) (node (lf 3825639449) (lf 135805524607056) (lf 3825639449) (lf 3825639449)) (node (lf 61029808365639) (lf 846766897281597476) (lf 61029808365639) (lf 61029808365639)) (lf 3195173)) (node (node (lf 123708011454617) (lf 8486367063997741006900) (lf 123708011454617) (lf 123708011454617)) (node (lf 9298023808194401697948) (lf 74772159971336) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 62129856946257) (lf 120953661784144) (lf 62129856946257) (lf 62129856946257)) (lf 3309935))) (node (node (node (lf 10470137988) (lf 9150620972045170425880) (lf 10470137988) (lf 10470137988)) (node (lf 8560118009301034107016) (lf 8412724221582542372950) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5704933397) (lf 1044912086746726412) (lf 5704933397) (lf 5704933397)) (lf 8523849851)) (node (node (lf 10268893319) (lf 6862963506918730334248) (lf 10268893319) (lf 10268893319)) (node (lf 106114751766697) (lf 990890333708189708) (lf 106114751766697) (lf 106114751766697)) (node (lf 794705) (lf 990876587799576602) (lf 794705) (lf 794705)) (lf 116061638501487749844697152)) (node (node (lf 103914386186389) (lf 8486313016404165951532) (lf 103914386186389) (lf 103914386186389)) (node (lf 4094124059) (lf 8117197971152999383048) (lf 4094124059) (lf 4094124059)) (node (lf 62129454227529) (lf 8117414165925346115632) (lf 62129454227529) (lf 62129454227529)) (lf 3506485)) (node (node (lf 55528894341157) (lf 9298194940028278063156) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819226783) (lf 8559955859918876213260) (lf 12819226783) (lf 12819226783)) (lf 62129454063665) (lf 3277185)))) (node (node (node (node (lf 1204359) (lf 9150341748868272947224) (lf 1204359) (lf 1204359)) (node (lf 8412490009117514285188) (lf 8265105220901695832128) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197630113) (lf 8560009903114404757516) (lf 141300197630113) (lf 141300197630113)) (lf 2056439)) (node (node (lf 1543675923) (lf 7084360458003596869660) (lf 1543675923) (lf 1543675923)) (node (lf 59927477755949) (lf 9372026976508780085344) (lf 59927477755949) (lf 59927477755949)) (node (lf 5839167513) (lf 792714905660030996) (lf 5839167513) (lf 5839167513)) (lf 139105067049149)) (node (node (lf 720660063086346376) (lf 9297969753449839362088) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 93091568025198314593337364) (lf 1062947929088426016) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15504023779) (lf 846764696245076000) (lf 15504023779) (lf 15504023779)) (lf 3227907)) (node (node (lf 34636831121435) (lf 8855401020266358947884) (lf 34636831121435) (lf 34636831121435)) (node (lf 68723570860061) (lf 693629116787933192) (lf 68723570860061) (lf 68723570860061)) (node (lf 136904835670185) (lf 9445777897618454413360) (lf 136904835670185) (lf 136904835670185)) (lf 3162439))) (node (node (node (lf 1155205) (lf 9297969744653746339864) (lf 1155205) (lf 1155205)) (node (lf 22542605918217) (lf 9298276011418640646208) (lf 22542605918217) (lf 22542605918217)) (node (lf 1468229559387742214) (lf 8117360102938608271372) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 16712114405)) (node (node (lf 46731190542357) (lf 8855392004271011168284) (lf 46731190542357) (lf 46731190542357)) (node (lf 1062946280693858444) (lf 806225706286743560) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8120770585) (lf 6051252716781923729434) (lf 8120770585) (lf 8120770585)) (lf 8658083903)) (node (node (lf 102265051635858) (lf 8855337967672552390696) (lf 102265051635858) (lf 102265051635858)) (node (lf 2023609) (lf 1062952878165819452) (lf 2023609) (lf 2023609)) (node (lf 134706081112293) (lf 8707854082677108604960) (lf 134706081112293) (lf 134706081112293)) (lf 3277077)) (node (node (lf 4362346521) (lf 8265105211006091182126) (lf 4362346521) (lf 4362346521)) (node (lf 139101174472891) (lf 6936768480020026228744) (lf 139101174472891) (lf 139101174472891)) (node (lf 138554371768492) (lf 8707908141265799938108) (lf 138554371768492) (lf 138554371768492)) (lf 3318163))) (node (node (node (lf 92919001325703) (lf 9150539907251877609496) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104984289445) (lf 9372026963314640552008) (lf 128104984289445) (lf 128104984289445)) (node (lf 893021) (lf 76973196492812) (lf 893021) (lf 893021)) (lf 2023639)) (node (node (lf 117110136316053) (lf 8486276979910565527582) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362477615) (lf 1112477078286237708) (lf 4362477615) (lf 4362477615)) (node (lf 6510272543) (lf 9445525683944693301274) (lf 6510272543) (lf 6510272543)) (lf 70927023743041)) (node (node (lf 33537319477261) (lf 9150620980841263448104) (lf 33537319477261) (lf 33537319477261)) (node (lf 8120639529) (lf 140754065293392) (lf 8120639529) (lf 8120639529)) (node (lf 135255434215590) (lf 990882084149657636) (lf 135255434215590) (lf 135255434215590)) (lf 3375401)) (node (node (lf 1008911880453079196) (lf 8265105214304626065460) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4362592303) (lf 1062924286098538504) (lf 4362592303) (lf 4362592303)) (node (lf 62129856913457) (lf 1153049056546455632) (lf 62129856913457) (lf 62129856913457)) (lf 3391859))) (node (node (node (lf 11745353863) (lf 6641584557038233780252) (lf 11745353863) (lf 11745353863)) (node (lf 163831125229602) (lf 9371954913417183887446) (lf 163831125229602) (lf 163831125229602)) (node (lf 14295916693) (lf 1152998479011627020) (lf 14295916693) (lf 14295916693)) (lf 16980598971)) (node (node (lf 10671546503) (lf 8264916056523206393896) (lf 10671546503) (lf 10671546503)) (node (lf 8855301943827497320616) (lf 1112518859728715788) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6510223393) (lf 6936714450018637217824) (lf 6510223393) (lf 6510223393)) (lf 141304358772929)) (node (node (lf 121508719730843) (lf 8855274919476792344620) (lf 121508719730843) (lf 121508719730843)) (node (lf 138001394393243) (lf 9445363544462503018504) (lf 138001394393243) (lf 138001394393243)) (node (lf 57731139051561) (lf 990888681219342384) (lf 57731139051561) (lf 57731139051561)) (lf 3506487)) (node (node (lf 88255274414894044227608580) (lf 7896071256936496496698) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 35738221944865) (lf 5903651734897633214476) (lf 35738221944865) (lf 35738221944865)) (lf 132507057856689) (lf 7084252369413516525592)))) (node (node (node (node (lf 872488965) (lf 7895981166252251250712) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 9298122889031309770816) (lf 1368103) (lf 1368103)) (node (lf 9445602264933327044768) (lf 6493992581253686394892) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 2056419)) (node (node (lf 5570256915) (lf 9150395794262824747036) (lf 5570256915) (lf 5570256915)) (node (lf 103915728511141) (lf 8855473108646722584676) (lf 103915728511141) (lf 103915728511141)) (node (lf 8120885321) (lf 81369229738004) (lf 8120885321) (lf 8120885321)) (lf 141304224522429)) (node (node (lf 828750302635262088) (lf 9297996775047603634216) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 6936804533563976614036) (lf 90165322604580) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1876069) (lf 846764698258341920) (lf 1876069) (lf 1876069)) (lf 3326211)) (node (node (lf 10805829783) (lf 9150593961442522431532) (lf 10805829783) (lf 10805829783)) (node (lf 35738221912093) (lf 720650711867850760) (lf 35738221912093) (lf 35738221912093)) (node (lf 8389533805) (lf 103359462293564) (lf 8389533805) (lf 8389533805)) (lf 3293511))) (node (node (node (lf 1105927) (lf 8855301930079440338968) (lf 1105927) (lf 1105927)) (node (lf 57727112224777) (lf 8265105225299742343240) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120453641) (lf 9445525676248111906828) (lf 44535120453641) (lf 44535120453641)) (lf 16980549845)) (node (node (lf 83418980732527781374738436) (lf 8855446047466539712540) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1433647) (lf 806241099449761800) (lf 1433647) (lf 1433647)) (node (lf 1810525) (lf 8560009910810986151962) (lf 1810525) (lf 1810525)) (lf 1153061709118619838)) (node (node (lf 18143888236557) (lf 8412679160297501147176) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564839) (lf 120958292295760) (lf 1564839) (lf 1564839)) (node (lf 15638241445) (lf 1062937480372518944) (lf 15638241445) (lf 15638241445)) (lf 3195163)) (node (node (lf 88521357631641) (lf 8855473078959908634670) (lf 88521357631641) (lf 88521357631641)) (node (lf 139101174472885) (lf 8560081958509419560968) (lf 139101174472885) (lf 139101174472885)) (node (lf 69826438291503) (lf 129749620490310) (lf 69826438291503) (lf 69826438291503)) (lf 3391845))) (node (node (node (lf 756688309476966532) (lf 9150548914451132366872) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 101716705222793) (lf 8265105231896812109908) (lf 101716705222793) (lf 101716705222793)) (node (lf 925777) (lf 1062926485121794060) (lf 925777) (lf 925777)) (lf 8121032761)) (node (node (lf 7822230220957885309074) (lf 8265105202209998159902) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 7583834161) (lf 846775145632071692) (lf 7583834161) (lf 7583834161)) (node (lf 192420978016286) (lf 990876586591436826) (lf 192420978016286) (lf 192420978016286)) (lf 70926889590849)) (node (node (lf 51131384569877) (lf 9298275998224501112872) (lf 51131384569877) (lf 51131384569877)) (node (lf 16711622837) (lf 135805524623468) (lf 16711622837) (lf 16711622837)) (node (lf 57731273498665) (lf 1153011673150914596) (lf 57731273498665) (lf 57731273498665)) (lf 3195179)) (node (node (lf 303139) (lf 9150548929844295155764) (lf 303139) (lf 303139)) (node (lf 8523341871) (lf 1044909887723470856) (lf 8523341871) (lf 8523341871)) (node (lf 70926084186217) (lf 8707908158857985982556) (lf 70926084186217) (lf 70926084186217)) (lf 3375481))) (node (node (node (lf 3288440841) (lf 8264898035527627112476) (lf 3288440841) (lf 3288440841)) (node (lf 3288702989) (lf 9150621006130030886998) (lf 3288702989) (lf 3288702989)) (node (lf 16443416725) (lf 720657308937617428) (lf 16443416725) (lf 16443416725)) (lf 68727732019261)) (node (node (lf 1253401) (lf 7084333443002902364200) (lf 1253401) (lf 1253401)) (node (lf 1466419) (lf 98416223453204) (lf 1466419) (lf 1466419)) (node (lf 6510321697) (lf 8560027928508030550048) (lf 6510321697) (lf 6510321697)) (lf 141304224686305)) (node (node (lf 103914654638221) (lf 8486367059599694495788) (lf 103914654638221) (lf 103914654638221)) (node (lf 1126003273486450842) (lf 6936642379230459625480) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 66527500509225) (lf 1153018270220599344) (lf 66527500509225) (lf 66527500509225)) (lf 3506491)) (node (node (lf 125905692565667) (lf 8486466146488078221370) (lf 125905692565667) (lf 125905692565667)) (node (lf 70922862469153) (lf 693631313797922828) (lf 70922862469153) (lf 70922862469153)) (lf 1153054011597586608) (lf 8264843990133075312664))))) (node (node (node (node (node (lf 155655) (lf 6641584554839210524696) (lf 155655) (lf 155655)) (node (lf 125906229469349) (lf 9372026955618059157562) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115557171377) (lf 9445426597056309575692) (lf 106115557171377) (lf 106115557171377)) (lf 1007715)) (node (node (lf 3288604681) (lf 6862963500321660567580) (lf 3288604681) (lf 3288604681)) (node (lf 4094009357) (lf 9372026971011221946454) (lf 4094009357) (lf 4094009357)) (node (lf 5839052823) (lf 738671708118220820) (lf 5839052823) (lf 5839052823)) (lf 68726792364093)) (node (node (lf 84626873552489231146975240) (lf 9371729708147047514152) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1532083) (lf 84670381948954) (lf 1532083) (lf 1532083)) (node (lf 70925010214945) (lf 792721500716531744) (lf 70925010214945) (lf 70925010214945)) (lf 9482770506747171700960)) (node (node (lf 121508719730837) (lf 8486403088396713525292) (lf 121508719730837) (lf 121508719730837)) (node (lf 35738222026781) (lf 5903651732698609958920) (lf 35738222026781) (lf 35738222026781)) (node (lf 132506789404841) (lf 1153018270220681264) (lf 132506789404841) (lf 132506789404841)) (lf 3326269))) (node (node (node (lf 2483200005) (lf 6862999526919656341528) (lf 2483200005) (lf 2483200005)) (node (lf 15503532199) (lf 9298167925027583557696) (lf 15503532199) (lf 15503532199)) (node (lf 15302459524) (lf 8560027917512914272268) (lf 15302459524) (lf 15302459524)) (lf 1728691)) (node (node (lf 10403111059) (lf 7822284264148849655836) (lf 10403111059) (lf 10403111059)) (node (lf 130304007577741) (lf 9372026979807314968678) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510256153) (lf 1062930883168305172) (lf 6510256153) (lf 6510256153)) (lf 9445872513900345131196)) (node (node (lf 1270046982634954770) (lf 8265006128515753967656) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 466967) (lf 98418102501424) (lf 466967) (lf 466967)) (node (lf 13134568226422340206628) (lf 87968312770592) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3326217)) (node (node (lf 1318945) (lf 9372026947921477763116) (lf 1318945) (lf 1318945)) (node (lf 68723570810909) (lf 720650714552205320) (lf 68723570810909) (lf 68723570810909)) (node (lf 132507057823917) (lf 1062952873400860732) (lf 132507057823917) (lf 132507057823917)) (lf 3178845))) (node (node (node (lf 1237127) (lf 8486403077401597247512) (lf 1237127) (lf 1237127)) (node (lf 92919941079177) (lf 9371954905720602493000) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874249) (lf 8707709956493916209164) (lf 57729796874249) (lf 57729796874249)) (lf 991351)) (node (node (lf 86321931657363) (lf 9150666010240467468316) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702695) (lf 135798813491208) (lf 11879702695) (lf 11879702695)) (node (lf 139103322218653) (lf 6936768489915630878746) (lf 139103322218653) (lf 139103322218653)) (lf 70927023841401)) (node (node (lf 51129237069845) (lf 9150593959243499175976) (lf 51129237069845) (lf 51129237069845)) (node (lf 2023575) (lf 129749620490291) (lf 2023575) (lf 2023575)) (node (lf 9003074085041039229092) (lf 8707655926492527198244) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3490077)) (node (node (lf 106113677893785) (lf 7822284277342989189172) (lf 106113677893785) (lf 106113677893785)) (node (lf 139100905971869) (lf 8117414143935113560072) (lf 139100905971869) (lf 139100905971869)) (node (lf 1974385) (lf 129749754937414) (lf 1974385) (lf 1974385)) (lf 3244399))) (node (node (node (lf 1155085) (lf 9150593950447406153752) (lf 1155085) (lf 1155085)) (node (lf 8560081976655523119240) (lf 9150621005030519259220) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14430134419) (lf 990868891218182156) (lf 14430134419) (lf 14430134419)) (lf 1153058410315284664)) (node (node (lf 5838659603) (lf 9372026940224896368670) (lf 5838659603) (lf 5838659603)) (node (lf 106114751783081) (lf 98415686582284) (lf 106114751783081) (lf 106114751783081)) (node (lf 794717) (lf 1153006175592775706) (lf 794717) (lf 794717)) (lf 70926621089857)) (node (node (lf 103914654638235) (lf 7084360466799689891884) (lf 103914654638235) (lf 103914654638235)) (node (lf 16711622825) (lf 6936606350433440595976) (lf 16711622825) (lf 16711622825)) (node (lf 66527500754985) (lf 1062939679395774500) (lf 66527500754985) (lf 66527500754985)) (lf 3359023)) (node (node (lf 1351717) (lf 9298167918430513791028) (lf 1351717) (lf 1351717)) (node (lf 12819325103) (lf 666609715362562060) (lf 12819325103) (lf 12819325103)) (lf 62129722499121) (lf 3391869)))) (node (node (node (node (lf 1106053) (lf 7822176175558769311768) (lf 1106053) (lf 1106053)) (node (lf 125906229436549) (lf 8265096213702441074752) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197728417) (lf 720652910891106316) (lf 141300197728417) (lf 141300197728417)) (lf 2007267)) (node (node (lf 1225005489071423496) (lf 8855211860285916020764) (lf 1225005489071423496) (lf 1225005489071423496)) (node (lf 26941055082509) (lf 9150621011627589025888) (lf 26941055082509) (lf 26941055082509)) (node (lf 16510541974) (lf 792714903646765076) (lf 16510541974) (lf 16510541974)) (lf 141304224768221)) (node (node (lf 101715094446217) (lf 8264952085320225423400) (lf 101715094446217) (lf 101715094446217)) (node (lf 31339638464533) (lf 135800424022048) (lf 31339638464533) (lf 31339638464533)) (node (lf 17181712544) (lf 792721502729797664) (lf 17181712544) (lf 17181712544)) (lf 9482761497348356702400)) (node (node (lf 8117414155484147122316) (lf 8855392013067104190508) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723570860085) (lf 693629114774667272) (lf 68723570860085) (lf 68723570860085)) (node (lf 136904835899561) (lf 9445723854422925869104) (lf 136904835899561) (lf 136904835899561)) (lf 3440961))) (node (node (node (lf 1122437) (lf 8264952076524132401176) (lf 1122437) (lf 1122437)) (node (lf 15503515783) (lf 9150666030031676768320) (lf 15503515783) (lf 15503515783)) (node (lf 1468229559387750471) (lf 6936768482219049484300) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 8389566517)) (node (node (lf 1220629) (lf 9150485866255372320796) (lf 1220629) (lf 1220629)) (node (lf 130304812884109) (lf 9372081032898448162936) (lf 130304812884109) (lf 130304812884109)) (node (lf 8120967241) (lf 8707854076080038838292) (lf 8120967241) (lf 8120967241)) (lf 9445872510601273245884)) (node (node (lf 837756402579759250) (lf 9371810772940340330536) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564857) (lf 1062947930162167856) (lf 1564857) (lf 1564857)) (node (lf 15906676963) (lf 87968312852512) (lf 15906676963) (lf 15906676963)) (lf 3178773)) (node (node (lf 4362346527) (lf 8855301942174068244526) (lf 4362346527) (lf 4362346527)) (node (lf 95509714830349899516968988) (lf 8117306057544056471560) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1135039063399366828) (lf 8707854098070271393852) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3211615))) (node (node (node (lf 2751668233) (lf 8265096191712208519192) (lf 2751668233) (lf 2751668233)) (node (lf 128104447402121) (lf 9150620998433449492552) (lf 128104447402121) (lf 128104447402121)) (node (lf 761937) (lf 990868890010042380) (lf 761937) (lf 761937)) (lf 2040055)) (node (node (lf 99516339658901) (lf 9372062967922403770396) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737416622121) (lf 806225706555179020) (lf 35737416622121) (lf 35737416622121)) (node (lf 1135030266232471708) (lf 8560081968405024210970) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 70927023808609)) (node (node (lf 18143888187405) (lf 8855464068462118993960) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120639541) (lf 12013387856) (lf 8120639541) (lf 8120639541)) (node (lf 135255501365474) (lf 90165322760228) (lf 135255501365474) (lf 135255501365474)) (lf 3227941)) (node (node (lf 864779649745649816) (lf 8855301945472603127860) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 9298023808194401632412) (lf 990866690986786824) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 62129856946225) (lf 1153042459476590672) (lf 62129856946225) (lf 62129856946225)) (lf 3342703))) (node (node (node (lf 11543879812) (lf 9150666008041444212760) (lf 11543879812) (lf 11543879812)) (node (lf 163830319906850) (lf 8486511197877514797142) (lf 163830319906850) (lf 163830319906850)) (node (lf 6241820693) (lf 9445777877827245113356) (lf 6241820693) (lf 6241820693)) (lf 8389615675)) (node (node (lf 14429659287) (lf 7084324435803647606824) (lf 14429659287) (lf 14429659287)) (node (lf 132503030833321) (lf 1044933529236733964) (lf 132503030833321) (lf 132503030833321)) (node (lf 1056865) (lf 8707908122574102265882) (lf 1056865) (lf 1056865)) (lf 141304359002353)) (node (node (lf 121506572230805) (lf 8855247897879028072492) (lf 121506572230805) (lf 121506572230805)) (node (lf 8254890043) (lf 8559919828922833928200) (lf 8254890043) (lf 8254890043)) (node (lf 62129454227497) (lf 8707709976285125509168) (lf 62129454227497) (lf 62129454227497)) (lf 3359031)) (node (node (lf 88253503491431971867082756) (lf 9150666023434607001652) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325167) (lf 8707529812508821061644) (lf 17114325167) (lf 17114325167)) (lf 70926083956785) (lf 3342721)))) (node (node (node (node (lf 1335431) (lf 9371702677753190219800) (lf 1335431) (lf 1335431)) (node (lf 8412526037914533249156) (lf 8486466149786613104704) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7121298999747529801888) (lf 8707583855704349605900) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 2023651)) (node (node (lf 1812111379) (lf 7379508363183486566428) (lf 1812111379) (lf 1812111379)) (node (lf 59926672416781) (lf 9298276029010826690656) (lf 59926672416781) (lf 59926672416781)) (node (lf 6510272585) (lf 9445525680646158417940) (lf 6510272585) (lf 6510272585)) (lf 141304224719069)) (node (node (lf 828750302635278484) (lf 7084387486198430908456) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 103916265447589) (lf 1112518861070893088) (lf 103916265447589) (lf 103916265447589)) (node (lf 15369789603) (lf 8117414157129253093408) (lf 15369789603) (lf 15369789603)) (lf 3260675)) (node (node (lf 2214846491) (lf 9150548925446248644652) (lf 2214846491) (lf 2214846491)) (node (lf 35738221977645) (lf 6051252706886319079432) (lf 35738221977645) (lf 35738221977645)) (node (lf 9150666052579048063144) (lf 1062946276465541168) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3211591))) (node (node (node (lf 11074183301) (lf 7822284261949826400280) (lf 11074183301) (lf 11074183301)) (node (lf 26940786647049) (lf 9372062987713613070400) (lf 26940786647049) (lf 26940786647049)) (node (lf 1646665) (lf 8560081960708442816524) (lf 1646665) (lf 1646665)) (lf 16712114389)) (node (node (lf 46732801155093) (lf 8486466129995403804700) (lf 46732801155093) (lf 46732801155093)) (node (lf 1062952877965025420) (lf 806229004821676040) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 12691900407449786155080) (lf 6493974574551758274586) (lf 12691900407449786155080) (lf 12691900407449786155080)) (lf 8523833455)) (node (node (lf 102265185853586) (lf 9150485872852442087464) (lf 102265185853586) (lf 102265185853586)) (node (lf 1564851) (lf 12013142086) (lf 1564851) (lf 1564851)) (node (lf 15906709733) (lf 990879886334459936) (lf 15906709733) (lf 15906709733)) (lf 3293461)) (node (node (lf 6509830169) (lf 8855401021365870575662) (lf 6509830169) (lf 6509830169)) (node (lf 103916399665325) (lf 792708305905909768) (lf 103916399665325) (lf 103916399665325)) (node (lf 1135039063399366828) (lf 9445795918614033694780) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3342687))) (node (node (node (lf 92919001325701) (lf 8265105198911463276568) (lf 92919001325701) (lf 92919001325701)) (node (lf 101716168319113) (lf 9298276015816687157320) (lf 101716168319113) (lf 101716168319113)) (node (lf 761869) (lf 1152998479011299340) (lf 761869) (lf 761869)) (lf 2039929)) (node (node (lf 117110136348821) (lf 8855211861385427648542) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288703017) (lf 806234502648332300) (lf 3288703017) (lf 3288703017)) (node (lf 8523620383) (lf 846761397710192666) (lf 8523620383) (lf 8523620383)) (lf 70927023611969)) (node (node (lf 51131384602653) (lf 9150666016837537234984) (lf 51131384602653) (lf 51131384602653)) (node (lf 12953526453) (lf 1062970470351863900) (lf 12953526453) (lf 12953526453)) (node (lf 1908841) (lf 1044925280483409956) (lf 1908841) (lf 1908841)) (lf 3408169)) (node (node (lf 1008911880453079192) (lf 8412679166894570913844) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4362592287) (lf 74774173319176) (lf 4362592287) (lf 4362592287)) (node (lf 70926084202577) (lf 129749754937424) (lf 70926084202577) (lf 70926084202577)) (lf 3424627))) (node (node (node (lf 1433759) (lf 6862945485923151052828) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 8486529212276024311894) (lf 1417261) (lf 1417261)) (node (lf 16443482325) (lf 6493947549655459119124) (lf 16443482325) (lf 16443482325)) (lf 17114816699)) (node (node (lf 14429708439) (lf 8855211866882985787432) (lf 14429708439) (lf 14429708439)) (node (lf 1080969475564880044) (lf 135799082172428) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8657838113) (lf 738678304516898848) (lf 8657838113) (lf 8657838113)) (lf 141304224751857)) (node (node (lf 88521223348365) (lf 9297996777246626889772) (lf 88521223348365) (lf 88521223348365)) (node (lf 855787295844221082) (lf 5682263782215928414216) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 66528037642313) (lf 1044931877553094704) (lf 66528037642313) (lf 66528037642313)) (lf 3522871)) (node (node (lf 95119098552483) (lf 8265006138411358617658) (lf 95119098552483) (lf 95119098552483)) (node (lf 70922862567473) (lf 6493947545257412608012) (lf 70922862567473) (lf 70922862567473)) (lf 141303419347121) (lf 7379400274593406222360)))) (node (node (node (node (lf 1409359877) (lf 8264916047727113371672) (lf 1409359877) (lf 1409359877)) (node (lf 3154452519) (lf 9371909865326282195008) (lf 3154452519) (lf 3154452519)) (node (lf 9445602263833815416992) (lf 6936714439023520940044) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 2056403)) (node (node (lf 82814444134824463330082835) (lf 9371756723147742019612) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 97318390243469) (lf 9150621013826612281444) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839069209) (lf 990873288056553492) (lf 5839069209) (lf 5839069209)) (lf 139104664527069)) (node (node (lf 32437673631771) (lf 9371783751342576058408) (lf 32437673631771) (lf 32437673631771)) (node (lf 9002857885867424759972) (lf 98417297195044) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 59930162520101) (lf 9445579730438756728864) (lf 59930162520101) (lf 59930162520101)) (lf 3514795)) (node (node (lf 12819112095) (lf 9371954890327439704108) (lf 12819112095) (lf 12819112095)) (node (lf 68723839311917) (lf 720650712538939400) (lf 68723839311917) (lf 68723839311917)) (node (lf 8389501029) (lf 990895278289109052) (lf 8389501029) (lf 8389501029)) (lf 3342663))) (node (node (node (lf 4764803079) (lf 9150449835259330035736) (lf 4764803079) (lf 4764803079)) (node (lf 57727649128457) (lf 8486466154184659615816) (lf 57727649128457) (lf 57727649128457)) (node (lf 7047028807) (lf 846753700457709580) (lf 7047028807) (lf 7047028807)) (lf 16980549813)) (node (node (lf 83418980840616371656237074) (lf 9150593952646429409308) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 7449485359) (lf 1112485874110955528) (lf 7449485359) (lf 7449485359)) (node (lf 68725987057693) (lf 8707583863400931000346) (lf 68725987057693) (lf 68725987057693)) (lf 1153061709118619838)) (node (node (lf 33537319477275) (lf 8486466136592473571368) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564823) (lf 120954265763920) (lf 1564823) (lf 1564823)) (node (lf 16443613413) (lf 792723699068698660) (lf 16443613413) (lf 16443613413)) (lf 3244315)) (node (node (lf 106113677910173) (lf 7084387492795500675124) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557073053) (lf 8707655911099364409352) (lf 106115557073053) (lf 106115557073053)) (node (lf 1648386740367253606) (lf 7382630470) (lf 1648386740367253606) (lf 1648386740367253606)) (lf 3424613))) (node (node (node (lf 900803497552822404) (lf 9298122867041077215256) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 128105521225897) (lf 8855401042256591503444) (lf 128105521225897) (lf 128105521225897)) (node (lf 7583965257) (lf 76973196574732) (lf 7583965257) (lf 7583965257)) (lf 113643749955258445950943288)) (node (node (lf 7822230218758660702340) (lf 8486466131094915432478) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 91882494649641645491191848) (lf 1112492471449255948) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 192422991364126) (lf 990876586591518746) (lf 192422991364126) (lf 192422991364126)) (lf 70926889525345)) (node (node (lf 51131384569869) (lf 9372080988917983051816) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953526441) (lf 5460866824533992112136) (lf 12953526441) (lf 12953526441)) (node (lf 66528037642343) (lf 8560280132286187012132) (lf 66528037642343) (lf 66528037642343)) (lf 3244331)) (node (node (lf 811043) (lf 8412724202890844700724) (lf 811043) (lf 811043)) (node (lf 12953575611) (lf 5903624713299868942348) (lf 12953575611) (lf 12953575611)) (node (lf 62129722695761) (lf 1062970465721352284) (lf 62129722695761) (lf 62129722695761)) (lf 3408249))) (node (node (node (lf 5435924489) (lf 8855193845887406506012) (lf 5435924489) (lf 5435924489)) (node (lf 7315267629) (lf 9298194958719975735382) (lf 7315267629) (lf 7315267629)) (node (lf 1098999269653364884) (lf 720657309608706068) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 68727731888189)) (node (node (lf 18143619751945) (lf 8412499016312405999656) (lf 18143619751945) (lf 18143619751945)) (node (lf 434227) (lf 1062947928283119636) (lf 434227) (lf 434227)) (node (lf 53332555735073) (lf 8707601881097975398432) (lf 53332555735073) (lf 53332555735073)) (lf 141304224686273)) (node (node (lf 121506840682637) (lf 8855301941074556616748) (lf 121506840682637) (lf 121506840682637)) (node (lf 1126004372998078618) (lf 666607516339306504) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 108807456308923179341512744) (lf 990888681219424304) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178813)) (node (node (lf 125906229436579) (lf 8855401027962940342330) (lf 125906229436579) (lf 125906229436579)) (node (lf 96718788228421268288241696) (lf 8117261023746805940236) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 132506990739632) (lf 8855139800492854706200))))))
set_option maxRecDepth 524288 in
private def p25316 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1723f1c03908f210aa3f0c07d1ad51f6e01e8d9d0906110421847d9856e26523ebc24b04ba0d223e5c25505f51efe22c8da68f7b09e4719426d8ca209b232fc4b31099191e323865e8f77058c75147b9860e3a023b8c7e10ee11cb63f0872c8f131f843df471d8f121c723c3c7890f0d1d963c487648e8b1e243a247138fca1c4a3a6c7e50e991d1e3dc87468e571ee4395409f8fd2027a3dac7e90fcd1eb63f487bc8ecf1fac3b345138f6a144a3c2c7b50f091e963e587ec8f471f2c3d247158fb61c523ccc7db0f451dd63ed87988e231f8c38847738fc61eb2304c7d90c111dc63eb86088a271eec289432b8eea0caa396c77306551c5e3b8832a813f1cb404f400d8e2e0032389c71300191c7638e800c8e331c6400647158e2a0032388c7110019122e3278e5488cf119c24546bd8ca21af2714c3671c9908b6329822c9bfb194c6fe4dfb8c9e37ea703c64f1c0d213e327884e844f194c11346bb8ca21aea1bfc30706fd0df6183837c8d87194436146698c9e19a2332c64f0cc9198e32786628d83194436040ad861602b2190c3050641155632985548a9f194c2a745518ca615422a9c6530aa5079618481e48407195410144898caa1222247c655091d186e30d8e748b1f163c7144ec99c2e31023d9c7cb0f653b1e01d84771d8b15142154ec38d662aaa75cc10d1d3e09741258e651d72073a118c2c704613b060cd813103aa00540538405082201e416383488f9b1ed43e6453b8a5a14ec3144ebf889a39a275ec44d084d3aee35985c283d307a405d4eb99cca10141738349008e01e275bc2bd0b813ad608680db002a01723eac17f0e4f00a403642598f121c9a10dc32b0c121f543b8421384b20d22009c21b0026084a759c1a106913ac603e8b9e9d5f098c1a44ead8ec61d0a3c9c0270622030a3bbc32b0f261dda39ec7e50e793aae755814d02ae32ea755cd29027e337a754c35f082d019602080649d4f08141334ea58076109a104c30704113a8e0cd8e189d430cbc1654e9f808200ac02e4e018c9e38021bcc30706f11cee39d80bd0fc61cba246c65509193a7603e8c5c8cc319841a44e9b810e345274cc36d19bd236e00b82109083236c0d588409d2f112c7344e95827e054463c4e9381d6399a748c085187d3a3e39187318fca1cc2746c0fd03ad3a2e19f84169d13088c1654e87807210aa399c7db0e653a16020802900c11d263c487489c5719547154e83810a314a740c67506f1396648e838312291d6e0298e590eb539fe1b084169cfb043402f47838f961e0a73dc0fd01b139e601a853d084d39de0bf806c9ceb0ce431285509ce70c3410b47418f961d02738c02f00c539be14e82f29cdb0c2c184801a9cd713b427784e71b9d39a601c84790849399e030805f06ca045a732c19d033e0d22731c02f084d398601d8428891703cc245478f8ca20fac3c746bf8ca21afa72fc305019e0d6c1904377860e0dda72ec18102f211fa72dc4750c5139663f1872086ef0fa41bb46678c9e199a42ec64f10b91c963ed87248cd7193c3354e5786be01726fac64f1be939561b48df49ca7034408b43718602047c1b84e5186020dc2727c1cb083521762ca885c862b02dc18a47798fd61de271ece3d062938e632783671c713936327858f0cc9392e2f785e50bb2375a724c64f1c71391e30f86a895972bbc03f8aca9c8b169c15c431585fe0c52721c6510ce61aea720c305077a0d5c31f8320864b0c141924e3f860a0d5c1904e3d8ed61f7a71dc64f0c720d74332476b8fd21daa3c7c6770d7d1d663c787e10eb108b611685529c7318cc3324e378c420d2271ac64306451ce632883ef0d811c7e38f8738863f0c1418f4323860a0c8a719c283050a30e26a3cd470516307235ec6730d791cd607481188463078411846af8f961cd218ec30506391aae357860d0d5538c643c890b071a245a717c3070cea0df2716c65501de38ae231848a9c53193c31a884e8c7718ec3568e278c3a151a712c30706ed38863278e209c4718f4356478b9256248c25289268edf0f54200832b0ede1e2a6ffc64f1bfd1466329822b0a32154220fc92b124a124c491411d8c1a187c23f4115823a0ccc08a441b883e0cbc20d4e2186ce18dc3344e1f94522a543738a989c3b28bc55486cb1555386e0bd84790999386605181309c2f05fc70ac03500d9384e1b2826a9c2305dc3e04e0f81a21f06018806c8e371c6c3e04e0d855a00cc0374e0b867a1062704c031030a01b2703c3630cd5381601a84269c07193c42e4867806a01ba42ec3670cd509b6136833f0d81215614f806e84db1944245861f0d75089e113855284cf099c198826c909f0d9c3344491909e215442e849110cd38061b4866a9bff0da4334484f909a215c249884e909b1264252884c9bfb14542a84dfb8c6a198a6fcc7e30eb51d8e38d87628ea71ed43a9475d8fca1d726fbc2bf04dd37d6319866684c309840304df380c2017c6f8c36504c937be1b0841c8fab1fa43ea4ded8e961e563f187949bd7005c00980608edf1fac3b74de984a601826f3c25b00c11d3e2a185b087ff042c1a4437b8fc61cea194c7db0e9d0c9e193832907fd033606380cd003508261f5867706f507e60fc8209003537961b081c7022d378e6f18aa30ade25526f1c5590aba255a101c0ef091507de0fb82030035) (q (ReplayFast.packedGroup 6 0x3c3e49e8855806a2152757c02b08f21f8c06d80e10c86043c18f49938906264a620c349021e3a7a07bc0f7091d24f649e8f0e9663093c757493d9b5236745988f23008202c468a84f109063ca46d3893d16661e5c3cd875d0f66137426d81930d6636ac34c8c411e3a01e2620cb31188209dc14785b30bee35aa49ecd9d090600bc6d48e63084a3bac29784711b4a153c244843f12793cb60588d151b523c7c39f8775166710dc22588f31b492cc67918d49005a010462080b11a2a2cc45998d9d010235ac6f48f27086e3cb4087810909e2120c7978cd71e63028c00d81e10692068c16480789e5f04f40cb84dd0f5e1ec439e87750246001c2184f2d9e4631040588d15010235ac7938253005a3ca46d38543054210ac00986451e570d6c1904f2988b23102793c0410fc937a601680411bd13c960b780a302693c8e62080b11a2a01ec5e24f1d83ba3c72790c0930016038418681f283ff07fc00d4f1f832e048a78ec2bd04dd3ace0d18eb29e37028c70c84d3026a068c3dc4f198542004a788c017042d3c36237810101793c06049813688f71a7c23d84d29c573bfc31441e98a861f8a058c0b11c2a07a238cc7630e311efe156803300e51696153807083d31efc0f485a51c563baa77cc6391e013bae29b8e629c57169422581e891e7120c78945a583d223cc08580410b4a36a46d2802f00c236742478227128710fc241893d8a9628fa479c1e900821694017805e8b4b310477587bf1e1a35ac6d281e9188202c40178d9d09063c44086805b0222042c77c8d49051e08e42d2842108ee38ac6ff88f3127a250c2b5865b128236ac2d48f178a12134277ccd9d0a863b1c190801304ee3be278ac359063d3c465998b31016207a4786802f008201747888d490f7e35ac62085a508420ac478245a5851e36743df8da5016210ac297854f09a636a42d285ab0baa152c4d04f118082091c12b8e6500f2073c0e883e10a121062786cf0d1e1f368c22b8c409e1b36940f48da901622cc45998eb9193210dc620802f1e1a367407e805b09063c3c789846b08423c42789c54b085d3c4601180b116622ccc3cb879b0e621e8c7408cd7012e050c05e4f0f8f7e02c421584cd09a607342d285ab05f53c36020805d04ba092c732807905ce073a785c65b1d853c2632183249e0f17dc781c6990b653b5601785430542094c2158013042a191400b805d021a044419047e1890610c20f4cc41178a3b543f087bf1b3a038c6a4844103d13b566208eeb18823b547814f058b6216d434c86029e0736745e28da508921efc7348ee91932352411e8da9007e00742a584330f3e040c12c80529e030d743334eff814a11a277ec01904293ba62a18ea481c70a8477440dd81c6004406e4ed598822f146ce84371daa352422681e98f7e14dc0f48eea9d830f9c3dc41e9807e00740588b311666120c3f1843119321e5c3cd879f02061cc43d1825900a601f46b58e8119ae025c0a181e90e253a06760819b026213940088e8109713b760a18ece9dab11345e28eeb0f7e150c3f1807d1ad638fe1508e3e8163367476a87bf016238346a4802900de07741538d6b02ee3264013816519ae025c0bf8da31dba04e40208efd00be03f42378da9017a37dc3b187369dfb3b543df80b1005201bc1538d6b1dba3be677e8da89cab064c72a4ed5816231043df8eff1daa3be40128d489dff36a4058802f0f7e36740208edd1ad63bf473180610a6e150c1138da50562152c21f89869dfb0afc21b844b1b4a17542a585c10f8a1f1c3ae87751bee3bee00484329df302c401787bf00823b745988b331daa35240ee8ef700f20af416382c904de0ffc3af805d065208cc17082e91dce07c277bc041037a067c0ce8ef58fae0172772c6990b593b5601782a10a86094c772842a8163367405887bf1c1a35240ee8bc502ee326400f816519ae025c76e803f0e221c843a587bf1c1a35240ee801f1dde3b546b58e05046e10dc779c10300a53bc61ac864506413bbe15388668fb700ec2a1842a81632f1462087e1188202c43df82a11a92077476e8bc51b3a00fc00e84570fb6368c15e817b02d209bc64c8cd70ebe025c38a47db978a367401f801d0272115c6d1817b02d2326466b80970e2600343cb87410246064c3ed80788cef19cc36143eb87d619dc36140b198822f1405887e09dab147429b81f1047a3692058cd9d1daa35240ee87bf178a3b646d280b1193205ec77540b1888608f401f801d1dba3bbc0f78da90a9610cc3cb879f0e26096405880529ddf1d2c388809719ae115c0b48da29dab1efc76a8eea9ddb00a40374edd9c9a3b72773c51d0b6138fe2fa82550a7216dc17d80130d3e38fa76ecc411dba1efc6208ee71dd7115c6d143ff82220ffa774c5f50a7216c2773c2771da93b9610a8013002e191472f805c9dc71374770c7b30f353b7e31e86a89dbb0a0c6a44edb8f2a1c8276cc5f51daf14dc2d84ed58076150c2da84c908553b4e23280ac81eb025c0a3812281e303c407a801a9da3120c26e4ecf812e048a766c03100d53b2e0ee826e9d93109432085469d47009c0fa80c30a3a3a06235842a8f7f369c3df8e7588aa368a72ac2bd00f11efe3df8ec89c9b09dc43345338a661514314484d82161f5a3f6c097024d1fae2a584328fd310cc3f3c5c10f9a1e723f2c02d04a6) (ReplayFast.packedGroup 6 0xd5c7d7c63f063d3eb637d83631be9394632d8c6a8ef31de47284fab8c66198a7d4c6a5054a0f4a7d3c6351bfd3e966fc82708f9717e43e546398d3a1342103c3590c86081c191435d8c720d743344fa386ba18e418f4fa1857a0be27cfc5f71f3b1a6c2d94e2587ce38927cdc6a50b653e6631b8dfe9f2f380470180649f2b0db47b88ead1e893e4e1a182ca9f230efc20d4f8f80523db27c3c1891f0d3e360ee8df68d471a8c3144f8b9bfe07627c3c0331f0d3e2601982a900dd39ee0498e7a9f0f0aa40394f7587ee3dd27c2c6ff03b106f61ad831c835b010439381bd00f1048609081ad07553e0e23784b89f031f9c7af4f7f8d662a627bec5c10f9f1d943e74f7b8a2a153a7bcc0531d1e02ea76dcedb00a53dde020825d0496399403c4f758d0a0eb27b9c7430ec609ca7b8c36d029a049a0ccc0a7033204c27b7c35906393db60be806a9ed7028408480de8a83150429886289ed300bc2144f6787821aaa18dc2150026078c18d86289ecb0abc0384f63888200fc2418ee3086105060a081229ec3112c7314f5f807e10ca7aec3e105953d6e29c85ae88d302ac234463d8c7a11fa55dc69b0b5d271e0418c8490531acc2df421b86de086a3fac035085502d655d87f5016a02cc4e347f590521fd27acc3110fe520a641480b9106d3d5e0078f109eab006410b4f539e2201726d3c02b1b4e017260fc02f08552aee3fa8895016e229a532c3f10d8129860c480728a6714cc52ec03b085525ce1ce83a3072226fa443c88712ca22141c1888892cb221c1c3838d12cd197e32f89370abe24ca443c88712ca0e644b94a4f963e022c55d4931860e0c144984a4b890630c24bbc181079d0b3e167898312e20e0c4bb42cf859e25cc1c78966859f0e241cd896481db035416740e981da03a400d4a4982f611e401c80e0947b060434e84ce92630604207869d07990f5611c894e83eb08e418881f481e703cc00d4321842e183c19042cf8c8a0c8a121c3d5059e087c121476f859e087c3b7456d8ada24c24aac29705220a5460f46478c56191a32fc5790ac6293a2b0c5610aee15ec4aa40d9806e03622bac43f088a11245e64571890613b421c8a3c892312442b8857509361254532457594c2129c5394571895a197c2508a5c8adb15c42ba857b0ada25422bac57112ae15d455045718aee15f42b8894e926324c45258a490ae62942525c56f0af2292a498c935126e15ac49847678eea10ba3aac7670ea93d4602f8061044637c26b2c0291e7135160b9806d09a200443d6c1350f5a04c267ec18917630a8c03845a59aae169467e80891762020c613808d1a8a00a479c84511ac916962d28d569e9f0d941344f4d88160bda7a5c1690261357e020805e8b4b16942298c268b4b355c7a58bb1011635147a68d5f02fe16927a6cf4b1762022c6a28eef08aa35927a5c7d51abe113c6ab45a588a216946b24f49866204627a3c03f0861090e1a882428eb316544274229803639b411483488487090c3ac84009e8b0afc1384e218b1e38842144f438c460d0c2aa4f418ce239425e2c03b17893cfe2a58f3a9e7b025c38e879e9e7715fc72dc71b0f392b7e3598a948f5b0fa43dc47578f5a1d5a38bc0b1089a1c5c56f8bb501062d9c2278451178e16dc5e44d1788fa396a2dbc5f5006a0a9c29b85b695bf02c4044871795be1134058844f08a21c5c01a8d031a2e346c15385370bea16de039842b099216da38bc7171c2e35b238bce170e2d2b7e058844d15be113c2298451188638fc6234e818c9e165a720c5f50b6138fe29b87e295bf02c456f845316cd36762fa85370b6e09546ce8e410025367612a82a105f52fe627680b095bf02c456f807f187d2b7e22680b115be01fc6174adf816210dc01f8d9d00fe2b7c56e8c0d17ca040c22784511886311c29b8e3f183e077424184310f2e1e6c38987a3012e2fe40b48e809e2f1a6478b4f19807614f42154e738a6e3b92060ce73018139d623b84710c51368e0ee87129b3b007400f8be49ad7040c05e4d15882a0bea38bceef1b5d027e04f871699af150c78c4bc58a863af22acc5630ab207c24dec1dd03e124f604180b1816204e470a893c816324f470a8d9d127a26f40b58cd7016234540cb81851b4613ac0188bc50082120c26e87af0f621cf43ba8123000e10c421b84251c1e017a5e2cbc51ad624f44de81851ce9369e00a80de9ad7369c49e80b11a2a021c43382a71ad53cce11481e49dd7112c7754f2d82d638526d4c27f04dd36960148c989a93002c1374c9982e601b2323c34f0c8d2cce04b8f1e937b32640588d151a92368c799846f09d63674599893d006a0104030805f06ca381403782051b3a36a42c28f2d1ad611546d38eeb0b4e3694132854b0baa088c15f89bc96672ccc6d445858b0a089a599c0b11a2a10dc599879b0202120c3d184b89e730a9c0374f378f461e6a79ac52f0a7e18a2799cbc51a923ccc6d14f2d927a3cb40374f33927a00d40588d15010e01bc6b58f2d854e11546d34e939d26017a6a4c93d1a92335c794c1731c293c8e29e82169a9335246ce4f0f890629026a4cc991a922f1404b893d006a02c468a806d00823cb4212805f1cce13c42418197098a38b407588dc9d371dd439f4d49812e02c468a801f007e3a6c6b58f0f1a92077478f8f1d8e82003274dc0b11d35))) (q (ReplayFast.packedGroup 6 0x774188828103e61d2c6fc87950ee609bc861c42f0b7a136a860c4f1024501ae151806a8247120c0cb9007027e1ebc3d8873d0eea426409150bf80520cec1a38f7705c201ba85ecda519c542ee3598a86927f24fc53d857914f942e60169084a16f0a0461f50b5850202c2859c28118911d461408adc8d5f1abc3a850b189be1acc60d8de718ad42be08b805c95bf1b0463785d715bd42b62f48c74a1572fb47e58c14a0fb0104164807907c60be2839c19b20f9063e0c785b09c8f1844723405980b241ca854c04100f2070417c50a7882a14240ec418f8b5a0b8c0e781d7098e063a620cf9518811036152840ca14b01dc09b50a38f9a16fa83fc2a50bee41fa850c04100f20704179509fa08a066c0eb850b213e04dc306867507d6213c384509f826e04c40b38378881b17dc20645138d4a144a84ec4591ba11a8e34a86a29c6f0a2c84e4b8b8c2a38da448c39b11212df6020807905f22dde075847386c2045a052c473014a036a526c56114a229342b38934878b2ddc5c5814316f9037e1e280dea13b0a0c6ac424584a209141a44fd98eea1d7a103c18108160a9435283d31fd6081c7ec509b86860cc408b4d9d8542367284cc0070fc101360f78007009a02ea715c2870161225e1cd889688f711ec26986911c55425e093800b04e5425615285b0a1273fac3dc85aca1231acc53a4abb854a2aea847c2990b490ee61dc80e0a11b0a0c67c508b8d1a18a2844c6a50b693fa64a2894b0daa249a33ec5f51fd10dbe33e836f07593ff67fe80b0a0ab0c2c82a5067830e419a843c16d1c31103620682faa10b0c1418482108f9710343e5508384660bea827c23d13792c7658e904ea10337d4333863709a5413e10b8305209d41fe20682f6875f1a0c1fc83ae9f9b3f344de507d82ce073a83dc15f0292337a83cc6c520f217746e94e6f881639ba83cc5c90b96375283bc78f07993e8680d8fa1137941be205906ea0eb193c328870ca0e739b41ff507183b203ac0ea44cf899e07647cc870ea0df0a7417d4fa184663e82324c6490c9616fa289c17509a1036618c80d883bf077c2894f1b82de3c6a811c07f178103ee07d84638912184423190231ed605e418f506d94e2073450c506b89e24082833c4cd20ce134a060c00b03b60302834c36d1f49419e34e850ea0cb01ec5dc5063857a406a830c1690265417e0bd84cea0bb05a47f94eb181023ac282dc07d17a941660208db2a0af173c2f08dd2a0ab0c1406f5053810234b2828c07f01062e62827c35706913db60198f6ca09b040c0a380bca0570db47a24785812e051418881230f0a1cfc07e902a96630ffc598805ca09736246ba854b1b193db61548f6ca093080406e4785828a025c0e881d903260fcc09187430e7e1e1439983af018619ec23584cea08f2cc41ff80648aff152c2bf504583363d2a821c02d0222095a820c3e1083140fe01f87e0a07b0fdc698503b8e7a3c7a81ccc99171d40de1f286c0a06b0db41395033827e3f861b68fe0a06305143f6502f862207ba28dc1e30a3540b615e85c29f270cfc7c94ea186623a82815c733017540a60c482b2a04f152c7ff5025811a35e2035c18300d5408e01581090142036a810c483200d407e00487e081f7042405080faa03b3dec526501b850a3b2a80cc5df0b9a364a80bc1b5144540562ed85ed1bc1404e1f382caa0230fbc1f0870aa01f119c00d4ecf82763b3a124c2bf0b85084e1248212a01b05cc2695009a0122f5239dc0ff1f9604ec04b873aa01709ec09f836d1e8a3ab47f05009810e34b2803c19709b940163598a3281b3028c0b680d8a007023460c500182ea04ca7ffc2bf0b813ff60aa815918fd083e020802d1cd907fe10781fe9dfb004477e4ffb860a0c2410c4ff9958a01ec5884ff7850635727fac40b07a53fce0cd813296ef05240ac8b769a9b0a0c1438d4c9fe30b240cf80789fdf104412f82fa9fdb043474f4feb854a3fa635285ae9fcf0a947cd4fe58506355a7f1c283190d3d6e2fa8f5a9fc3065c0924fdf86160c1c09a425784ae01726dbc0411b6d3f762a58f809f6b1a941e74e818c860c7a58ec6531d010c0658e828306013e560848e9e8edf03ac08b41f5804e07d21a8c3510edd25ce7218fb492cb09ec7ca465f92e625922b0c5610cbd3dae0158f6a947b142451e4f4187b63d027d8c1470fd90ef61de8fb09fb71be42454e29806a1092076c35b01d9119e32a8466860718d4714430186020c0c1394fd988160bea7ebc16909a13f563528ed09fa7096c0324fd18b76137a730c53d1cc10036357800c9f8300d40354ed182ea134a426ced100be21340304ed1808a010c1ff87d700c93ad6157806e9b57060c3934bcb979636aa73ec7310179379e2788ed09b6f00ac73e47e5821a1f926d9c02d1bcd35c61b48666989701041304bcb9796114c6254261805e112c1304d1f80563ad25e5cfc1179602c422784511b6636dc68f8d65011a35c27e7c1651c293f36194875e8193032400d4fcb82762cca7e4c2ad0b69347e70b8d1e9f8f18dc3314fc19f8236dc7e2c45101613f06058807f1f813f0e01c8ebc9f83312c0458867054e35c27dfc11d1dbd3ef623184889f77110c3f54fb980c2162c7b04fb787763b02097c0a3025d3ed6360878f07ca0f3a7d9c66f0d153cae32280d51e551d6631b87589f63) (q (ReplayFast.packedGroup 6 0x219c1518d65189610d46e88d391b6a10e4281812319de36942278ddc886b312c21a84511a5510d60d08867054600a4625804109c201e4749843701d6017412e824b05de0c7475980f7086a17343bdc0b10b8b430467040eb9c2a00a43b780eb06620cbc0d28da50252006c0f286230c1e145c23f842a89c30a8c0148041057a0b1c17082e505c6154c02e90d5037a10d42e680b1194a0c4480d848309e227243b089d9035e1ecc2dc84e0886b114465280b109060c444ed41a19896010421a81a1184630246138c2111e630840efc54b0ba60af42e241a1886a427462581df18a2313460781a118a600bc5be41a1886a077c60782c9189610d40ef8c51189a174c0d08277213a010462990b70a0600bc23682e90b6216cc7f3858f0d36143462b86b78cb62a42236c40d00ba315c2878e010d82196c7bf41df886a068484e8c4b0d6e010403c819308da2ddc0ef47718bee143a3a4c43b21cd1ade625909d034210d415e81df0cb211b20ddc1bb0f8d19662e9854b0b8b1f9c0d8446d83be09dc6358c1508da13d42aec04100f200bc60a90df090609741258eb3180242ac2acd00709c71d143db446d84ee0a046228275982a01041648503005e120c13a82e9182a140c2d98fe70d36143456f4275881a017463786c10a1e435484841df98b630445f481df008201e40c984e31821077e62d8ae915ca0af485a838103ba040421f854b09e206c424187970f3a1e6c39e875d0f9a1e8c7e582750b82171425d84b91e8215ac35b865908da1dec0ef8770886b157421a90e31a9d10d6229855d034242746258d591aae321c017855919f2355c15e8101087e38ac2a584f10362120c3ce879b1e5e1f343d18cc50b8a12e4359846b08de3fdc21a8d548abb0a0c0d04559808201e474984370e92423221ac6991da106866258041034210d42ac8c211812309c21d85d310c6152c15e90e50b81156621a81a1005e427462585590aba3f446298c0f16fb13d40208c0f17ce01e40c9810116fa09741258eb317f6025c7e5873f0e7a1ccc3d790d9216241fc61f4b7d97ce010403c805d21be1dbc5be835b06d20a942fb8c3f0a1e315c188865b13c93f460d08c4b213a10d42ae80410ab23b8e03c819316ef06c424184ed1dc523ce21d88638e9201e22aec0410ab201e40c9802f18d62fb460a8c5109ea113c6318e93086e04046f390e90f5e1ec415287310eea311484c90d88ab30af42ac85d30aba314c5f3844f189e3b2c3ae87c50ebe0ca40ee80271d76315c2fb86991fce16b48648c3e8abb174c15e90dc8ab30af46358bed182a3144765850308721d7c3b087330eea1ecc2278c630202120c3f084db000e1acc86c8c6f188a0a94783443588a606860d080411846312c62d8c11086a01e40c98c4d09c710fc8734435886a31320d0c02f189601040d08d5719f2353c4798c4b0342355c6a78cf9190e42746ac82c70aa6040422b8d55087e152c87381930346171c2e888e31ab9068684e81a10ab2138c6de8041193a348403c8193004a00bc62590eb020213c422b8db921d20a94058831103ba137c2ae85f70d3243b4865874b1bf21dcc7e8826e8abb34842788c9d0202370428783f910c62ddc51044df83ba137c3a581ef0aba07ca26fcdf90ee609bc2de84dea1d33a4c86f8f0700b6143c40f44e3a13a06842ac90e91a5a010463f854b00f2064c0178c4b21d6120c0d887970f361d743d984571a523b2c27185bb0d6643b469850e9a13a06842ac802f21d143b62fb907f0d3202c42d683110a7e0c944f550eb844e154c02e83310edd43a602088f380f23a4c21b87488ab3009415e8457086a36f464e8db903ba3b2c3af875d06521f1447985c30ab21712479c6b31b8217dc4794435857a10d2479c6992195238e34c843f0a960af4278848303621e743cd87cd0f46171425d8f070d62195c17187088e93064c87344359d961d7c0ddc775036310fc47941a383460b9417588d5035e25f20d1c9a111c60b8c0d78a2c834300bc62580411a5636ec6528dd1029e06c403c81931d2604046f384f1090610dc3d887b71e5e1e643a48ce1097206ec0d181a108d60fcc3eb8c1f05e6169c17c41b19a5632946dd802f057a115c7658dc90ebe1d843ae87330eea1ecc3e281011bce06c487485c709063f9c26d80b10b7243640038434a1d30af46dd80411d76120c6f38dd5035e17dc78382e105c6017486a8a189efb3df476550e78906379c7708f12a13b427414284510516308a86fc05d16ee0bca84ed09d08a2437a872c7c50f8e1d743ba826f00121faa871c08319ed437e22c8c22a13b114484e457f887615fa84ed0db1896427412e824b0082437c03c81931d6611645fe8c1117d231347e590e18e7a1ebc6f350df857a437a86dc4511896436a84ec02f0b36010402e8061213a438403c8b7d01d61dbc2fd90d506620cbc1ad8553034a1144290845918222fa462684f10a96120c5378a7713b2143437e842106223b4405850e1857a114486fc5c908b2313486ececb0a963df286dc45918b542762cd8451213a316a461c8c310fe07ac44d461f8c3e1a9a0d6c3ff058e06b286cc02702a20c4405d50d7890629c286ac0ef091d434e0ee8272a1a30514867c36d219b07741408f730fd942a60208ff107fe0b1c85450cb9fce16b405890c98a3a431e18881f2a18b) (ReplayFast.packedGroup 6 0x97607280fb03e2114c125c4571b7103ee01580411fe23fb475c87d704ba3bdc07d420783ba03943f183d70a3a08cc4de830f0e9602c46fc903482db05b40728041049605042a5820717fa304421f819721cd05060208261182a316c60084f50872120c0cb8123200e31143d787b10e7a1dd43f0800702820c3c631424b84960b9c242c45305ff115c69442e7849605b417f854b0082098407284790fc60f5c7bd825d061e3a047b587d7091e0b2403c83e908a632ec058848306da27f2125c16d05fe010413084df01ca00ac020850d090a092c11384e10142006c0f2862309120b9a270c48500821f5c24782c909c201e2242c0e500823a7c7ca90d5090a138628681a505ce0cf42a944df82da0bfc2a5804104c2039423c8e690fc63dec1eb825d00b60c3c7408f6b0fae123c164807907c6120c42c81b5142d0f5e3f180411f2a0c3c1eb848580f20f7616382c918810f5e0d283e300ee41f472282f285ff010413082ff08a634aa17fc04104c2039404182fe861f11e483342ff99c213c42418f2f086e39a4121416d80820984072802b0146006c28c816d1d3e43540f882ff0a1a0c3c1738c110657113c609430f98b60c062278c6285ff010413080e50056028c00d851902da3a7c86a81f10a1a090c2a582e708a634a424184e714dd0b9e2a580f589e203d2121c453043b115c6e441f188f2419c78d416d84960974015804101463acc03c90a50592006c70c81e502da18741bc40f5890629ba072c04101ca3fc407a81ad805207c40d6805c83e301047f890bf0fad063e75687ec81eb03d40c78c9d08a62f9a0c7c0f5031e353c2298c2083bf077c03c418f81ea0394020818f08a2114c227802f18a6313c0e1c1df00f23ddc77b81c300b9077e0208ff1058e0ffc77a805d033a0b8417382e9039e090c0eb418f80823fc4626845908ae063c03c8f771b7a36e40ce802f1dea3bdc0e1d0a92142070c0f8418f8082009c14184591fe20af41638ecb07fe1d7c194802f00ba08cc17082e9137a3b9c6de40f581ea063c5f08453190d063e0c7854b0082077c103c5d305fd077e07a818f008203947f88c4b184600bc0d880eb0f2e331439e81431dba1fb40c9836d08ae01e40588d55058e102c0c083ff039d03d60c7854b01ca010401780f50ba6081c0d8805d0f3a3ddc3e68eb681eb03d462580e5005e03ac0c7804117d23f8c63c845908ae07740d88ca719461e5c3ae8ecb04e60af41b5836d00f202c477b840b054a3ed207ac02f031e010407280f5040e01740ef8f76840f01047f883ff058e3b8a07ac18f005e081c62580e501d6152c0208ff1034e012c1668bfd03621e5c3ce873d0eba1f3407a8ef500ba06741138f7705c20b9c17482bd07ae170480d90b50ba231747ce8c6081eb01047f8884d00b60ffc85482c70b8e01e4850882903263bdc0e18c6101ea17dc62c86390571081e62580e501d6152c0208ff108b2114c22b821d1dea01740ce82271eee0b8417382e9040d087601380411fe2213421b854b034e012c16680fd00b60ffc854821d058e171c03c90a103263bdc0e184df012e050c76e80910e861cfc39587cd0ec61ccc3ba85c10b7e192418080bb1e260f7418784850655137e67181f119bd10d618889e8840f075c0d3804b059a0f5c71582071c6d0f5e410897d11aa268404883d706a61744395879108010bfe276848303621e743cd87cd0f6617040d0ce5509b9063e625818f18a2312c2298dba831f312c2d290db008203947f88c4b005e063c0d08079058e0ffc02e82e105ce0ba40e781d708a6113c6358c630487131c2d942078b66081c34d850a834301047f881a70096067407b87d71dea0ffc85481c103860b1c0d082f283e316a426841a183421b1427986b30bf61b047008a99145216a436e8a9a831f312c072802f01d6436c0208ff118b637446528ce11fca00940ee84830286115c6e481a300f20af41638ecb07fe1d7c02e832904660ba40f882070a3a063a0d1c0411fe2064c0ce80f71dee3bd444681c3054a1e1405841a189da120c50a893b048626d2075c0411fe2066c03c82c707fe3bd402e80a705ce0ba484f40e581ca06846b28c4b01d60bfc6ac8cff0ba6354c2a581a285ff039417f84511a9d0bfe0d080eb01ca312c2a585c90346114467c40eb81ca312c2d240e581ca06846b284351942219c1518da10622009c6de8d250a06312c17f85d304ee01040d180eb00f2064c26f40eb90ce0a8c13b8029057a0b841728ecb00ba1d7407581bd21aa1f1446c89db09b2170a21acc4b0342039417f8041086a01e40c984e110ce0a8c13b85c90346114464e80b1004e0c4427884de886b0af421a84e188a2348221ac4351b4a406c3b0874108a232747e58cda886b11542288db883732a240dc8a2a85ff35946e284511b7503960d08c4b086a023c2a58867054609dc6b2804101ca068c69684831efa06c427682bd0f3601e43d9819309b903962e98ca70162009c0d8831103ba1e5c3a681ef0ade07ca047c5c90a96219c15182770052019c020804b059a068c7be82c305820af403c90eb01d603dc02e825d05da0bbc18e8a2d10d629ec4f5808f06a6039432682ff0e5a1ca20d1c867005201040d1807921d603ac02e82ed05de28b40da886a8347219c13b802900820b1c170855300ba03ac0d144358342)))) (q (q (ReplayFast.packedGroup 6 0x3d606580911b7d032e02c8091011e094c79380410196043c130885502d630646368c710a061f6c66b8e2d06ba3cac2068c750a1e03d20b5c453021f01640658091011e094c793804104c2374c6978dd70fb6335c716835d1e5610346ed850f09ee03d632d848314e5032e2288091011e215422c8c5e8123023c065810f0122215407a845315e903d6047825301ea01043f280cb0c321854305834102831f6c15085431daa11fc77e840b0d4a41141bf8976821f1144048c0f5019601040258261012103d6065808f10aa03d45718b0f01062ce207ac08f1e4e094c0658335068e045c0d0885501ea2d3458b808315e903d6020808f1bd210dc065826110aa0cd41a38f27022e11441a083470ca619545898b4515d6152c2e4828b02120af403c81a501ea07c428641098b821f143e3875d0eea3bec13740cb819601660478f2700821f948218ff104a600b46f4826100b208c416381e11ef6153c73783208197023c129802d1e4e0104087816b04c221540658c15181e152c0a08c170fb60a842a18cd7042a0d747958519081a306c28784f30355032e0478855008209840b5810f04a600b479381410196314462985030fb6335c795835b01aa045c19f846c8197010409f816b021e032c0b688f30211032e047804104c205ac129802d035a070c06581ad057a19640b541c3808223cc2e9854b058e0b941718553145a06bc3a441ad8282023c42a8041027e09840b5810f04a63c9c63585030fb60a8466b855d04ea3caa0a0c45102d50426084808f10aa05020b5c10f011e05ac42a8c1082d7043c0478855189a0104130810f011e215462d8de91e4e03f421b825321aa05aa0d5c65b151d043e229808f04a63c9c020810f04c236ec69084591b7a1f6c150854300260d74795835b01aa103408b8dc10a1e0cfc35984f70cb61b0454c41a18fb60a842a180d5002505b6047825307b9043e0478f2701fa37a421b82530082116413090d5021e05ac2428d2d0fb60a842a1801321123caa0b5c1b10f361e8c3ce87cd0906152c02084f121ce12e425d819308d6195c03c8c1f057a3dec2e085c7127d043e0478de90082098422c843704a63c9c69582431ba2120c27887db0542150c797801319c2137c7954109811e3c9c0878109008204fc0168f3081cb1a7476840cba1be01e2047c0e5011e032c5a8845315ed023e072864f0ca61954020804b04c2032c047809102d62b8c57884830a96174c53e8a7b08a2196c57a85f715f105ae04780e5009601041308453012103ee1b5905c8123069c328864f0ca619541668b39168a152c2418a7d1502024432e865b0d721cac5aa8791082a100450b408f8196039404780fb15c601041308af10ba6152c56a86530caa114457a848301ea1dc453d40cb805e010413080e50c32185c3058345068e359470a854703ca1fd400d80cb08fe369405640fb88a6023e017804104c2039430b860b068a2c8459c8b4501f62bac6b28e150a8e2d340f287f50036032c04740fb81ca2ce40208261168a152c58986530caa115c07d8b41087e03d4873850f032606ac2fb88e300f103ee5a28b210c2e182c32986550a8e2d34290848314ed03ae359899881cb010409f80e501d603ec6df8c551aca11446e340fb88a603ac0728dbe81d703940208261005e03ac07d816d02d6114422781df0876068417081ad1832382469b41ad832e0104130802f02d613d40918de70f5e1ec439e87750fc2001c78f81391c2a319c1878c4883433cb46338c7108f2137c78d416b98be374c697806b1c2a10fc27880b102d6048c672416d808203ac07d826101ca114c22c84571ba634bc6eb8dcd087e120c2788f2f19ca028c26f816f1d5d03ae01780e5008203ac0b681a118be11442278c710386319a0d0c0411fe206b20b6c0eb01ca05b45f88ca91aca1144659416d81d603940b68d5b185611446b28d6682db0104130816d09c211440ef82e10a26359443381a11a79144e60c8fcb032e4382270c04104c2317c6e98d2f19ca219c0d0c27709e213820b6c51308a2113c0b68d651b4a377a0b6c04104c2077c0138c1918e2319c27a84df2166120c0b6875f0f620684765451398be35946d28dd708aa3732270c483004e05b43d8900685c330146b28cf083bf31b46b28de0834715647e540eb81ca0b840758453195103ae07280eb08a6356a075c0230082098401780eb01ca114c22c845719ca375c6e682830906050c0d181de85c303941708d5b01063402170c0e505c2271c65442e181ca0b842298d2e89bf0a942898f070a1d0b86012804104c2114c6e98283008205b43af87b11d9639546f3416d86521dd43cc810109e210fc241842f0976159c2ad89bc81cb0104072813f805e39b2072c0e5027e38246b2816d05c211441ebc44f1b850b866dc84551b7905b6072813f1aca382407d80411c2a09844338dab02d605b403c8193040e10dc1708041040e10dc70a816b1b5635947048451089e34d467590c11b5d0b861708d2d05cf115469442e1a1ce1dea103ce150056017c0688e2882db0b1c16482e1188104fe07280fb02da081c626825d01ca081c07d816d05ce2fec6108c0f03ba0c3c85b8c3f027e0db47b98fe085cf039407d816d040e31340f8825d889e313a103c45301ca03ec0b6825d01ca03ec0b68d4f004a336c14182070495) (q (ReplayFast.packedGroup 6 0x3264173416d83ba0682006c1a9001a05b443382a7194e1154651416d8352003415c8c8710ce0a8c05882771c2a04e40b98c7906da434c3b087411fc1003615c81a900b200340b681f304372f4443382a7043507ce21b82b90352007c07f8e1510ce38a4702813904ee0a9c151846b0a3a02c41aa81f31ab10d5618d81f38622031439b875303ba07ca0b6c059088202565d6816d1c29003615c81a900b2003470a8867027209dc15382a3012a0d1e5e8821b88aa2f5204ac0b1003e03fc04a8d591b960c44275821b0a3a120c862421b803e1fd423580c5207e1e54397409581fe007c058831b0622115459d8095018a11ac71487f50b120454286821b09e220ba04ac03f0e5e02543ca864b1ebd0c6e22a8d54801b0ae40d4805919fa385443385b704ee00340b68bac801b05cc058803f003e03fc18d80ff003e00fc0a88347001a0c4400f803f160e2c0c0ee8095018a11ac3fa851d03e637b481f4347998a3f2c39f8775207d0c6e6ac8ce3001b077404b800c857321540d4c2b900b20d1c5b5831b18b6110c5f48c1101fe152c0d48115089a211c7bd83ae86370ae41a381a906aa09545f48ae718222bac01d853d085611c41e3813902a204ec0588bfd053a0c6c1ba8efd02690f1e01d842b08e2016408a8b6b17d2304407f848909e2120c3fd84c510ad0d5615c834718b206a46ce845518b90d1e15c81a9068e0f1c02c8bc506a91006226842487bb01645e243c7868e0ae40d4805900f60d165e28344875f1134752434783520ae402c83471b3a0d5622c8bd4868f01ec15c81a91b3a0d1622c8d2c857306a402c845305720d140448b5f16de152c2e9843b178a045422685030202210c4238849044e3dec2fd8701101a21142b9884a868b114c0d4834500b236740f0434581120ae622981a900b22d845ef803b087a0ae460a854b022a113408184271ef6211a15ccd9d04eb114460b41df853a1f2a0d4c0590352077c67c8bad00f6308a0efc05903be2e5c0418b6283bf01fc0448c088353077c0d4802100b20454044827500fe2f7c08180cb182a0a1460b85f50a6e0a0460682431576304c60d851109f20d1213ac059022a008403f8bdf0206032c60a8451182e17d429b8275054a2aec41185d7183509d60108bdf0206032c60a8c170bea303410d831104ea0644609815d0fe509d608180210196305460b85f5062220cc2eb8e73183509b62fc8537157507b601f8fba835306a460882ff0352077c0108c7f0206032c6958059022a0b340f68d2d048617d429b80b104360c444188833057234c424186b309de143c434826d10ad07b622c8c108353077c0108059022a041406581a900f62fa462d8c5902a613f413a8321054a17d429b85af157614443fe881f10c20f1c0f6882e86433174170c45518b109d65f48c5902a600840658c5b0162064413a83110bea086c3f941a983be008408280cb00b2045416681a900f62fa462d85370bea090c19080b1062220cc41882b918c21414287882e8573166c25e86c50d3217c441a87d30fa218b43c487b50a4a181c34441a9820a016408a807b18ba2fa413a82b909e206a47b142b9888200840658c5b057217e4630850503590ae601f82b90b961674630869d100205d45fe84f1032e3d8a15cc7ff02ea2ff404b82850042208c1e483bf10e207742cf87110e2a1d2c3af8fa084eb110401080cb18b62fa462e80b102a20a6c18882750b8e17e463083af0a0a0fe434187870f021e7c3f787331e8e1bb424980c484eb0c4414d821b0572206210dc3250c860c820efc1df0436016413a845316c109d613a8059022a020c5af8b6d02a613fc21c810105c20d1c5b7844d0ba6210c42485f70a210d1e29b85f5157614445ba83458bae2192170cb6d16be11bc08a819116ce1ff43fb87f90622144422684210fe617dc190421b83be0b8402c8b5f16c209d408a84390202086c15286a504862dbc226854b108e3dec2da421b80b22d7c5b081010872045413a8b670622086c22685370bea0c8422e883286433e8c192831d06b2165c30783310aa90b8622981de84eb016422981e188a22dc20efc05916d6077c0f0826180b22dac118c45717a1078602c8bd503c201645c08b9f022a040411882a504862f4c226854b108e3dec8444243854a14dc33e423180b22e040588299020213c42418123171e08c439790d9000e10c43cb879b0eba1ecc8698de706d6064c78042319bf21e543b990c31d95086e41583250a7e191421141e180b22e7c5c0814f03c107c63e6882883c310dc5c08b9f022a15d45e981010a6e17d42118feb08ee02c419283110fe613242d641df80b2070e22c8b6a835b120c81f86b30f3606ae3d984da8343025c1b687150ebe434a087c281021d05b609c8cfd02e602c45c7828102430c4404b836d21a61d7c3b087330e821e0c09090d882d7316c08280ca82833dec4c3400d801a4362087c36d21a503d62a585c9088608f42908f3b1ebd032e221803f047a3b6c3f540998fe206f444240958622077401387370e5e1d4c3b1871103e607bc80d82730132025428f8523046a08ec161821a81230d54120408f8c7e0c9202cc041011e094c04880590682182c30a861916a2032c3f2845102822d72065c0590122023c5a8885515ee020c58c40598122023c02c80cb01ea2154693808318a9) (ReplayFast.packedGroup 6 0x18666fd8fc71d0d185e51d8853096a29a230ac4a11091182e24185e114e1182632d898a87db0f841f681d68c0f16dc70e85f18b6e17c22e6c6071c3a16dc2e646078d9a1b543648a348be31b8455745b78dce1b442db45cd8d9a1b1c51845b78dba2ab22cfc33b0c4e12322cec16f099915763f08ee11bcd0ee601780a302de11e475783b91da115663fa8fc10b56134a2aac2af14c115360148eb48a4b0db47d2877f07550ee60c380a307723c92231c463091d148e443865f0a46224c1c288948a470e5c1c588a086330c642918a250daa2a62291c6d30dd628da18cc6e70dca1b345144037806e0c6410c451f86863d2227cc02d1e22018a270c1770e4d10ce31b866686271d143b29096858700ec12a8240807b08c409f803d08a60b0c045831315e6384457f431386262b3c7778afa862708c4182830b1492384429142c39562384455a4261860a1384219403d88a604fc28f826104620f44161831309b6385c70a803d0a4a05940ee80270a9a022c5608ac909f22ada2a6cb2516562c0427cc36d09f114965278b1a87a32b640458ab084c33bbc1e8826100762b5a1e8c2311dde2ac400f852307a200fc57043d187a22b742428ad10ea205b2291c44f15d9147e09f8231159a2bcc045801f0586385c70a8867165e00f45ab817d02ca0a7c59a8b0b1646025c0ee87150e7e3dc2289c1dd06da009c27cc0971e3a3ec21e8c2a507a1138615082550a72004a26dc17d1ec912ee1888910890b05a47ef446d84ca0172206c307060a0a8c206446182ca1c9a130ceef04c22b5a219c339065a094c21982a104d510ce18483050a86085a218c6130c4e14f423f87f4881b102c1e5404d801201321e8c307060a1a940c083d0875f09f41418b1a875b09f4579436f8d861c1a02bc05700aa006a1a3c5370b590c3e01d82ab04a508c61878231011a0214569434587322422187c231011a0c3a195c39b0712270a189c035055a094a187c231061e0104161430f81162ae2118c23100b20c3c228831301123bbc58a4321865207ba189c23100b20c3c2288eef15990c3e1878ab901062ac2187c08900fe2b4a17fc71904e50b0e01a8e6c8583077401390c6831b0a8c0c64275807211e482a42618542094e18483050a860862120c309060a3c8a11dc253217108d63178fb284632c340448abd027f010409f4073855e01ca10dc37b1ee107ce06d835b01c1078614e86a51eb5026e04d800d00b2020c0448b688137003402c809a83531a7405841958a7a3a9204fc08316d1026e5e6807b189901ae3aa8240801b026c00680311e723824035809f081a34b204fc09b001a3824035809d88a20b9a04dc05900d6026c5b08453173d026e04d809d00fe01ac006809f0162116469680e705fd027e0358d2b03da1e5c3a6801d001a016404f8d2d1f8614742a18cf9047a0a644de409f9a5603d41a28cf8813b026c035800d00b2304413a8c1503da1e7438d8c110ba62f147e18c090a3a08f42bf409b813601fc035809b001a116469685370fc60bfa04dc06b1822003413a85370fc60caa035c00d00b201ac04d8e0900623ce41a38451078d026e035800d0136027c0418059013a049204fc083013e0164092c44f16d9027e02c87e30a6e020c0f0409b80d6003404d8261013b016475f409b80b201ac5b5823100b201ac00687e30a6e070c5ea406b813e00340188f3900d6215404484410162219c13b8e1502723cb4704803f03e600840d48b471696338c6e581dd020a0db4869875f0ec21c943ba87150e821e0c0298433013a026c0928235047615340d7819507560eb43bb83130cfe18220d4c021007e115466f8b3b167e0db40ee810521a61d7c3b087250eea1c543a0878300a610cc04e809b024a08d411d854d035e06541d5836f0eee0c4c304409f8112027a0b5d0a30f39027e03d81a900b2003410d8c230042027c0b582b98a6e17d484a40e7830e1a9423c84d2813f016400681a90436308c0ee802115d22b9401c803f015e02c485a82b90fc6109c7e1842b18b210dc2fa846b02ae041427e85ad0cf613043d587a70f521d8c3ca87110e4a3b2c8698f4700a60b04161836d01ce118411d809e8573008428e853718b607b46f6904e84370a842a18e411f8506a603d800d0352317418782e0835301ec0d48c5d18461104058828905c20034058803f08f23c6c5fe836d21a61d7c3ba87e0835300340d4807b064106a602c81a19cd21f8c29e844c801b01640d4821b034200347778ba4801b068410d81a9001a3bbc641400d8352003415c821b03420ebc4338021007e09dc15382a31a3605b465f8e1502e610362278d34875f3bbc67f4355889a381210dc2b9001a06a402c81a10112086c1aa80591c2a00d4433813904ee0a9c15183af172632641e3c44f17b50ebe0908bc88437016410d43559dde2e1210dceef17650686228800c812b0db43f6400d8352016415c81a1001a02545c08ca5190e03d47778ca6812b06a402c8095043602540d0800d057206a400f80ff10ce0a9c0f980cb1ba20c6e22a8dc883e70c6c6ac409583420ae40d48059012a06a467e80b10342003415c803f003e03fc70a886702e609dc0f980cb02da33820f9c1511aae33140f6836d0f2e1cf43f641a1857206a402c8c7f173e33e401f801f006a219c13b82a7054634b4058816d1976))) (q (ReplayFast.packedGroup 6 0xe1c1a2434f860e0c1443a838310ed05fe34486210c260d3c05888410d5a05fc0d9434f82fa06ce22c8ae68307051c35c83f501620fec1f988350bfe155c41986c5060e0c140c183cd0d3a1bf437b8b3d09fa243c4a3887d02a618aa0c1c183031206ca0c1c6b90c260cb4313833b167a06cc0c18afd022e11fc080846f101d08d6361870a83672b9c04086b8828f20d42ff85570d1220cc309832d0c4e0cec18383050f1602c40a3867b03661644381870112420f3449384a30962248c218880a8367155c0a380b10d8a0c1c18281b31216245c49586470fbe1ed422a823483671b14182840f0de61c1435c834f11d6243c1df81b310e90d3e183834f11f2251c1df81b311010d3e317834f0c8e18ac3ef87b507b623b448f8919077e19b443b84bf0d150f6e11a815307b60efc27588f487b713ac43e414781621b1418383051012051c20786f30dfe1ae44af891d122a23ec4ae867107b60efc1a78647110618ac3ee813b0ef1051e40480b10d8a0c1c18288ef1216245c496892b0d3a0f24377834f0c8e2cf443c892f0c561f740a3867107b61de23c5c833100e1e2c404c7030dee24b23c5c833106a201c1c086210c260c1c18288091c6224b437e86ad09921e2a404c381066e0cb418383050de61bfc382841712be247448a8949071a220c0df84d711a5201e1c08337065a210c3818705082e0c1c18288091212243c489839510ea12cc0e3880690130e3c1d38919123621dc0e384b31011210e183830512160e3c48b4835969e20cc2f988351685210618383051cb20c1c18283890736242241ac5f30c36184c19c8337065a0afc16588e91202169c47f855b0cd2240a419c62106720cdc19686bf0c02166c01e8b4f164e2d4c16582bf106a23a458f82ab083220cc05848358b8e0ce419b82bf0e520b2c47489071bf216a43b489050d960b7a419c3f711f920c601e8b268863397472943a18462384470b8e1510ce10c41d043d187a22b64593807f15790f46418808507a120c6573807d158915f60be8e148af7011403045778aee2204457857b118d15de2be887b0aee21fa2bec57d0af222b2415c33d04c9208630185390c01207e36488ce901b064c3f04803810a022c5ba477184fe1dc23a8c3e307c21f823a2c0670e8a1f5c3a890649003342c6c08083186d1fde03f8c348fe7016461a47f18fe230d4609808d18b11fc61ec8d09010a34a23f7c3e104511fae13e87708fcf020469543d98102020c6bf437187b20dc23f2c04b02311f8602080788faf1f5c3a887451a0d1f5e6058b61011630420f1c1e30c511f4e058815d029a31e23e8c5690db21b1c46547cb801a2e723e3cc19001a303a3c1c64f0ca21c1a2b4c8c9119a1b3446845618ad229342b085650afa254a3b7c1c10edd15a65268561154615a44ab411b839a046a324c6491bc62a843c18a9e8f6f0f7c1bc422580920b1c03c40d3809201e2064c0d30191088611282208f57007c237904c8f031e0468187ab176a1edc70b8e151c2235b409c81651916331c00f8097020611bc05e872f0f2a197c6b447b7985e114c05847ab81621eac2298c2e8f571e0468187d50f5635b23c0c781127a30ba3c0c0b10a061eac6b68e1502e6331c3db8d690f02138c81047b7816202245da47b18ba2196c55547ab889e02c23c0c0291b4a01b47048cc702722ccc64545258cc637ec31985ac8443088400d43ab8a2e006a190c1dd06da14941d582d106421e02295c5f30a551ea67e28eef0cb914d61b190808a5716c42d985350a56422a3ccc36d206607747b9455d89e2065c21f90210aba1ebc003903a8f23183471347898a2e07923c3c9e70706289a3c2c3630cd106d642081af036a200a3c1c56312a119263248783129e156c4a947838ae6159c54e45598ae61562324c5790abe15ac4a6455983d6169227fc1830f05048e2ea8648815f048c61e80af192e361c228844f1b32363c0dcc479030a1562091c4531b0d02be6c380af08a630f2057c1231b1e385c0574123889e361a057c0af187a34440418d86815f38544338f911a2202bc6c387851b2a366c30185d30246363c27f8511020211142378865148a298c08a805b1c0210844a28a910ae606e2091ce1503122f2c01a8c9919aa361c3c28d951a22140c22281231af91e166c38d1101122f0c77584511b311e0e1578ecc8753385443383a182fa0aca1ccc39907420ea41d189d087430e644c183a712cd0e661ce83a1073225c23bdc3591f5d161e2c382268cef0fbc33b47778daa2a6a1c9c3a5072626fa37ac6f50d8118ae3158e3d0c8d1dce36886d512ad1dc67198d46870b0e141cf8397138916de2e68e1d0b6e28ca3b2c237047e16922e6c6b10b99098601d8260846b0e3c11a47618bc641e23aac5e720ad1d460428eb08e8b021482847418bce405239dc5e720311cb600f873a8e5708c47fc472984f23e32206c17d0819090601d824084a700ec129471185423d6a35cc23116211a2601e8b488cff007c7bc467d80063c820f8c1ed0a9607c43ce465f888240fa065c02101951976058865d1792022403f8d1b0cbe311a32ec65d00b235bc0468d1b0cbf385c2278dae8cbb311c04280591add1966017853d04b610a40098f2b1ce119562738f828ca7112c73c464b8c46151a324c54b057e3e02316c3fd17951876311860f08fd) (q (ReplayFast.packedGroup 6 0x8047b74485838e39fa224c35f05da105a218c3030b5d10363a3877c87ff134408e43fb8a32006a1edc03f1de50f462f9868d0b590ebe29386050a510e867e6872886a71dc43f587bd1851037e1a980de86ff0d0c132429d855616ba0f1c47920bd050e1559088806f1a4c35087db0a8611d40f1803682832a4454986dd144503ae075814302820a7218bc5090c710a762298b8e8283114c0a1805902b202c45848b050282053c14f8139053a339c284816b1e2e0c5a1b9c6371f150c5e207869d0a1217fc267429d88a6050c14e8ce11dd60dfa179c2db14310a762ab86c508a6050c02c802f03be196c66585eb053a1b146728603206e3b0a14ec5570d8a114c0a18139029e0a7c02c802f03be196c66585eb19b6120c17981cf01ee0a72179d0d5053b180c54141e186e60f320efcdfb1f8e10aa0b5c02f08963d84212852d08e21a8c268414182b6050c66f80eb1722021402c8ccc81df152c0b581ec81d70e8403f814f02860a7c0ac813900fa00cc58480b11996102c0a08ce119ca0bcc66281e1053a09540ef8ce31cde339c16482c705160c5c732834919b6073c0778973090603aa179c0b1075e336c2058103004600fc220865f0f2e1e7c3ae825900a608cc12182f320c6338a1d7c0b1054a0dfe22c8ce28283050c03f814119b50c5e205829d062e0dfa0a0c4490aae01f403f814319960564058810300961134672854b0196331414e806902823a921d6c6a50d3a17f21bfc3cb1fea1a541bf43a182b601fc0a18cde870f1a6c2f985ae86a70d4c4c186c713010d4e36886cb1351037e4d689850dba26aa06dc0df01b50c9e2a58f7b154500de1558036863709e419342d382e22ec20dec4510635024610f82d30121033e06781bc86a341140cd801500f10d3e2a585a4868b025c3d5433b85221e02161c7d70e8a30cc0448b64855304743fa429f853e0b0c65b827d04fe09e45fa82a9197d0a7e14f8cba867326247538934866f152c193c2bf1ef90a7e14f8cbd058632dc2f68cb908763304184c54b02130afc08443078f9e37da17ec48309da137214fc2fd197e0a7c1618cb7011632ea17ec45119750bc6074811685df112c0ca42c39982003465c42a99c1a32d20c6c867031a385214fceeb170d09ae1f786bc84c30d8c33241078c6e35c207cc3530eda1dac38f878d064e041a079c0f901e5094e72185b2848309ec7a2423b8f7e150c3ed84c91f9108c643390291c29083e0c486a509a106b60d680450086411a0d6c05f00c2093c1ff406d89de01b20bfc5d103e100ce0c18059006501b622081ac8067060c019817f168601b4182830b0e5608c45828457167a292410784590d1108c624284571679083e57e82c3163e2b14196833b060e0c1412180b102320c441b68103104d06ce2418a828067060c019814782fe2b12019c06d006601fc59b40338b3e18942ab83390aa21124309832d0cd200cc241844d147e29042af8a4280db05fc57380350c42184c1838305028e3bbc2068e1710aa3844036868901622cf43568b1f15fa05943438311160a0db44e24147966e00345a741138b9a181c51c4033822606cc11d8b2f04622cb40a3827704c22c6c145828915b21e04019820f0b16421211dc1130366166c41841b3828e09e411d859b007a06cc58f423b828e09fc34441b3828e06cc2cd8e0d007a09f457341b38476051c0d98297048106ce11d81b3028e09dc184830504d6162c129821884d7051c13b8309060a0844129c03304fe2bca0d9c113028e09dc19c832d04d606ca11dc231028e09dc016908504b6094c5ac829704762bba129c2310b3600f45a14231853e044c118814704ee094c1d7429f8462044c0a3829f05162cba14fc23100ce051c14b83ac8463155c130829f0d12044c0a3827706720cb413f828915b22c6c3c081b304d63e3c1188b26853f09842cd803d068a2b9a130c113028e09842cd803d04f22c9a0d9c309060a00ec1084113828e18843098339066e0cb419d81b3053e166c2fa85f7007a186c5a786bf0cca2d4c5a18b1f05060a0457380b11aca103427f8ac504d21ae457e8113047a03fc4088817102a16f4368880505d6202a14fc1471c9a06cc344814704c20a2c56b4261828e0a14344423b9c9a051a0d9c1b30d121144344814710aa0a2c57341b3828e09dc11d8260828f0a7c0a381b3007a016456282a90b8e1a242fa85f7168607c45a9429f836600f459b41b38366051c154805908a22b1459b8b1f007e0034010845915ce10347e78e1101622c140b68afc8367051c161814700b20aa40d98ac516862cdc07a8b1f08b2215457341b38b3617ec362814703660b9417782f10c360164154829f15960d3c1d083870a96189c19d848d0462069c17e8a0b126628fc4d9864d090e0d421d0c44708762b0a1c3c38715c10a7e3128613053e00d42a38ebc836711440d9438780fe2b0a1a7c14700b211320d9c86703650d167068b1e855305fc5a7424180fa2b32107c03305523fea0a3c14706720cb410781470482162c09f8e0507a1090619c832d0b26083e132820f04d5051e09f8147007a166c2ff83d1007a166c1d041478306051c120813f1589090611f82371686090458f4147828e060e0bf8b26828f051c0bfc4510079051e41988350d12051c0c1817f068a02c4498845516790d161838305069e) (ReplayFast.packedGroup 6 0xb3e1c282cf072627441c589f88227173408985b70be21b6451b438587e60e14167482b991e051466545018a0202ba026c7530e660132413c0851779205e32d8525102b142c5484811810a2eda407c083024d20365b4808b1861202e0448126901302340418c30900f316c32d8c6080e700a4039455f8bda157a0a6c36d02991dfe61b808b16dd053613d814d1eea41a43bf4321828a0c823e5c809100e1f2c55f480995d62ca403e8ac6900f022c0428ab28f9701fc56d42df87ee0b7a304c2830c111ef624787bc8d5f0c94322853f183d009e64887cb004e1afa0fac027062207d435780c2900b3ef426947f38d161e5a2a8c55118b11d1601a8eb485871d143eb82c3010e02345b547eb8fd6022c0428b5e8fd72dec03f8be28fbf1b44465432184f20c823eec08d024d1f2e666816d0d7d1f1e0128023190d1efe0a68bfc8f7b120c44c47b5864a191434f84d280e305cc03847ad81d6052463c447b805e04340bd80a508f21f8c244847a8f5703cc247479382fa02c2022c34306620114056822880171cc43a6800a8c931924058478d8f1a1e4c5e9464982c640f468345198906285210bc2170a3219223c9c78d177208e45d6478d8eca360411e8d408bbf177c6c8478b81c62f1214ec543053907fe0ff80e0806f150c01b46c38d8616c206cc10d01b11b0e36185b4853b1a9414e477d9f7a1f6a0b3c16706ea04ca3bcc4710fb51dbe0088f548edb3ef4538476b8ba617b461d474780b22dca23dc52f08f51cae228844f18c91c7e3d684c3002210aa381c2a51e991bfe23c8a3c8df714dc2fa8ee48def0ac42d846f5833e1f8230ac61514a11bce0c487268637152c18d46ef8a960422361c69b0c051afe6c58e0d1a8518e66ef86390211177e2ef85d31b2d002e013815d051a0c44005828d06223a8a321c6430fe91ae6197831c8d1b009c6d1457f83da396c2bf46718ea23aa2302c10d2092347a060ceeb056e1812002c005018119b62f9850e87f34304667416382c602bc1fc878088931d442244659804e05b2326c00d1bbd0c8e188846f064518b6188800286470404001416387ea18b2093c16306462e7402c812702c6303c0428d048a83108477241638a820c8c0b14037855600dc2da454188a61502323c44b1b6515062288127182e049c605832316c23bac60a85ed087630642a585410a86042460682ab089e422460945418646049c5b08eeb182a30642a58c0b0bda0c6c60442d5942e1f3416a85c083173a2402e40a981521502096c12d0315042613d8108896f02143c0440d8ab612da1b8c2bf000a36a2093c32302c6114401a8e150d72049c6928d0d06e234f42068c9904620624346829e824f385409c886704ee00d475a864d0c8e1e043388e09193231ec14f809706da434c75681268c9b00d475a8e0d0d723bac70a813910ce09dc3368e0919320a7c32685db0cb21d7c3ae83290f8a3ffc35f854b1a2633dc63e81dd0472009c81746bf8b4a34641908c808c9b193468e8321190919b635c86bf0cda113c691466d8bb63834775886704ee19b42278cfa8d7f113c69b46bd857a203235cce150272219c13b803506462e645d38b9d174a176c7068eb5172e2e6c39483370ebe2e8c3998537085611ac2278ba11c1232645bc829f012e1e4a190c02706220c82346c65d0ca615e469c875d0a961f147ff468b8e621d347514671889e3422336c337089e34ca32cc7290af233d2328c5f31dc90c8e228832286b33cd475e432380fe012c32c8651064619b41ac8eef1a7919b6010808b007e343401a8eb50f02113c6848e09193231ec0b6829e8ca301fc02586510cb31f1c3eb46518116191c1ac864d9a02383469e46479a1a383467945e785462982160c2810581103622784511a690dc62f385db1a790c8e191808b1a090d6600683238646219c15384511a490c8e03f87c682c701643e58ba6825f058c097422f8c8a0d6419140c59d92398a05fc4c509860f4a001c0c5000602fa0b0c11f02c210341b8422b845608bc00d456d8ada37f42b043b7876e3caa19dc40f0e1d0a6e14d833a8c7337746e1854b1bbd18de1998e8a86830cd41a0841887a314e41e841719d5602c2039c17100e518be1af8449040a20aa1efc36d19950ed633a83df076a0de2315cd4d050230aa313c6251b021d546e846258e821cec6c846219b0235cc2a58d848c3f34240448bba8c3707346f744cf8c9e1944384442d885a36ea0e4c1c9099d15e613d902a862f060418b40918af202421a6c2a51f3d0c561a683148247110c091411b86c2046a1c9c39f072517c636a85f08c270d843b7460787ca1bd2294c6330a510136000804c82db0a040b6412182760482302c44b0cb117c62e385f082a7054c786457f8ba615fa04dc1a7013507d614681f487630f7c1ab83b1083117f61988e0a8b7b1914192400b801607ba190c36d03ba0c8416d82d503de3e943a5420b80fa2f620fdc1fb0416006a246c0430919167e62c8c13011a1fca1cccf370971026606f8bcb0732222444880988b27119423f45918c22187a2afc5e9015d154603e8d7e8a531bec13045278a4e14a44cf86cd133914a636986e51355149e4d189a70d9e266a288c3c909923b7a068c0d11bc913ae2c18f7a899f131428844bf8b4a0a846e844878c6e18d4211405786ca03a402b81188403))))) (q (q (q (ReplayFast.packedGroup 6 0x385c2278026861f0abc423406b89e61b14035830f05ea143c1c98a950d660e321c9c06b0bae0e32187c06b09e61b1418783930d66143c03b439380d60e367778594861f01ac2eb85e9061e359422f434b8d921b3454b40a984c214fc2d6406b81520b3427986c500d61acc2eb834b1dd614dc17a8a95068e1ba471f869f098e130c465871f0fb6108c71783250e2e281c1c689f2869701ac2eb86b31dde02a427986c500ee0d2c7218fab15560e4c36984c314d60e5c0e684ad10e50e5e26388cb09861b147d58aab072e16ac36a4397934e0e5c034865b18890e4e03586b30bae1b14279850b00ed0d2e362834b04d340dc1298665054209a21a5caad0dd2047c55581130822072c0e6885910e6087c4f985ad058b150c740421f874e02cc256865b14d611e464d411f8d8a149203bc6c5152a40dc72186d080d73bbc05482cd0d8a117408f8eeb0a6e0bd4071806b068e1ba471f869f098e130c192871f0856108c717800f0e2e0e2c03b821f0fbe07141718078843f0f145f88145180901de7d6885310ba01da026c021009901ae77780e30c5614dc2ab84f313362a5454486b50b5a01ac202839280d70b3417182ed077a26e44a289e3043e0b141a581eb00d510163628fad1bea122c0eb836700ef01dc17c411f88ba02a427986c5023e101472185ab0ab21ba426186d5983e113421145598b560a843628a890a4a2a4418c82ed077a25142ac89e2880b13cc054845d023e0a842cd803d0d8a1b2c2928269082210140e282e305da016403c82250aa61134023856116b60d22134c6c502261b0439c833d065e0be402c82688d971b141da90371c0e1b9a1dac6c50d95047e77786c50daa1d3c37086e90d3e131c331862b111e083c0e283bd076a235c09989750716047a374c6c50a15047e08f8cd88dc33bbc3a7862b13351b5e32d8c6c8dab1b142d785430a7e210431589a30dae1a4a365c6cb0da319940a0464198920e7432d8a2e8c5718ac6a68c48861f31b403f805917b90bd6721834684470c3c3bb8a26815313cc36282a50152088c32086b30a1e0bd2320c223054a219c2cac595010601fc02c8ba68b2b1d1c60c42f79c720bea111c40b1fce1b141528253044614dc7f785af1bea218a111c40b054a0bec7f386c504a61ffc374420f8d8a1b4434940a98d8a175c2f482230152090c10782f681530a9443380a888bf34ec0448bdc85ef34ec0418c6c8153175c05480830e8d088e2eb81a71fce3bbc054c5e90152306469d8eeb10ed02a636282a504a602a437086d50a16102c15284f315360e4c36282fb08be38e42ca886a81531b14279850b0d8a0a94129840b0726193c152859b007a016405482fb05ee117c111836704d2165450443858d8a22f41c288b3020e1ff2218d0331d5a043a203c6c5054a094c3528feb05ea132c54d86410db20c3c54c84070ccd0bd6362877b152a0fcc7218739028210c417a487b84a6267a43cc50f02c5083e287820e82c7106c0b18a228e8f02243a3487780fe2e9a42bc041109b410c0b64703857e170a37ace430b591a4e12989a6848b1b0439c86f483f3022c5b9416d8ea21062054c70305920a9420582fb048a011c2d885b303f21a4c054404d86220a040b6836d028a1fb43a1804d0e7d211e03f8c3a8fff38e443145c38b861ca23bdca95206e288a3b9c31113e5170e3e785c2872f269c17d8a33072e1dec4f9473b92521dcc4ad455f8abe1cec43b8d808dd30a942d946d78d8e269229cca9511c2136453843918ffe231c25688b487170e2c447896f071a25d21c5c38b07460e444e1438b91460e2c44d402d805a14e412d8df51df2211a29cce39109900b601685390b560c0c7248e3b10ad1b464d186cf8da225fa18cc31907261b3c37486d715551b3e1c9831914661b3c51748778bb2374a43ac51f1c2521ae5228a090daa291a369c2a10e9d0e161c286e50da6233a274c4e91b99218e735850b07251f7e46387df1155218626581cb09a521663e888c690af236c821483394a229543638a528e7717442f58d848abf17bc2af85d71b25199636086bb065e1834332472b9f8e1f6a2efc73b0bbd1bae2ea90268183194c060456d8aae15b2315c3810c5518be176862e861309fc184433784f20cda009cdfb002518c636f86ea861f1b844194037861e00da1edc44107b514c6229872a862b18c418a451b8a62146a04cc3d301311dc62cd87708613173c18443378baa0cda090c28102410f6e00f83da8fa3195c3e84799850a1e62429c1cf1fb60752408c07f102121360168e3b1c923d5c1b4805c908f3d5c8214845824e34821e2c07f078920364068c4c908710dc774484184c22102009ce3b1c06004a373ca910dce2a4a420c30305f520d61ae87088417200c10546cb952a2a4c3658a2284af00b420b8e7f04ad148e29180b08dcf1b1c54a45cd8b9a02c2239c63708e505060a08835152e1b9c51348358dc21b7c36c8a248dd71bac3698a3890671b2436f8a2890631b2436f89e8904f22c444b88a48f7f208c4d184a113291e1e0588781010a31123bfc3890f0e28021c4c38907360e3c4fb438993820e244e5420b84163182195c32b13e20e0c50245f18efe01fc41345b78b6e02c22e6c5cd18b205745f445cd82be056465145b7a0f61efc62c43938632387c54886d114450e1645f86cd1181) (q (ReplayFast.packedGroup 6 0x94c10f81c084a736e410fc483056a265206ac02f0896087c29e825b1ed216643238fd31bd63d5c1b480d505e1088e6948db909e2435a10fc44b005e087c74b80411d26399c7c987e080c703b41178062843f087c69483d918b1087e0f5850d09ce083e15a899a83d70a4414b8c228383115c6264177867238120b1c2b513110506284831712aa0aec4cd89890282128c4c741418a120c5c15d89551312266c2588497104638b44ca411f90ce15f432982b28153194c11840918ea2095a044c6ad1c463b1203bc2b7134900f6374802d804e1b140168eeb05ea00f403b8e3f01121acc1a386a5012213bc54a88690bb22ee40818c8e81231b14245831906c2106419f8118811300b403b8e3f0d8a0bd429b8eeb004e2f5c65484ef02060d1c352869f016216c404482ad0fb6317c23584c9070902260588325011101de3628e6b00ee00b47758027007a1b1417a86b3152a17645dc806d1ae501de03b803d0d8a00b417a8eeb004e36145eb8ed7012202c472383f7091236fc2418a7514e228543668fad14e5024636282ab0782356c18c82371bea0d9c7f44077868e00b201ec4ef007a009c01683470d3e090c0588e3f0d8a0bd429b8eeb0aae166c03b82a1064a02243598a95151627a40548a9906320bb4171894b137607ac0488757075d02a67d68df514520cbc1c187b9140502263628bd71952356c0818311105e27a44f1848b0d9a279203bced7005900f63628e6b004e00b401e86b30d8a0bd429b80771516022415282a1054e02c405482ed077a252c4f481eb1846115c6aa40a98d8a0c6451486331f461aa44f486750706280a044ced9005900f601e8ed880ef1c442d782a5016200f43598a9515162a6c11186d90d0a0bb454c8d5512963e8c0f589e8807b0a9c0b1402d8d8a00b42af803d00d71acc2778076807b00f4016802709de374c6c286c50abe022435280b107ee288c29486b6807b1b14016855f007a1acc7358076807b1b14016855f004e374c2748816805b009c777817700d61acc01684ef0d4a02c434f86c51c86166c03b85d118b600f415085ab097e1f8c6528325086900f63a7908f10f500b603586b31dde05dc01386c5005a09a4362803d0dbe18c437280a9155d00b63628407005a022405882a10ba21694265847708f23f1c652832502820c4481b89e880d73bbc0bb80270d8a070472184ef0d4a02c434f8dd30d8a01ac15085ab1ab61f8c65483250622277c4f1856b0ade279471c890e80d73bbc62f811f07e601aa0e0c0271ba63bbc0bb86c509963f9c23b847901623f1c65485ad09de196c2a1808902822a5c6ad8325206e0c4441841778d8a39ac0bb86b3004e01dc2e88dc908ae316a0bbc02702c7317c0b0c4571b99047e36282f7063101ae35280b10e9e356c14c85270a5225ea016c5af0a7e1b14129802d076a0984373402d8b5e14fc3628253005a088c130834a807b1b1455686e30db628cc0548aaa805b1b1412985af04462a6c29f86d904c22a62013c6c500d6009c08f8e43005a3bac01e816103f21acc37486a51c7e1a7c26384c30fd6232c3ed8a6b01720c944f9403d805a14dc77586c5023e390c013806b09e62a5435981f9006a219c70a87f51d6a1444264811d02ee058c093402d8d8a00b4287802d0d8a047c721802700d600f4359820f005e070437484c70986232c60f85ab0d26010410f8a33039a395c0b6421f85b20e743c0420f80d6009c08f802d007a1acc36281611c8617c4226857514a900f636281611c86166c01e81f9005e070437484c70986077c3ed8c1f0b56083c0e68341077a11ec10f83910dae01a4042882312de02cc64a421f918e27bc4d183a300d23122107c20f0fbe01a43208c6c83831a94285402d8d8a047c721806b005a00d44338e151d6a16ac21584c91dbe3f1c18c841b1c220aa2016c4f3004e01dc35986c5023e390c035859b007a07e41c9821f005a3eac548831906820704348838d099a11c479a86f6871b071c2648865095a298a0e0cfab1522390c72384890a7229c40e084a110c900b63628e43005a01044268318843f1b14350866315220c641e183c1117a266c03486d682c305842d5886682c300d421584c30a15047e1a3802700d613cc362838d0d6601dc08f850f1c2e1ba208fc0770d8a143c03b84110d8a069c22e84bd023e101481b81c5039607345558aad10e6232c473821f13e60ec450383950cde12dc0b0445d8dd201da208c7450d8a143c36286e9053a047c2029037061e2aac13384110be110161cb84048823256c2b385ad1ef62a9a202c5f10d8a044c36086f5067a37f41e283270a9628b436e8aa4878b2044406438d804e01ac27986c5071a0f1420d850f07690f16279806b004e0e3436283c51c2e142c36543c58d8a07e401786cb0a4a0e5c0e6816d0082395a1d3c2b10b5d0e5e362824502250e361c687450727049c041808d18750e3636284db01121ba414e81810a4a07e4187811307d629941e681cf01da134a187c02f080607140e687e1031701040c541f9861e02140fc430fa04630ea044c6c5152601dc1da86c701522a42013c06b0d8a17bc2af85d71dd614dc5e08027061e022403f8d0f1876384470b8fbf0fe90e160ac8384861f3bac5e0807f0e8a30ea013ceeb178214dc2d7830f0f0235ec01f807f1876202c2cd8fcf1c22) (ReplayFast.packedGroup 6 0x266c24c849b13463e6441141a994f226542d08297052a2a140d48c608383031c07c81c1038637020e0c095018e01540e080f883870c5c15b41c1886e0adc0e083170612376a0e0c3171ba903e6125809500aa10dc07c8c5b0612317a07cc21d06120582069c4210a8a034c21081fb0a8a070424180f914be25046ff8a8305b6129483641c188b2313207cc4830386216c52f8dfb094e0702069c0d304fe0bdc4ca40d381f20434125845901a503e6106804b034e0b846fd866908260bd41c080f905ef120c12540f990b6297c4ed8a19062a02dc07c42f581620bb4241885b14be276c50c84a7073629c437c8a848497092c62642e183860bb20fdc05b0b1e08143df829703863132021c02f1f7a123c021842b01cb3ef4240827f01ca07ea111c055012a07ac1158223056a087e4ca821f090636ea159c5090d3a0cea111c05b03d60acc3ac8222856707ac15a8261931e208c24a8994845700bc24790d506660d0c021846c843f23dc4ca823904c1085e6dd81c38906216c54184ad14bd0316308864a80ab398c04a80c700aa0314017854500ca43540868dff042e070c23f84650456087c62d41c38a8a37fc01781c30ac237546dd85090906290454184af14e108ae23f821d08ca087e2b0822b0ad9085e017842481a7085c2418a5e818b00bc13190d51cc6015e71082050b0a09fc4c489a1134626542b2842c80ab398c0f58095018a188c30785150912015402b8dff0ac2087c6dd405780ca015606285170c46025401780c7056639a4131810b00aa37c402b8f51015a066c06942b3818a00bc0638263021a18742124263805e357a062c095005e0312111c2b50f7d085e62c846f17d1034622c82e0818f025406380d1089a38a42358fbd036e085c2f08d2b17a60bdc6dd42179482083c10b8e69022a098c42442178a1a13c452241b78aea2f4c2208dba81a302543aa80c7012a0acc179843704460bcc21084371f7a01044338e15006a034423b8c99098a062405883f505ea06dc02e82691f32397c173821704c228620dbc05b069606dc338883c81a3010428684f1069601744a282db144603441df86368697016c432901706be0efc3a8841685e7010443380351c0a081c742805f1cce08141a18df08567219c70a80350fea38a421b8223086e01041598c991c12062405883f505e6017486a82f505ce24a450c82d1047209844d781fd1d420bc217ac5c51b750bce2c7805b0c5e284451784ad10790ace020850d09e20acc02e894505b6288c1df82e78ea21212159c05b10ca405c1df862e84d314841ea40db893a21ba063c2c3012a036c0638fbd08f209a462d8c11189a2fa42f0843f09060404520885b08423e6402d8a79150615cc4a04269810234ac422843f0447211469583091a5d039624486110c46088c2a340c781b600bc04a813f0082116462d8c6115d631342f0848301ca09a413f8ec7005e10ac0fd8223132a3bfc0fe82050a66006c02e868f018e134a134cc5b005e109421b842b0a3a09a2072cc1109e231342418c5b0bc22fa40d18bfd05660a5407280b085673044626848317d2040462d8425086e10ac28e82b31d8e07ec111899510b607f410282f112820d8417942b3989a09a6611823918be094e79f81b084474354247833301e619a40fe89a3095a208a0fdc98f14be07f480740db812a036c2868fbd03f6139c1118c5b0c163132111cfbd03f6139c28687e70bc229c4040820f890621120fdcdc90bc2094a06dc50d005e025413480db09ce07ec1078c5b189a17842418a6314e24354244848f10ca184419984ad0cd22a42107c041052e020469588450bc2120c4cd8a7121aa119c0fb8e9e83f7036c273850d03d6083c0fd8c5a841f07ac06d84e70a1a020469581fb8bc2083a06dc0410a1a372462c8d290bc2088c14b84f113364354247846701b63dac0fd82ba84d3143413484e708ae316c5f485e108de298a134c50d1b9234a465185e1044613c408090d510c9070e6fe85850af503561e58522812b070c06a826905ce385c17682e705663db4058865f0f2e1cf422a8e151c223f3c09c8ca3012a337a159c45505650b9e29e8e79086e00d417a82e71f0e02c414a80871c2a32644228139053e0d0632f836d06730c4c3cf42f78cbe120c3cd87a305ed0b9e17a808705cd0bde08284f109710bd652e8fbd179a2e7c24182a91f0e06840588115170205448608101171e05cc3fd426983860ea413442ed88aa36e2159ce1717a109a60e18269010e211467c865f046e1e7c12c83db18fe3824173426981aa070c1548e0904d10aa622a8bd0853305447ac4269973e13c45e68483006a2e040d1903884173ef42108a6c83b309dc14a87931f81070e06a8269053200ec29e820b038601f4626848308aa15443f1842b03b23ef40588c5f052a173c3ec429984d2035410581c300fa308c62682370cbe1e7c12c83db17d211542a8847902f61424266429188ee3ef4192896883b314240c0840f0d3a41c40ec870f06d20462134c0d50585098e08281011701035606a86530752095c06a42618906353a12bc44b1c0a194c01780411d0a081c02f824f04c61e2417842538a1a088a06ac45901aa173c62f40d58896416406a41c18a1229c20a0ca4110b612d454140d583d60354017844b0082017c86a81c1043e05046e041c183d6))) (q (ReplayFast.packedGroup 6 0x11842cd83010f02113c35f8c91219e333219dc36d031d0c060cb8161002e1c9c0be87d50052138470684611dd60bd422782b305c20c046cf83159aa20c8466e43018602352c19b8dac8603176c020831504390b8664f8c89066e32b2159cdb11ac632c41908cec843b33a419085a482c3065c00b872702fa04e42708e0d08c202c40b08d411996323c1ef90cc82c3065c00b872702fa02c43ea84e11c1a11847758161043a09d664e8cdb0642353a10ec21d1b920cdc6aa421d83860804084c5d50a9610fc084420180aa33820e1cca5066e321a0b0cca9018f33941908d5a80ab025c4b24017832e070c0b08eeb002e01540578c371496142434c876b09da080202ac4bd1dd601542ed821d18a2315c063869909da111412ec4cb0a82291210ec5db1dd613b4241821d0a96089e0d8879d0f361f343d985c10d7a137210ecc6f0a121a641004055897a31d4636805518aa13b424186990bda08063b684ca802f070c0b081c7043a05840cb81c3040209742ed8eeb005e0bd424183010a960c5453d80170f5508760cb8089021a05840e18eeb0602080412e85ed0a96120c53d82271d3d08062278c66838705840cb8c5f18663bac62d831f1899058622981608307113c6c44161832e05840e180af03060aca0e1c19702c20874170813f04ea32746e085090d32080426581c3016211ac0758cdb1dca025c28e854303ea353a13ac275063f06c43ce87cd0dd50b860cb8eeb16863754159c2011e063b942a182b084eb08747758ddb1ba62d3c65485090d3208042658fd7016211ac0758ce51dca025c28e854303ea356a10ec7e3021a07a423c827502f614fc23d80dd066a193c5aa82b3063d05860b084571afd05860cb82e104963bac0b08041005e0bd410e85d5062b120c2a58a7b05ef4354247877d00ba0ccc1bf42f59ef6153c30e842a85c3065c08680891dd6058474f822708ae37246dc85d50a96120c53d40899f7a1f6c044404380860dba0cbc1970016360c17082f51a1a0bb401a84f5193238246688c931af2120c0d142f59c2e0bb66c1844f1b150b860cb800b1b060aa62298c3885230fe46bb41ff887243020cbc45103fe00d4148800b1a0e0aa464c8e091996323c0cb8ecf0e7a1ebc8358d728553002c1114291801607fc2288e17044711546bf4201881e1a742678509030205ac0de41ff801611440fd416f89da264a051c02f0fc60ee423c816f014607fa0fec5090f7605a40cd904503a20754209873483f7116461941d99c36323a0e5c45101a1071e2278c34838705a40cd8ff30fc23b047eb41c18ee20ad446b411f8ee20ad40c98f4b20c207043c789a709b2047a0e0c1931e9614244cd84d5023f119c4ca40f99336262425884970946208c4ca8e2d131d010e38783e50e0d002e005804301f2047c07987dd005e07040e1844b084a3ef40e3808518e614242b841c788a6314a0e1c0d31d0602146398c6b0a1213b424185ed14e10706177808518e6314c63587410a1213b42418c7114e2152c244848f1e862a3208fc00b0fba002c02180f9023e0ea40bbc6531f1219741eb84390e82113c31c411f8a62002a07cc0430016047c07980f8823f010c005808b078d0476257899a81f302140458b7081e7385c3ee40c798ae1424627409588723c3a048c439088a314202acc750a12319a021c4510017010c063800b1a5a024404a8055015236f401a8dd11c2a326409c855d19c5015612b850d1b7a120c69684f11ba2015407c8a70812b010c0059008812334b480486531ba236f421f80911f0e02c486090bc812336f4696848309e200d428680411dda3e2407980b107ea024450a400b818e010c08e8e151c2211843ea813902fa329c6718dcb0162025c6de80951ab2002c08f8dd0801700d411c800b0f2e1e8424184e708de10fc217840d03e902567088ca708c2338c04b8e1502fa02c43ea8dcb0ca6374404a8e9b1ee1047606383a90086031c70b8dbd17aa372c08e853d1cf21fd421b846b0906139c32f879b0f4612e40818e11194d04766de8bd51ba2048c6eb40c780863174829804318ba031c6ac828f1bb204746e58dbd02ee2f54017848303823a5c2258ca7084a0c5c05882bb06220a420e0c11d1b9636f42418c5d1ab20a3c6e880d3037a0aec07c8994837b14240c0840f05660dcc51e417780863a7208ec45718b903e62ea8dd6818f010c62e80c705de416a063cdbd1ba202543ce87cd0dd6375a04ac1b11bad010e04a80c7008604742f080f91c2e06f208ec0c7023a385c02182a9018e0474021809503b20bb40de823f088611340bb41a9815a088208ec0d10086031c04a811d01620a5422c8c5b18c22dac11f85091c362fa408182b711ee21d4411411d823a01f418b8bd8823b0c5c63040f98bc22f4c03e8c5a808702543aa804281a73ef424480c5183d0226247833308c5010e01780c7012a010c70a8e1108c21f540be88670162034c07982ed01f21fd408e808906fa120c54289ff0d0e3a6207cc545040a06f421f84831482250421082db1432072c0e38785092103ce7de848f0fea07f407940d380aa03e43fa811d1c46034a07cc63b01a7034c24182ec81a702c454286871b92355465182390622250410089da80ab3ef424480c50fe9010e063809500aa088c02180d301f2307c0e081a9090637046268509052e) (q (ReplayFast.packedGroup 6 0x3e1201ec6b30e05005e02b8017004e015c00b86c51dd601943ed872b00820914821803d053a05b41cb84c30631019602b80170d8a3bac2af802f007a077c032824500ee1a94089830f005901de09f86c5048a3bac01781df1e1602c47758b450b4a11ec35986af0ee63292032c0571dd6005c362855f005e077c6df8dd30cb6120c1158a8280bf0cdc611405780ae017c6c180650faa0aa2032c05705da017e03b802f002e1b1403282ef03be1f5402f85ef00ae02141228e5115561acc638406580ee1f5402f80571d0601dc3ea801700be17bc02b802f0d8a021424180650896077c72880d3150501de02f8057012a05dc03b4095875201de298805f802e392c02b802f002e1b1402f82ef1ba2077c32d824515561acc6eb405f80ae017c3ea8b4d0d1200bc00b86c500ee060404a844b1d2e05ac0d68f61084a130c1978403017e044c71a9076812b015c6de802f002e1b1404a8dd080ef015c02f87d518ba35641478b4d0d1200bc00b86c50cba0aec1fb897f0bfa01040b6875106660d7c598848f043d017e02b80170d8a372c02f8e150afa1974355868507ee28c4727807680bf015c6e5802f002e1b1402f80b309f6374432d80d10171017e02b8c5d1b962d34344802f002e1b146ac828f00be02dc22581ad065e100c06c84330cce18d47b440d9802e1b1408340b7802e015c6e584fb0d8a374411c865b0172380477c8e031f8e369c4888813127202dc65340b9802e1b1440a405f8d8a1974342834a80af015c3ea805f08a2088a02fc05f00ae1f5400b86c51eda1aac017865301a2179427780b90d021a0c06c8dac8173005c36280ec80ef13ec549405788a2015c01780170d8a017c17781df1b02177432d824515561acc6c2405788a2005c02b802f0d8a017c17781df00ee19ec34180b10302134402082450226100c0e681c500ba1f8412382ca80ef01dc00b85e500ae00bc362805f05de077c07c82450172201c55586b318bd02e6362824500820bbc01781df0172179414b8111098610ac28e80e50b461f0c3d2811d023e0f040e68260823f1b1412281810fbe0c040c083bb0c0a4174075865b194904764d186ed0782081416d873a82230c0c4cd40f9802e017c02b82ef005e1b140ef8077017213941228319078209fc29340b9830217943628805150a03e4549824502262ab40e284d911c901de02f805705de00bc00b86c503be179405c8ec70d4e19cc33a859101620fdc14a80770222010482e904302da0c644bf84c7098618143d688aa82231b144038a91145e130c0e6811c8173005c05883f70d8a02e203bc0b1052a015c01780170d8a017c17781df1d8e139403b86a70ce60adc2934077802e179403b40f989ca134206cc65b1029015e00b80570d8a017c05980d90bc600bc06885010a162a4432d818281b3005c362805f0166015c0178c331afe360434085dd0cb603640688aa9118e1aac1e4828b134503660a5815b02be332c64780d90161015e22880568167112c059407784fe01da02bc0170bca017c02b868101f210dc2258db91b920c246e640f98d8a02cc7cb8dc90cb6294421f8db880af005c2f286c501f2015c2258fab04fe39ac285899b1ece041e122886280af005c02f80f90bca00bc36280b304fe01046af8db700c239ac28590d51336015c0fb842908ca18f207cc5e50d8a39ac076c50b152503467008ef91c0637ec7a940b990ae28c2059c25b0a7a39842cc8ef9020e13e202fc3a908a2017a04ac1df0cb6034c0d9405f80be07ea032c4251f7a025202fc451002e179401786c500be112c0ef80651846316c40380f904d2108402d814080cb017c225802f002e1b140ef85e503d6078400b85e500be112c068806500b604440598181021a00bc36280ed0856031471a820306ce36ec652848313b6297c05c88b881db005c2f2805f08960344032805b022202cc0c0810d005e1b140ef842101da03e44618ca501d6066c08f81c0816707ac2f286c501620aec1fb88f705a225fc820896280cb017c225802f002e1b1406881df0bca07ac0328181028202cc0f0c5a50cb6058e15a89a282831b140ef842b018a047624482170cb621bc5348495150502ce225802f0d8a077c2f2842108f203e46dd8ca5008201747de822f0906216c4ed80b3117103e632d8521154101960f585e501620aec34188231346269425984ad1336130c4c7405f83d6005c2f2816308aa005c2f2802f00ca2b9c5758c59084a047402f80ed01f2316c21f8c4c81f30604017842508e20504731405f805e10942388e6300be005a032c02f04c61094032801703d60d8408e86c5020e06042f2824503c2130c07c830387820c620f0c859022603ac0e68fd6828314b40b5853b035a1a8c0e681e080cb098c00b802f084a17942388e6300bf1b1402f8065091a0c0c06d40bf830200bc32781df1df210cc196840902d60ad405f40db8282127c06d411d83d6179405882bb023a0fdc34189a51f5a25fa131c455002e17943628263021636e4735850b091e435a1b0c455002e17941b78e69005e10943628c9d1f7a32a41228360823b02c415d8683134a268c261811c86df36dc65143678cb609a611c82691bf6255a1a5c2bb06950d8624190ba86971aac4d243018d9e269a0bed01d1cc505862ea8626802f05840cb80170e4e05f409c87d509c2) (ReplayFast.packedGroup 6 0x21546e18d61007e19347e78e1119d6196465740e5864a11dc321405f9c2e202a026c3111031003e227807f01f2041c405800f0f1630ac2cd805f0cbe1e7c12c804d089a31b4734823d07b62fc2026c6fb0bea009c63a400f821600fc21e878b009a1134734800f208a0d440fe8093057a03943f4854b0b4a2fb402bc65f0d1a1e5a007c04d1cd210f402b85d301de1acc0078c2d09da03b2007c5d3087a152c7c082bd03da1e6c3d9823d0afe1474213800f00f2064c17e4057807e16945f68c010042197c0ee8f3c809b1bec71f82430a6e17d402b804d20ba0d4476085ac809b009c6168bf3009a301a085c78b1842042c628823d0ba6111c2268e6917ce040c27680ed18ae196c08884870cc5044649b884b0a3e3d3a085c6fb0bea009c62b41079016042c08380f9022200ec2268ea5084a3dec7de845118d6250c6294111889a39a42288c6b18a630a45f781030195041e07c8107021711446384107820e068429e819514ba10dc235810b08a22fbc27681030cbe0436241839882171144629410788a230a40108c53007e197c3cb875d03ba1c4c04990451806043c04b806d0cba2fbc37f8c7281f301fc07c8c670a62041c3c58c24820f313c63180cb047a15fc28e8fc302062faa07cc07f0a6217d46278c67001a038c612802718d209b462180f90ebe1dd432f40f98502043c5ff819b018503b634c85f70a120972072c5c701ca174c85640e5804e31ba06cc3eb12e61a6c1e740d3812e0514188867e81a311e42ce40c7854a1a6c2fb883507a5030e76590d3057a0dac03c8015026d02ee01c8e87016f109429b844c81131e5432f405f98aa3bbc6e34057804e2f2a022c04108920b9c02e4017808a005c225802f00823ee2022c045002e180c18b808900be015c02280170c0615f401780b705ea071c02080ed01a1022600b8603008a1bfc022805f00ae15f40e38057008a15f404440b78bfe005a02fc45300af015c02280170c0615f418b824a80af01142be80571866316c62f80b700bd015e02280170c06015c22b83171afd015e02280170c060c5c02b80b7802e17fc022854305561b0a02bc4571b92355419b8dcc808b00bc00b8041018e02dc3ea80170c06142402b85ff0d323f5c05d80450186114c61840c3805e010405980ed0faa114c61d8c371496152c2768a6e81673dec2a983fb08560d0c7694045817602dc00b86030a1217fc02080ed0faa011474880850f0e31242a58bf9090629bc2c3822d12760b444da4045817602dc00b86030a1217fc34c8fd700ae1f54022808518aa2fec5f38095828a0392022c0170b8e02dc3ea85ff0c06142434c8fd701760254774843700ae02140598ec70082410c33487db01da01143778437180a13b4241814506da082c53987ed0ab61d9c39f40458176021405b80170c0617fc04a8ec70082410c33485090d323f5c3bc80ed00ae1f540178af118da300415f836d09da120c4da89fb2022011480940958a121a647eb80570faa00bc35780d3012a02146288be7184213b41468239062225ac48785a70b0e10ac4ef89e10eb2156c4f240958faa142402b804101da021434c8fd701a610dc2e382b1012a0a340b740bb816e005c30185090bfe1a647eb8057016202ec6c081d91b0a20ac6b98ccb03621e5c39e83df0fd902ee05880b7002e180c28485ff0d323f5c02b87d50b8e030c774843701761eb406c8cdb193a03946df40d98f5a036414980f90dde33941b687ed0e861cfc3b18775203e09ca07ccdd319c2039619d857881b332a43778ca4818702c405b80170c0614242ff86991fae010407680570d5e034c28486991fae015c3ea802f01b2030c13a40d998b6317c6268be917fa308c0d88145012e0a3411c83110fe5030e02b87c70a121a647eb87ad052610dc01785c701ca120c07c80c30a963c4c3ce87cd0e3617042df82bd05a21ac43f085810cae0362061c02f0b8e16946708311012e27544b485a7085611ac06187370e5e1f341bd8edd0326135c81687e081f310dc6e98ce51ab6025c11c83110d1625a448687970b4e10bc21589d70ab61d644ee40e58d3214246548ca5190e06c42a582390f3a1f3438d85810cae17042df82bd0d621f8406cc70b037e3c5a069c041005e357c03084251be6042c23881a880af1424086817b00ae078a05bc041005e005c05b80c788963ee205bc041005e005c2ff859b01da02dc3c080c701b20bd40698e0d0d5e113c6ba86bf1922412c05c40d99c22034e22784531869031e00b85c71afe36043108d731b0a139c2418226817f3adc3f040b7802e17fc2e380bf08c2384470680d3086e02dc063844f1b5a36c46cf831b1a95031e22782b305c20c54377821c81730c4424189d8816f02c405c80b719b6327402a8dbe816f02dc06386ef040102fe02080170bfe03b430180bf01ca00bc17a80d881db00bc17b40e5817e022600b85ff0c063fb42c3808901b30214068c44f0b8e313c6338c6309da120c0d8854b14de1e7438282d4817f005c2ff85c70162034405f80d3808200bc6af80611cc610947748df10a7e164c11040d18162005c2e38db7017f10dc05c84570177317c62d86ef189902e66dc8dc90dde373205bc1c3195102ce5f38be517e21bbc5f64095984230ac37785a480ef0c947d1831d06ae183411a40658622056405d40578dfa)))) (q (q (ReplayFast.packedGroup 6 0x18b4058406980d2233a06ece3b1f8e0372032c02500c90a660b48f1703320564188889d0cb61ef40b5417382e602c414c83250c7e1914806437d820a04041104373887e0c22026c10100990016398875d000a09ba0dbc65f0f3e09641ed400f801e06da06ac00f01a90dbe00785b686cf003c2e64361801e1eb21afc00f0f190d5e00787c68697003c324433b801e201a18ec00f0c410c6e0078e9482e3003c0b84315801e1f4a187c00f1c550c0e0078ffc8603003c6eb42fd801e374a17bc00f158d0bce0078b4c85db003c5a040b1801e02c2173c00f15cd0b860078c5e85b7003c62e42d5801e34ba160c00f16d50ade0078c108567003c5fe42a9801e318214bc00f19490a4e0078b128523003c6e84275801e2f52136c00f1ab109a60078dbc84c7003c6ec4261801e34b212ec00f194d096e0078d828497003c6c24247801e35fa122c00f18b108d60078dca845b003c6e4422b801e373a113c00f1951088e0078ca28443003c5c0421f801e2fa210ec00f1955085e0078c7e8417003c6474201801e2f5a0ffc00f1b9907f60078dda83f7003c68341f9801e33820fbc00f1a6107ae0078d2883d3003c63c41e3801e338a0f0c00f19c907660078cc4838f003c66f41c3801e339a0e0c00f171d06fe0078cda8377003c66541b9801e36020d9c00f17a506b60078d2a8357003c6ea41a9801e36fa0c9c00f193906260078bcc8307003c6a7417d801e36ea0bbc00f189905be0078db882db003c6b9416b801e37020b2c00f17a1057e0078bd882b7003c5cf414b801e2ee20a0c00f1a8104de0078d5c824f003c5d64125801e33e208fc00f1aa904760078c868223003c61140f9801e356a079c00f186503b60078c5a81a7003c57540bf8206034a048c00f002e341a046c7530581022e3828602810b196c35988ce810705cc268400f81da0244042800f01da020c045802f017e155404640bf801e005c079408d801e005c093808d1af61e0461d84391b4a4304669408581da024405f800f01da005c041808b010a3e1c079d003187502fe076800f023a0bbc2ff8017024e02342ef80f88123003c00b880e810b003c07680170116049c041808d046230ea041c00f011600bc07980851dd603b400b8127011a020c2aa88010ba6152c0d887490f3a064c3e680be810703cc00780ed002e049c041808d010a3bac04580911dd21f6c70681e9086e11ac4008be30a060404525839903610246079800f01da005c093808d0f02020c0428eeb0116044470483b9012243045fb4111801e03b400b8127011a1e040428eeb01161abc0928e151b4a219c1798437052203cc2a585d3010a003c017808b01da005c09380411dd602340598503026e044418890c118ed044609c8eeb023e27842d38110826f43046614125801e022c079808501da005c093808d0f021abc0418eeb1002024460e8be30ba6152c281831102a2047c3018699056216d47bd896d13da27841cf87051399047e0be89eb13c6226c2758111898a307a042c00f011603b400b8127022238540c4811d05de17fc04280f9801e005c07c411d81da022c1188111801e005c0938083011a114461c41079e120c9423b8c1e81e7022c07680f31c12041a079c11101da03cc706810681e7022c08880ed023a003c00b8127020e03cc6d28d3f191a33240908780823b003c0178555020d044600780ed002e049c22890248217062470a4107801e005c404812680ff01fc28740f9832e1b14283887881db0164007408b801e016400b8127089e022c0468d8c8117113c0078059002e049c076859b1dd6022c1ec808d0b3e362482588670d7e174c13b87490d7a3df2076c44f001e016400b8127011a11446c5408b801e016400b8127011a35d2042c5d30c4901fe3628196801f1144007405f86da0514189402786da0c4a007c05f001e009c0428b7101e60f1a007c05f004e0234093800f1c1a384426d807f004e03cc007407f9c2a0594227807e801f009c045808500be003c2ed80ed0a86113c5b68bc50ca20afc24188030d6603e475d40ed804e022c042805f001e2d8c076833716dd03b602f8027010a03b45b1800f0bb60afc2e186b310061a642f9834681f313b4077c1ab0f9103b602f8027010a049204fc5a712a5022e02f808b004e113c0798bce8117017c077400f801e07e203fcb91178e2ebc1908b8280bf022c013c00f004e017c03f8e0d08a22efa03fc00f004e2ea42278bbb00be385c5cc803500fe2efc0dc855516f61e0464c8121171101fe007844f004e2eec02f859b0461017e013800f08a62d92013c027006a017c73b880a80bf009c007844f0c3e017c0f384510d7d017e7088c911f9e33342be87811a8635d401f8658804f009c007809f00fe07e41e2845118722f142a1805e813f009c007845100fe07e41e28c1d1872027c2f88ebf0196040c3f5409f801e0f14013853700bf194403680ae804f003c22787f6801f003c227805f004e385c09380350bce21543d48e091932027c00681ff1729027e5d58b7f02422e32013c00f004e049c2ca800d013d009e007802708a62dca013c44f001e114402f845301de2dc40138b6f0ba6152c21d845b01da2dd40dd8828804f1bec2fa802716e903be2298b6880bf017c777845117b5017e2298b6c801f003c227845100be3bbc43382a30cba) (q (ReplayFast.packedGroup 6 0xe540068240803f007c00040d980b2026c100401f803e031e044808b017f01ec04fc2e1001a05da045c059040200340c4408985aa0034422401f803e016422b821f058205dc081844101b2197a00fc39d08ae007c0bc840b05720b8415280c6803f1eec058836f08ae0acc1b682e100b20b040bb806d0cbe0aa43cf85f706261b4c003c28705020442000c01f000207fc12387f1000e095c433816f045a10fc04480b1055e0dcc11a4089848e07fc116802b8baa1bba003c1eb048e021c0b24001803e0004097801f00560004003808909fa022c393825710ce0f242ff800b0a1a1b2c0cb408b80020e72044c2d504c2022412b83b08113115c15b400780020224003405581020442003c1ef000300ac00080bf0a9a115c079400180560154045809f017e1534775821f05c205dc076854b0baa10fc15f86eb0fd21f1400080070e62054a05fc02b0e8a0b0a04fc081011700ac22b8745056d015601584ff01163bac02a82e101a603b401b8111066e05da02ac08100a9022e01584ff0585015601582d50526015401b83a280ab13fc3eb402b805604bc0158457016207bc27e83f5013e0224014872704ae219c2ff80450a1a01545114089810e086a02ac1610eaa0c02015c457016200ac12580f303f6015410580891c1a05040b683230e5e1e5412b81b10371022601581fb00aa082c22b80f30162052c0b6839906460224397405588ae00ac07981fb016238347968141086206ea015c457016202fc27e83f5005601540458eed00521c9c70680450a1a095c1cb82f51396288406b831101f20d3c0c140d7844e04740c98337052d022e05883f502ae13f41708191043e11bc08080d70c3a3bac2a780ed02ee17542a5808a81af1fe423988a680ab00ac05880bf0586021c70682210402049c02a8322805702fc058814d02123cb4286802b03c206a483584e3206500ae05883f509fa1f040158eed008a3cb40208385040e095c21b815d0baa288c2d385a90c06307c5138e0f01ae0e2474f8209109e1c2a0aec1f9218205f2084c0bf029a02c422b82e11dd603b4084817681172314454808b1175053604380b105860804796900b038102fe22b82b705aa0534706812502ba1ca43ae87c5017d05760588217024a0c440ae846f02b6040c001805580aa1cda0a6c457056e0b540588031051a056c7068f2d00de04940b8829f04ee008411b82bf0af20db44b28fa5029a1d7c00387210e961e9c0fb8775137a14747028437089a21140298f4709360e4a146c3af05a907be22a8260817f0b544228eeb0dd606b200fc01f017e0a342be8244817f007c05f845708aa15f416d40bf803e005c26d845705c20b0405f82ab0a863ba40bb844d00da0e1c15440bf89b603cc00b82c105c2044411b80bf043e1ca43af872507b605da05fc4db002e0b040798111046e0084170817900721ca413c81dd0ebe0ca44de81ef0a3a0c34213843702ee1c9401f87151cf6014a02ac7630e51007e00b80b1003e02fc02a823503fe091c0b28295051a09147e78e111c2a071c1118139012e05bc09182bf045a41a41e0428d848e005c1ea405584820a3418a812f0162115412e82db1f9e01540f143159c22027a146c28d05bf116412d428d802e01f410dc45504e902fe1eb80bf0435090622a830084370ea4122412f88aa096a05fc3a9013f115416d401f8162005c04f8e0d07ae0b8412282c101e602fc10f8367020611bc00f82bf04f605dc08787970cbd043e398875d1a9202f205fce0d01e6034c00b82c105ce0b842a18ee90fb610dc15f81771f86043c1598579029a1d7c154877507a202fc7af410f833604bc1b5865f1fb2090205fc5490a36345a04fc0b1002e027c100824b03fe01f41708fcf1c2207841138097068a086c397409f81620f5c04f811f022205047e78e1103b2015408e409f8162005c04f8245048e05940b78fcf1c2208dc220803f038e02fc111409f8162005c04f810f0582052c1108fcf00aa0702087c0b100420a347e78867062a09dc08781bf03d206ec220803f020608dc3ad8728821f0db408783130ebe1e7c39983450cbe064a146c0f3043e05dc11b810308de0f6c747837e813f02c400b8e1105ce0b0406980f302ee0a3411b8441013e14dc743847505621ca415f852b0b6237e415485c70ed20b7a04fc17701e603b4133844d1f8617542a588f11ef6027a1c9c5370be63a1c1c9834687af005c22b824707ab01f40b243d381c60f721e7ce691c7e11321dac3b5032d0a6e058829b052a05021dac3c307690f2e64c829e853305a414c8f1703bd0f1e2be851301610f1642a82468787171c2f2819685ff077414282fe87831cbc78c846b07190efe00b814a814b122486a80a483e705f411c818281c303840f98fae877b0db405843bb860203e4058879903c10ee6010801f17c10ed62ee81b8876306b41b98844875f38341d1ceeb024a06b419b8844873b12f422b81cb05b50e667068140872711ac1c943979e120c9432287f4872b115413443938cf61302005c5c71c96002a1c8c57d016101161df804484a710fc129438d803e35aa191c15d0645036e21b80da81bb380406e400b859a002a10cce430995085610a8ef104310e1629f847d1d0d0e0e38686770e1d0366241879b0f461952063c0d909ce031c154833b0c32142c7bf437f86ce) (ReplayFast.packedGroup 6 0x8040e080d12016052a068c1a7011503360d382c28173166c1e1403d8bb200f2051c08105a901ce079827f05b5006e00d800080b7016c40e8997095a263202dc05b103612844c8405b892a124c412405580aa050200dc02f183e1094225801b00b6077c03987db0666016400b833f083a180c360850f03e101ce1998059002e0cfc20e802f03be147402c8603002e1b04287831902d606ac0578137019e07f202dc6c500360d0c01784250896307c02c812f0fb614bc02d81e501e21f8202dc0591f25006e01784250896016402d801b0d8a04bc02ec6990995006e01784250896077c02c860300b6006c247832f002e086424881170ea2034418c84cd03ee05ac0d581c30272157202dc059002e143c02d801b0d8a0cbc19e802f084a112c02c8017008204bc3ed80e704ca42ba02dc01b065e00bc212844b183e0164058805b00ba123c039812f01720fcc0518699183e14fc197802f084a112c334870907de1f8205cc32f005e10942258c1f00ba016c02c812f0a7e19a419e87db04ca1a646fe80f70ea2033405c841e81ef00bc212844b00b60174039832f183e016409780b10147028c1f387e0817307cc0b6407380ba016c058802f084a112c60f832f00b20f8c1f883e900e604bc051c6fd058a0582039c1970d3214fc334870880bb016400b850e803700bc212844b00b2005c039801b0d8a106c1a5860303be157c508850f00b2005c362841b069628bc2528a2280b7016400b86c50a1d006e03980b1005e10942258c1f027e016400b804101ee006c24781a51b4a028c234805b02521f6c34c852f0a7e13ac08384d3025605842d98045099e18a433c86f1030e017416e816d063a082c05c814080bb02c402c801700ba0334107812d02d9061e195805d1422124c51741618b4e1c14167412980b200bc212844b025d016e0208da5005e307c09f84cb099a1a3c34b869902520eac31482f308b2034a00dc073005e1094247801b03de02c402c816d002e21141fa802f084a112c60f87db0a7e07cc3f081611cfe016c6ff841e82c301640c5412d810205da00dc48f01ee01cc01784250896307c28e8059002e006c0b0812d0162123c225843700b2005c02083f52182120c0dd8da5014603cc181820b0202061c84d8dfd035e0c7446f41878ff6131c42f839f07362074416820d020d05860b084f1090606bc46e4161805e10942258c1f0a3a016400b812d812206b4096812e803700bc212844b183e147402c8017003602440d681ef025b1f6c16a8125019f17540b0401b805e10942258c1f00b2005c020818703de1f6c34c84eb0036033473f8e57082d033605884d30906286450b805d0de2163c50f89250b72158c17e405d943a1c241f589f500ba0e3c06789c88037307c29f852f0d321f6c2d387050e023bb400d87e080bb286c41c84ad1419006e058802f00b2005c020805d09a6033c1678f33019a04b400d405d805e109460f84eb0162112c020805900ba3c540c881b512f20e944e441ef88960164097418780b2005c0f784f1030d07be73f841706c612420c3ca0f142a124c24a8a251f4e20ea07bc07300b2005c20d834b03ee05ac247850f09e21462039c18700e61bcc02c801701ee0aa405781c7810207da07bc69d1da20692039c6f3005e109422580590d8a077c039855f01ee071c32d81b8838f00bc212844b00b2005c32d8081035903de017842508961b140ef8c1f01ee00bc0ef80590c06005c42281ad064e0b5207bc0590d8a180c00b85050a1e2a42039c0590d8a180c00b833b056e03cc076850500e617ac5488a2f14d203dc30d8a83092a21ba0b1c35302c504f62f585dd04b504ee09d82b701d6085a09dc13d056604ec10f413d81d604f40f44187805e10942258059091e071c0f78491099a132c0c38de50d3a1a9472183ad03e30c6409741ef83be1a7426541c780b2005c287869d005e01043f084d3030e071c02e909b059507ae02c81bb012206e42ae816c838f016474487e08323071c24a8493104a20fc0c8886c838f071c2508a671322064450941c7906e206c428819185b20c7209ac845035a049419b82d480e703cc1fe82a8804b00943af87751dd606e40d8816c804b01cc079828303ba00940488fd508d605d4139836b1e4a04d41058093029e3bac0b681b90362040473e8796831b021c105417983260034113417181020b020b7c8710d8e21ba06dc0db0c2a29020b2c61702ca2944256884882cb12a4255886e82c308e4129415d84fa0c1c37541578bb240120a9c239035904be2ff8196823f172c75d40c3832a09b201bc5c903e1007e00b8200800300041668059003e07fc0b2803702de003401f8fcf078a071c08f8e11044619641c8403783fe091401b812f02de00340cd805902ca197c3cb875d07a6047c14180c2806f09140e38037044604bc04b805902ca040c0b7803f001a0f4c08f80cb0cb21a3411680b10e4617d420582a521060f6a01bc245006e04be22c8234806f05bc02c816508820914176812f054a0ae401b834d045a113408f822b0c321822097c1c702de091402c816501620dbc143834082130ce432f401f8002007c777812f1f9e04220a6c301001a09a2097c001003e04bc0a681a703190536000801f025e3bbc02c808910aa115413a81e304ba09a4136803f078d04be7778e110213))) (q (ReplayFast.packedGroup 6 0x2ac060835105920af482280a7012601ec82e836b03360894166803300b2000c06f827705163fbc179834881c702ac06083510592417429b909281bf007406d803f08b209b40ee871904e1036e0d4816b04d2060c08f87cf203502ae0608fcf01b602ac0bb40db81820d4417282e9208a0064008819b02d20bac0e780a700b21eec08c835b042217d4049905d06d63f3c001803f01560b6c1dc82ff022102ae0608351208a00440cd816905d6073c05381d500b21eec08c8335059a00cc055905d01a202661a882e505d2411400c8011033605a417581cf014e01643dd811906b608441b480fd00f641743c78ff5061e0262068c4c30cea14ec21540bf817e0222060c089000202fe03d80590006143c06080be813701ec0fb809b03f9031e41980c714b61b3452b40c78d921b6452c407b80023ca4063401380b2000c082809f022a004c03d40c7818e066c20a800102d214240ea40c199fa351205bc38320ea1982042c4431fb901a602c806880f7085c04d822680d301ec0014013829e1ff2001c00304ea030422c82c08007000c05b40098baa0afc2a580088007030400980010582080405880690a121a647eb81c10006052c02a8e1b044101a603182010d66004c05880c10582000414380030296176412487c50eba15e47a280fb0381000e001878b024d004e00081811e2e0004001812705560604352820101820b0403189730d660a74042814b01c6102c0d9801301be196c0344085859a000c09382ab00021a9441085b4800702140a5820101820b0400080031c7e088406885f3007a018a068c5371c7e034406cc6a5068d03460f380b1074e056418886991c86023c03180cf805a1acc263889e810b00940ad8001000617d471f85370486088405890d1038241741a883e72125000e00180c100020b0417b8025028e02c40ad80e704420214075819b208a059c00880ab06b10216012815b000602c40008201030206cc0f38085054a052c133835f0baa21fc18b8602810b1a940c0831709a6018c4b98fc7010901de35c80768007000c0d98001019e0e040f383cf044243440e0904502d200443da8298819f030416040cd81b63ef40b240c1816e02f670b8000816f00940ad40a99e321002045c07d05b501ce0458072811b1b142af860311ed020e0338457039608d2038c1590f760872031c15f004a005c0fb405586da05640c785788013057400487e8802f016400b40038006056a015c0011c2e00ac02a8da500e216a42d380830cda0d5202ace0d010e0e040008e15030a0394054846b1c2e3bbc046800300960454031805502420632046c0011c2a061470b8087042e0494868829e8057000470b8eef010e385405484c910ce0ab4046804b005602da046c0011c2a219c15680a90992385c777808d016f07ec1a38134811b3bbc000808d1c2a061405484c910ce0ab40438e17016e04541c080e508d6018c0908054816f082c1a380d6815300d43fa801b016d02367948000810f00d475a80b0809f021c027816f10e5021e4ad89570d8e256203fc0870049018e01281d903d203fc18880870502206415381ba80ab0094396811c804b018c0408055000201fc02c8063000602c4125808d004a05042a18142811b016416f407f80aa0164031806700fe006c23581a7027602340dd820b012e040401180bd0e5e0dec7e5408d8102018e02a80030162000437982e100aa016407980010036000c0588063089610840768177011a050c19b811080c70154170805901e6398c28e806305b63bac77480ed0222033c0bb406380aa0164079859b00c6044417780a880c7166c02a805901e602a402a8041005e006c03f80011cc611c417380d3000602c40d3853b00c604ec1ba8e932001018e173800100aa398c069801b08e214ec020802f00fe079c0318001000602c434a805500fe087c080801b09e205dc7de848303460acc0ba837502661fec30983cc811709f4145825a80ff0154037c01b08f2000202ac0030162000402a8cfd01b101560d382c3000602c40858000809b162403f4003834e022c01580010006049c0a5804d047605c2026c02b0402000c093803b04ea013478c8425036610dc0a5830903110136015814b040209d414a8003024e00ec000846b08f20df41108151009a01543d78c99038200ac835818880ab0afc3ae8371021d0136066802b80060e0402c80410002013402a806f0056030404080a982ee023616d80ed06e60b82015c04d108601bc02a808100820e0402c80c105c203b4015817680df006c23c805904160e0403780590496006c235804101823ba40dc816d086e0404278810d036101be02a805905be03ca02ac059003638246d287271c1a0c6c26284c9015207ac02c85ff032e002c28286ca809b01640a0804d1b4a076480580f8809b016402a4045850e09ec07940038002069c068801b00b2000c7048da50e4e00a426284c900de01141c081e7003616f402684f10efd01361bb8e250fc1000e00d847900b20a041c081e7003616f415880f108b201340aa846b1dd603dc105831102023c14001851d011a1cda07bc38103ce16f4158808101e101361c081a704ba013412d40f185020e040d3821f01e60136188804d07ea11cc4b340d1834e022c06881a701e2382416140f183ce0e040d3837d022a08840b982c281a3) (q (ReplayFast.packedGroup 6 0x1da035c2790741003e33d800e8037006c0354093805602a200bc0170031002e0058018812300541b0408b82460062044c07d003101860208060801b003400c40718d8a02fa037c01506ad01b600a829680cf005412e4065802a089a02bc015043d013600a8216806f00540c94027847e006200ec02504c100660008037003a026c00c8091178a024c02b803700e2033c01381ed0f3e09640488015011202f41ed4019806e01c429b80270ca2006200ec03700e2385c22c801c806f0004012804b034e02ac00a8089004a00d401b846b0e5a32640324037802a009402581a7022a009c3fa8e290056024c01b8589010900de04d80150112009407f81a7018200dc2e584f700ae0134432405f809602aa02dc5c701b60a442e380e5018100e600e807f056d005e13e82b6802b017c0008015002e0682018c0170006019c1704019802e000c049806d014d00560008031002e01bc05b80191cd200e40bd8017089a029400a401986160c1452440159cd21f8c2c6852d0b3611e401c803102f6005c2698e1b1dfe0344351803f01ba038400a80190142016c064811b01a901be0008479002e02ec01880170006022c04d4031806239da02fc05f00de02aa006c00d01710136006804c808b0034022408d801a0232072c00d027901ce006807281c700340b140df801a04ba06ec00d0535036e00683b4803f003400f40cf801a0efa048c00d0121032e0068f5c818f00341d340c1801a065a05fc00d0abd02f6006835e816f00343e540af801a0d2a055c00d058502a60068230814f0034057409f801a3e4a04dc00d04b502660068602812700341254089801a082a042c00d0bfd01ee006860080e300340fd4069801a0b2a032c00d03750166006841a80af00340dc4053801a0ac201fc00d057500ce00682b4804f00340b64021801a099a00ec00d01e50046006802b0751003e364816e801b007400080210d4a02c434c8e43001e17d4019800d002238fc0478361004e07840ec81e903860c440674027804e007400080210d3200cc02c800301f2060c0368136804f0034008801d0002008435280b1001e38fc1b0830f00b2000c1b690d10212064a010c01d001e17d41a3400f80a600cc00e8001001a004402c8003089a003c07c8071030639a432f806d023a1e5c09b80eb0e7a17dc3f681bd0779003e02c844d000239a402980590006003c14b817d012e00fc02b400f80b2000c11e800f035206dc113400f80a60074000800d00b2000c00781790326197c065806d0f3e03f410e85f7214e06f409c8283004e02c2007c059089a003c029800d002203ac00e80010506434401080b101120604152888a80a700cc000801100b2000c0f081f903b211340df8e690196040c0f4403387a600760068459060201a4006801100b2000c13480010cbe01b43cb879f04c61cc43ae8259003a17e422682911cd20974075809702060e34065807a803b00040a68509082a01640018269088200fc17982cd0066019400e8d1505f209dc15e82c9058e02dc765826f033a09b40ed81d7007603a200ec0590006003400e805280cb01a40068059000611340de8e690cba09740a4809702060e34032807b88d609b4035c03b015101a600881e2804301a400640138fa215a440f88c6801b004c0358021001a02f4010c02100b2000c170807b01da17e4154808380da05da03dc01305c201ac08882db00b2000c07a817680d701ac05880110026215415982db00b2000c22a824502ee01ec0d0821e80f70db41448145021101ae42a81770026215416d81cb0026008442a82e100d6171c02c800300f639bc15e808501da17e4033407b84aa0c5c2fd406b90aa027a010c013004202f442a800d829a00440448867054602c41dd800d00d501c607c800d030501ae42281bf0f32060a02fce0900010086010809e80a708cc12f824d00a63994746402182ee0164001865f0f2e1d343cf803f00260b6c0e5805f043e00e423c87e302f6068428e811100420774142867d0e39017e00982db02ee0164001865f0f3e09643cb8011056600fc04b83db0d1a08cc088906f01620a2402f4013800200ac1708059000605dc00985f700cf01b4154401380b2000c0158177007e004415980131fce02c403382a91e0e3c5c150817b0222196410f406780da0b82009c02b013d004606080670f76030400980b1015601ec02c806b00020d4482e904502d21e2c39c8ec100221ed4007844d03be02642d980c705c601c4413406b810603040cd807b015617ec112801301620164001835120ba41140b48199057a0b2439c836b1d820044049830f001e11340ef83791716037c0638251035601c42bb401380d6004c169809e80d7004c033c0ab00f601640018fcf055203b40bb817f05c1004e03380ab00f600040ba80a7033602fc2fd809b01b6143c277806b05fa0b5432d801301ba2a4205fc0a70336137c00040a7800205d409880a7012601ec800836b210e02ac02c8003017e102c1a89073057a04641ad83651f5217ec83782fb04ee037a06dc7610602174414840ab800203040cd82250f764174822835102d2004400c80a7059202ac06d825520de3c6429e82150ede2c741db81ce81b7038c0608351057a411404987bb1f9e01ec02c800301b600fc07282a905c20b6c10f8111023e1a343e240e581c6) (ReplayFast.packedGroup 6 0x4002800300be001c00840058012006c00680031c2e003c0028015001200ec238800b098a05a4034809f0fca02b41f682288017002401d800d1cda000c70b800f000e002c00280130a12130c03d80c10e720054034809f08661f940668113009e012c1f08212802711c400680031c2e003c0028015001200ec034809f0fca004c05682290fde067c0e9401383360742006c0090036001403a8049008e005400180cb00d21f940eb84c5039d001670b80090006006400d8fbd001a00ec0018103000e002c235807d016e05dc119802700a20b5c168865f090603b44db879713621624002400f803201f4069400d80fa015a004ce170006006403e8111046e02da001c02f001a001c0428009000610ac7de800d000e016c06086c503be1b14020801f001e299439c8078801f1acc3d88a87090605f2001c00300120034003805b0842006c3c880c50912021406f800f0d8a077a007c6c5003e1aec3598aab150e124c535400380120034003805b005210942138061000638b42c7800f002e01cc0094017840a00ca009c989132a12744d1400f800e0212006c0090052001c00c809b002a1094213819500c2000c238858f0b1608bc101800d018609a416d828f0906002c009400d813600242388203032a00640148007001a003a009c0070012030400f86b309de1b140148a71132a2a1c0e484c3039a41dc01f400f84fe00cc0718989093a2652004c02f002a002404d8427032a0184001852d06ca02840f282f08013001c0128019003a06b4422837305a9001e003802b0112003a003c0170026001c04c86990a123f5c00f80190056003c00484830041002600980070132142434c8fd7003e0064015800f0012008601b81bf062e015405840098026001c04c8509005e008c02080150d323f5c059801f003200ac007802d1dd210dc18b80b1004200240364021803200240108018805b001c04c86990a123f5c00c808f005a16940fc8321062e02c2016c6990a123f5c015800f01d600542a581b114fe22dc3cb81810e7a02c403b89d9071e0c4481881d880473ef402e4021812a07e200bc02f0a6e026c21340138056003c0038019004a0b5442280170be6004a00bc02505aa006415f884500c6001c16a85c709063aec35984ef01dd004e0d6843f0011003e0078177003203b418f82e0801f05dc00780070be600c4052400f800e003c2f982a901060b82007c0ed02ee022c1704007800e0e040438019002e004c01c81c7000e0e040438013007200640518019000e0e0404380130072020400c8013001e00f40924013802e001c1c0808700260a740164013802e00640498017004240dc00381810d4a008c204866b00260a7400c8f9b07664174075808e805b006415482e1007a0442010c0210047036400340218046001c00b80190702021c3528f9b0b5a0aac6fd851d022600840314023800e060400b80150d4a1e3c4b986c1079a0aac2d6832f1c69008615481fd026e1d94037806a802f001c18b802d0152001c1c08087056e01340118017053a0084092402d800e1a942d6402185aa006415f8ecb0ebe0ca428e853702a626f2007c29d000f02a40078ee90056001c02985b2801f010c0168059002a00d405880070a861084784800f003206b402682d5024a011418885d50b0a27ac2a58844801f0064284802100e20fdc03f800f0622019c036400f93a6273c4f789f100ca0734256800e80ff01c42d280678cb621845174065939e181c4f94045808a006202cc035016200641ae80430a86163c6fd8509008b06b402682d5024a175411c84ba8087001c2d64035800e0d1a016c007068e001c00c802b016200b41708057056e3f5c04a82b2805b00b4058802b006a001c05585ad099611ac00a851d0a8614bc2108f7b1f7a010c1ff81390112011402c8943003e0b5202cc019108a060c7eb81f5012e06fa022c03712860192021c4770f0639d41968669008500d60038019005602c40d682fd01da01b47eb805503f1001e0038699005600b405540078d32001c010c0a700560272003c0070d221a6435d84c709861a7c00a802b016201143ed832500a600847d687b700ce01c41c54021803202c41fb80af130a2584444897f0b76056403240078d3e1a6413584c70986005400c80b107ee1f6c1928035000e019c7ed85351bea02d41998065091e0162003c02b0fb6001c0388021005e007c21586b30b56269a010c0711f56001c00c80210eca023439d895710fe3edc0e2833b0266024201ac01900fe00d2033ce730056019c05c8089055200b477485370846130c06340b98a6e00bc213406780ce026c01580190a6e165c119807d016f015c0db8176815f02c400c83f702ae0b82055c09d0031019e2c18ee5003200ac033809d8552024e03e806280cf160c2d685b1005600b42618a5d00a5016600c86b30bb229ac4398495150d00d600c8059015e0b540ab81f6805300a473b4011815200d400880670126027201ac035015200640008e171f0e013416a80b1012a0f2a033c0a90032019c130857d1f9e385c05881e3046a025c4b28300815301fc00c40739c9a01ca052c025056d01a6198832f00d1012e025844c8043012c01040039abe000a030c0610005028612780028137112c001402f805e000a014c029000501060208002811f005406b4077811e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25316 : (runProg 6 (evenMask 217) (s25316,get4 s25316 0) p25316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h38 h44 h47 h71 h85 h98 h103 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u104 := (R u103 (R u101 (R u71 Z1988 71) 101) 103)
  have u99 := (R u103 (R u101 (R u71 Z1997 71) 101) 103)
  have u111 := (R u103 (R u101 (R u71 Z1999 71) 101) 103)
  have u119 := (R u103 (R u101 (R u71 Z2000 71) 101) 103)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s25316 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4919,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z920,Z5691,Z920,Z920⟩,⟨Z1631,Z6928,Z1631,Z1631⟩,(R (R Z2909 u104 104) u119 119)⟩,⟨⟨(R u8 Z367 8),Z5085,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u21 Z1100 21),Z5831,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2170,Z7198,Z2170,Z2170⟩,Z3172⟩,⟨⟨(R u44 Z578 44),Z5335,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6246,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2452 44),(R Z7409 u119 119),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3307⟩,⟨⟨Z713,Z5461,Z713,Z713⟩,⟨Z1500,(R Z6756 u104 104),Z1500,Z1500⟩,⟨Z2672,(R Z7663 u104 104),Z2672,Z2672⟩,Z3601⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4961,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z964 91),Z5733,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u98 Z1752 98),(R Z6950 u99 99),(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z434 65),Z5127,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1134,Z5857,Z1134,Z1134⟩,⟨(R u44 Z2233 44),(R Z7262 u99 99),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3202⟩,⟨⟨(R Z639 u5 5),Z5363,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1356,(R Z6372 u104 104),Z1356,Z1356⟩,⟨Z2554,(R (R Z7453 u99 99) u104 104),Z2554,Z2554⟩,Z3351⟩,⟨⟨(R u71 Z761 71),Z5499,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1516,Z6787,Z1516,Z1516⟩,⟨Z2771,(R Z7702 u99 99),Z2771,Z2771⟩,Z3726⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5010,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1011,Z5764,Z1011,Z1011⟩,⟨(R u44 Z1827 44),(R Z6984 u104 104),(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u121 Z2980 121)⟩,⟨⟨Z483,Z5177,Z483,Z483⟩,⟨(R u21 Z1161 21),Z5986,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R Z2352 u45 45),(R Z7305 u119 119),(R Z2352 u45 45),(R Z2352 u45 45)⟩,(R (R Z3262 u111 111) u119 119)⟩,⟨⟨Z675,Z5393,Z675,Z675⟩,⟨(R u91 Z1389 91),(R Z6608 u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2585,(R Z7504 u104 104),Z2585,Z2585⟩,Z3446⟩,⟨⟨Z809,Z5591,Z809,Z809⟩,⟨Z1541,(R Z6827 u119 119),Z1541,Z1541⟩,⟨(R (R Z2829 u39 39) u53 53),(R (R Z7775 u99 99) u104 104),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩,Z3799⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5036,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1034,Z5793,Z1034,Z1034⟩,⟨(R u57 Z2080 57),(R Z7015 u104 104),(R u57 Z2080 57),(R u57 Z2080 57)⟩,Z3096⟩,⟨⟨Z510,Z5294,Z510,Z510⟩,⟨Z1228,(R Z6066 u99 99),Z1228,Z1228⟩,⟨(R u47 (R Z2407 u39 39) 47),(R Z7373 u104 104),(R u47 (R Z2407 u39 39) 47),(R u47 (R Z2407 u39 39) 47)⟩,Z3279⟩,⟨⟨Z695,Z5420,Z695,Z695⟩,⟨(R u91 Z1426 91),Z6716,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2653,Z7554,Z2653,Z2653⟩,Z3522⟩,⟨⟨(R u65 Z859 65),Z5633,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1584 91),Z6903,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2872,(R Z7849 u119 119),Z2872,Z2872⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4940,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z925,Z5710,Z925,Z925⟩,⟨Z1644,Z6932,Z1644,Z1644⟩,(R u57 Z2929 57)⟩,⟨⟨(R u8 Z371 8),Z5091,(R u8 Z371 8),(R u8 Z371 8)⟩,⟨(R u21 Z1104 21),Z5839,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R (R Z2217 u99 99) u108 108) u111 111),Z7209,(R (R (R Z2217 u99 99) u108 108) u111 111),(R (R (R Z2217 u99 99) u108 108) u111 111)⟩,Z3179⟩,⟨⟨Z593,Z5340,Z593,Z593⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6264 u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2477,Z7428,Z2477,Z2477⟩,Z3312⟩,⟨⟨Z717,Z5469,Z717,Z717⟩,⟨Z1504,Z6767,Z1504,Z1504⟩,⟨Z2685,Z7674,Z2685,Z2685⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4980,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z973 91),Z5737,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6956,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u65 Z447 65),Z5143,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1138,Z5869,Z1138,Z1138⟩,⟨(R u44 Z2237 44),(R (R Z7270 u104 104) u119 119),(R u44 Z2237 44),(R u44 Z2237 44)⟩,Z3207⟩,⟨⟨Z645,Z5369,Z645,Z645⟩,⟨(R u27 Z1372 27),(R Z6464 u104 104),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2567 u34 34),(R Z7462 u104 104),(R Z2567 u34 34),(R Z2567 u34 34)⟩,Z3394⟩,⟨⟨(R u8 Z779 8),Z5506,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1520,Z6794,Z1520,Z1520⟩,⟨Z2794,(R (R Z7710 u104 104) u119 119),Z2794,Z2794⟩,Z3745⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5017,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1019,Z5775,Z1019,Z1019⟩,⟨(R u44 Z1838 44),(R Z6990 u119 119),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z488,Z5188,Z488,Z488⟩,⟨(R u71 Z1182 71),Z6006,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨Z2374,(R Z7334 u99 99),Z2374,Z2374⟩,Z3266⟩,⟨⟨Z679,Z5401,Z679,Z679⟩,⟨(R u91 Z1393 91),(R Z6618 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2594,(R Z7514 u104 104),Z2594,Z2594⟩,Z3475⟩,⟨⟨Z816,Z5600,Z816,Z816⟩,⟨Z1546,Z6836,Z1546,Z1546⟩,⟨Z2860,(R Z7804 u104 104),Z2860,Z2860⟩,Z3822⟩⟩,⟨⟨⟨(R u8 Z261 8),Z5041,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1039,Z5811,Z1039,Z1039⟩,⟨(R (R Z2112 u97 97) u109 109),Z7026,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u91 Z541 91),Z5313,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1234,(R Z6071 u104 104),Z1234,Z1234⟩,⟨(R u47 Z2438 47),Z7384,(R u47 Z2438 47),(R u47 Z2438 47)⟩,Z3283⟩,⟨⟨Z701,Z5435,Z701,Z701⟩,⟨(R u91 Z1430 91),(R Z6722 u99 99),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2657,(R Z7634 u99 99),Z2657,Z2657⟩,Z3545⟩,⟨⟨Z885,Z5637,Z885,Z885⟩,⟨(R u91 Z1591 91),(R Z6909 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2876,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4947,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z930,Z5721,Z930,Z930⟩,⟨Z1649,(R Z6938 u104 104),Z1649,Z1649⟩,(R u121 Z2933 121)⟩,⟨⟨(R u8 (R Z378 u7 7) 8),Z5100,(R u8 (R Z378 u7 7) 8),(R u8 (R Z378 u7 7) 8)⟩,⟨Z1108,Z5847,Z1108,Z1108⟩,⟨(R u44 Z2224 44),Z7232,(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3192⟩,⟨⟨Z608,Z5348,Z608,Z608⟩,⟨Z1324,(R Z6318 u104 104),Z1324,Z1324⟩,⟨(R (R Z2487 u104 104) u108 108),Z7433,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3317⟩,⟨⟨Z723,Z5478,Z723,Z723⟩,⟨Z1508,Z6773,Z1508,Z1508⟩,⟨Z2690,Z7682,Z2690,Z2690⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4985,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z985,Z5748,Z985,Z985⟩,⟨(R (R Z1787 u33 33) u39 39),(R Z6973 u99 99),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,(R u57 Z2956 57)⟩,⟨⟨Z462,Z5155,Z462,Z462⟩,⟨(R Z1142 u85 85),Z5954,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u44 Z2241 44),(R Z7281 u119 119),(R u44 Z2241 44),(R u44 Z2241 44)⟩,Z3211⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5376,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u91 Z1380 91),(R Z6502 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2574,(R Z7467 u104 104),Z2574,Z2574⟩,Z3413⟩,⟨⟨(R u8 Z786 8),Z5543,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1527,Z6802,Z1527,Z1527⟩,⟨(R (R Z2802 u102 102) u117 117),(R Z7721 u119 119),(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩,Z3753⟩⟩,⟨⟨⟨(R u8 Z160 8),Z5024,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1026,Z5783,Z1026,Z1026⟩,⟨(R u38 (R u37 Z1908 37) 38),(R Z7005 u99 99),(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z498,Z5192,Z498,Z498⟩,⟨(R u8 Z1207 8),Z6038,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R (R Z2379 u102 102) u109 109),Z7340,(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,Z3271⟩,⟨⟨Z683,Z5405,Z683,Z683⟩,⟨(R u27 Z1399 27),(R (R Z6624 u104 104) u119 119),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2642 u119 119),(R Z7533 u99 99),(R Z2642 u119 119),(R Z2642 u119 119)⟩,Z3493⟩,⟨⟨(R Z825 u72 72),Z5606,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1551,(R Z6857 u104 104),Z1551,Z1551⟩,⟨Z2864,(R Z7812 u104 104),Z2864,Z2864⟩,Z3827⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z5052,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u53 53),Z5819,(R (R u21 (R Z1066 u5 5) 21) u53 53),(R (R u21 (R Z1066 u5 5) 21) u53 53)⟩,⟨(R u98 Z2148 98),(R Z7034 u119 119),(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u91 Z550 91),Z5317,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1242,Z6088,Z1242,Z1242⟩,⟨(R u47 (R u44 Z2442 44) 47),(R Z7395 u119 119),(R u47 (R u44 Z2442 44) 47),(R u47 (R u44 Z2442 44) 47)⟩,Z3296⟩,⟨⟨Z705,Z5441,Z705,Z705⟩,⟨Z1470,Z6728,Z1470,Z1470⟩,⟨Z2661,Z7642,Z2661,Z2661⟩,Z3574⟩,⟨⟨Z906,Z5648,Z906,Z906⟩,⟨(R u91 Z1598 91),(R Z6915 u119 119),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2885,Z4906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4953,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z934,Z5728,Z934,Z934⟩,⟨Z1654,(R Z6944 u119 119),Z1654,Z1654⟩,(R u121 Z2937 121)⟩,⟨⟨(R u1 Z415 1),Z5119,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1112,Z5851,Z1112,Z1112⟩,⟨(R u44 Z2229 44),(R Z7240 u104 104),(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3198⟩,⟨⟨(R Z615 u108 108),Z5356,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1350,(R Z6344 u119 119),Z1350,Z1350⟩,⟨(R u121 Z2529 121),Z7440,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3325⟩,⟨⟨Z751,Z5487,Z751,Z751⟩,⟨Z1512,Z6781,Z1512,Z1512⟩,⟨Z2699,Z7686,Z2699,Z2699⟩,Z3645⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z5004,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1002,Z5752,Z1002,Z1002⟩,⟨(R u44 Z1823 44),Z6979,(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u121 Z2976 121)⟩,⟨⟨Z478,Z5168,Z478,Z478⟩,⟨(R Z1146 u85 85),Z5970,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u44 Z2245 44),(R Z7298 u99 99),(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u47 Z3231 47)⟩,⟨⟨Z671,Z5386,Z671,Z671⟩,⟨(R u91 Z1384 91),(R (R Z6572 u99 99) u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2580,Z7483,Z2580,Z2580⟩,Z3437⟩,⟨⟨(R u8 Z797 8),Z5568,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1533,(R Z6821 u104 104),Z1533,Z1533⟩,⟨Z2811,(R (R Z7770 u99 99) u104 104),Z2811,Z2811⟩,Z3763⟩⟩,⟨⟨⟨Z182,Z5031,Z182,Z182⟩,⟨Z1030,Z5787,Z1030,Z1030⟩,⟨(R u38 (R u37 Z1915 37) 38),(R Z7010 u104 104),(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,(R u44 Z3066 44)⟩,⟨⟨Z506,Z5243,Z506,Z506⟩,⟨(R u8 Z1215 8),Z6054,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u47 Z2401 47),(R Z7351 u119 119),(R u47 Z2401 47),(R u47 Z2401 47)⟩,Z3275⟩,⟨⟨Z688,Z5413,Z688,Z688⟩,⟨(R u91 Z1422 91),Z6690,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2648,(R Z7543 u104 104),Z2648,Z2648⟩,Z3510⟩,⟨⟨(R Z829 u72 72),Z5627,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1565 27),(R Z6862 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2868,(R Z7816 u104 104),Z2868,Z2868⟩,Z3841⟩⟩,⟨⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),Z5077,(R (R u71 (R Z347 u69 69) 71) u72 72),(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨(R u21 Z1096 21),Z5824,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u98 Z2161 98),(R Z7180 u104 104),(R u98 Z2161 98),(R u98 Z2161 98)⟩,(R (R Z3155 u109 109) u117 117)⟩,⟨⟨(R u91 Z558 91),Z5324,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1252 u72 72),Z6100,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u44 Z2446 44),(R Z7403 u104 104),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3302⟩,⟨⟨Z709,Z5456,Z709,Z709⟩,⟨(R Z1495 u85 85),Z6749,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2665,(R Z7657 u99 99),Z2665,Z2665⟩,Z3589⟩,⟨⟨Z913,Z5661,Z913,Z913⟩,⟨Z1622,Z6921,Z1622,Z1622⟩,Z2903,Z4912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4935,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z921,Z5692,Z921,Z921⟩,⟨Z1635,Z6929,Z1635,Z1635⟩,(R (R Z2910 u104 104) u119 119)⟩,⟨⟨(R u8 Z368 8),Z5086,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u21 Z1101 21),Z5832,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u47 (R u44 Z2175 44) 47),Z7199,(R u47 (R u44 Z2175 44) 47),(R u47 (R u44 Z2175 44) 47)⟩,Z3173⟩,⟨⟨(R u44 Z580 44),Z5337,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6261 u104 104),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2453 44),Z7423,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3308⟩,⟨⟨Z714,Z5462,Z714,Z714⟩,⟨Z1501,Z6758,Z1501,Z1501⟩,⟨Z2676,(R Z7664 u104 104),Z2676,Z2676⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4962,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z967 91),Z5734,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),(R Z6951 u104 104),(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z437 65),Z5134,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1135,Z5863,Z1135,Z1135⟩,⟨(R u44 Z2234 44),(R Z7266 u104 104),(R u44 Z2234 44),(R u44 Z2234 44)⟩,Z3203⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z5364,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨Z1357,Z6390,Z1357,Z1357⟩,⟨Z2559,(R Z7455 u99 99),Z2559,Z2559⟩,Z3352⟩,⟨⟨(R u71 Z764 71),Z5503,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1517,Z6789,Z1517,Z1517⟩,⟨(R Z2775 u53 53),(R Z7706 u104 104),(R Z2775 u53 53),(R Z2775 u53 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5014,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1014,Z5765,Z1014,Z1014⟩,⟨Z1828,Z6986,Z1828,Z1828⟩,(R u121 Z2981 121)⟩,⟨⟨Z484,Z5179,Z484,Z484⟩,⟨(R u21 Z1163 21),(R Z5994 u99 99),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2367,Z7308,Z2367,Z2367⟩,(R (R Z3263 u111 111) u119 119)⟩,⟨⟨Z676,Z5394,Z676,Z676⟩,⟨(R u91 Z1390 91),(R Z6614 u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u98 Z2586 98),Z7506,(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3447⟩,⟨⟨Z810,Z5594,Z810,Z810⟩,⟨Z1542,Z6828,Z1542,Z1542⟩,⟨(R (R Z2830 u39 39) u53 53),(R Z7784 u99 99),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩,Z3814⟩⟩,⟨⟨⟨Z191,Z5037,Z191,Z191⟩,⟨Z1035,Z5798,Z1035,Z1035⟩,⟨(R u121 Z2093 121),Z7023,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R Z3099 u108 108)⟩,⟨⟨Z511,Z5303,Z511,Z511⟩,⟨Z1229,(R Z6068 u99 99),Z1229,Z1229⟩,⟨(R u47 (R (R Z2408 u39 39) u45 45) 47),(R Z7374 u104 104),(R u47 (R (R Z2408 u39 39) u45 45) 47),(R u47 (R (R Z2408 u39 39) u45 45) 47)⟩,Z3280⟩,⟨⟨Z698,Z5427,Z698,Z698⟩,⟨(R u91 Z1427 91),Z6717,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2654,(R Z7555 u119 119),Z2654,Z2654⟩,Z3524⟩,⟨⟨(R u65 Z866 65),Z5634,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1585 91),Z6905,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2873,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4941,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z926,Z5712,Z926,Z926⟩,⟨Z1646,Z6934,Z1646,Z1646⟩,(R u121 Z2930 121)⟩,⟨⟨(R u8 Z372 8),Z5092,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u21 Z1105 21),Z5842,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R Z2219 u108 108) u111 111),Z7227,(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,Z3181⟩,⟨⟨Z596,Z5341,Z596,Z596⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6282,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R (R Z2482 u104 104) u108 108) u111 111),Z7430,(R (R (R Z2482 u104 104) u108 108) u111 111),(R (R (R Z2482 u104 104) u108 108) u111 111)⟩,Z3313⟩,⟨⟨Z718,Z5470,Z718,Z718⟩,⟨Z1505,Z6768,Z1505,Z1505⟩,⟨Z2686,Z7675,Z2686,Z2686⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4981,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z977 91),Z5739,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R Z6957 u119 119),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u65 Z450 65),Z5144,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1139,Z5870,Z1139,Z1139⟩,⟨(R u44 Z2238 44),(R Z7271 u104 104),(R u44 Z2238 44),(R u44 Z2238 44)⟩,Z3208⟩,⟨⟨Z647,Z5370,Z647,Z647⟩,⟨(R u27 Z1377 27),Z6470,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2568,(R Z7464 u104 104),Z2568,Z2568⟩,Z3397⟩,⟨⟨(R u8 Z782 8),Z5507,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1521,(R Z6797 u99 99),Z1521,Z1521⟩,⟨Z2797,(R Z7711 u104 104),Z2797,Z2797⟩,Z3747⟩⟩,⟨⟨⟨Z141,Z5018,Z141,Z141⟩,⟨Z1021,Z5776,Z1021,Z1021⟩,⟨(R u98 Z1860 98),Z6991,(R u98 Z1860 98),(R u98 Z1860 98)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z492,Z5189,Z492,Z492⟩,⟨(R (R Z1196 u85 85) u119 119),Z6014,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R (R Z2376 u102 102) u109 109),(R Z7335 u104 104),(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,Z3268⟩,⟨⟨Z680,Z5402,Z680,Z680⟩,⟨(R u27 Z1396 27),(R Z6619 u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2600,Z7516,Z2600,Z2600⟩,Z3488⟩,⟨⟨Z819,Z5601,Z819,Z819⟩,⟨Z1547,Z6838,Z1547,Z1547⟩,⟨Z2861,(R Z7805 u104 104),Z2861,Z2861⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5047,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1040,Z5813,Z1040,Z1040⟩,⟨Z2117,Z7031,Z2117,Z2117⟩,(R Z3103 u108 108)⟩,⟨⟨(R u91 Z544 91),Z5314,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1236,(R Z6072 u104 104),Z1236,Z1236⟩,⟨(R u47 Z2439 47),Z7385,(R u47 Z2439 47),(R u47 Z2439 47)⟩,Z3284⟩,⟨⟨Z702,Z5436,Z702,Z702⟩,⟨Z1447,(R Z6723 u104 104),Z1447,Z1447⟩,⟨Z2658,(R Z7635 u104 104),Z2658,Z2658⟩,Z3564⟩,⟨⟨Z898,Z5643,Z898,Z898⟩,⟨(R u91 Z1592 91),Z6911,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2877,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4948,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z931,Z5722,Z931,Z931⟩,⟨Z1651,Z6940,Z1651,Z1651⟩,(R u121 Z2934 121)⟩,⟨⟨Z406,Z5115,Z406,Z406⟩,⟨Z1109,Z5848,Z1109,Z1109⟩,⟨(R u44 Z2226 44),Z7235,(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3193⟩,⟨⟨Z612,Z5349,Z612,Z612⟩,⟨Z1325,(R Z6320 u104 104),Z1325,Z1325⟩,⟨(R (R Z2511 u33 33) u53 53),(R Z7435 u99 99),(R (R Z2511 u33 33) u53 53),(R (R Z2511 u33 33) u53 53)⟩,Z3319⟩,⟨⟨Z724,Z5481,Z724,Z724⟩,⟨Z1509,Z6776,Z1509,Z1509⟩,⟨Z2692,(R Z7683 u119 119),Z2692,Z2692⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4987,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z989,Z5749,Z989,Z989⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z6974 u104 104),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R u121 Z2973 121)⟩,⟨⟨Z471,Z5158,Z471,Z471⟩,⟨(R Z1143 u85 85),Z5956,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u44 Z2242 44),(R Z7290 u119 119),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u47 Z3219 47)⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5377,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u91 Z1381 91),(R Z6504 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u98 Z2577 98),Z7475,(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3415⟩,⟨⟨(R u8 Z792 8),Z5546,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1528,Z6803,Z1528,Z1528⟩,⟨(R (R Z2803 u102 102) u117 117),Z7722,(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩,Z3754⟩⟩,⟨⟨⟨Z165,Z5025,Z165,Z165⟩,⟨Z1027,Z5784,Z1027,Z1027⟩,⟨(R u38 (R u37 Z1909 37) 38),(R Z7006 u99 99),(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z499,Z5206,Z499,Z499⟩,⟨Z1208,Z6042,Z1208,Z1208⟩,⟨(R (R Z2380 u102 102) u109 109),(R Z7341 u119 119),(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,Z3272⟩,⟨⟨Z684,Z5408,Z684,Z684⟩,⟨(R u27 Z1400 27),(R Z6626 u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R Z2645 u99 99) u119 119),(R Z7536 u99 99),(R (R Z2645 u99 99) u119 119),(R (R Z2645 u99 99) u119 119)⟩,Z3495⟩,⟨⟨Z826,Z5621,Z826,Z826⟩,⟨Z1552,(R Z6859 u104 104),Z1552,Z1552⟩,⟨Z2865,(R (R Z7813 u104 104) u119 119),Z2865,Z2865⟩,Z3828⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z5053,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u53 53),Z5820,(R (R u21 (R Z1067 u5 5) 21) u53 53),(R (R u21 (R Z1067 u5 5) 21) u53 53)⟩,⟨Z2150,Z7035,Z2150,Z2150⟩,(R u121 Z3132 121)⟩,⟨⟨(R u91 Z554 91),Z5319,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1248 u72 72),Z6090,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u47 Z2443 47),Z7399,(R u47 Z2443 47),(R u47 Z2443 47)⟩,Z3299⟩,⟨⟨Z706,Z5443,Z706,Z706⟩,⟨Z1477,(R Z6729 u119 119),Z1477,Z1477⟩,⟨Z2662,(R (R Z7652 u99 99) u104 104),Z2662,Z2662⟩,Z3575⟩,⟨⟨Z908,Z5649,Z908,Z908⟩,⟨Z1606,Z6916,Z1606,Z1606⟩,Z2896,Z4908⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z4957,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z935,Z5729,Z935,Z935⟩,⟨Z1656,Z6945,Z1656,Z1656⟩,(R u121 Z2938 121)⟩,⟨⟨(R u1 Z417 1),Z5123,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1113,Z5852,Z1113,Z1113⟩,⟨(R u44 Z2230 44),Z7244,(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3199⟩,⟨⟨(R Z616 u108 108),Z5360,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1351,Z6354,Z1351,Z1351⟩,⟨(R (R Z2537 u97 97) u117 117),Z7441,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3326⟩,⟨⟨(R u71 Z752 71),Z5490,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1513,Z6782,Z1513,Z1513⟩,⟨Z2753,(R Z7687 u119 119),Z2753,Z2753⟩,Z3647⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z5005,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1003,Z5757,Z1003,Z1003⟩,⟨Z1824,(R Z6980 u119 119),Z1824,Z1824⟩,(R u121 Z2977 121)⟩,⟨⟨Z480,Z5173,Z480,Z480⟩,⟨Z1147,Z5974,Z1147,Z1147⟩,⟨(R u44 Z2248 44),(R Z7299 u104 104),(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R (R Z3258 u111 111) u119 119)⟩,⟨⟨Z672,Z5390,Z672,Z672⟩,⟨(R u91 Z1385 91),(R Z6605 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u98 Z2581 98),(R Z7484 u119 119),(R u98 Z2581 98),(R u98 Z2581 98)⟩,Z3441⟩,⟨⟨Z800,Z5571,Z800,Z800⟩,⟨Z1535,Z6823,Z1535,Z1535⟩,⟨Z2815,(R (R Z7772 u99 99) u104 104),Z2815,Z2815⟩,Z3773⟩⟩,⟨⟨⟨Z187,Z5032,Z187,Z187⟩,⟨Z1031,Z5788,Z1031,Z1031⟩,⟨(R u38 (R u8 Z2026 8) 38),(R Z7012 u104 104),(R u38 (R u8 Z2026 8) 38),(R u38 (R u8 Z2026 8) 38)⟩,(R u44 Z3069 44)⟩,⟨⟨Z507,Z5266,Z507,Z507⟩,⟨(R u8 Z1218 8),Z6056,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u47 (R (R Z2403 u39 39) u45 45) 47),(R (R Z7362 u99 99) u104 104),(R u47 (R (R Z2403 u39 39) u45 45) 47),(R u47 (R (R Z2403 u39 39) u45 45) 47)⟩,Z3276⟩,⟨⟨Z689,Z5414,Z689,Z689⟩,⟨(R u91 Z1423 91),(R Z6696 u119 119),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2649,(R (R Z7544 u104 104) u119 119),Z2649,Z2649⟩,Z3517⟩,⟨⟨Z830,Z5628,Z830,Z830⟩,⟨(R u27 Z1566 27),Z6871,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2869,(R (R Z7817 u104 104) u119 119),Z2869,Z2869⟩,Z3854⟩⟩,⟨⟨⟨(R u8 Z364 8),Z5078,(R u8 Z364 8),(R u8 Z364 8)⟩,⟨(R u21 Z1097 21),Z5828,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z2162,Z7190,Z2162,Z2162⟩,Z3158⟩,⟨⟨Z560,Z5325,Z560,Z560⟩,⟨(R Z1253 u72 72),Z6186,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u44 Z2447 44),Z7405,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3303⟩,⟨⟨Z710,Z5457,Z710,Z710⟩,⟨Z1496,Z6752,Z1496,Z1496⟩,⟨Z2666,(R (R Z7658 u99 99) u119 119),Z2666,Z2666⟩,Z3593⟩,⟨⟨Z914,Z5680,Z914,Z914⟩,⟨Z1623,(R Z6923 u99 99),Z1623,Z1623⟩,(R (R Z2906 u104 104) u119 119),Z4913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4938,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z922,Z5703,Z922,Z922⟩,⟨Z1640,(R Z6930 u119 119),Z1640,Z1640⟩,(R u57 Z2916 57)⟩,⟨⟨(R u8 Z369 8),Z5089,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u21 Z1102 21),Z5833,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u44 Z2179 44),(R Z7200 u119 119),(R u44 Z2179 44),(R u44 Z2179 44)⟩,Z3174⟩,⟨⟨(R u44 Z583 44),Z5338,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6262 u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2454 44),(R Z7425 u99 99),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3310⟩,⟨⟨Z715,Z5463,Z715,Z715⟩,⟨Z1502,Z6761,Z1502,Z1502⟩,⟨Z2677,(R (R Z7665 u104 104) u119 119),Z2677,Z2677⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4963,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z970 91),Z5735,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6953,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z441 65),Z5138,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1136,Z5864,Z1136,Z1136⟩,⟨(R u44 Z2235 44),(R Z7268 u104 104),(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3204⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z5365,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨Z1358,Z6450,Z1358,Z1358⟩,⟨(R Z2562 u34 34),(R Z7458 u99 99),(R Z2562 u34 34),(R Z2562 u34 34)⟩,Z3353⟩,⟨⟨(R Z773 u111 111),Z5504,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1518,Z6790,Z1518,Z1518⟩,⟨Z2790,(R Z7708 u104 104),Z2790,Z2790⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5015,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1016,Z5770,Z1016,Z1016⟩,⟨(R u44 Z1835 44),Z6988,(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R u121 Z2982 121)⟩,⟨⟨Z485,Z5183,Z485,Z485⟩,⟨(R Z1173 u7 7),(R Z5998 u104 104),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z2368,(R Z7312 u104 104),Z2368,Z2368⟩,Z3264⟩,⟨⟨Z677,Z5399,Z677,Z677⟩,⟨(R u91 Z1391 91),(R Z6616 u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u98 Z2587 98),Z7508,(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3449⟩,⟨⟨Z813,Z5596,Z813,Z813⟩,⟨Z1543,(R Z6831 u104 104),Z1543,Z1543⟩,⟨(R (R Z2832 u39 39) u53 53),(R Z7791 u99 99),(R (R Z2832 u39 39) u53 53),(R (R Z2832 u39 39) u53 53)⟩,Z3820⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5038,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1037,Z5799,Z1037,Z1037⟩,⟨(R u121 Z2100 121),Z7024,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3100⟩,⟨⟨(R u27 Z522 27),Z5308,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1231,(R Z6069 u104 104),Z1231,Z1231⟩,⟨Z2435,(R (R Z7375 u104 104) u119 119),Z2435,Z2435⟩,Z3281⟩,⟨⟨Z699,Z5431,Z699,Z699⟩,⟨(R u91 Z1428 91),Z6719,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2655,Z7561,Z2655,Z2655⟩,Z3525⟩,⟨⟨(R Z878 u85 85),Z5635,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1586 91),Z6906,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2874,Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4942,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z927,Z5717,Z927,Z927⟩,⟨Z1647,Z6935,Z1647,Z1647⟩,(R u121 Z2931 121)⟩,⟨⟨(R u8 Z373 8),Z5094,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1106,Z5843,Z1106,Z1106⟩,⟨(R (R Z2220 u99 99) u108 108),(R Z7229 u99 99),(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,Z3186⟩,⟨⟨Z602,Z5344,Z602,Z602⟩,⟨Z1307,Z6302,Z1307,Z1307⟩,⟨(R (R (R Z2483 u104 104) u108 108) u111 111),Z7431,(R (R (R Z2483 u104 104) u108 108) u111 111),(R (R (R Z2483 u104 104) u108 108) u111 111)⟩,Z3315⟩,⟨⟨Z720,Z5473,Z720,Z720⟩,⟨Z1506,(R Z6770 u99 99),Z1506,Z1506⟩,⟨Z2687,(R Z7676 u119 119),Z2687,Z2687⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4983,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z980 91),Z5743,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1773,Z6958,Z1773,Z1773⟩,(R u57 Z2951 57)⟩,⟨⟨Z455,Z5153,Z455,Z455⟩,⟨Z1140,Z5871,Z1140,Z1140⟩,⟨(R u44 Z2239 44),Z7279,(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3209⟩,⟨⟨Z650,Z5371,Z650,Z650⟩,⟨(R u91 Z1378 91),Z6478,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u98 Z2570 98),(R Z7465 u104 104),(R u98 Z2570 98),(R u98 Z2570 98)⟩,Z3403⟩,⟨⟨Z783,Z5508,Z783,Z783⟩,⟨Z1524,(R Z6798 u104 104),Z1524,Z1524⟩,⟨(R (R Z2800 u102 102) u117 117),Z7719,(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩,Z3750⟩⟩,⟨⟨⟨Z149,Z5021,Z149,Z149⟩,⟨Z1022,Z5779,Z1022,Z1022⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R Z7001 u99 99) u104 104),(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z496,Z5190,Z496,Z496⟩,⟨Z1201,Z6018,Z1201,Z1201⟩,⟨(R (R Z2377 u102 102) u109 109),Z7337,(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,Z3269⟩,⟨⟨Z681,Z5403,Z681,Z681⟩,⟨(R u27 Z1397 27),(R Z6620 u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2606,(R Z7520 u119 119),Z2606,Z2606⟩,Z3489⟩,⟨⟨Z822,Z5603,Z822,Z822⟩,⟨Z1549,(R (R Z6848 u99 99) u104 104),Z1549,Z1549⟩,⟨Z2862,(R (R Z7806 u104 104) u119 119),Z2862,Z2862⟩,Z3824⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z5048,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1041,Z5817,Z1041,Z1041⟩,⟨(R u44 Z2121 44),(R Z7032 u119 119),(R u44 Z2121 44),(R u44 Z2121 44)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u91 Z546 91),Z5315,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1238,Z6078,Z1238,Z1238⟩,⟨(R u47 (R u44 Z2440 44) 47),(R Z7386 u119 119),(R u47 (R u44 Z2440 44) 47),(R u47 (R u44 Z2440 44) 47)⟩,Z3290⟩,⟨⟨Z703,Z5438,Z703,Z703⟩,⟨(R u21 Z1455 21),Z6725,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2659,Z7637,Z2659,Z2659⟩,Z3569⟩,⟨⟨Z901,Z5645,Z901,Z901⟩,⟨(R u91 Z1596 91),Z6913,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2878,Z3890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4949,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z932,Z5725,Z932,Z932⟩,⟨Z1652,Z6942,Z1652,Z1652⟩,(R u121 Z2935 121)⟩,⟨⟨(R u1 Z408 1),Z5116,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1110,Z5849,Z1110,Z1110⟩,⟨(R u44 Z2227 44),(R Z7236 u119 119),(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3194⟩,⟨⟨(R Z613 u108 108),Z5350,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1330,Z6338,Z1330,Z1330⟩,⟨(R u121 Z2516 121),(R Z7436 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3321⟩,⟨⟨Z727,Z5484,Z727,Z727⟩,⟨Z1510,(R Z6777 u119 119),Z1510,Z1510⟩,⟨Z2693,Z7684,Z2693,Z2693⟩,Z3642⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4989,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z992,Z5750,Z992,Z992⟩,⟨(R (R Z1791 u33 33) u39 39),Z6976,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,(R u121 Z2974 121)⟩,⟨⟨Z472,Z5161,Z472,Z472⟩,⟨(R Z1144 u85 85),Z5962,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u44 Z2243 44),Z7293,(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u47 Z3221 47)⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z5378,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u91 Z1382 91),Z6522,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2578,Z7476,Z2578,Z2578⟩,Z3417⟩,⟨⟨(R u8 Z794 8),Z5559,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1530,Z6818,Z1530,Z1530⟩,⟨(R (R Z2804 u102 102) u117 117),Z7727,(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩,Z3756⟩⟩,⟨⟨⟨Z175,Z5026,Z175,Z175⟩,⟨Z1028,Z5785,Z1028,Z1028⟩,⟨(R u38 (R u37 Z1913 37) 38),(R (R Z7007 u99 99) u119 119),(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z501,Z5217,Z501,Z501⟩,⟨(R u8 Z1209 8),Z6044,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u47 Z2389 47),Z7342,(R u47 Z2389 47),(R u47 Z2389 47)⟩,Z3273⟩,⟨⟨Z685,Z5409,Z685,Z685⟩,⟨(R u27 Z1403 27),(R Z6628 u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R Z2646 u99 99) u119 119),(R Z7540 u104 104),(R (R Z2646 u99 99) u119 119),(R (R Z2646 u99 99) u119 119)⟩,Z3508⟩,⟨⟨(R Z827 u72 72),Z5625,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1558 27),(R Z6860 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2866,(R Z7814 u104 104),Z2866,Z2866⟩,Z3835⟩⟩,⟨⟨⟨(R u71 Z343 71),Z5075,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u53 53),Z5822,(R (R u21 (R Z1068 u5 5) 21) u53 53),(R (R u21 (R Z1068 u5 5) 21) u53 53)⟩,⟨(R u98 Z2152 98),(R Z7036 u119 119),(R u98 Z2152 98),(R u98 Z2152 98)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u91 Z555 91),Z5320,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1249,Z6092,Z1249,Z1249⟩,⟨(R u47 Z2444 47),Z7400,(R u47 Z2444 47),(R u47 Z2444 47)⟩,Z3300⟩,⟨⟨Z707,Z5450,Z707,Z707⟩,⟨Z1483,Z6730,Z1483,Z1483⟩,⟨Z2663,(R Z7654 u99 99),Z2663,Z2663⟩,Z3578⟩,⟨⟨Z909,Z5655,Z909,Z909⟩,⟨Z1620,Z6917,Z1620,Z1620⟩,Z2898,Z4910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4958,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z936,Z5730,Z936,Z936⟩,⟨Z1657,Z6947,Z1657,Z1657⟩,(R u121 Z2939 121)⟩,⟨⟨(R u1 Z424 1),Z5124,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1132,Z5853,Z1132,Z1132⟩,⟨(R u44 Z2231 44),(R (R Z7257 u99 99) u104 104),(R u44 Z2231 44),(R u44 Z2231 44)⟩,Z3200⟩,⟨⟨(R Z617 u108 108),Z5361,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1354,(R Z6369 u104 104),Z1354,Z1354⟩,⟨Z2541,(R Z7442 u119 119),Z2541,Z2541⟩,Z3327⟩,⟨⟨(R u71 Z755 71),Z5491,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1514,(R Z6784 u99 99),Z1514,Z1514⟩,⟨(R u38 Z2767 38),(R (R Z7697 u99 99) u104 104),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3649⟩⟩,⟨⟨⟨Z88,Z5008,Z88,Z88⟩,⟨Z1005,Z5761,Z1005,Z1005⟩,⟨Z1825,Z6981,Z1825,Z1825⟩,(R u121 Z2978 121)⟩,⟨⟨Z481,Z5174,Z481,Z481⟩,⟨Z1148,Z5982,Z1148,Z1148⟩,⟨Z2329,Z7303,Z2329,Z2329⟩,(R Z3259 u119 119)⟩,⟨⟨Z673,Z5391,Z673,Z673⟩,⟨(R u91 Z1387 91),(R Z6606 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u98 Z2583 98),(R Z7486 u119 119),(R u98 Z2583 98),(R u98 Z2583 98)⟩,Z3443⟩,⟨⟨Z804,Z5577,Z804,Z804⟩,⟨Z1539,Z6825,Z1539,Z1539⟩,⟨Z2824,(R (R Z7773 u99 99) u104 104),Z2824,Z2824⟩,Z3776⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5033,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1032,Z5789,Z1032,Z1032⟩,⟨(R u38 (R u8 Z2027 8) 38),(R Z7013 u104 104),(R u38 (R u8 Z2027 8) 38),(R u38 (R u8 Z2027 8) 38)⟩,(R u44 Z3072 44)⟩,⟨⟨Z508,Z5285,Z508,Z508⟩,⟨(R u8 Z1221 8),Z6058,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u47 (R (R Z2404 u39 39) u45 45) 47),(R Z7364 u99 99),(R u47 (R (R Z2404 u39 39) u45 45) 47),(R u47 (R (R Z2404 u39 39) u45 45) 47)⟩,Z3277⟩,⟨⟨Z690,Z5415,Z690,Z690⟩,⟨(R u91 Z1424 91),(R Z6704 u119 119),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2651,(R Z7545 u104 104),Z2651,Z2651⟩,Z3519⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5629,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1571 27),(R Z6879 u119 119),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2870,Z7837,Z2870,Z2870⟩,Z3858⟩⟩,⟨⟨⟨(R u8 Z365 8),Z5081,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u21 Z1098 21),Z5829,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u98 Z2163 98),(R Z7193 u99 99),(R u98 Z2163 98),(R u98 Z2163 98)⟩,Z3167⟩,⟨⟨Z565,Z5329,Z565,Z565⟩,⟨Z1254,(R Z6202 u104 104),Z1254,Z1254⟩,⟨(R u44 Z2448 44),Z7407,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3304⟩,⟨⟨Z711,Z5459,Z711,Z711⟩,⟨(R Z1498 u85 85),Z6753,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2667,(R Z7659 u99 99),Z2667,Z2667⟩,Z3595⟩,⟨⟨Z916,Z5682,Z916,Z916⟩,⟨Z1626,(R Z6924 u104 104),Z1626,Z1626⟩,(R Z2907 u119 119),Z4914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4939,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z924,Z5704,Z924,Z924⟩,⟨Z1643,Z6931,Z1643,Z1643⟩,(R u57 Z2923 57)⟩,⟨⟨(R u8 Z370 8),Z5090,(R u8 Z370 8),(R u8 Z370 8)⟩,⟨(R u21 Z1103 21),Z5834,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u47 Z2188 47),(R Z7207 u104 104),(R u47 Z2188 47),(R u47 Z2188 47)⟩,Z3178⟩,⟨⟨Z586,Z5339,Z586,Z586⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6263 u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2455,(R Z7426 u104 104),Z2455,Z2455⟩,Z3311⟩,⟨⟨Z716,Z5468,Z716,Z716⟩,⟨Z1503,Z6764,Z1503,Z1503⟩,⟨Z2680,(R Z7666 u104 104),Z2680,Z2680⟩,Z3604⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4979,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z971 91),Z5736,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z6955,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z443 65),Z5139,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1137,Z5865,Z1137,Z1137⟩,⟨(R u44 Z2236 44),(R Z7269 u104 104),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3206⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z5366,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u27 Z1365 27),(R Z6462 u104 104),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2564 u34 34),(R (R Z7459 u99 99) u119 119),(R Z2564 u34 34),(R Z2564 u34 34)⟩,Z3359⟩,⟨⟨Z777,Z5505,Z777,Z777⟩,⟨Z1519,(R Z6791 u119 119),Z1519,Z1519⟩,⟨Z2792,(R Z7709 u104 104),Z2792,Z2792⟩,Z3742⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5016,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1018,Z5773,Z1018,Z1018⟩,⟨Z1837,Z6989,Z1837,Z1837⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z486,Z5187,Z486,Z486⟩,⟨(R u71 Z1180 71),(R Z6000 u104 104),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z2371,Z7332,Z2371,Z2371⟩,Z3265⟩,⟨⟨Z678,Z5400,Z678,Z678⟩,⟨(R u91 Z1392 91),(R Z6617 u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2589,Z7509,Z2589,Z2589⟩,Z3456⟩,⟨⟨Z815,Z5599,Z815,Z815⟩,⟨Z1545,Z6833,Z1545,Z1545⟩,⟨Z2859,(R (R Z7794 u99 99) u119 119),Z2859,Z2859⟩,Z3821⟩⟩,⟨⟨⟨Z247,Z5039,Z247,Z247⟩,⟨Z1038,Z5808,Z1038,Z1038⟩,⟨(R u121 Z2106 121),(R Z7025 u119 119),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u27 Z528 27),Z5309,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1232,(R Z6070 u104 104),Z1232,Z1232⟩,⟨(R u47 (R u44 Z2436 44) 47),(R Z7376 u104 104),(R u47 (R u44 Z2436 44) 47),(R u47 (R u44 Z2436 44) 47)⟩,Z3282⟩,⟨⟨Z700,Z5432,Z700,Z700⟩,⟨(R u91 Z1429 91),Z6720,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2656,(R Z7564 u119 119),Z2656,Z2656⟩,Z3536⟩,⟨⟨Z883,Z5636,Z883,Z883⟩,⟨(R u91 Z1590 91),(R Z6908 u99 99),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2875,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4943,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z929,Z5718,Z929,Z929⟩,⟨Z1648,(R Z6937 u99 99),Z1648,Z1648⟩,(R u121 Z2932 121)⟩,⟨⟨(R u8 (R Z374 u7 7) 8),Z5098,(R u8 (R Z374 u7 7) 8),(R u8 (R Z374 u7 7) 8)⟩,⟨Z1107,Z5844,Z1107,Z1107⟩,⟨(R (R (R Z2221 u99 99) u108 108) u111 111),(R Z7230 u104 104),(R (R (R Z2221 u99 99) u108 108) u111 111),(R (R (R Z2221 u99 99) u108 108) u111 111)⟩,Z3187⟩,⟨⟨Z605,Z5345,Z605,Z605⟩,⟨Z1321,(R Z6316 u99 99),Z1321,Z1321⟩,⟨(R (R (R Z2486 u104 104) u108 108) u111 111),(R Z7432 u119 119),(R (R (R Z2486 u104 104) u108 108) u111 111),(R (R (R Z2486 u104 104) u108 108) u111 111)⟩,Z3316⟩,⟨⟨Z722,Z5477,Z722,Z722⟩,⟨Z1507,(R Z6771 u104 104),Z1507,Z1507⟩,⟨Z2688,Z7677,Z2688,Z2688⟩,Z3616⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4984,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u91 Z982 91),Z5747,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1786 u33 33) u39 39),Z6971,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,(R u57 Z2953 57)⟩,⟨⟨Z459,Z5154,Z459,Z459⟩,⟨Z1141,Z5872,Z1141,Z1141⟩,⟨(R u44 Z2240 44),Z7280,(R u44 Z2240 44),(R u44 Z2240 44)⟩,Z3210⟩,⟨⟨(R Z665 u69 69),Z5372,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1379 91),Z6482,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u98 Z2573 98),(R (R Z7466 u104 104) u119 119),(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3412⟩,⟨⟨(R u8 Z785 8),Z5538,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1526,Z6800,Z1526,Z1526⟩,⟨(R Z2801 u117 117),Z7720,(R Z2801 u117 117),(R Z2801 u117 117)⟩,Z3752⟩⟩,⟨⟨⟨(R u8 Z158 8),Z5022,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1025,Z5780,Z1025,Z1025⟩,⟨(R u38 (R u37 Z1907 37) 38),(R Z7003 u99 99),(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z497,Z5191,Z497,Z497⟩,⟨Z1206,Z6034,Z1206,Z1206⟩,⟨(R Z2378 u109 109),Z7339,(R Z2378 u109 109),(R Z2378 u109 109)⟩,Z3270⟩,⟨⟨Z682,Z5404,Z682,Z682⟩,⟨(R u27 Z1398 27),(R (R Z6622 u104 104) u119 119),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2641 u99 99) u119 119),(R (R Z7531 u99 99) u104 104),(R (R Z2641 u99 99) u119 119),(R (R Z2641 u99 99) u119 119)⟩,Z3491⟩,⟨⟨(R Z824 u72 72),Z5604,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1550,(R Z6850 u99 99),Z1550,Z1550⟩,⟨Z2863,(R Z7807 u104 104),Z2863,Z2863⟩,Z3825⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z5051,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u53 53),Z5818,(R (R u21 (R Z1065 u5 5) 21) u53 53),(R (R u21 (R Z1065 u5 5) 21) u53 53)⟩,⟨(R u44 Z2130 44),Z7033,(R u44 Z2130 44),(R u44 Z2130 44)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u91 Z548 91),Z5316,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1240,Z6086,Z1240,Z1240⟩,⟨(R u47 (R u44 Z2441 44) 47),Z7392,(R u47 (R u44 Z2441 44) 47),(R u47 (R u44 Z2441 44) 47)⟩,Z3292⟩,⟨⟨Z704,Z5439,Z704,Z704⟩,⟨(R u21 Z1456 21),Z6727,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2660,Z7640,Z2660,Z2660⟩,Z3572⟩,⟨⟨Z904,Z5647,Z904,Z904⟩,⟨(R u91 Z1597 91),Z6914,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2879,Z3892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4951,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z933,Z5727,Z933,Z933⟩,⟨Z1653,Z6943,Z1653,Z1653⟩,(R u121 Z2936 121)⟩,⟨⟨(R u1 Z411 1),Z5117,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1111,Z5850,Z1111,Z1111⟩,⟨(R u44 Z2228 44),Z7237,(R u44 Z2228 44),(R u44 Z2228 44)⟩,Z3196⟩,⟨⟨(R Z614 u108 108),Z5352,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1344,Z6340,Z1344,Z1344⟩,⟨(R u121 Z2523 121),Z7438,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3323⟩,⟨⟨(R u47 Z728 47),Z5485,(R u47 Z728 47),(R u47 Z728 47)⟩,⟨Z1511,Z6779,Z1511,Z1511⟩,⟨Z2695,(R Z7685 u119 119),Z2695,Z2695⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5003,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1001,Z5751,Z1001,Z1001⟩,⟨Z1818,Z6978,Z1818,Z1818⟩,(R u121 Z2975 121)⟩,⟨⟨Z475,Z5167,Z475,Z475⟩,⟨(R Z1145 u85 85),Z5966,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u44 Z2244 44),Z7295,(R u44 Z2244 44),(R u44 Z2244 44)⟩,(R u47 Z3225 47)⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5379,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1383 91),(R (R Z6570 u99 99) u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u98 Z2579 98),(R Z7477 u119 119),(R u98 Z2579 98),(R u98 Z2579 98)⟩,Z3418⟩,⟨⟨(R u8 Z795 8),Z5562,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1531,(R Z6820 u99 99),Z1531,Z1531⟩,⟨(R Z2805 u102 102),Z7731,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3757⟩⟩,⟨⟨⟨Z181,Z5029,Z181,Z181⟩,⟨Z1029,Z5786,Z1029,Z1029⟩,⟨(R u38 (R u37 Z1914 37) 38),(R Z7008 u99 99),(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,Z3052⟩,⟨⟨Z504,Z5218,Z504,Z504⟩,⟨(R u8 Z1213 8),Z6046,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u47 Z2392 47),(R Z7345 u104 104),(R u47 Z2392 47),(R u47 Z2392 47)⟩,Z3274⟩,⟨⟨Z687,Z5412,Z687,Z687⟩,⟨(R u91 Z1421 91),Z6662,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2647,(R Z7542 u104 104),Z2647,Z2647⟩,Z3509⟩,⟨⟨(R Z828 u72 72),Z5626,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1559 27),(R (R Z6861 u104 104) u119 119),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2867,(R (R Z7815 u104 104) u119 119),Z2867,Z2867⟩,Z3837⟩⟩,⟨⟨⟨(R u103 (R u71 Z346 71) 103),Z5076,(R u103 (R u71 Z346 71) 103),(R u103 (R u71 Z346 71) 103)⟩,⟨Z1095,Z5823,Z1095,Z1095⟩,⟨(R u98 Z2160 98),Z7176,(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u91 Z557 91),Z5323,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1251 u72 72),(R Z6096 u119 119),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u47 Z2445 47),(R Z7402 u99 99),(R u47 Z2445 47),(R u47 Z2445 47)⟩,Z3301⟩,⟨⟨Z708,Z5452,Z708,Z708⟩,⟨(R Z1494 u85 85),Z6748,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2664,(R Z7656 u99 99),Z2664,Z2664⟩,Z3579⟩,⟨⟨Z910,Z5656,Z910,Z910⟩,⟨Z1621,Z6920,Z1621,Z1621⟩,Z2900,Z4911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4959,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u27 Z941 27),Z5731,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1658,Z6948,Z1658,Z1658⟩,(R u121 Z2940 121)⟩,⟨⟨Z429,Z5126,Z429,Z429⟩,⟨Z1133,Z5854,Z1133,Z1133⟩,⟨(R u44 Z2232 44),(R Z7259 u99 99),(R u44 Z2232 44),(R u44 Z2232 44)⟩,Z3201⟩,⟨⟨Z621,Z5362,Z621,Z621⟩,⟨Z1355,(R Z6370 u104 104),Z1355,Z1355⟩,⟨Z2548,Z7443,Z2548,Z2548⟩,Z3337⟩,⟨⟨(R u71 Z758 71),Z5493,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1515,(R Z6785 u104 104),Z1515,Z1515⟩,⟨(R u38 Z2770 38),(R Z7699 u99 99),(R u38 Z2770 38),(R u38 Z2770 38)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5009,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1008,Z5763,Z1008,Z1008⟩,⟨(R u44 Z1826 44),(R Z6983 u99 99),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u121 Z2979 121)⟩,⟨⟨Z482,Z5175,Z482,Z482⟩,⟨(R u21 Z1152 21),Z5984,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2345,Z7304,Z2345,Z2345⟩,(R Z3260 u111 111)⟩,⟨⟨Z674,Z5392,Z674,Z674⟩,⟨(R u91 Z1388 91),(R Z6607 u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u98 Z2584 98),(R Z7503 u99 99),(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3445⟩,⟨⟨Z806,Z5587,Z806,Z806⟩,⟨Z1540,Z6826,Z1540,Z1540⟩,⟨(R (R Z2827 u39 39) u53 53),(R (R (R Z7774 u99 99) u104 104) u119 119),(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩,Z3778⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5034,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1033,Z5792,Z1033,Z1033⟩,⟨(R u8 Z2030 8),(R (R Z7014 u104 104) u119 119),(R u8 Z2030 8),(R u8 Z2030 8)⟩,Z3074⟩,⟨⟨Z509,Z5287,Z509,Z509⟩,⟨Z1223,Z6060,Z1223,Z1223⟩,⟨(R u47 (R (R Z2406 u39 39) u45 45) 47),(R Z7371 u104 104),(R u47 (R (R Z2406 u39 39) u45 45) 47),(R u47 (R (R Z2406 u39 39) u45 45) 47)⟩,Z3278⟩,⟨⟨Z691,Z5417,Z691,Z691⟩,⟨(R u91 Z1425 91),Z6714,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2652,Z7553,Z2652,Z2652⟩,Z3521⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5632,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u91 Z1580 91),Z6902,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2871,(R Z7840 u119 119),Z2871,Z2871⟩,Z3859⟩⟩,⟨⟨⟨(R u8 Z366 8),Z5084,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u21 Z1099 21),Z5830,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R Z2166 u108 108),(R Z7194 u104 104),(R Z2166 u108 108),(R Z2166 u108 108)⟩,Z3168⟩,⟨⟨Z576,Z5334,Z576,Z576⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6222,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2450,Z7408,Z2450,Z2450⟩,Z3305⟩,⟨⟨Z712,Z5460,Z712,Z712⟩,⟨(R Z1499 u85 85),(R Z6755 u99 99),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2670,(R Z7661 u104 104),Z2670,Z2670⟩,Z3598⟩,⟨⟨Z918,Z5683,Z918,Z918⟩,⟨Z1629,Z6926,Z1629,Z1629⟩,(R (R Z2908 u104 104) u119 119),Z4917⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25316 ok25316)
