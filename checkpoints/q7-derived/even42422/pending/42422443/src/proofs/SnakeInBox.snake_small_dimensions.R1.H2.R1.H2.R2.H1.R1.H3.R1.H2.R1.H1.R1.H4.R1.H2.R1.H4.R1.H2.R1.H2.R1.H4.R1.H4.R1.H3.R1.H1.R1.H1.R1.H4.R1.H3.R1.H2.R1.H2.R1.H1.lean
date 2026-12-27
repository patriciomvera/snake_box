import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s41957 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9372081034554964132026) (lf 130853695766576) (lf 57349)) (node (lf 105014166282383) (lf 954870333855924252) (lf 105014166282383) (lf 105014166282383)) (node (lf 3825541145) (lf 9150485866255372320796) (lf 3825541145) (lf 3825541145)) (node (lf 16711868569) (lf 15973376110) (lf 16711868569) (lf 16711868569))) (node (node (lf 84122371432583) (lf 3195149) (lf 84122371432583) (lf 84122371432583)) (node (lf 55528088969251) (lf 1026930679290298440) (lf 55528088969251) (lf 55528088969251)) (node (lf 139101174472885) (lf 9298023798844391161900) (lf 139101174472885) (lf 139101174472885)) (node (lf 69825498701911) (lf 639588121490604044) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 1204243) (lf 3309885) (lf 1204243) (lf 1204243)) (node (lf 12416589993) (lf 1116987275252531244) (lf 12416589993) (lf 12416589993)) (node (lf 55531042054213) (lf 9372081021903331885156) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400242012121219110) (lf 87970459942926) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 102815008776339) (lf 3457393) (lf 102815008776339) (lf 102815008776339)) (node (lf 4362477613) (lf 6346391615862070296604) (lf 4362477613) (lf 4362477613)) (node (lf 7449747535) (lf 10737836064) (lf 7449747535) (lf 7449747535)) (node (lf 2023669) (lf 90170691190816) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1335443) (lf 2089087) (lf 891820486949388356) (lf 1335443)) (node (lf 18144022470681) (lf 878300894658461736) (lf 18144022470681) (lf 18144022470681)) (node (lf 67624059232283) (lf 9371972895929856196636) (lf 67624059232283) (lf 67624059232283)) (node (lf 1117015867118911640) (lf 639585922467348488) (lf 1117015867118911640) (lf 1117015867118911640))) (node (node (lf 106507) (lf 3326229) (lf 106507) (lf 106507)) (node (lf 95119098552453) (lf 1144037463741677664) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228341807) (lf 9150593962542034059310) (lf 4228341807) (lf 4228341807)) (node (lf 9371954918371161194702) (lf 720652911562194956) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 5704687641) (lf 3539273) (lf 5704687641) (lf 5704687641)) (node (lf 33538393350157) (lf 1135009370343440442) (lf 33538393350157) (lf 33538393350157)) (node (lf 98531217821732469624815622) (lf 1112511162878771208) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369576617) (lf 108861181181966) (lf 15369576617) (lf 15369576617))) (node (node (lf 51129237069837) (lf 3219847) (lf 51129237069837) (lf 51129237069837)) (node (lf 864788446912512144) (lf 8264898035527627112476) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 6510223433) (lf 135801497845808) (lf 6510223433) (lf 6510223433)) (node (lf 8121131109) (lf 108862389141536) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 11074084997) (lf 70927023841377) (lf 1071965570347958342) (lf 11074084997)) (node (lf 88521357598865) (lf 1135014320024813612) (lf 88521357598865) (lf 88521357598865)) (node (lf 1548349) (lf 9372080983420424912926) (lf 1548349) (lf 1548349)) (node (lf 14698569883) (lf 8117360100739585015816) (lf 14698569883) (lf 14698569883))) (node (node (lf 918828892453707908) (lf 3359011) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 6912532515) (lf 783712106733486108) (lf 6912532515) (lf 6912532515)) (node (lf 1581121) (lf 9298167921729048674362) (lf 1581121) (lf 1581121)) (node (lf 70925010214945) (lf 8117414146134136815628) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 14429659287) (lf 3490135) (lf 14429659287) (lf 14429659287)) (node (lf 26941189316623) (lf 1035951069262037088) (lf 26941189316623) (lf 26941189316623)) (node (lf 13490512069) (lf 98415686582284) (lf 13490512069) (lf 13490512069)) (node (lf 2056427) (lf 738675006653104154) (lf 2056427) (lf 2056427))) (node (node (lf 121506572230797) (lf 107213927612460) (lf 121506572230797) (lf 121506572230797)) (node (lf 103916265447589) (lf 6641611578635998052380) (lf 103916265447589) (lf 103916265447589)) (node (lf 7852433477) (lf 13154803780) (lf 7852433477) (lf 7852433477)) (node (lf 16443547829) (lf 96768029491236) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 13355786375) (lf 70926620958785) (lf 15972810832) (lf 13355786375)) (node (lf 8265006124671624773784) (lf 878307492936286266) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 95507501207548606221221916) (lf 9372080988917983051816) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 123709890928845) (lf 9127460872) (lf 123709890928845) (lf 123709890928845))) (node (node (lf 927837191354310790) (lf 3391797) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 10920724715757726105608) (lf 837756401773658142) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 7121298999747529801888) (lf 9298185939426093072448) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1876069) (lf 1071933684510752780) (lf 1876069) (lf 1876069))) (node (node (lf 10268893321) (lf 3375461) (lf 10268893321) (lf 10268893321)) (node (lf 11745419407) (lf 6641584554839210524696) (lf 11745419407) (lf 11745419407)) (node (lf 1794253) (lf 846775146571595802) (lf 1794253) (lf 1794253)) (node (lf 140203773452495) (lf 8117459189826991996954) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 34636831121423) (lf 878294296514854936) (lf 34636831121423) (lf 34636831121423)) (node (lf 1466535) (lf 8412526031313100505116) (lf 1466535) (lf 1466535)) (node (lf 14967038163) (lf 2023504) (lf 14967038163) (lf 14967038163)) (node (lf 16712114361) (lf 8781650068370359042084) (lf 16712114361) (lf 16712114361))))) (node (node (node (node (lf 286727) (lf 70926889558109) (lf 8191246184813662093372) (lf 286727)) (node (lf 122606218076311) (lf 1116978477548142603) (lf 122606218076311) (lf 122606218076311)) (node (lf 12416622761) (lf 9150539909450900865052) (lf 12416622761) (lf 12416622761)) (node (lf 16711852233) (lf 1048695) (lf 16711852233) (lf 16711852233))) (node (node (lf 92919001325701) (lf 3326221) (lf 92919001325701) (lf 92919001325701)) (node (lf 29140078370853) (lf 1144024269602144328) (lf 29140078370853) (lf 29140078370853)) (node (lf 103915996946589) (lf 9371900847131911159852) (lf 103915996946589) (lf 103915996946589)) (node (lf 69825364418591) (lf 6936669403027247153164) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 1812127763) (lf 3440961) (lf 1812127763) (lf 1812127763)) (node (lf 12550791341) (lf 837768496401563700) (lf 12550791341) (lf 12550791341)) (node (lf 11953940565910645915652) (lf 1112477078017802248) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911047) (lf 7231916388498450808846) (lf 16040911047) (lf 16040911047))) (node (node (lf 981886983952629915) (lf 3391859) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 97318524526737) (lf 7895918118056491204636) (lf 97318524526737) (lf 97318524526737)) (node (lf 5302181903) (lf 135800424497184) (lf 5302181903) (lf 5302181903)) (node (lf 2056439) (lf 8117360113933724549152) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1089541) (lf 115457138711704186634616894) (lf 8191345268403510935620) (lf 1089541)) (node (lf 53330676293663) (lf 1008913530189774888) (lf 53330676293663) (lf 53330676293663)) (node (lf 11585104750433446281242) (lf 9372080982320913285148) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 8255152219) (lf 84671522357256) (lf 8255152219) (lf 8255152219))) (node (node (lf 1206980094170578948) (lf 3195163) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 125906229436549) (lf 1117019164512288870) (lf 125906229436549) (lf 125906229436549)) (node (lf 8523341871) (lf 9297996781644673400884) (lf 8523341871) (lf 8523341871)) (node (lf 9371954918370892693662) (lf 6493992581253686394892) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 10182981046451145162756) (lf 3342667) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 11879686309) (lf 1008916277358231624) (lf 11879686309) (lf 11879686309)) (node (lf 7896134315035445444742) (lf 98415418540040) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 126459139653800) (lf 1071934784022380558) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 6241394717) (lf 3441021) (lf 6241394717) (lf 6241394717)) (node (lf 417827) (lf 6420241642551826022428) (lf 417827) (lf 417827)) (node (lf 102157552558725185994768402) (lf 16577331248) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8389566549) (lf 10738073632) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 13221798021) (lf 70927023808577) (lf 990900778263347270) (lf 13221798021)) (node (lf 123705863954577) (lf 1026927929101942830) (lf 123705863954577) (lf 123705863954577)) (node (lf 68723839311931) (lf 9297933724652820332584) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718605909) (lf 882780299124572168) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 9961593105863866925062) (lf 3227941) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11745419427) (lf 900805697045331996) (lf 11745419427) (lf 11745419427)) (node (lf 70922862567473) (lf 9150485886046581620800) (lf 70922862567473) (lf 70922862567473)) (node (lf 12987084341976316379168) (lf 8117450174931155845132) (lf 12987084341976316379168) (lf 12987084341976316379168))) (node (node (lf 14429708439) (lf 3244381) (lf 14429708439) (lf 14429708439)) (node (lf 61027123585039) (lf 1135043455203901560) (lf 61027123585039) (lf 61027123585039)) (node (lf 13490512009) (lf 12013633548) (lf 13490512009) (lf 13490512009)) (node (lf 7449960495) (lf 8117360110635189665818) (lf 7449960495) (lf 7449960495))) (node (node (lf 121508719763613) (lf 109964250185800) (lf 121508719763613) (lf 121508719763613)) (node (lf 9002857885867424759972) (lf 7822203199355556839452) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510330785989) (lf 135802974240838) (lf 121510330785989) (lf 121510330785989)) (node (lf 974951) (lf 107763145932836) (lf 974951) (lf 974951)))) (node (node (node (lf 13355901063) (lf 3227907) (lf 8781650099156684619868) (lf 13355901063)) (node (lf 1335331) (lf 900827140743299136) (lf 1335331) (lf 1335331)) (node (lf 106115557187765) (lf 7084360466799689891884) (lf 106115557187765) (lf 106115557187765)) (node (lf 123709890863261) (lf 8781641045777941495816) (lf 123709890863261) (lf 123709890863261))) (node (node (lf 88520417992841) (lf 3408183) (lf 88520417992841) (lf 88520417992841)) (node (lf 92919941079177) (lf 1116979578671136798) (lf 92919941079177) (lf 92919941079177)) (node (lf 869299194036617376) (lf 9372062987713613070400) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1603345245797105700) (lf 8781641047976964751372) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 12416393353) (lf 3506533) (lf 12416393353) (lf 12416393353)) (node (lf 16040452239) (lf 7822230218754297856024) (lf 16040452239) (lf 16040452239)) (node (lf 1925327) (lf 891811142845382682) (lf 1925327) (lf 1925327)) (node (lf 1076488969238724782) (lf 990876586591518746) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 34636696870927) (lf 878307490654584856) (lf 34636696870927) (lf 34636696870927)) (node (lf 2023615) (lf 7822257242551085383708) (lf 2023615) (lf 2023615)) (node (lf 14430036119) (lf 12013535312) (lf 14430036119) (lf 14430036119)) (node (lf 8389615675) (lf 7231970450385677025328) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14020088513050675216444) (lf 120958896275516) (lf 77978150488493595035746308)) (node (lf 122606218043535) (lf 1144021518205829148) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953526425) (lf 9298122869240100470812) (lf 12953526425) (lf 12953526425)) (node (lf 15101141145) (lf 7231754255613330292744) (lf 15101141145) (lf 15101141145))) (node (node (lf 110512261177481) (lf 3260687) (lf 110512261177481) (lf 110512261177481)) (node (lf 55528894341157) (lf 1135023667417153620) (lf 55528894341157) (lf 55528894341157)) (node (lf 7084401006900703232156) (lf 9298167914032467279916) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 105785658223678075989245982) (lf 84671790792716) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 14161240211) (lf 3227973) (lf 14161240211) (lf 14161240211)) (node (lf 102266259734690) (lf 1008905282241953844) (lf 102266259734690) (lf 102266259734690)) (node (lf 8412634141899923931268) (lf 891811141637423112) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870067985174806694) (lf 7305757407988951777294) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 2214830107) (lf 3375481) (lf 2214830107) (lf 2214830107)) (node (lf 106114751766697) (lf 9297870667660967264284) (lf 106114751766697) (lf 106114751766697)) (node (lf 14966972615) (lf 135800692539428) (lf 14966972615) (lf 14966972615)) (node (lf 2056403) (lf 7305757417884556427296) (lf 2056403) (lf 2056403)))) (node (node (node (lf 4630585349) (lf 140203773386943) (lf 122058944790596) (lf 4630585349)) (node (lf 10625756950164884652056) (lf 878300894926897196) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12685107355) (lf 7822194193255813709854) (lf 12685107355) (lf 12685107355)) (node (lf 6376087579) (lf 87970057289736) (lf 6376087579) (lf 6376087579))) (node (node (lf 86321394720901) (lf 3326235) (lf 86321394720901) (lf 86321394720901)) (node (lf 8412526037914533249156) (lf 1144052856904466556) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575583) (lf 8265006135112823734324) (lf 12953575583) (lf 12953575583)) (node (lf 70925010329693) (lf 738667313292935180) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 10182981059645553180676) (lf 3260753) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 11611185293) (lf 1008922874427998292) (lf 11611185293) (lf 11611185293)) (node (lf 1646665) (lf 792710503654096908) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 122055320911886) (lf 1925227) (lf 1925227))) (node (node (lf 4093878285) (lf 3408255) (lf 4093878285) (lf 4093878285)) (node (lf 1466531) (lf 7379472334386467536924) (lf 1466531) (lf 1466531)) (node (lf 14430134419) (lf 12617441340) (lf 14430134419) (lf 14430134419)) (node (lf 16980582645) (lf 120957017227296) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 2617319431) (lf 8658067577) (lf 13288603718) (lf 2617319431)) (node (lf 106113677893777) (lf 878307492533633076) (lf 106113677893777) (lf 106113677893777)) (node (lf 33539064438813) (lf 8265006128515753967656) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725718556701) (lf 882780302345797640) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 96216999387271) (lf 3424553) (lf 96216999387271) (lf 96216999387271)) (node (lf 1384489) (lf 1026906486611935260) (lf 1384489) (lf 1384489)) (node (lf 96718788228421268019740704) (lf 8265105220901695832128) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15101304993) (lf 891789697402585100) (lf 15101304993) (lf 15101304993))) (node (node (lf 1677910025) (lf 3162463) (lf 1677910025) (lf 1677910025)) (node (lf 12819243183) (lf 6641530511643681980440) (lf 12819243183) (lf 12819243183)) (node (lf 1646729) (lf 1112519959240359948) (lf 1646729) (lf 1646729)) (node (lf 7449731119) (lf 7231970438291049119770) (lf 7449731119) (lf 7449731119))) (node (node (lf 990895282853224602) (lf 125357412974692) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 319511) (lf 8486285986010308657180) (lf 319511) (lf 319511)) (node (lf 134705007206597) (lf 13289021510) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023655) (lf 999889283538616356) (lf 2023655) (lf 2023655)))) (node (node (node (lf 22541666164743) (lf 3547567) (lf 130856782774366) (lf 22541666164743)) (node (lf 11208532131) (lf 1026927930309902400) (lf 11208532131) (lf 11208532131)) (node (lf 103916399665325) (lf 7084387488397454164012) (lf 103916399665325) (lf 103916399665325)) (node (lf 139103053652125) (lf 999873892657643528) (lf 139103053652125) (lf 139103053652125))) (node (node (lf 97316510998665) (lf 3359035) (lf 97316510998665) (lf 97316510998665)) (node (lf 11342766217) (lf 900812294115098664) (lf 11342766217) (lf 11342766217)) (node (lf 581699) (lf 9298276015816687157320) (lf 581699) (lf 581699)) (node (lf 125909316706469) (lf 130851279847436) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 32437673631771) (lf 3457383) (lf 32437673631771) (lf 32437673631771)) (node (lf 1450033) (lf 7822284261949826400280) (lf 1450033) (lf 1450033)) (node (lf 1053962173398220994) (lf 990890334647713818) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 8657952849) (lf 84670985928730) (lf 8657952849) (lf 8657952849))) (node (node (lf 86441664369572614550798358) (lf 1026927927625547800) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 9076653869361316282518) (lf 9297996768450533867548) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14430150857) (lf 14764703795) (lf 14430150857) (lf 14430150857)) (node (lf 17114833147) (lf 8191237171017337569328) (lf 17114833147) (lf 17114833147))))) (node (node (node (node (lf 1597573) (lf 139105000128700) (lf 8117459212916736180292) (lf 1597573)) (node (lf 8191210140627843104918) (lf 1008913529518686238) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16711622809) (lf 9298167905236374257692) (lf 16711622809) (lf 16711622809)) (node (lf 1008923978503880856) (lf 630578723212591112) (lf 1008923978503880856) (lf 1008923978503880856))) (node (node (lf 7379454313395251101828) (lf 3195157) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 88255274414894044026257412) (lf 1144031966183538774) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9298010295745849426076) (lf 9372062976718496792620) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 140202833862863) (lf 6493974566855176880140) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 5704491027) (lf 3211591) (lf 5704491027) (lf 5704491027)) (node (lf 128655344124066) (lf 1135006071808557108) (lf 128655344124066) (lf 128655344124066)) (node (lf 56630687899719) (lf 74774777298952) (lf 56630687899719) (lf 56630687899719)) (node (lf 16711999657) (lf 8781532962685419290638) (lf 16711999657) (lf 16711999657))) (node (node (lf 1946378253) (lf 3473785) (lf 1946378253) (lf 1946378253)) (node (lf 7084346957107568115856) (lf 6862945485923151052828) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14966972559) (lf 11006828580) (lf 14966972559) (lf 14966972559)) (node (lf 1728691) (lf 8117450185926272122912) (lf 1728691) (lf 1728691)))) (node (node (node (lf 303109) (lf 1148553160883421374) (lf 1071964472044535876) (lf 303109)) (node (lf 10625756967207516209176) (lf 954870334929666092) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 16845889723) (lf 9371720695450234617886) (lf 16845889723) (lf 16845889723)) (node (lf 14832853147) (lf 90169080578056) (lf 14832853147) (lf 14832853147))) (node (node (lf 774704907479523460) (lf 3211553) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 2751782947) (lf 900803498022076440) (lf 2751782947) (lf 2751782947)) (node (lf 17114325179) (lf 9298167918430513791028) (lf 17114325179) (lf 17114325179)) (node (lf 70925010329633) (lf 8191147079233580695564) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 5838725143) (lf 3359063) (lf 5838725143) (lf 5838725143)) (node (lf 103915728511117) (lf 1117010364996714582) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535120437257) (lf 882803942651101196) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943843) (lf 9530507278) (lf 16040943843) (lf 16040943843))) (node (node (lf 88521223397517) (lf 85771571191836) (lf 88521223397517) (lf 88521223397517)) (node (lf 4094107701) (lf 8412490002516081475612) (lf 4094107701) (lf 4094107701)) (node (lf 6241820755) (lf 135802840023108) (lf 6241820755) (lf 6241820755)) (node (lf 16980549861) (lf 999887086797176864) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 4764852231) (lf 8658067521) (lf 120954869743696) (lf 4764852231)) (node (lf 123705863905425) (lf 1026927929504596020) (lf 123705863905425) (lf 123705863905425)) (node (lf 35738221977629) (lf 9298167911833444024360) (lf 35738221977629) (lf 35738221977629)) (node (lf 12839492372788973043740) (lf 8781541966586139164680) (lf 12839492372788973043740) (lf 12839492372788973043740))) (node (node (lf 783713206245908614) (lf 3408175) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 31338833158153) (lf 1144000076923781148) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115557171377) (lf 8486511185782886891584) (lf 106115557171377) (lf 106115557171377)) (node (lf 7181492323) (lf 891789700623810572) (lf 7181492323) (lf 7181492323))) (node (node (lf 31338296188937) (lf 3375457) (lf 31338296188937) (lf 31338296188937)) (node (lf 131403519221927) (lf 8412417942723020161048) (lf 131403519221927) (lf 131403519221927)) (node (lf 876635) (lf 12013649934) (lf 876635) (lf 876635)) (node (lf 69826438291503) (lf 8117450182627737239578) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1302559) (lf 139651064135806) (lf 1302559) (lf 1302559)) (node (lf 1515687) (lf 7084360458003596869660) (lf 1515687) (lf 1515687)) (node (lf 52232641372183) (lf 135804584968272) (lf 52232641372183) (lf 52232641372183)) (node (lf 13872528070710259515448) (lf 120957285662756) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 9740205152082650513412) (lf 3227913) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1859747) (lf 1144021520621748288) (lf 1859747) (lf 1859747)) (node (lf 139100906021037) (lf 9371783753541599313964) (lf 139100906021037) (lf 139100906021037)) (node (lf 9298167940976811278492) (lf 6051171644292049518604) (lf 9298167940976811278492) (lf 9298167940976811278492))) (node (node (lf 792713258540826760) (lf 3522875) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 101716168319113) (lf 810742500590780460) (lf 101716168319113) (lf 101716168319113)) (node (lf 1630403) (lf 9372063005305799114848) (lf 1630403) (lf 1630403)) (node (lf 134705543946405) (lf 7305604285601620901902) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 85232590957989897477251082) (lf 3539307) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 3288719401) (lf 9298167903037351002136) (lf 3288719401) (lf 3288719401)) (node (lf 120960037978252) (lf 16577151002) (lf 120960037978252) (lf 120960037978252)) (node (lf 202318730346544) (lf 999883788262293530) (lf 202318730346544) (lf 202318730346544))) (node (node (lf 105014166282395) (lf 878288799225069596) (lf 105014166282395) (lf 105014166282395)) (node (lf 8120639541) (lf 8265006121918684200988) (lf 8120639541) (lf 8120639541)) (node (lf 16711950551) (lf 14899634270) (lf 16711950551) (lf 16711950551)) (node (lf 17114816747) (lf 11811815472) (lf 17114816747) (lf 17114816747)))))) (node (node (node (node (node (lf 155653) (lf 2072701) (lf 11812208688) (lf 155653)) (node (lf 122606352326799) (lf 963877533110681628) (lf 122606352326799) (lf 122606352326799)) (node (lf 8120639529) (lf 9371846795140289593372) (lf 8120639529) (lf 8120639529)) (node (lf 15101239497) (lf 16577839214) (lf 15101239497) (lf 15101239497))) (node (node (lf 110511187370119) (lf 3244301) (lf 110511187370119) (lf 110511187370119)) (node (lf 29140078338083) (lf 1035937878545055816) (lf 29140078338083) (lf 29140078338083)) (node (lf 106115557073053) (lf 9371810775139363586092) (lf 106115557073053) (lf 106115557073053)) (node (lf 53332690001951) (lf 5903651734897633214476) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 188435) (lf 3326269) (lf 188435) (lf 188435)) (node (lf 11879653513) (lf 1135001673762045996) (lf 11879653513) (lf 11879653513)) (node (lf 11953868501719538221060) (lf 9372081032898448162936) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13208400242012120989734) (lf 720654014295048206) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 120409073901723) (lf 3482023) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362477609) (lf 6420178592157042720796) (lf 4362477609) (lf 4362477609)) (node (lf 5436465167) (lf 12013797408) (lf 5436465167) (lf 5436465167)) (node (lf 2056437) (lf 738678308409212960) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1597587) (lf 70927023726687) (lf 999906875724660804) (lf 1597587)) (node (lf 53328528793629) (lf 878307491728326696) (lf 53328528793629) (lf 53328528793629)) (node (lf 11584834534455804051482) (lf 9298194926834138529820) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1794139) (lf 6493947543058389352456) (lf 1794139) (lf 1794139))) (node (node (lf 122891) (lf 3375385) (lf 122891) (lf 122891)) (node (lf 125905692598437) (lf 1117018065000661092) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228341791) (lf 9298167915131978907694) (lf 4228341791) (lf 4228341791)) (node (lf 8265145767599913156766) (lf 8117288045344570212364) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 5704687645) (lf 3162443) (lf 5704687645) (lf 5704687645)) (node (lf 33538124849165) (lf 1008911879311720512) (lf 33538124849165) (lf 33538124849165)) (node (lf 98531217821735768159698950) (lf 12013600776) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16711753897) (lf 8781541969884674048014) (lf 16711753897) (lf 16711753897))) (node (node (lf 51131384569883) (lf 3375485) (lf 51131384569883) (lf 51131384569883)) (node (lf 864788446778294416) (lf 9150341751067296202780) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1513262256791076936) (lf 11811577904) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8121131093) (lf 891800695740088352) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 13221568645) (lf 70927023841345) (lf 108860241739846) (lf 13221568645)) (node (lf 106113677910169) (lf 900827139535339566) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738222026805) (lf 6862963506918730334248) (lf 35738222026805) (lf 35738222026805)) (node (lf 16846119067) (lf 96766150443016) (lf 16846119067) (lf 16846119067))) (node (node (lf 1171471) (lf 3391779) (lf 1171471) (lf 1171471)) (node (lf 6912598055) (lf 810733704497758236) (lf 6912598055) (lf 6912598055)) (node (lf 70922862583841) (lf 9298276008120105762874) (lf 70922862583841) (lf 70922862583841)) (node (lf 12986944728738600452128) (lf 103363488743436) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 10671546515) (lf 3539287) (lf 10671546515) (lf 10671546515)) (node (lf 34637904994319) (lf 1117015862554853472) (lf 34637904994319) (lf 34637904994319)) (node (lf 110514274869385) (lf 135799081926668) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 90170288537626) (lf 1957999) (lf 1957999))) (node (node (lf 121508719730843) (lf 107214464483380) (lf 121508719730843) (lf 121508719730843)) (node (lf 134702591025317) (lf 6862972507520915324956) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308438262509879364) (lf 13154312260) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16443416757) (lf 7231970443788607258660) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 10134610055) (lf 8657838145) (lf 1048656) (lf 10134610055)) (node (lf 8265006124671624773776) (lf 1008913531397734458) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 95509714830349899919622172) (lf 7084333445201925619756) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 139103322218709) (lf 74775381278728) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 79724190736521) (lf 3473717) (lf 79724190736521) (lf 79724190736521)) (node (lf 10920724719606218145800) (lf 864777999537930270) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 869299194305118384) (lf 9150620994035402981440) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 55531981545509) (lf 76974404534284) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 101715631349897) (lf 3391845) (lf 101715631349897) (lf 101715631349897)) (node (lf 16040452263) (lf 6641602569237720039448) (lf 16040452263) (lf 16040452263)) (node (lf 1925325) (lf 1112492472388780058) (lf 1925325) (lf 1925325)) (node (lf 140203773452463) (lf 108861986488346) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 52229017165839) (lf 878296495538143256) (lf 52229017165839) (lf 52229017165839)) (node (lf 1466519) (lf 9150395794262824747036) (lf 1466519) (lf 1466519)) (node (lf 14430134471) (lf 130849870561360) (lf 14430134471) (lf 14430134471)) (node (lf 2039993) (lf 999889285820432420) (lf 2039993) (lf 2039993))))) (node (node (node (node (lf 548871) (lf 70926889361469) (lf 108864268189756) (lf 548871)) (node (lf 105014032031887) (lf 1116978477548462108) (lf 105014032031887) (lf 105014032031887)) (node (lf 12416622745) (lf 9298113862040845713436) (lf 12416622745) (lf 12416622745)) (node (lf 14295834777) (lf 2023552) (lf 14295834777) (lf 14295834777))) (node (node (lf 110511187370117) (lf 3162383) (lf 110511187370117) (lf 110511187370117)) (node (lf 24741763391493) (lf 1008922877850550356) (lf 24741763391493) (lf 24741763391493)) (node (lf 139100905971885) (lf 8265105209906579554348) (lf 139100905971885) (lf 139100905971885)) (node (lf 105785658228184424664186958) (lf 7231817308207136849932) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 5570256915) (lf 3547567) (lf 5570256915) (lf 5570256915)) (node (lf 15772016813) (lf 900818891184865332) (lf 15772016813) (lf 15772016813)) (node (lf 125908377247941) (lf 1112479277041090568) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911015) (lf 8191147080333092323342) (lf 16040911015) (lf 16040911015))) (node (node (lf 981886983818403986) (lf 3473779) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 106114751783081) (lf 8264852999531353325596) (lf 106114751783081) (lf 106114751783081)) (node (lf 7449862223) (lf 792723702357032996) (lf 7449862223) (lf 7449862223)) (node (lf 2023651) (lf 8191147090228696973344) (lf 2023651) (lf 2023651)))) (node (node (node (lf 872488965) (lf 140204578824415) (lf 120959433146436) (lf 872488965)) (node (lf 53328528777241) (lf 1026927928699289640) (lf 53328528777241) (lf 53328528777241)) (node (lf 11585104751532957909018) (lf 6346436652957855711262) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241869851) (lf 693629117995892744) (lf 6241869851) (lf 6241869851))) (node (node (lf 1206988890263601156) (lf 3244315) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 6641602578041397330052) (lf 1135033563021803622) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523341855) (lf 7379562419573154644020) (lf 8523341855) (lf 8523341855)) (node (lf 9371950412022486253726) (lf 7305649320498383061004) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 10182981059645553180690) (lf 3178833) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 12685025453) (lf 1035937875122503752) (lf 12685025453) (lf 12685025453)) (node (lf 8486430125394151096454) (lf 806229005090111500) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117019166727536808) (lf 8191345238716696985614) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 33537319477261) (lf 3539325) (lf 33537319477261) (lf 33537319477261)) (node (lf 417811) (lf 6641602571436743295004) (lf 417811) (lf 417811)) (node (lf 14430150867) (lf 990895284127760444) (lf 14430150867) (lf 14430150867)) (node (lf 8389566517) (lf 1071944679627030560) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1105927) (lf 8658083937) (lf 122059079008326) (lf 1105927)) (node (lf 123708011454623) (lf 1116999921649516590) (lf 123708011454623) (lf 123708011454623)) (node (lf 33539064504365) (lf 9371720700947792756776) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725987057749) (lf 8117450172732132589576) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 9961593105864873598986) (lf 3309861) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11745419399) (lf 954848892573876252) (lf 11745419399) (lf 11745419399)) (node (lf 70922862567457) (lf 9298059838636526469184) (lf 70922862567457) (lf 70922862567457)) (node (lf 15101321437) (lf 8191237151226128269324) (lf 15101321437) (lf 15101321437))) (node (node (lf 14429642887) (lf 3277149) (lf 14429642887) (lf 14429642887)) (node (lf 11142112670088899641358) (lf 6198808653873847435288) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1646789) (lf 9396215820) (lf 1646789) (lf 1646789)) (node (lf 8523735143) (lf 8191147086930162090010) (lf 8523735143) (lf 8523735143))) (node (node (lf 121508719730829) (lf 116561319952468) (lf 121508719730829) (lf 121508719730829)) (node (lf 1098981675520925874) (lf 7895990175650529263644) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14832804037) (lf 990900781685899334) (lf 14832804037) (lf 14832804037)) (node (lf 974935) (lf 882795695508586532) (lf 974935) (lf 974935)))) (node (node (node (lf 13356032135) (lf 3252619) (lf 999920072146010204) (lf 13356032135)) (node (lf 2617548835) (lf 954870336271843392) (lf 2617548835) (lf 2617548835)) (node (lf 106115557187757) (lf 7379508371979579588652) (lf 106115557187757) (lf 106115557187757)) (node (lf 139103322218653) (lf 990866693402886152) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 97316511015049) (lf 3424567) (lf 97316511015049) (lf 97316511015049)) (node (lf 11342766245) (lf 1134993977180651550) (lf 11342766245) (lf 11342766245)) (node (lf 869298094524989600) (lf 9372081002112122585152) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1603345245796859940) (lf 990868892426141708) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 828750302635278472) (lf 3359079) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 131403384938639) (lf 8264952076524132401176) (lf 131403384938639) (lf 131403384938639)) (node (lf 1794243) (lf 1112497969947000858) (lf 1794243) (lf 1794243)) (node (lf 1144045712696787118) (lf 999883785980477466) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 52228882915343) (lf 900827138058944536) (lf 52228882915343) (lf 52228882915343)) (node (lf 1368215) (lf 8264979100320919928860) (lf 1368215) (lf 1368215)) (node (lf 122609976631495) (lf 8590909520) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523833451) (lf 7305757426680649449520) (lf 8523833451) (lf 8523833451))))) (node (node (node (node (lf 1106053) (lf 139105067049149) (lf 122058407919676) (lf 1106053)) (node (lf 122608365592719) (lf 878300893987373086) (lf 122608365592719) (lf 122608365592719)) (node (lf 16711688377) (lf 9371909845535072895004) (lf 16711688377) (lf 16711688377)) (node (lf 16711950489) (lf 7305541231908302716936) (lf 16711950489) (lf 16711950489))) (node (node (lf 110512261243017) (lf 3293455) (lf 110512261243017) (lf 110512261243017)) (node (lf 88253503491431971867082756) (lf 1144030866671910996) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9298023808194401697964) (lf 9371954890327439704108) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 140202833862875) (lf 8781343810401557757964) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 945853788618670227) (lf 3260741) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 128654538801314) (lf 1026919680751468596) (lf 128654538801314) (lf 128654538801314)) (node (lf 8412670170696942895236) (lf 1112497968739041288) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16711999717) (lf 103363622961166) (lf 16711999717) (lf 16711999717))) (node (node (lf 18143888236557) (lf 3408249) (lf 18143888236557) (lf 18143888236557)) (node (lf 97318390276241) (lf 9371657643955939688476) (lf 97318390276241) (lf 97318390276241)) (node (lf 16040714439) (lf 990890335318802468) (lf 16040714439) (lf 16040714439)) (node (lf 2056371) (lf 8117414157129253093408) (lf 2056371) (lf 2056371)))) (node (node (node (lf 106501) (lf 1148555360443678942) (lf 999906878006476868) (lf 106501)) (node (lf 87046201075363972919820312) (lf 878304193461829676) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 16845873339) (lf 7895981169550786134046) (lf 16845873339) (lf 16845873339)) (node (lf 14967087323) (lf 720650715760164872) (lf 14967087323) (lf 14967087323))) (node (node (lf 95118293082253) (lf 3408159) (lf 95118293082253) (lf 95118293082253)) (node (lf 8412526040113556504708) (lf 702645114417414168) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114341567) (lf 9298023803242437673012) (lf 17114341567) (lf 17114341567)) (node (lf 53332690051105) (lf 7231916387398939181068) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 1237015) (lf 3342673) (lf 1237015) (lf 1237015)) (node (lf 12684992653) (lf 1117009265485086804) (lf 12684992653) (lf 12684992653)) (node (lf 44535120453701) (lf 792710508217499660) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449960547) (lf 8781650056275731136526) (lf 7449960547) (lf 7449960547))) (node (node (lf 6241361933) (lf 3441023) (lf 6241361933) (lf 6241361933)) (node (lf 1466515) (lf 7822194192156302082076) (lf 1466515) (lf 1466515)) (node (lf 8043744303020015894674) (lf 16577429564) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712114405) (lf 990879887542419488) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 4764803079) (lf 70926889590881) (lf 999920069864292432) (lf 4764803079)) (node (lf 123705863938193) (lf 900827139937992756) (lf 123705863938193) (lf 123705863938193)) (node (lf 68723570860077) (lf 9150449844055423057960) (lf 68723570860077) (lf 68723570860077)) (node (lf 12839492374438441861204) (lf 891787498379329544) (lf 12839492374438441861204) (lf 12839492374438441861204))) (node (node (lf 96217938927759) (lf 3457321) (lf 96217938927759) (lf 96217938927759)) (node (lf 22542605918217) (lf 1035913685866692636) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115691421873) (lf 9150548936441364922432) (lf 106115691421873) (lf 106115691421873)) (node (lf 123709958095008) (lf 8117459182130410602508) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 2214797321) (lf 3211615) (lf 2214797321) (lf 2214797321)) (node (lf 11879702671) (lf 7084252369413516525592) (lf 11879702671) (lf 11879702671)) (node (lf 647235) (lf 98415686975500) (lf 647235) (lf 647235)) (node (lf 69826438324327) (lf 103364428267546) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 8117414157133615939724) (lf 126456924602470) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 93696104730989123072213014) (lf 9150368772665060474908) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1098999269653364932) (lf 13288529990) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023639) (lf 11006509092) (lf 2023639) (lf 2023639)))) (node (node (node (lf 40134926082057) (lf 3383707) (lf 14899216478) (lf 40134926082057)) (node (lf 1351843) (lf 1035935129564659776) (lf 1351843) (lf 1351843)) (node (lf 103916399665309) (lf 7822257251347178405932) (lf 103916399665309) (lf 103916399665309)) (node (lf 9298167940976811344076) (lf 130851011411976) (lf 9298167940976811344076) (lf 9298167940976811344076))) (node (node (lf 97317584773261) (lf 3391803) (lf 97317584773261) (lf 97317584773261)) (node (lf 101716705222821) (lf 963862688898400296) (lf 101716705222821) (lf 101716705222821)) (node (lf 680003) (lf 9298276022413756923988) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 9396289548) (lf 16443547845) (lf 16443547845))) (node (node (lf 50031738740763) (lf 3506535) (lf 50031738740763) (lf 50031738740763)) (node (lf 26941189365801) (lf 8265006119719660945432) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832738501) (lf 999897533902471194) (lf 14832738501) (lf 14832738501)) (node (lf 8657952817) (lf 120956614574106) (lf 8657952817) (lf 8657952817))) (node (node (lf 86441664369572064459407374) (lf 1116999920173121560) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1515577) (lf 9371783744745506291740) (lf 1515577) (lf 1515577)) (node (lf 16711868629) (lf 14765416540) (lf 16711868629) (lf 16711868629)) (node (lf 16980599019) (lf 107763951239216) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 1204359) (lf 139104999932092) (lf 8191246189211708604484) (lf 1204359)) (node (lf 8191210140627843104910) (lf 1135014319085289502) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9150449853405299277976) (lf 9371954881531346681884) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1117015867253227672) (lf 6051171642093026263048) (lf 1117015867253227672) (lf 1117015867253227672))) (node (node (lf 7379454317793297612932) (lf 3227925) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 88255274414894044227608580) (lf 1026943873429831776) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1564735) (lf 9372080991117006307372) (lf 1564735) (lf 1564735)) (node (lf 140202833862815) (lf 6936696424625011425292) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 5704687635) (lf 3227975) (lf 5704687635) (lf 5704687635)) (node (lf 1417261) (lf 963872584503050298) (lf 1417261) (lf 1417261)) (node (lf 98531217821735768226848834) (lf 135798813491208) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15503794345) (lf 882783600880680974) (lf 15503794345) (lf 15503794345))) (node (node (lf 4093878299) (lf 3506553) (lf 4093878299) (lf 4093878299)) (node (lf 864788446912544936) (lf 7084306414808068325404) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16040714383) (lf 16577232932) (lf 16040714383) (lf 16040714383)) (node (lf 9224480056518695862450) (lf 107762877497376) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 565253) (lf 9408965512754617893054) (lf 990900775847329862) (lf 565253)) (node (lf 88521357631641) (lf 1008913530458210348) (lf 88521357631641) (lf 88521357631641)) (node (lf 138001528610971) (lf 9297942726354516951070) (lf 138001528610971) (lf 138001528610971)) (node (lf 14967070931) (lf 8781388844198808289288) (lf 14967070931) (lf 14967070931))) (node (node (lf 918820095555379332) (lf 3244321) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3154452519) (lf 711654512695427100) (lf 3154452519) (lf 3154452519)) (node (lf 12819226783) (lf 8265006138411358617658) (lf 12819226783) (lf 12819226783)) (node (lf 70925010313297) (lf 96766418878476) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 10268893331) (lf 3408215) (lf 10268893331) (lf 10268893331)) (node (lf 103915460010125) (lf 1135024763506229334) (lf 103915460010125) (lf 103915460010125)) (node (lf 12101424440460528091144) (lf 1112496869495832588) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16846282987) (lf 720660608143589402) (lf 16846282987) (lf 16846282987))) (node (node (lf 103914654638235) (lf 107212853870620) (lf 103914654638235) (lf 103914654638235)) (node (lf 3825639461) (lf 9150359765465805717532) (lf 3825639461) (lf 3825639461)) (node (lf 5704933445) (lf 990899682174271556) (lf 5704933445) (lf 5704933445)) (node (lf 16980549845) (lf 130852622024736) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 9597689991) (lf 70926889394241) (lf 14898937936) (lf 9597689991)) (node (lf 123708011454617) (lf 1116999922052169780) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723839311925) (lf 9371954888128416448552) (lf 68723839311925) (lf 68723839311925)) (node (lf 12839492374438441811996) (lf 891787501600555016) (lf 12839492374438441811996) (lf 12839492374438441811996))) (node (node (lf 927828394321764486) (lf 3440943) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 89462576903014139050622984) (lf 756691608480841758) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 106115557171361) (lf 9150593972437638709312) (lf 106115557171361) (lf 106115557171361)) (node (lf 7181459491) (lf 990868890010124300) (lf 7181459491) (lf 7181459491))) (node (node (lf 10330428900450345598984) (lf 3440993) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 105015240155279) (lf 9150287705672744402968) (lf 105015240155279) (lf 105015240155279)) (node (lf 12175328519692063621130) (lf 9530433550) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 110621361574202983892762670) (lf 107762474844186) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 18144022454287) (lf 702645106632753163) (lf 18144022454287) (lf 18144022454287)) (node (lf 1515671) (lf 7379508363183486566428) (lf 1515671) (lf 1515671)) (node (lf 12618104422856248672278) (lf 655411) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1693419988264583224) (lf 8781641061171104284708) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 79791760605869319544422404) (lf 3260681) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1351717) (lf 954873085252239432) (lf 1351717) (lf 1351717)) (node (lf 139100906021021) (lf 7379562415175108132908) (lf 139100906021021) (lf 139100906021021)) (node (lf 9298154428528259072156) (lf 6493893502061884063756) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 792721505079378060) (lf 3178813) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 12416524453) (lf 864785696119324716) (lf 12416524453) (lf 12416524453)) (node (lf 1728707) (lf 9372081019704308629600) (lf 1728707) (lf 1728707)) (node (lf 1099004218327990436) (lf 8117261024846317568014) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 85232590957988797898440714) (lf 3285391) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4362477615) (lf 9371954879332323426328) (lf 4362477615) (lf 4362477615)) (node (lf 1695823) (lf 1071955127940530202) (lf 1695823) (lf 1695823)) (node (lf 1007699) (lf 130852219371546) (lf 1007699) (lf 1007699))) (node (node (lf 122606352326811) (lf 878294296783290396) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362543145) (lf 8412580074508629049372) (lf 4362543145) (lf 4362543145)) (node (lf 15101255833) (lf 16577708126) (lf 15101255833) (lf 15101255833)) (node (lf 17114816731) (lf 8191345257408394657840) (lf 17114816731) (lf 17114816731)))))) (node (node (node (node (node (lf 286725) (lf 70926889607261) (lf 8117450201319434911804) (lf 286725)) (node (lf 122608365609119) (lf 1008913529384468508) (lf 122608365609119) (lf 122608365609119)) (node (lf 8120639513) (lf 8265096193911231774748) (lf 8120639513) (lf 8120639513)) (node (lf 16711950549) (lf 1048627) (lf 16711950549) (lf 16711950549))) (node (node (lf 84122371432581) (lf 3260685) (lf 84122371432581) (lf 84122371432581)) (node (lf 55528357404707) (lf 1117002671837872200) (lf 55528357404707) (lf 55528357404707)) (node (lf 139101174472877) (lf 9150539918246993887276) (lf 139101174472877) (lf 139101174472877)) (node (lf 69825498701855) (lf 6051225687487578062860) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 221203) (lf 3350935) (lf 221203) (lf 221203)) (node (lf 12416524425) (lf 1144008873016803372) (lf 12416524425) (lf 12416524425)) (node (lf 11953940559313576148996) (lf 806221308240166920) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911075) (lf 7305649321597894688782) (lf 16040911075) (lf 16040911075))) (node (node (lf 837756402579759250) (lf 3506545) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11215908654132681343016) (lf 6641539521041959993372) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6375989319) (lf 10738393120) (lf 6375989319) (lf 6375989319)) (node (lf 2007251) (lf 7231916398394055458848) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1597603) (lf 69826438225983) (lf 13153992772) (lf 1597603)) (node (lf 35736342749209) (lf 900827139132686376) (lf 35736342749209) (lf 35736342749209)) (node (lf 11585104751533025091634) (lf 9298275991627431346204) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6376104027) (lf 693629114774667272) (lf 6376104027) (lf 6376104027))) (node (node (lf 221195) (lf 3473689) (lf 221195) (lf 221195)) (node (lf 125906229469349) (lf 1135032463510175844) (lf 125906229469349) (lf 125906229469349)) (node (lf 8523341883) (lf 7084387492795500675124) (lf 8523341883) (lf 8523341883)) (node (lf 9371954918371161194654) (lf 87970325725196) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 5704687621) (lf 3195211) (lf 5704687621) (lf 5704687621)) (node (lf 1351112876781576228) (lf 1135012668878323776) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 127008023060679) (lf 16577003528) (lf 127008023060679) (lf 127008023060679)) (node (lf 136354878750920) (lf 891790800135438350) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 2214830093) (lf 3391869) (lf 2214830093) (lf 2214830093)) (node (lf 434227) (lf 9297915703657241051164) (lf 434227) (lf 434227)) (node (lf 5839167571) (lf 12013928496) (lf 5839167571) (lf 5839167571)) (node (lf 8121131061) (lf 990879885126402080) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 11074117765) (lf 8658083961) (lf 8191345269503022563398) (lf 11074117765)) (node (lf 123705863954585) (lf 954870335063883822) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738222026797) (lf 7822194198753371848744) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810525) (lf 103363220307976) (lf 1810525) (lf 1810525))) (node (node (lf 9961448981879698046982) (lf 3457315) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11745435815) (lf 837755302262030364) (lf 11745435815) (lf 11745435815)) (node (lf 35738222010401) (lf 7822320312737077985344) (lf 35738222010401) (lf 35738222010401)) (node (lf 12987084341976450695200) (lf 8781496932788888633356) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 14429642899) (lf 3178845) (lf 14429642899) (lf 14429642899)) (node (lf 61026184060943) (lf 1135030261064368224) (lf 61026184060943) (lf 61026184060943)) (node (lf 1646791) (lf 1112510063635562508) (lf 1646791) (lf 1646791)) (node (lf 7449960551) (lf 6936768489915630878746) (lf 7449960551) (lf 7449960551))) (node (node (lf 103914654638221) (lf 107214867136570) (lf 103914654638221) (lf 103914654638221)) (node (lf 134702859460773) (lf 7084333436405832597532) (lf 134702859460773) (lf 134702859460773)) (node (lf 14832804051) (lf 16577495108) (lf 14832804051) (lf 14832804051)) (node (lf 991351) (lf 103365099356196) (lf 991351) (lf 991351)))) (node (node (node (lf 11208351879) (lf 3162371) (lf 130850474541136) (lf 11208351879)) (node (lf 8265006124671624741008) (lf 1135014320964337722) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 95509714816837451367415836) (lf 9150368781461153497132) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 123709890928797) (lf 8191345235418162102280) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 88520417992845) (lf 3522869) (lf 88520417992845) (lf 88520417992845)) (node (lf 10920724719606218129416) (lf 963857191340261406) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 869299194305118368) (lf 9298194946625347829824) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 64328208785445) (lf 8191345237617185357836) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 10805780617) (lf 3424613) (lf 10805780617) (lf 10805780617)) (node (lf 12819226767) (lf 7084360455804573614104) (lf 12819226767) (lf 12819226767)) (node (lf 1695939) (lf 882803943590625306) (lf 1695939) (lf 1695939)) (node (lf 1144045712696983758) (lf 8781541976481743814682) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 52231030448159) (lf 878300893584719896) (lf 52231030448159) (lf 52231030448159)) (node (lf 1564839) (lf 9297969746852769595420) (lf 1564839) (lf 1564839)) (node (lf 14967038151) (lf 135805658841168) (lf 14967038151) (lf 14967038151)) (node (lf 2056315) (lf 130852890460196) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 286739) (lf 14020102025499227619388) (lf 8781541995173441486908) (lf 286739)) (node (lf 122606218076303) (lf 1116999920441557020) (lf 122606218076303) (lf 122606218076303)) (node (lf 16711622837) (lf 8265105201110486532124) (lf 16711622837) (lf 16711622837)) (node (lf 16711852185) (lf 135805658988654) (lf 16711852185) (lf 16711852185))) (node (node (lf 92919001391241) (lf 3211535) (lf 92919001391241) (lf 92919001391241)) (node (lf 55528357437477) (lf 1026937276360065108) (lf 55528357437477) (lf 55528357437477)) (node (lf 139100905971869) (lf 9371909854331165917228) (lf 139100905971869) (lf 139100905971869)) (node (lf 105784551419033653416149022) (lf 693631313797922828) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 10403111059) (lf 3178821) (lf 10403111059) (lf 10403111059)) (node (lf 12550774947) (lf 954862086713409588) (lf 12550774947) (lf 12550774947)) (node (lf 8412670172896167502018) (lf 846775145363636232) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15503777959) (lf 96766553096206) (lf 15503777959) (lf 15503777959))) (node (node (lf 981886983952621714) (lf 3539315) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 97318524493969) (lf 8412426952121298173980) (lf 97318524493969) (lf 97318524493969)) (node (lf 6375989263) (lf 882803944261713956) (lf 6375989263) (lf 6375989263)) (node (lf 2023635) (lf 96767761055776) (lf 2023635) (lf 2023635)))) (node (node (node (lf 73733) (lf 140204578824383) (lf 8781641078763290329156) (lf 73733)) (node (lf 53330676293657) (lf 1116999921246863400) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819341499) (lf 6420241643651337650206) (lf 12819341499) (lf 12819341499)) (node (lf 6376087635) (lf 7231844327605877866504) (lf 6376087635) (lf 6376087635))) (node (node (lf 1206988891270258698) (lf 3277083) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 8412526040113757855906) (lf 1135043458626453624) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575611) (lf 7822284277342989189172) (lf 12953575611) (lf 12953575611)) (node (lf 1843297) (lf 738667310071709708) (lf 1843297) (lf 1843297))) (node (node (lf 10182981059645284696068) (lf 3211601) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 11879686285) (lf 1117002668415320136) (lf 11879686285) (lf 11879686285)) (node (lf 8486466154191170060422) (lf 1112473779751305228) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136354878521512) (lf 120955809267726) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 51129505521677) (lf 3359103) (lf 51129505521677) (lf 51129505521677)) (node (lf 1482931) (lf 6862963500321660567580) (lf 1482931) (lf 1482931)) (node (lf 14698586323) (lf 12616958003) (lf 14698586323) (lf 14698586323)) (node (lf 7852564565) (lf 87969520812064) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1006706695) (lf 8658083905) (lf 8781650087062056714310) (lf 1006706695)) (node (lf 88521223381137) (lf 1135014320159031342) (lf 88521223381137) (lf 88521223381137)) (node (lf 33539064504349) (lf 7084360464600666636328) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555767837) (lf 107761266884616) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 81605370723245044522893318) (lf 3375401) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 15503581351) (lf 963856091828633628) (lf 15503581351) (lf 15503581351)) (node (lf 70922862469153) (lf 8265096213702441074752) (lf 70922862469153) (lf 70922862469153)) (node (lf 123710025212065) (lf 107761535320076) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 7895918115861830975622) (lf 3293533) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11142328850567662002214) (lf 6346382606463792283672) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 13490495625) (lf 16577036300) (lf 13490495625) (lf 13490495625)) (node (lf 7449927727) (lf 96767358402586) (lf 7449927727) (lf 7449927727))) (node (node (lf 846764701413228684) (lf 117660831580246) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1098979476296319140) (lf 8264925057125391384604) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16443482325) (lf 1112510067527876678) (lf 16443482325) (lf 16443482325)) (node (lf 2040055) (lf 891802891542118436) (lf 2040055) (lf 2040055)))) (node (node (node (lf 7305658333200028598407) (lf 3326211) (lf 130856648556636) (lf 7305658333200028598407)) (node (lf 6644080675) (lf 963877535526600768) (lf 6644080675) (lf 6644080675)) (node (lf 106115557187741) (lf 9297969755648862617644) (lf 106115557187741) (lf 106115557187741)) (node (lf 121510330736797) (lf 122054918258696) (lf 121510330736797) (lf 121510330736797))) (node (node (lf 97317584773263) (lf 3473719) (lf 97317584773263) (lf 97317584773263)) (node (lf 97318121824393) (lf 1144001176435408926) (lf 97318121824393) (lf 97318121824393)) (node (lf 1597507) (lf 9298167929425630068808) (lf 1597507) (lf 1597507)) (node (lf 15369789637) (lf 122055186694156) (lf 15369789637) (lf 15369789637))) (node (node (lf 1269787) (lf 3408231) (lf 1269787) (lf 1269787)) (node (lf 131404458745999) (lf 8412526029114077249560) (lf 131404458745999) (lf 131404458745999)) (node (lf 1925315) (lf 98416626106394) (lf 1925315) (lf 1925315)) (node (lf 1144045712428351662) (lf 10335420442) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 52228882882575) (lf 954870333587488792) (lf 52228882882575) (lf 52228882882575)) (node (lf 2023591) (lf 8412553052910864777244) (lf 2023591) (lf 2023591)) (node (lf 9076798001593970114710) (lf 16576938064) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523833403) (lf 103365904662576) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 1204357) (lf 139104664395965) (lf 130854501072956) (lf 1204357)) (node (lf 7010483411371519295630) (lf 954870333990141982) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12416524441) (lf 8412724189696705167388) (lf 12416524441) (lf 12416524441)) (node (lf 16711753881) (lf 630578719991365640) (lf 16711753881) (lf 16711753881))) (node (node (lf 6198790635083801870468) (lf 3326223) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 88255274414894044227608610) (lf 1008923977362178134) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 9298023808194401697948) (lf 9150620983040286703660) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 140202833862871) (lf 693631317019148300) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 1946361875) (lf 3342661) (lf 1946361875) (lf 1946361875)) (node (lf 128655344124076) (lf 1035926880006225972) (lf 128655344124076) (lf 128655344124076)) (node (lf 8412670172895966150788) (lf 74772159815688) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504023721) (lf 8117450176030667472910) (lf 15504023721) (lf 15504023721))) (node (node (lf 33537319477275) (lf 3424633) (lf 33537319477275) (lf 33537319477275)) (node (lf 106114751766673) (lf 6346436651858344083484) (lf 106114751766673) (lf 106114751766673)) (node (lf 13893165199) (lf 11006271524) (lf 13893165199) (lf 13893165199)) (node (lf 1859795) (lf 103364830920736) (lf 1859795) (lf 1859795)))) (node (node (node (lf 2483134469) (lf 1148555360443678910) (lf 130855037943876) (lf 2483134469)) (node (lf 10625756967207516225564) (lf 878307491996762156) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 138001394393243) (lf 8264916051025648255006) (lf 138001394393243) (lf 138001394393243)) (node (lf 14832853203) (lf 738665111048454152) (lf 14832853203) (lf 14832853203))) (node (node (lf 112710479126669) (lf 3440927) (lf 112710479126669) (lf 112710479126669)) (node (lf 8412526040113757855876) (lf 711652313672171544) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12819325103) (lf 8265042163909842763828) (lf 12819325103) (lf 12819325103)) (node (lf 70925010329681) (lf 792710505600253964) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 2080579607) (lf 3227987) (lf 2080579607) (lf 2080579607)) (node (lf 103915728511141) (lf 1135023663994601556) (lf 103915728511141) (lf 103915728511141)) (node (lf 40136939708425) (lf 1112485874379390988) (lf 40136939708425) (lf 40136939708425)) (node (lf 8255299691) (lf 999877191192526862) (lf 8255299691) (lf 8255299691))) (node (node (lf 6241624093) (lf 3473791) (lf 6241624093) (lf 6241624093)) (node (lf 1482805) (lf 7895981168451274506268) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 891820490371940420) (lf 1744981) (lf 1744981)) (node (lf 16712114389) (lf 122056528871456) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 1543626759) (lf 70926889590849) (lf 14764703824) (lf 1543626759)) (node (lf 123708011454621) (lf 954870335466537012) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723570860061) (lf 9298023796645367906344) (lf 68723570860061) (lf 68723570860061)) (node (lf 12839366271999406669852) (lf 8191246156226359771144) (lf 12839366271999406669852) (lf 12839366271999406669852))) (node (node (lf 113810124972175) (lf 3457325) (lf 113810124972175) (lf 113810124972175)) (node (lf 26940786663433) (lf 1116978479159509020) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691421857) (lf 9298122889031309770816) (lf 106115691421857) (lf 106115691421857)) (node (lf 6913040483) (lf 108861046964236) (lf 6913040483) (lf 6913040483))) (node (node (lf 3825475609) (lf 3318163) (lf 3825475609) (lf 3825475609)) (node (lf 16040468655) (lf 7379400274593406222360) (lf 16040468655) (lf 16040468655)) (node (lf 745551) (lf 135799082319884) (lf 745551) (lf 745551)) (node (lf 61030076833839) (lf 8781496940485470027802) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 990895282651873420) (lf 136352529252472) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1515699) (lf 9297942725255005323292) (lf 1515699) (lf 1515699)) (node (lf 1761367) (lf 16577511494) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 1071946878650286116) (lf 2039929) (lf 2039929)))) (node (node (node (lf 9740061028098481635332) (lf 3178761) (lf 15972958318) (lf 9740061028098481635332)) (node (lf 15235063971) (lf 1116999922857476160) (lf 15235063971) (lf 15235063971)) (node (lf 139100906021045) (lf 9150422824656682041388) (lf 139100906021045) (lf 139100906021045)) (node (lf 8265136760400524181660) (lf 9127854088) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 97317584773257) (lf 3440955) (lf 97317584773257) (lf 97317584773257)) (node (lf 97318121808009) (lf 1008898685172187176) (lf 97318121808009) (lf 97318121808009)) (node (lf 811075) (lf 9150612004428334268512) (lf 811075) (lf 811075)) (node (lf 16443547813) (lf 6051225688587089690638) (lf 16443547813) (lf 16443547813))) (node (node (lf 85231410240267290920763402) (lf 3539303) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3288719405) (lf 9298023787849274884120) (lf 3288719405) (lf 3288719405)) (node (lf 13758931085) (lf 1112511164086730778) (lf 13758931085) (lf 13758931085)) (node (lf 7449747505) (lf 990876589007536154) (lf 7449747505) (lf 7449747505))) (node (node (lf 88521357615255) (lf 1135014318682636312) (lf 88521357615255) (lf 88521357615255)) (node (lf 3825639465) (lf 7379562406379015110684) (lf 3825639465) (lf 3825639465)) (node (lf 14430150809) (lf 14764925020) (lf 14430150809) (lf 14430150809)) (node (lf 16980599003) (lf 891809488611885104) (lf 16980599003) (lf 16980599003))))) (node (node (node (node (lf 1335431) (lf 1139548161054572732) (lf 108864805060676) (lf 1335431)) (node (lf 8191210140627843072142) (lf 1144021518340046878) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1531963) (lf 9150611967044938924060) (lf 1531963) (lf 1531963)) (node (lf 1117010369560772760) (lf 6493893499862860808200) (lf 1117010369560772760) (lf 1117010369560772760))) (node (node (lf 7379454317793767399558) (lf 3277077) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 95119098552483) (lf 1117015865977405536) (lf 95119098552483) (lf 95119098552483)) (node (lf 4362592315) (lf 9150449847353957941294) (lf 4362592315) (lf 4362592315)) (node (lf 140202699612319) (lf 7231844329804901122060) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 3557007385) (lf 3342663) (lf 3557007385) (lf 3557007385)) (node (lf 33538393350181) (lf 1008908580776837178) (lf 33538393350181) (lf 33538393350181)) (node (lf 98530627489893313900199942) (lf 990890333439754248) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16711983305) (lf 8117459183229922230286) (lf 16711983305) (lf 16711983305))) (node (node (lf 6241361947) (lf 3539321) (lf 6241361947) (lf 6241361947)) (node (lf 797232803100295312) (lf 7379454319987958022172) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1071978770998018190) (lf 1112496871911751728) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2007157) (lf 882793496485330976) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630814725) (lf 70927023841401) (lf 999907975236288582) (lf 4630814725)) (node (lf 88521357631633) (lf 1026927928967725100) (lf 88521357631633) (lf 88521357631633)) (node (lf 16845856923) (lf 9298023791147809767454) (lf 16845856923) (lf 16845856923)) (node (lf 16846151899) (lf 738665114269679624) (lf 16846151899) (lf 16846151899))) (node (node (lf 918828891648401540) (lf 3277089) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 6912548903) (lf 756690508969213980) (lf 6912548903) (lf 6912548903)) (node (lf 17114325167) (lf 9150449853951027707962) (lf 17114325167) (lf 17114325167)) (node (lf 53332555735073) (lf 7231970430594467725324) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 10671562903) (lf 3424599) (lf 10671562903) (lf 10671562903)) (node (lf 846773498580074636) (lf 1144031962760986710) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1477220814650114056) (lf 891811141905858572) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1958123) (lf 8117288053041151606810) (lf 1958123) (lf 1958123))) (node (node (lf 121506840682651) (lf 107212988088350) (lf 121506840682651) (lf 121506840682651)) (node (lf 4094074917) (lf 9297933718055750565916) (lf 4094074917) (lf 4094074917)) (node (lf 64327672045637) (lf 999906881429028932) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980549813) (lf 10738466848) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 10134560903) (lf 8658034785) (lf 1071978764487606352) (lf 10134560903)) (node (lf 123708011454609) (lf 1135014320561684532) (lf 123708011454609) (lf 123708011454609)) (node (lf 68723839311917) (lf 9298275998224501112872) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103053766869) (lf 990866690986868744) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 927837190414786694) (lf 3457327) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 10920724719606218145828) (lf 774706006990356510) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 106115557105825) (lf 9298167925027583557696) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504023779) (lf 999876089399083020) (lf 15504023779) (lf 15504023779))) (node (node (lf 88520954929289) (lf 3490145) (lf 88520954929289) (lf 88520954929289)) (node (lf 131404458762415) (lf 9371648634557661675544) (lf 131404458762415) (lf 131404458762415)) (node (lf 1695949) (lf 16577052686) (lf 1695949) (lf 1695949)) (node (lf 140203773485287) (lf 882790197950447642) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 52229017165851) (lf 702645109250031640) (lf 52229017165851) (lf 52229017165851)) (node (lf 2023609) (lf 7822230220953321111580) (lf 2023609) (lf 2023609)) (node (lf 12618104419007622332438) (lf 1466448) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1693423836756623416) (lf 990882086565675044) (lf 1693423836756623416) (lf 1693423836756623416)))) (node (node (node (lf 9740205152083657170950) (lf 3326217) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 24741763391523) (lf 963880284506996808) (lf 24741763391523) (lf 24741763391523)) (node (lf 106115557138605) (lf 8265006130714777223212) (lf 106115557138605) (lf 106115557138605)) (node (lf 9298167940976408625308) (lf 8117206980551277395980) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 792721505079378056) (lf 3195197) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 11342749833) (lf 900814493138354220) (lf 11342749833) (lf 11342749833)) (node (lf 1859779) (lf 9298276031209849946212) (lf 1859779) (lf 1859779)) (node (lf 1892455) (lf 84671925010446) (lf 1892455) (lf 1892455))) (node (node (lf 102815008792731) (lf 3309935) (lf 102815008792731) (lf 102815008792731)) (node (lf 35737416605737) (lf 9298275989428408090648) (lf 35737416605737) (lf 35737416605737)) (node (lf 5436465223) (lf 98417028759584) (lf 5436465223) (lf 5436465223)) (node (lf 811091) (lf 10335813658) (lf 811091) (lf 811091))) (node (node (lf 88521357582479) (lf 878300893853155356) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362543129) (lf 9150449837458353291292) (lf 4362543129) (lf 4362543129)) (node (lf 16711868617) (lf 135804585246814) (lf 16711868617) (lf 16711868617)) (node (lf 17114816699) (lf 120958090969136) (lf 17114816699) (lf 17114816699)))))) (node (node (node (node (node (lf 155655) (lf 68727731888189) (lf 107764756545596) (lf 155655)) (node (lf 87421577519247) (lf 1026927927893983260) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953526453) (lf 8412670146501176623132) (lf 12953526453) (lf 12953526453)) (node (lf 15101239449) (lf 1466496) (lf 15101239449) (lf 15101239449))) (node (node (lf 92918464454789) (lf 3293453) (lf 92918464454789) (lf 92918464454789)) (node (lf 55528894275619) (lf 1135017070347386952) (lf 55528894275619) (lf 55528894275619)) (node (lf 139101174472861) (lf 9298113870836938735660) (lf 139101174472861) (lf 139101174472861)) (node (lf 52232909938719) (lf 6493947545257412608012) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 679955) (lf 3375425) (lf 679955) (lf 679955)) (node (lf 6789194545579406164104) (lf 864786795630952494) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 97926681115941660810297348) (lf 806229004821676040) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15504007367) (lf 90169483231246) (lf 15504007367) (lf 15504007367))) (node (node (lf 981871590655615122) (lf 3359091) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106114751783085) (lf 7084261378811794538524) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449731143) (lf 16577200160) (lf 7449731143) (lf 7449731143)) (node (lf 2007219) (lf 792721500716531744) (lf 2007219) (lf 2007219)))) (node (node (node (lf 873787397950718084) (lf 115457138711704186634747966) (lf 107760730112068) (lf 873787397950718084)) (node (lf 53328528793625) (lf 954870334661230632) (lf 53328528793625) (lf 53328528793625)) (node (lf 94905178124558541550665754) (lf 9372062967922403770396) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241869907) (lf 8191047997842755108872) (lf 6241869907) (lf 6241869907))) (node (node (lf 1155085) (lf 3162395) (lf 1155085) (lf 1155085)) (node (lf 125906229502117) (lf 1144039662764933220) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228243487) (lf 8264979113515059462196) (lf 4228243487) (lf 4228243487)) (node (lf 9371954918371161129118) (lf 720652914783420428) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 10182836931263069306884) (lf 3260747) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1351112876781576204) (lf 954873081829687368) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 8486466157489772093634) (lf 1071955126732570632) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136354878750888) (lf 9530114062) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 4093911069) (lf 3416479) (lf 4093911069) (lf 4093911069)) (node (lf 483379) (lf 9371702679952213475356) (lf 483379) (lf 483379)) (node (lf 6107619411) (lf 11812134960) (lf 6107619411) (lf 6107619411)) (node (lf 8389566565) (lf 999887084515360800) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 13221601413) (lf 70927023808609) (lf 120959567364166) (lf 13221601413)) (node (lf 106113677910161) (lf 1008913530592428078) (lf 106113677910161) (lf 106113677910161)) (node (lf 35738222026781) (lf 9150359772062875484200) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555816989) (lf 7305793433487435923464) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 9961593097067773902854) (lf 3195173) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 15503532199) (lf 864776900026302492) (lf 15503532199) (lf 15503532199)) (node (lf 35738221944865) (lf 8265042170506912530496) (lf 35738221944865) (lf 35738221944865)) (node (lf 12987084341976450596896) (lf 7305793435686459179020) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 10671546503) (lf 3195229) (lf 10671546503) (lf 10671546503)) (node (lf 61026049777679) (lf 1144037460319125600) (lf 61026049777679) (lf 61026049777679)) (node (lf 13490512009) (lf 9395658764) (lf 13490512009) (lf 13490512009)) (node (lf 8523735147) (lf 7231916395095520575514) (lf 8523735147) (lf 8523735147))) (node (node (lf 121506840682637) (lf 107215269789760) (lf 121506840682637) (lf 121506840682637)) (node (lf 846777897163571364) (lf 7379481341585722294300) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14295916741) (lf 108863664291910) (lf 14295916741) (lf 14295916741)) (node (lf 1040503) (lf 8117450188125295378468) (lf 1040503) (lf 1040503)))) (node (node (node (lf 13355835527) (lf 3195139) (lf 122060555403356) (lf 13355835527)) (node (lf 8265006124671490523280) (lf 1144021520219095098) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 95509714830349899516968988) (lf 6862999537914772619308) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 139103322218701) (lf 120955406614536) (lf 139103322218701) (lf 139103322218701))) (node (node (lf 97316511015053) (lf 3359031) (lf 97316511015053) (lf 97316511015053)) (node (lf 97318121824421) (lf 1008893187614048286) (lf 97318121824421) (lf 97318121824421)) (node (lf 869299194305052832) (lf 9298276011418640646208) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1603345245797105732) (lf 120955675049996) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 12416458905) (lf 3457381) (lf 12416458905) (lf 12416458905)) (node (lf 16040583343) (lf 7379508360984463310872) (lf 16040583343) (lf 16040583343)) (node (lf 1794255) (lf 1112496870435356698) (lf 1794255) (lf 1794255)) (node (lf 1144045712696983726) (lf 891797397205205018) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 17044242358287) (lf 878304192119652376) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564823) (lf 9371756723147742019612) (lf 1564823) (lf 1564823)) (node (lf 14967038103) (lf 8590590003) (lf 14967038103) (lf 14967038103)) (node (lf 8523849851) (lf 11006902308) (lf 8523849851) (lf 8523849851))))) (node (node (node (node (lf 548883) (lf 114852675792889672658288700) (lf 12617121852) (lf 548883)) (node (lf 122608365592731) (lf 1135014318951071772) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953526441) (lf 9150548916650155622428) (lf 12953526441) (lf 12953526441)) (node (lf 16711950537) (lf 6493884492663606050824) (lf 16711950537) (lf 16711950537))) (node (node (lf 110511187435657) (lf 3244303) (lf 110511187435657) (lf 110511187435657)) (node (lf 55528894308389) (lf 1117009268907638868) (lf 55528894308389) (lf 55528894308389)) (node (lf 139100905906333) (lf 9150593961442522431532) (lf 139100905906333) (lf 139100905906333)) (node (lf 105785658228184424664121374) (lf 8117261023746805940236) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 14161207443) (lf 3195205) (lf 14161207443) (lf 14161207443)) (node (lf 15772115117) (lf 963869285968166964) (lf 15772115117) (lf 15772115117)) (node (lf 7822338331541218279556) (lf 882803942382665736) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407143297191) (lf 8781442890692871716878) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1286173) (lf 3252619) (lf 1286173) (lf 1286173)) (node (lf 106114751783057) (lf 9150296715071022415900) (lf 106114751783057) (lf 106114751783057)) (node (lf 7449731087) (lf 891811143516471332) (lf 7449731087) (lf 7449731087)) (node (lf 2056419) (lf 7231970441589584003104) (lf 2056419) (lf 2056419)))) (node (node (node (lf 2483101701) (lf 140204578693311) (lf 990899678751719492) (lf 2483101701)) (node (lf 10625612834976808796184) (lf 1135014319756378152) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 105016045559963) (lf 6641602572536254922782) (lf 105016045559963) (lf 105016045559963)) (node (lf 8255168603) (lf 720650712538939400) (lf 8255168603) (lf 8255168603))) (node (node (lf 9887652997285959254020) (lf 3293467) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8412490009117514285188) (lf 1144050657881211000) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575599) (lf 7896071253637961613364) (lf 12953575599) (lf 12953575599)) (node (lf 53332690051153) (lf 90169349013516) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 10182981059645553131524) (lf 3244369) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 12684992677) (lf 1144024266179592264) (lf 12684992677) (lf 12684992677)) (node (lf 8486466157489704943750) (lf 1112477078286237708) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136354744303784) (lf 990869991937769486) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 51131384602653) (lf 3383707) (lf 51131384602653) (lf 51131384602653)) (node (lf 1532083) (lf 7084324429206577840156) (lf 1532083) (lf 1532083)) (node (lf 14295916691) (lf 12617932860) (lf 14295916691) (lf 14295916691)) (node (lf 7852564533) (lf 8191345248612301635616) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1543577607) (lf 70927023611969) (lf 130855172161606) (lf 1543577607)) (node (lf 106113677893785) (lf 878304193998700596) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723570860085) (lf 7379562412976084877352) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725987057693) (lf 8781532959386884407304) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 87420906365063) (lf 3408169) (lf 87420906365063) (lf 87420906365063)) (node (lf 8486285992611741450374) (lf 1008892088102420508) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 96718788228421268288241712) (lf 9298113881832055013440) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15101321377) (lf 882782501369053196) (lf 15101321377) (lf 15101321377))) (node (node (lf 1253401) (lf 3342685) (lf 1253401) (lf 1253401)) (node (lf 11879702695) (lf 6420169582758764707864) (lf 11879702695) (lf 11879702695)) (node (lf 13490495625) (lf 1071955127001006092) (lf 13490495625) (lf 13490495625)) (node (lf 8523735087) (lf 8781442897289941483546) (lf 8523735087) (lf 8523735087))) (node (node (lf 990879889489084556) (lf 123158389719136) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1098981675319574692) (lf 8412499009715336232988) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16443416773) (lf 13288128563) (lf 16443416773) (lf 16443416773)) (node (lf 2089207) (lf 108862657576996) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1122313) (lf 3350935) (lf 14764998748) (lf 1122313)) (node (lf 10699552943005363372067) (lf 1008913531800387648) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 139101174472891) (lf 9371756731943835041836) (lf 139101174472891) (lf 139101174472891)) (node (lf 139103053717661) (lf 8781650052977196253192) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 88520417976457) (lf 3522871) (lf 88520417976457) (lf 88520417976457)) (node (lf 11879653543) (lf 810740301567524904) (lf 11879653543) (lf 11879653543)) (node (lf 565315) (lf 9371954905720602493000) (lf 565315) (lf 565315)) (node (lf 15369789605) (lf 999876091680899084) (lf 15369789605) (lf 15369789605))) (node (node (lf 17044376608787) (lf 3424615) (lf 17044376608787) (lf 17044376608787)) (node (lf 8781505959783715618958) (lf 7379562404179991855128) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1925339) (lf 135800021450778) (lf 1925339) (lf 1925339)) (node (lf 9372022478413690945710) (lf 1071941381092147226) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 52231030431759) (lf 1008913529116033048) (lf 52231030431759) (lf 52231030431759)) (node (lf 2023575) (lf 9150422815860589019164) (lf 2023575) (lf 2023575)) (node (lf 15101255893) (lf 1112511168515915868) (lf 15101255893) (lf 15101255893)) (node (lf 8255266875) (lf 8117450194722365145136) (lf 8255266875) (lf 8255266875))))) (node (node (node (node (lf 1335429) (lf 139105000128732) (lf 12617515068) (lf 1335429)) (node (lf 8191075032088930599054) (lf 963877533244899358) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 16711622825) (lf 9150593952646429409308) (lf 16711622825) (lf 16711622825)) (node (lf 1117015867253227720) (lf 76974940848136) (lf 1117015867253227720) (lf 1117015867253227720))) (node (node (lf 7379382255801213173892) (lf 3178773) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 88255274378863047984037892) (lf 1135024766928781398) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9298023808194401632412) (lf 9298276000423524368428) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 123710025162911) (lf 6051252709085342334988) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 5704458259) (lf 3162439) (lf 5704458259) (lf 5704458259)) (node (lf 128655344107682) (lf 1116991673299042356) (lf 128655344107682) (lf 128655344107682)) (node (lf 1630279) (lf 98415418146824) (lf 1630279) (lf 1630279)) (node (lf 16711999689) (lf 107761669537806) (lf 16711999689) (lf 16711999689))) (node (node (lf 51129505521691) (lf 3449251) (lf 51129505521691) (lf 51129505521691)) (node (lf 106114751733905) (lf 6420223628153316507676) (lf 106114751733905) (lf 106114751733905)) (node (lf 16040845519) (lf 12013830180) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 882793493264105504) (lf 1859763) (lf 1859763)))) (node (node (node (lf 4630618117) (lf 1148555360443547838) (lf 13154385988) (lf 4630618117)) (node (lf 10625756967207516225560) (lf 900827139401121836) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12819325083) (lf 9150359766565317345310) (lf 12819325083) (lf 12819325083)) (node (lf 16846135515) (lf 8191093033839028895752) (lf 16846135515) (lf 16846135515))) (node (node (lf 112711552966797) (lf 3178785) (lf 112711552966797) (lf 112711552966797)) (node (lf 1368103) (lf 810731505474502680) (lf 1368103) (lf 1368103)) (node (lf 12819325087) (lf 9150593965840568942644) (lf 12819325087) (lf 12819325087)) (node (lf 53332689952801) (lf 8117360102938608271372) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 5838675991) (lf 3490133) (lf 5838675991) (lf 5838675991)) (node (lf 97318390243469) (lf 1008923973939626070) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120453641) (lf 846775145632071692) (lf 44535120453641) (lf 44535120453641)) (node (lf 1630370142700265570) (lf 130851414065166) (lf 1630370142700265570) (lf 1630370142700265570))) (node (node (lf 51131384569869) (lf 107212585435160) (lf 51131384569869) (lf 51131384569869)) (node (lf 33538930286629) (lf 8264916049926136627228) (lf 33538930286629) (lf 33538930286629)) (node (lf 51132995625029) (lf 107764152664132) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712114357) (lf 8781650066171335786528) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 2617368583) (lf 8658067553) (lf 1071977664975962192) (lf 2617368583)) (node (lf 106113677861009) (lf 1008913530995081268) (lf 106113677861009) (lf 106113677861009)) (node (lf 35738221977645) (lf 9150593959243499175976) (lf 35738221977645) (lf 35738221977645)) (node (lf 12839492374438441861148) (lf 108860778528776) (lf 12839492374438441861148) (lf 12839492374438441861148))) (node (node (lf 113811198713999) (lf 3359023) (lf 113811198713999) (lf 113811198713999)) (node (lf 26940786647049) (lf 1134992877669023772) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115691323553) (lf 8412724209487914467392) (lf 106115691323553) (lf 106115691323553)) (node (lf 6778806307) (lf 8781541968785162420236) (lf 6778806307) (lf 6778806307))) (node (node (lf 3825410057) (lf 3342687) (lf 3825410057) (lf 3825410057)) (node (lf 97318524477583) (lf 7822122132363240767512) (lf 97318524477583) (lf 97318524477583)) (node (lf 647179) (lf 9529876494) (lf 647179) (lf 647179)) (node (lf 69826438324271) (lf 7305793443383040573466) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 990895282853224588) (lf 138551552508028) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1564857) (lf 9371729701549977747484) (lf 1564857) (lf 1564857)) (node (lf 52232641470535) (lf 135804450734160) (lf 52232641470535) (lf 52232641470535)) (node (lf 1693423836756623476) (lf 90168544067620) (lf 1693423836756623476) (lf 1693423836756623476)))) (node (node (node (lf 9740205143286557491204) (lf 3211529) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1368227) (lf 1135014321366990912) (lf 1368227) (lf 1368227)) (node (lf 103916399599773) (lf 9297996777246626889772) (lf 103916399599773) (lf 103916399599773)) (node (lf 9298167940976811344028) (lf 1071931486695702536) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 720655664502898824) (lf 3473723) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11879653541) (lf 1134999474738790440) (lf 11879653541) (lf 11879653541)) (node (lf 1614019) (lf 9298276029010826690656) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 6493947546356924235790) (lf 15369543845) (lf 15369543845))) (node (node (lf 85232590831888008332066826) (lf 3441003) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35737416622121) (lf 9150593950447406153752) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832738445) (lf 12013748250) (lf 14832738445) (lf 14832738445)) (node (lf 8657707057) (lf 122056126218266) (lf 8657707057) (lf 8657707057))) (node (node (lf 88521357615247) (lf 1144021517937393688) (lf 88521357615247) (lf 88521357615247)) (node (lf 3825639449) (lf 7822284264148849655836) (lf 3825639449) (lf 3825639449)) (node (lf 15101255881) (lf 16577691740) (lf 15101255881) (lf 15101255881)) (node (lf 16980598971) (lf 108863462883376) (lf 16980598971) (lf 16980598971))))) (node (node (node (node (lf 1597575) (lf 139104597278908) (lf 8781541999571487998020) (lf 1597575)) (node (lf 1318945) (lf 878296496611885096) (lf 1318945) (lf 1318945)) (node (lf 34638710399003) (lf 9298185919634883772444) (lf 34638710399003) (lf 34638710399003)) (node (lf 1117015867253129368) (lf 78074452492296) (lf 1117015867253129368) (lf 1117015867253129368))) (node (node (lf 7379454317793767399556) (lf 3293461) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 99517413531813) (lf 1135030264486920288) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592303) (lf 9298023799943902789678) (lf 4362592303) (lf 4362592303)) (node (lf 140202699579551) (lf 7305631306099873546252) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 5704491033) (lf 3490121) (lf 5704491033) (lf 5704491033)) (node (lf 26941055082509) (lf 1116994971833925690) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217785703672605851654) (lf 999897532694511624) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16711983273) (lf 8191246159524894654478) (lf 16711983273) (lf 16711983273))) (node (node (lf 33537051025421) (lf 3187075) (lf 33537051025421) (lf 33537051025421)) (node (lf 864788446912544912) (lf 7822176177757792567324) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510223439) (lf 98418102501424) (lf 6510223439) (lf 6510223439)) (node (lf 8389599349) (lf 891800692518862880) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 9463472261) (lf 8658083965) (lf 13288210502) (lf 9463472261)) (node (lf 106113677910173) (lf 1116999921515298860) (lf 106113677910173) (lf 106113677910173)) (node (lf 9224227824150620029082) (lf 9298194927933650157598) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14967070875) (lf 7231916385199915925512) (lf 14967070875) (lf 14967070875))) (node (node (lf 918828892453732493) (lf 3326241) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3154436131) (lf 774704907478728732) (lf 3154436131) (lf 3154436131)) (node (lf 17114325151) (lf 9298023806540972556346) (lf 17114325151) (lf 17114325151)) (node (lf 70925010313249) (lf 7305757406889440149516) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 10268893319) (lf 3473751) (lf 10268893319) (lf 10268893319)) (node (lf 1433647) (lf 1026943870007279712) (lf 1433647) (lf 1433647)) (node (lf 13490512069) (lf 1112497969007476748) (lf 13490512069) (lf 13490512069)) (node (lf 1925347) (lf 87971265249306) (lf 1925347) (lf 1925347))) (node (node (lf 103914386186381) (lf 107213659177000) (lf 103914386186381) (lf 103914386186381)) (node (lf 93091568025198314593337380) (lf 9371720694350722990108) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6241820741) (lf 13153894451) (lf 6241820741) (lf 6241820741)) (node (lf 16443547861) (lf 8117360116132747804708) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 11208302727) (lf 8658034753) (lf 122054381387856) (lf 11208302727)) (node (lf 8264866511433774596240) (lf 1144021519816441908) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 68723570810925) (lf 9372062974519473537064) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103053766813) (lf 999873890375827464) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 927837191354318991) (lf 3309873) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 10920688686960707141640) (lf 783713206245113886) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 106115288670369) (lf 9371954901322555981888) (lf 106115288670369) (lf 106115288670369)) (node (lf 8634112179769926238370) (lf 9395896332) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 10805780631) (lf 3514795) (lf 10805780631) (lf 10805780631)) (node (lf 131403519221903) (lf 6641539518842936737816) (lf 131403519221903) (lf 131403519221903)) (node (lf 1679555) (lf 1112477079225761818) (lf 1679555) (lf 1679555)) (node (lf 140203773485231) (lf 891797393983979546) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 18144022421519) (lf 878287699444989976) (lf 18144022421519) (lf 18144022421519)) (node (lf 1564851) (lf 8264952078723155656732) (lf 1564851) (lf 1564851)) (node (lf 12618104422856248573974) (lf 974928) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2040053) (lf 122056797306916) (lf 2040053) (lf 2040053)))) (node (node (node (lf 9740205152083657170948) (lf 3178765) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 29139809902627) (lf 1008916280780783688) (lf 29139809902627) (lf 29139809902627)) (node (lf 106115557138589) (lf 9150449846254446313516) (lf 106115557138589) (lf 106115557138589)) (node (lf 1826911) (lf 78074720927756) (lf 1826911) (lf 1826911))) (node (node (lf 792721505079361672) (lf 3277117) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 101716705222793) (lf 1008900884195442732) (lf 101716705222793) (lf 101716705222793)) (node (lf 1613893) (lf 9372063007504822370404) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 693632416530776078) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 120409073885339) (lf 3441009) (lf 120409073885339) (lf 120409073885339)) (node (lf 3288703017) (lf 6198817663272125448220) (lf 3288703017) (lf 3288703017)) (node (lf 6376005711) (lf 135800424103968) (lf 6376005711) (lf 6376005711)) (node (lf 111830139851395718072385586) (lf 738678305187987488) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 122606352326807) (lf 878307490923020316) (lf 122606352326807) (lf 122606352326807)) (node (lf 8120705081) (lf 9298023790048298139676) (lf 8120705081) (lf 8120705081)) (node (lf 14430052505) (lf 15972810803) (lf 14430052505) (lf 14430052505)) (node (lf 16846119099) (lf 122057602613296) (lf 16846119099) (lf 16846119099)))))))
set_option maxRecDepth 524288 in
private def p41957 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x481a913c41d08c148964429223917a08e2910c5d10b92482244dc98f1135487e4ca895aa43b229c4cf890c927b265c49e521b84e60ac290cc4fd0e7e15c290bc741242b1cfc3cd5213845e4846453899f116d483e02d80e301b948361b491baa29318cc8a4520b80b600fc0718098917f241445f52098ae2481e39d87390f3548162638234a4070c6400e80e0a403107418c51ff89ee010c2a68510a3fb4134820858b207941362c0857f209947ee0fd9196a3f3041409351f78c66440435351f58c7a1cec2b851f3804615c28f8c41d062d47be31f8188a3db09e418c51eb90621a9a8f4c7f70631479e4fc824713fd470602291c0a3cb13f43cd51e38e7a478619890daa3bf09cc18851dd84e60aaa8eac1b923aa02ea47ec9a111f9476e20884e0a3b31ac432b51d7881e138a8eac561030d474e00a818aa3a315bc18c51cf808a46ce13991b2a39b18fc0c651cb92f623fa8e4c905111144b62ab85552259471e2e58674a38b007406e51c3899a08d28e0c331018146fe0a9822e917b25ec45e51bd80b6038c8b151738e7a0c648b98314928f26844a351bb8e7a1daa8dcc73d063200942b851b786d2037a8dac73d0ae146ce19882aaa36318cc35351af81be03848d6c05b01fd46ae1b491a98e7a436a8d3c6cd0aee071c31986a70cea19e441591a58f7620628d1c05b01c6036a8cfc4f70aea011c8cf51a1827224e28cfc6f70a21467602d80e901b5466e20e91998e7a0c628cbc63f030d465664080b31649464e2bb80e52323071c05d518f805602aa8c6c7d30f9e1aaa8c5c7d30f9e1a828c4c213097a03828c3c273004d46162b1855d23071c243b4518181da45fe1af80dca2fb02ac43f899f114e0664896517b840645928bcc54b0fc618842858724a2ef00ac03c517588620622892c19322b6041489248ad92f622b28b9c273067945c61398318a2df010c04d516d865e45ae13982aea2d30ecc1d88026a2cf1c242a0852aa2cb0da4070516386d2037246fc95511bd45860fb8186a2bf080c351515d9266253c2d185550ca9448601b9120a2b7028401981a5015145660fe820107e141de15e9076a2af15d406046a98092144a352c6a90ace1a928aac5690ade1a8a878c7cf097243c241bc7cf106d454e23c87f710314546021854d0a25453e3f387c7107e1d3c413514d875a102c1e5514b80ee222e445899f10e945263668678925324a42ad5147921e24b28a2c037228702ac8a0c5a3227f22244828932a27b12cc271513b8156220c03c9103931e21e24d6d1031359109e1d38171084d44e61d38426a26f0f6c1eb8214a26b26bc4d651338c6207ac0bb513187ce13a2897c25109cd44b60828176a257447c0555129911a243e4d0890ea24f172c287512582ee448e849887ea24302a4281911f9112241448a511d87d6085288dc91b131e223a88cc7c920ed23c64d788f0a22f0f9c0b55115827216942ee51138eee1dcc830511182ca025a887c5e50d4544362e2879aa21712c427448e18f8a0fe44705109897a1da249cc7c50f4642343ed91031271428e16e83d321462332865c1f107a6432c45a48e5836a3a3a438c87111c9441e3e787f110653a7e74f8e9d0a663a82882c3ad0902101c3de83caa20726bc4c850ff88061f1487f48d39306234a4cac99713290f3e1d683cea2031fc440c50ff85c61f6c87ec8d31306266287dc3ad080e0f2a87cc4030f8a0e943d2828911c31f6c1df88e11325086e25f8214842f085c1f3821a9d07067474150f7846243d644089a1117143ce25984e8930f24fc4b8c98312e121ce43989870efd23864d388e0a1e31ff441b48e790e6239c1e94909921223464cb88d092d726bc4b5498193062602877c79307e1229620082e302b6234c4c188a4a1db1f041e650eb8f9e12f441b88390f260d641f850e98aa2059404d50e78a663442872c2ab0df5438e1d787cf0ffa1e6a1e4c3ad07910f361d683cca1c312843f48425874e109286fc96b135e233286ec9af1271384e3f888349c23385470885331c25436e1398312a1b3140c4838128a1af09c41674907922622764bd889c903f18e40c343c7875a0f1a40dc81f0f06206a275c3d32146241a273c4eb07ae139a86ac1c721a7011c05d50d1896620da867c5e50a5124464c78910a19b0f9427145df8f96177a841c0472105432e4cb88ea8a5713e429550c9808e15d405e50c7866e02f246ec98311b9422606d80dd0132025c0a484bb082a4222437c86f123943161aa876890d702ac441886b12221412861c12108cd430644290bf92f6252a85ec5ad0f3542ee3dc879a9197255446550b9868a42c285bc63f0ae1423e01a908f0157028405550b5807a0b5c29a90b380a601e2858c0a3019142be1a980dca15b007400b90ab86060262854c41109d1429e2ed89898efe24ec4d38988922f267c48b50a5918e268443b50a3935e239a850c2f50131427e0a98230a13b0164064509b85fa026284cc4bf0fe2422a84bc87f212b267c445415d82ba0fc2849c99f114d424645489a11119423e14b88c99106263c464495d92be2572846c5a50bb5422e3e7869b106d42263e882c707e1421e25c87fd087d42162cd80e0a10715d428850818f9e1d8c1668710a0ff17b40a08620a0fb1b54374507b816609340eb507986020bbc1f850778daa1c023ebc7c50fad) (q (ReplayFast.packedGroup 6 0x262c3bf473792f21cda476c9770e6d16a649a85a88ab7249c2ad48eb924a156a474c9230ab50f4e47683d2918b23ac1e948c391d20f4a137c8c504dd2306460826e90cf230c137401190ce0042436c86d002121a6434801090cb2194008509d8b12028c84e52b7808614428a8c4f722a1453e254914e9c271f3c70946a989ee1aa2868c7cf21a114be27c852e8a4f13e429348338f9e20ca41dc7cf107520d63e788348b6713ec2d9450f89ee143a41cc7cf1071044e1d9811287970eb41e547118fa21c42296c4f90a5914a627c85288dbf13f436f450d89ee143228ac4f70a29144e27b85128a2313dc28845ed8fa617b294ec4f7253943662cd90d8a10713dc84152b581da0d4c0fb80df0ad2436a959c5b50ce94ac607692af80ce1654857517d814245f2186c021061a062a956c32921b54aae4878876a5530ca415752a785561f0487d52a589de1414951c6e125430bdc157529f8c724a6a94ec0490ae6174437c8514a5371b448e352998b2615c2592c6371649461e0209186a38f15cc8e352978b22443a94ac55d0ace19d2949c0ed03ee207c131801b021a135c26f80d925230d5c1f8497d92aa25f2947c32905594a3637686f30f354a2e194835304e60c4486d85690e8210fc06f515f8b3218cc366915e84ff09fc09352898b360d7c3b4517f8b3645fa437c0110a3a21bc4365287823e01da93dc0f30aee49ea942c4df24f147f607a855123f9032602c80a309e221dc446891900ee01e406380c90a3a04dc25382bb21454a0e0518877111a01dc063814f03b2097a93cc05d24f14a0626b835d074149fe278851d00ee17540a786d10b96186293ec0f30aee071c93dc32d017d496e077925aa4f3017c1f8527781e646462bb9190a14745dc03b8401214543562b980f321a949ce1e988eb132e236c1a6526d8b2e18cc36686a2a1bf437c16e525b8aee071c91dc03f017521f6482887ca46b15cc86a52318baa053c30c522d837a207a8fec165013f0c0c04ec09d0026027a8dec4f70ae6172c024850ea36f1cf41aa831291ff014c8bb45538aa6403c2be900a8aa7154c47f92710b0a416a15ac2fb07e10ab615a801705594366032836b01b9320e10383f0964b18d43cd497ba3fa16142c3905c91ff15f42bf904a8aa715ec47f820324e215f42a980df0b0e0da464148ffa4e215f47d481a724e215f42c38c830aa623fc4bd857b241925ee2be858719063ea4263837109ce25ec40d8b2492f720ac9188fa9098e0dc4273857b0c6646dc0ec820d087e46f42bb925a91ff49c42a988ff0af615f42c3920d190523fe2be923520aa18cc2c38c8324623ea4263837109ce15ec41591b7041a1a6c21f925b100615f486c8f6c91df0c141f8455787a6242c477455386e2155c2a9922d01ca206c938857d0b0e41549248c83246a48c491d92472482107423188ff12f622140568edea48f2ef41288c80a47715f42649062a45b154c1b8857b24e215f42c38fa91906131c9189055246a06bc273881b190248b40598bfea46b202c831522d89ce48dc10681d3175e4904843920c915326844544f3b866246aa0d1d22d034606bc79d522d9f4a06547b451ed808a0ac263fc73f23d922261f8806506c20382440c72f0e5a1b7438845538af6155c3198c7f0406039407486cd231a1a9c35192710afa161c64192311bba3b7c9238e61015a00ac4448881120a268448a891d10ee48b42be8e6100a617542a99235204948b627b8573245a15c48fb875f0f761ee407080130a2948d629a85050a4201e437086fd05a21c9c2fe872898ff31fc1b884e724e215f47d486cb0afa161c6419231098e15dc319857b2476200c91a81d9041a46f40ca8f6ca37b48c42bd91bd1ed948d62bb863323d61a9c8fb882b0f0e1eec33a81c1246948ee2be85770cf248ec0598c7d10ae418a641d11320c931fe938857d1f5231fc0d58ede98ff0dc4273926d24e215f4918857b0aae3ea476f9063098e02b4443888112aa268448088b924e6212c42b885d08c610749208c81190631fc41592758f622062939c371240a076491b5271a07e49be3bb9050a4db444c936857d0b0e4192893c4f70ae6153c0219126a4db40fc2c0904ea4c318fc1069260a4d721dc934c9a11101499e27b80490a2149960a98076a10f0ebc843526394de29e44238a749297252c4bd8912a4c3061c92fc01b01b531863fd883698bb317462c884718c149761b283f0a4a712c4929821ca4571044915816aa4b7490457d443f875e12dc21f525986d2421291dd23b0cf148861d7843ea37b46f4910525786d2495639e8312a4a70f6c27048a7914e04a44cf8896a4a31d043cd524f86624936139831692df265c4b7524b8e7a0c52924c1b1036a3b6a923c1b11dbd4916131825f0822138a921c5ab0f35490619e83690e7a45c2910c5570aaa48828cad19517fd48fe00d818ca47b0074157523b81663202901c3690e7a480a91cc4c91f5948de1b491aea4630c6c18e91ab1fa548862318179212623ea8dec41d246143660ca857d0b0e41846f08ddd0aee15ec33992210b6a409408290d9237a398291ac43f246148ce90c879aa4630da48dc50d98076154c0a9853521b148be4a3892ca45b15cc910489990ee21e64d0889880ff263c43c807d80fe000403e522b87ce1382910c4f7244219ca914c5d10b92) (ReplayFast.packedGroup 6 0x4c7c0bb53ed803a0ac29f5c8e7119a0b8a9f4d207216d4f9e21b843d10694f960ec80c6a7c74f5c11893e1917a22429efc041012e026c17a80faa7bb01ac1f853d78b1a4f5a9edc1db225a031a9ecc10502514f5e0f180c6a7ab17842d953cba79622329e9c0590b12076c0c993d1818e425c05452cfa59e1da2954c27325514f3e0268076a79b4e7405453cba4d2456a9e4c73d216d4f1e441910324c94f16189801701814f0e01f80ef01754f063848728a77f0d9406c53bda23e4b4a9ddc89d11094ee6386852ca76f226c45553b5863e02aa9d9c2790dbd47de8fb812ea76307ac4c5539ba7364272995c04126554ebe0808186a75b0d3c18953ab8b1a07ac06553a9895e138a9d3c2030b3246729d2c0e90b3643648ac919ca74703a402d91638b36458a9d0c63126ed4e7e368825ea303166c8c0539da23e14129cdc88d24d202aa9ccc7c1079d4e5e082819912ed4e5628f833f27271bf43b4539186d20c629c7c6e10a094e36321843d03154e2e2c691eaa6e313bc9b85389a6a6222c03a536b8b1a4daa9c3c021055d4dce18f82d726e623fa9c2c40d07954e0e28f911b21394e0618f82d726ff463c9359176a6fb19043cd41fd81da49841af90d9040207f48ac907909be0e829bdc053005621fc44189172206244428f88ff0a0a140c9bcc6d5057a1c043d6896d92da249c374537783324be29bac31f216a4dce935918ea6e306cc2df8996a6df2234447926926db243c881933ba676463a9b5c1eb018d4b9e18f918f212e4b9a9b4c5ad0c7a1e6a9b3c59321194d962df8128a6c7175430c5361a12e4272994c04326514d7e28a840926bb1f0c1e5535b90fe02ba9acc4b90ffa20ea491c6e912a2248a1e9c97107a54d5e06d806307e14d561ba90b0a6a7163c973535189de014c29a886d122a140a9a7d2ab0a054d360b28094a697166435353498c6224a44588176a68f10241e553458b8e173c3cd41638c4a19520aec16302b94d0e8e480a8a68314c4888533f90fe02a299ec91712194cee01b853511fe4ce61468504a66f12d4910533592324cce93480a8a663245c43a532f8b7e140a98dd31b26494cb6022833701714cae17e8094a653150c0308096a64f421c4b15325820a06740bb53238ffe10fa0a3c3f10286051c0135321a12a031a98fc8ad1122031a98ec0f3065a4c6400b80b8a63748749695319865a46da98bc7090a4d4c56486862b11d14c4e1349198a623144428785c70f7e1bb43cd50b78b2e42da987c33f21614c362a6850ea61700e498540cda1220332985c29b025e1b842da8514a613153c04b530780c2009a982c5f50a514c0e2f28526a3e3041431580a326020cfc858888d11520044965826923e14c06189831504d2107443488ab02f54bfe92790db067e1074858909102f548061349200a5fb4aac28252fb911a22a497cc10502ed469e2cb91a6a5ef157405d52f582ca0272975c04525d54bce4a28654a5e303cc97452ef8b6a143a976d27901294bae19880b8a1a715d486952e9865a4322973c04d21714ad62a2872884eb09d495a52e586aa1daa971c5510c414b8636786a2a5bf1f7c90352dd8efe0b642ab52db81ea0c0c1d052d98dfa175429152d786a6037a96ac62b02f11be600b83128de31bc437c879aa5a716fc28452d18a961432967c6fd0a454b360d980aca59718ac964c10502f54b1e2a7809ca58b010417a8094a50b135c94252c3805602a28b2c06722c94b0639e91838b26460a95fc63113154af602680c6a5770d7c06f52b98b2614a295ac6ef0e0a1b7a930c0ed06be166c06f520d86b244ca8fbc28710c947ae02690b0a30f15a4189517d8b2a019c8b151678b2a019c07051338e160b3a892c0330155448617e809aa22b0d1484e510f83d625dc867c007018d428e2a2852aa11b1c24295508980ce242a83fc2ed05fe0fc283bc59500ce036a826c87f212a42c24d3c591134d24de03084f9230d170e49b85c2935f166c901426f84de248a4d3c633221d269601590a29343165c8fb499f80b642224cbc0a12241263e052912490d700dc435498d8fa641fa4c5c03322f923863d288e093070ca495a497b8b2e47aa4bcc7cb222925de052913292cf1f2483b49658b22433a381c7c90e051c063e487008a0713bc281450789de141a284c4ef0a111416277850488570e9c2154423874e108a2edc7cb0bb520a63e5908c8fbb1f143ee47d98f8a1f623edc7c50fb517763e585dc8f8f1f1c41448278f8e209a291c4f10a4510a61d3842882eb02940ba417b814a05ea0bcc0a502f1146e278851a8a4313c4290451f89e2147a0bbc0a502ed032e05180ca877f0e941df40c581460312066c0a30199031e05180c68a3b13c428e40a9814202a2056c0a1015902be05080ae92ab25544bd49638b3648324afc59924c125562be904c9217164c8b348f9921623e2462c997118924164cb896490db24144364903920a240a458c9051161228648288a0912b241444a48eb934223aa008c9a10021231e4d088c69283257c4a0493792be24da48fc95f123d09be4c1826e92a3260c4b348d593062352433c9a710cd24d64d389a4924f269c4b148f3934e23ca460c9af1181235e4d788d69203255448045a9931e16a2434c98f10d1246e4c7891a91d3267c4744865933e2192492c99f12a11dfe4c6877e9247))) (q (ReplayFast.packedGroup 6 0x424c84a858d221d55ce4568930aae31f4c3e6861aaa8b55140828f5aa79b00dc9e6556f828a009aab6c27300820ac2ab5c7050ed155a64568885015d559e2b785670fa21f3c3b755658f860f32ab1d5631fda0c8c7e0556386420c7c7e25561863a3abaaafc4bb096e46624d8c7e7299e203c49a89b089a3127c1bb82bb09a155762e68b24aab744d44ac55598b06032aaabc03b0a055156020809124351e963d29454aaab23c44d1512b806e44ac28155538ade159caa8c7d10f9e1d92aa7c02f2a9b013403c554b8ade15840608017062d5516aa28f5a90d713bc43555498ad60f8caa3c06d22d1551680390311e2e066c9d55543a12a42729d5d3ab2a8342444bb553f9ab242746e8553da4f2026aa9dc01500260532a9cc5851e6114962f685250c4154de0269321a64221faa9ac1bb29f554ce0ec86a2aa63019c4b2552f807e03bc04b552d836653dca95d0c10ca945961019164aa5353f42999527925a5496487932eaa4718942bf88eaaa43235c466551f80b2147a33ec9a5231d19de33b85610cf950ce0c89432aa3b158c18c551b806e529aa8cc09701320b14a0d551790461a3aa8ac1cb067202faa89c015017554461a9950f89ba0e7aa86c0590a39542e31f81fb0d45267e0218543133d5426082862b2a0f4b2c0979505889e1962992c62b2649240e481894eaa0722c44a75501a10e4662a7fc5031297252c32a49a5805601348f580c722ee01dc253813506e60aec4d254fd8a66523aa7dc5630ac210c40c594f980420c5aa7bc033036602a2a7ac0530a3953ce01b80a8a86b054c0c881050252225c84a9093286953c6009801b0c7207042b8818b061e030297bc03f25ee483a268c3fb09a153be218818aa9db166c90754eb8f421f5a484c7f10feb1a5486842c9804e45a416483f089a30b8c48484d08fe71fcc3fa8570a9d312a441354e786da080406f54e58a9201849b354e38a66168aa70c4f70ae615c2a6fc577038e19d2a6ec73d2559536e3f88816a9b31fb489c54d7895a4882a6ac7a90ca2203aa69c25508fe1392a68c0670b2a0372a67c7e7104d5336246914ca99705f421f54c98fe220da8ecc62523b1531e07980bea98b18cc2cb8570a543012413986f72541530e00080a8a517260c94554c1866e0302a5fc1ad201a523aa5ec8030ce5431e02290c6a9771de44bf94b992de24f4380877d0bb552de2b491550d4212fc41a50a780a6189485348e391a6238a467c2dd119e1ba2a5ac0ed04060992949c1bd252552ce3199008a96306f4493c6390ce9233e49388cea95f15bc33a54ad805a4992a55d4a9227e523aa54c02b294f06b4054548da91a168aa52c6390315528e0b3815f07e152869908874a93f06843158654a93b1f34393549b8b32080c06d549980921bdc28a5497a64224aaa4ac8951265524e4959095257952460ed80c6a91f1af42d1548d90fa24caa45c053278f00ac9e34f118b063c429a4c91b125d403689f80a8a01316643514feb8c5623aa7c8c10526913c462be857f0b023e448068feb1e224024a44c20324c14d2e101934aa90f16340f180caa41313e490454858036026aa41c63f04395206078932ca8ff243c28154658f8251929c8c73d272151f60ec822ea8f71fdc91050a5a14a0a5aa3cc54b0dc2420aa3bc8ef012951c60739470a8eb0b441ce5471865a51c2948d29128e7084406d547186a602f406e8563003a0c4aa37c90f0a0950de31e9436933b155c4ce546d8c7a15c2a35c0590b12031aa34c5e90a51429e3148627006214d428e8077026e140c282851d0a3e16f436a90a6a8cf154404e5465854e0f228d1d1a30976483aa31c5990426468aa30c68d0baa14a2904c5932411517e1a280caa8bb151c4cfc59500c214ac4cf8528a8b7018427c854712c9509e01f9426a173163c85c54598aee070405d54578b7e4cbc4a58162a8ab0fe43ec54539226245444e887d289f513c09454418076014c29a9440a8a315149b3544f800e01daa26c6330bca1b2c297875d0d41512e033944989f215144b254478b6a140aa22c10527f912e63fe84b910694f9e0c693e70d55510e026803b28834994955d2ab265f00ec99744eb96522cdc28c8b40899f13ac267543f8e824d129f1c1e30d664f8aa1ec6e105314aee07392baa877058c9eb9439912a253aa1bc7410ae150d602693daa86700b4026926510ee21d4454909527b550c60ed92bca85f172c29f850ea85b15d48e0542b865a0302a14c0470aea509e0789425865a02f2a11c0470aea172c2a5850ea84301d41da82d10555507e3658672a83b084c8d7540580b65012477c2f111dd506e0b4816107e150662a8805b012e02640b4816105e249741f8820b01b1505e31593fd0d664bce84992f2a82b162c474529181b64a4406e539da73a02baa09c8a1129d50463fb818ca81f1404538540d80b603ac962525d86c24972a05c21104260fc2948c4bb25215026020805b01d64282a03c5b502c71acc0b1540581d642baa01c87724d24b0a2f5c5eb0b6550061f887e30e5d4ffe0ee8631131d4ff60ee93fb8c6205da13fc27f10c94f1e0d293c6a7f30db48d753f780c601941f853f58092158432186410de21452641c20b19054f1e9e380a8a1bf0af486f8966a7e7155c4a185db1052189c32a53f18c56076c0bb9211a42208c29f7c62b03b6) (q (ReplayFast.packedGroup 6 0x200c94e9037031e0ab40598ef3063600dc0578885117a221c4808fbd202e073455b8463083a486c00a8041031a39d40ec91be956f0ab426383292005021e0278815202e1ef43dd87b90f62021c7798ab7077a2c5e4ce8fe6956f2c3455b811f2b5a19ac0e386211f7a15440a98e74933b0cc41564087809e205480b87bd0f761ee440181b100fe00ccad680af0cd6221c43f8901212a424c0438e75133a3ef458b8467077a3f9c02093ed01292c5e2639003162e0ef47f3804127da4b1258bcab7045a2c424cece75043e06f47be8105133a130413281d902ee05d48968631088641cc57793a709a2032c79c499d88ce107e1de956d1fcd050602680531e72414483b81d9040605dc3189072810f1eec3de8815202e06c43dc804f00fe00cc057887f122e56b433587b10c421514043805320a1021e310861b0a8a14c42ea905120c615f428e407f86360c8c1568fe6809f20543de87bb0f721ec403f8087009e15dc0a0803f2b8602ea0a0c0870aee0b4480b8e75028240dc20f8fbd038e02ecad680451fce0ef4586811f156d107e0168577202e069c0a995af10ee49a443c95a6809f1ec440a87b90f761ef403f8087202e1e0c77995b71cea571c81b84ef0056405c0d882d11c0a38240548883220656bcadc853122ee265c47f804d009e01448288f3920ee054cad681570242532c7de81bd162e2c247be9595083e2672ae3c2d1028156de3dd807f0f6256dcae1c66b25c5570629885470c3641442ea95bf8b125432adbc7bb0f7a205480b807f03621ec43dc80872b5b2acc56181211595021e80b88032b5a39d404880870a2640dcadb8ef303623bcc01b82d10152221c46f89012b7e3ef407a80e920c6400c79c95c12b8657163ba9074ab8700dc054887f212a0dec84e94e520a15706779901720060c8423183850eea107419f95c0ab7f56fc83155c1a2e641d2adfc21f0122405c181900309ce131c77980370152221c4809017200603ec19084630eea107483a94e5248241442998c7aab6f405c92d80f11f7a400c27381a7098e56dcaddcb5317b204845fb55ad85a2405c0a0903709de00c4add887710ea440c9348879115224bcad695ab1de65704adf866b038e02cc05881c11f7a3df40528105288a049c83983bd1fce186c15985e504d241440298864ab7f15dc80b8b51077a3f9c02280c10726400cadf8fbd09ce131c5a955bf8aee03943688f392b7e19d2ae0c577031e066c0d38f7d1f7a18e407286751e72418c35685392b67160c2d155ad8062054cad98fbd1e721b44adf94df2b5956fe319863920e63df40cd95bd820a25daaddc2d12b5e56d6ada95b982a63ef43688620ab6f19ac31055b5806214c41228078ab6700c40a98fbd01ca56b2122c0530a8a41420a0c57308b21454ad2850d1fce00a40238887110614c41de8ef31196440c8bb832301130024149407f85a2205480b87bb0f721ec40a780891cea09140a090370ae6569428688830a6201fa0a0ce75029e405cad78875212a0504ad8d5b103623bcaad8c1a71f7a0964a6f80e50c6618e479c906320e63df42c1959983d64af20a0c14f1cea56bc881892f10f622f443a909510ee49a40188415202e02a477995990a6256c48318fbd0aee39d40a080e71e7201342c180c727ae168c0ed90730d5a3df431981c10ce905067de8577029e400c07e84c72b3608e4117866b0d6e07640b59073028252caad8c25929be039431986391e7241cc8878f7cab37131c11c86ad0d6e19d43199072ab3339d4018814f2b5e21dc93480a91de6440c49784152b36418cad895992b6556c6881892f10ea4254079839701ce3ef479c804d0b06031c2d182292b6156ce8318e75202e400cad98f3901ca3ef427384c7198e1adc839816b0bce185aad9c14f018655e407e824d04ae0dec5fa55b197ea076c0e08f7cab5f0b4403e959b8a72418a122c0891cea053c1688815202e1ef43dd87b90f62566c298807d10ee49a443c95a5206e00c412285772b5b3bccad5c1b1015109160a790172b4e063c0cd81a703623df47de8ef30c7202eca6f8015048a207aad3d01701523bccad383bd1fce0114ad4c3310179569e5618127038204147be55a58ae6116428a8fe70052011c77995a38362568619180aeab37566c81b959f8ae61432acdd0631cea00c420a814f05a214e45858b2700fa21dc8819269125e566430b814102d6048c56480a9038e3bcaaccc6ad0d96168c2bf90728113205480b87bd0f761ee40b28fbd20c602240498513206e02340d3959b28b641cc35b95990cd656765648acb0a022b42acdd0510a662c2c1de82fd1fcd56665948b310a022cfaacbc577038e02faacac7a30fb1564e33187bb102d564634d84bf1071563e2bb81cb0181563657f85a115f955a6138856b0082017c0134c718de211660248514889b11642268bab08862eba226c459088e11346344c67809a528403c417b820a00ccab4817a88b32eb4633845918e1562eab18eba9903072424b4c6dab163204636844318ed562eac58c71089e31a2ac5c44908b6319a4c6c98d0bda17fc0a48260ab13059407c5587a10e1daaac2c03125fa560209dc13f0276009aac1d1470b45560629c803100ed55fe199900eaafb00dc055557b8b0642c2abcc583229701348a590b0aaef0d8c1b383f0aaeb1bb438293b2a21f) (ReplayFast.packedGroup 6 0x54ca8a0c04d134a0a348bb512f84e610c418b512d80a6147a88bc18f256532b632b9343129d31a608885b2989b0b5c03e4bfb81ca080c83b4bf789f214fc4b24be3a24602a25f0d52b01592f7e2a0926697bb0dec11a4b71827220a25b6d55f04392dae03593b896d301a49ee4b678aea143a5b2cb5b1f6a1ad47d44b63897e0632493c1c1124d2d86046841502d52d7e106818c96b71b0435c905a96b315dc8e04b57836206947ca4b538c6616443504b51872e475a5a7c0470a292d2e0268583162f523403b4b1380a614d403b4af985ba2b4687e87da93bb486c19e49319262168a210d5bb0842047c4ee4ab7a28202a24eec11d195910862108b5293b71cf44cec4f92531266e0d281a71d8526361de8b5092bb054c11c47a5823e5602226c04d0b064af4445958088432d940918b7085cb064ca79414180ce165429441258b264c5a058cbf517ee14045fd40878822139203fc5892a71013e3dc87b1009e021c0a08e75024a418c0a08e750162199c3358087029e013c40a90170f7a1eec3dc87b124763bcc03f81651f7a069c56a8ad115862af405683f90f4a0a3c4428999117a234cacd82e484df47cc0c541418162199c043804f102a405c3de87bb0f721ec40a08ef300fe418c21086ad029e02ac4419269220624b4137805320a2113481b886f8a7e1432226c5390b46160483a87090e4d0506210866b0282418a210c0290062091481b41418d5a053c80b84211e7205043688fbc8283405c10f81a70282039c80184e7098e2f645fd8b9b051e2c5a210c04d0b0609bc43b910324d224bcad29037045314e42d14141933a2b445618abd051e3f9a058c087009e205480b87bd0f761ee43d882291cea02c40a08ef3133a3f9c1de8aef16260a3416b8af907730cb48014141845239d483187b90f761ef440a9017009e021c0a787b1016205047de807f005606ac1dc80af1e72220c4429103117a09bc025805320a241dc0ec82310d6e51248394141884215dc2b98ef3206e01fc01583b901563ce443f88832126440c0a0958088431084779807f00560ee40558f3910fe220c8499103028201dcac0853108990506003805320a241dc0fb8f7d033e0502210c1c729be02ec31c80451efa3f9c0cd841f877a2b0a202c01327d902c673a814f0162101480b8ef31f7a06ac73a802b00fe02bc44191030842418c7798e75083e14c429c844d8a1a40da20fc02b083e01da210ce750ae6418c81b9581083f014c82885450e5d1016779802b202e01fc0a7824d04ae09042028f3901da418c80180ab10fe220c84a91032b62107c33a855d0ae640dc29c958100fa012c16b80e11fce0ab418492032b89107e779901700fe418c801841f083a113492095c4883f18e47be862302f5101683183b9809a00ac0558883220609beac08077206e14c4acf40b19cea053c80b80b11f7a0394a6f8f3920c618cc31c804d0b0641cc7be81eb257a2234447926922065694ac09036816315dc73a9017043e069c831840504de131c80180e71e7202c433a86330c7241cc10b8f7d03ba1adc5c5426fa0c6405c0d385770772039c79c80b104dd1016208911709c902c60e080b11efa0914a198539206d0ee68319017034e087c2bb900309ce0ee47f382ad016619d45fc86330d6e41ca1dcc3bd05ae3132137c21f0cea18cc31c9073042e3df40ee8b868453154411442458ae61452114c7b10f72013c3974125811e1cba043c04f102a405c3de87bb0f721ec43ce8087045204940c7866b038e06f47798f7d00fe0ee401980af10fe245c31084051cea09142a59036848b14c401980af1106440c4438901020a02847028e09100613bc89593cd2b6a091409085bb10d2119414082b90dae108413744058c4203a4ae08f38877304940c780870452071c77980330f721ef440a9017009e01fc05788831136440c0de8f7d020a19ac3dd87b1024e0ef47f386210772515473a43b98a62091403b41258452205480b87bb024a06c40cd8ef31efa18e436894de824b1eec3de8229009e1ee440a87b10f3a0ee44ed8b4b16a22d5c5ac8b5b13ba100c147841f024a046c3ec8fe71cea266494e8951206e1ba428086d716aa1b442a2861b20a2418c2ea80530afa21ba1dcc7bb0f7a013c40a90170f720ee41de841f02423f9c73a8b9f253a0ab40399037063644ac1988ef2877308a410f80870f7a1eec3d887830f0a19145ee8be3080a56544cd86d112ba2f7c30d86210d8a151433f898d0bda091c1f38b85106e1a145f34229902a405c3de87bb0f723ef411481a707722f745a88be102a639d48a88551206e14045ed43b9902a405c7de87bd0452069c043804f0f721ec43ce83bd07723f9c156841f1cea054c5a58b5b0fb2197c4cc8b5311a6131c16e900305760e245a7465f872a139a20fc41f202d08a6043804f102a1ef43dd87b90f62200c3c2866b0ce2197c7f3818f1f7a405c01c83bd04522adc81b8b5f06460c747799003038203c40738f7d20c639d479c853928652d7e0c7901708ce240444380a91de602cc5b18c6902a644bc0788e74956f1454ad28047110e3bcc480807f08cd08a67de8ab704524b4481b4ab782a64b8c73a42299f7a405c1de8b6916c22db45b58501051a08a45b38b6316be186c05987270aa205240e68525041a03da32fc65f010e013c40a87bd0f72)))) (q (q (ReplayFast.packedGroup 6 0x58625e0cbe70e9e2f02b60c0eb01b94c462a59310a7b706449ed535180624d429f7c19727dd4c6e01d931aa7e3065c9f8563da20e58f2a78c57729e153f62be94fcab0b14e4ac253b18c624ec20bdc19902f5505e0cb9416a89b1644a2656a1805a5a82a86c5892a1958a64289628ab5700ecad5529980564a62a1ac02d286955261f09548a51703b494554d3880e534a460c3a91181219e1d488668b5313cc2d452d380764b4a470c3a511c11db6258876ca8ab0104a2a51d581ca4752a95c0f32a55547e2c4951eac3b1294b0e512f865e44baabac73f2ae954562bb9514a5430ca495054d9894a5362a73c59b29cd4f5631d93d4a577166c95d52cb833a4b2a8c4c599231157f62bb95fcac2711fcb094b67808e2d9a5a7c575169d4ece39f93b2aacb102cab254cd8f7a533213ac73904e95afe07a84dd07455af6432887500f1451e8a38504ad7704f410e56b983f245d2b5bc6390b6a1b4433a56b5895e0dbab59c2fd01395ac6312868cad5f07640c656ad8e9e1a3ab55c7492161259627c8964ad530d549865109a2121d92b53c6330d9a19d29dec037277a53da88bd203222e53cab52c4ef132d5a8e2ba90c6a2af011c8ab56a187560e94b4fc153024d4ade2a192b6ad3b15d48ff569b80a65602b4cd527291d5a5e2be85372259507e319941ead2b18e40e1867aa8af06a4a2b5693865610b41a88310ad2310b418a568f8d665a36312952cad17253c8e494f6a14301048505689a23e4b32b43c7110e515a16a0d809aa223016c0749110a157010c2a790aaa5ef07d41f851a380b600fc05d92f70aba468aab9d64f2ae65112b41c99511e95a062c88570acff00fc19680f1017159f60c3856701b559ee02692828f4b014c3d25679833202a2b3bc57f0d5e168ab3ac5e50a8a0492b39c06728a1593e2bf964eace301349eb53858f6e4e12b37c6250cad479627d91e4acdb22f484f544583225112b35c0e722fd45762aa85a291431af429c80310b7e054c0d4915d10fa2284a2756698a96467a9ecc19127b1478e8f1909caccf4b8c43a566580ce2fdab31d3cb27ad50fe27b8571243250faa3ac33f28e9431639e90c4acc31cf4944565f89e218942c288e8acbb1da43b384bf0e76422ab2dc6e10a19596631c81bd2535595e4108764acab014ca5649318caa15fc85f8930aca716348eb56518086150c287542f8ae650baa49c5832926523a991c90d122a425443e90b106f201e2493c577124d060e0c19322ac9f1adc2d1550d8a6a5432b26c0470b962d9a44cc1e30b1a1acc3128898ac97179430c56498b06523ab23c58d018d59160c7929aa82b1894a0a564380b603ac8bf5641863e02ba3b6c243010d1d9e3b685690ecd58fe2f386a2ac7b20e487884b3092d53761aa94dc901f1fa4407563b8332067477356318f4e58c2b1cc68316e158de3e1914cac6b0b0c3a69118ac67100c3ec56318fd2114c406562fa1ba268ab16c66b092158ae03982e2ac531e7c3ec562785760b72b12c7e70f8d588e2c19537aa6e4b0ab10c935132523264648298ac3f14c4895561d8fda1f1aa01c02b009a500c03c561b88121f0415283cc80ab015402b88c4ac3312c42725617881a1edc1e452e38b124b8a8e5d1cb1109585619f83a0ac271f0c87d5611a20601d2b07c9cf004d44f6209913ca3ab07dc0dc91d50176006c2ae80daac1b1cf481a489991321a32b05c89512ad582620a83f0ac0f120c273560588d6421aa76c36929d9580e02083c105f20aaab00d00706423b32affc3332b1d57f60e595e2abf7070406053b5806a4ed2afcc0ab2bef0c6c8d555f585d61c3486b55f38c7253baaf8c8150f3545d631c81c322e957be1f8925d085a0c424aec6bf099a2572af6c067004d57ae0d28f9aabd30f0417d82aaa3c70cfc8f155998b1a5662af1c0452bc5579e19980c0abcb22344549324abc70cec06055e1883a477aaefc0532bbb14dca56509f8352427aaedc59500ce41dc29481d90baa1a32aecc3eb060d575e20583c6989b054c62655d58e7a1dba981c5912605574e2f28b52a7cf179431f801b27cd574607a92f4ab9f018404c55cd886e0c42ae5c117002157262b18316ab8f1074927522fa45e195a932c04d257a222c93255c38ada009aae0c35301b11be619686f8aa6313e4a9855bb80aa077c06354a1a94201daadcc04d295948f6009923cab6f161c89655b580824aa244cc957112a031a03dc07b1132049aad8c3110042062aad7c14f0d5a0992ad6c3bd1631569e4979103295956960c680210621262e315898aab372234a9cd26929ed54ae0e28339017154662bb81c1247503160ed8235117222dc4549095019603142aa800702ed07d608681f5030d523620483c6a5ff0cc497f5471866651860e280b8a6cf019c9b3545585d209c415553dd8b32036a9dcc0e1049203729cac0430a254d0e1d384a30aad4c5e242881aa61b10c418a426f8c8610d413751bf8b1246fa491c73512454b8e02c9095122e4e5485846f981ce0d4c37c80bd0026005c8c380dc8df30d4c2ae85630df251c2968c3b5083a200c24c52c58c56065c0bb52b3807e15d49865299835602ba933c0310a72140a920c05b01c6483e90791a3a3465462901c0370a0547ce2a585cb2b3d475e3128925212a1acc9eb81e3009651828dfc917212a0164a8680c70baa) (q (ReplayFast.packedGroup 6 0x243c48b92670b6a1ddc83a964f0b36154c82583690e7a15f49c9912c8aa71ddc2bb86332e62154c80b8229098e069c1de831d0d5a52f423353c58aee3f947ef80b506d21cf42cd863323721dac9e29086af075e14497910302a601f43ba9782af0b24bc88181532efd51362bb944caeeb5dd4838578385ae59cc7f2577fad3601f416b8fceaee35de47e7547d8ac64782a26c4f92899167ebb58f3b0b3e5dc43ba964f20da41c4a7e97828b3f57f4bb5977f0eea593c80a9071098e1b2c0a981a72f0a21d443d8917117a08e4117859f03b251f4a5985e5209d5e160a994ad2d36012ca24904eaf07512c82757818eee5712bbfd76b2ee300c4496890f0a0a1b84497910302a65dc403e577dacea411abbdd67320a151f6a7a969b0baa21eca5988bd28f95de62be8053225a01e4bbbc2d512d95dd6b39904aaee75144805577185a245ae022833122d55dbe13a879aa89b5134a62576d822e2192bb5c7771ce925b636a896d0e015da602995a6aecf0294b74576584e60cbc1e082b2a347468c6f091a31b525d043ba8e02ae83166c3e787d12bab0da4aea546390421dba907c4890561448602085512241468e9078edf007e038c6ee805b2ec6154490580972346518cba04f91814a3e42bb1c55105fa482aa39c10d004d4efe10593bea8c7038c2cc946328e623babb0d0fd0fb15d7626686c1046d3fee35e8ffaaeaf000c9625573853e102424483c6a41f5d44ab98f8d1b061544907859b2e571dd47dd55739a265d44bae95731ffe5d5c17e8fc1007a369401f80e300b6154404b91a3029e063ca2b8ffd2e56072c7a68fed288a04141de88ab2ebf226c09357578aa2482aab9cd132ea25d7401f80e300b61544bab89c90b3645a4b95877520e255cc7bd575d8b321544bab575b8b0215f482757598d5e1952babc03f01c6016c90789c922d15d5602d9258aea720843b557519d765d3e3bb8ef285f30be417483f08c5b250441445a98c5a16a2b94c13d07e15a162a89684ae270cbc8d54d438292086268dc0210555344eb898d432e06344c68d85351b91344e29c85331a255c0e2ca97029a875c4c3e6878b0f021f4429884ff2e52350c90582fd0df61c92b94c7d30fa214c402d852d0a663752b89d7291bba5c4ab99c3bd08c14d960cb803102a604149b252f983224be29fcc59b06d246bc02d97330416081c19e88ef08620c6400b827727f15d0e3159742ae6f5c5c7215729ae5214e42998d231ba2016c27c9169007e3522b89d7132e525cdcba5574d856a4e1aba5d03f0a6a3982989c41d26254f162bb81cb06664f12ba4c00d025d5d1e2bb974583824702ba1c1970ca9033e00d85770382207c06780baabf715dcafd5737ae5214c402d973701c600fc90591a3241e025c17e85992e83053c0c7972b1f52416c7e98f6d007a0414a2288ab113604a409385bf077a41540e5900eae7f09dc899573d8c4218643f1869f2d861c2c3b757218b325c84b9dd1af06da0daca0d572185fa016c10980d32e42506ab9cc4cd0d7208d2b9bd7291dbd5cd600b9198ae67016c2cd83690e7a421418982070416005c13b88ef27f34fe404d572784e65c9ab92c59b2e49532e31985770d9616640228273066257f48e080bd299652cc353963f0bc2421c089924f0ada0c440688026a9970cc413980d323c20c443a094caae631b2c2bb8633039619d215ac2eb056902d631f820d0b320da407080df0036007c0c380b523695cbe086818cae4b483c17e9724ae5314cc29c97132e52395ab96c1c10c7219eab94d7132e5214c4907859b0a663fdc2998775209d5cae01f941981c65062b94c5332e263b52b93c431065e0c42b92c05b0082026c17e805b27f20dacb90c70b21ad4fe60b4941b19064fe2b89d7130a624d9cb9057238b7e1952b90cff92e3f444c831571d899a418a346c1dd0c621a32aa5c0a50c6224a44589444a3a70ccc21881bf29f6552c8e980c0ae3706a42df8162ae3318e40c4541d87e24974a0e56e7814a5b9ab89c5392e26390c29c853126ce5c5e3ba8e72ae2b10c424b57138b2a14c49078ebb0b2a483c9b387751de15c4625884e0a41f016c071803f241d5c3eaae8675102a2c92aaec6792aba19dab86c1ab04695c2e35f9709899608d2b83c35b01be12c41cf4f3d833206940d98f3ca70f00549c356c180b65b02b82d0c1015d51ce0319472a47f083491f9084ae071f443e980670a5d5c060fb81889f2706cc0d88f92929716fc4a5932eadff02bc88f8502adfb03b41ad820101b15bee997921d26495be635786bb1ce15bde26e9016adeb137c18083a29f071dc47c15689ad124cba719c7711c655bce34d869f0c353ee635786bb1f715bc63e8852eaddf06b40b156ed8b0e53d2b75d1472c9d389671294451cbd5ba62bf96e78c6223a2b72c2d100f95b8e0a994ad000e049ab63c2f32d8d5b8631586251ed54a462cc805b01d64a420bcc63103ba05e2b6fc6570cb6155428085a2adbb0eb41d78498adb70ecc1d7818aadb31adc360906aadaf1ddc80b56d583b2208434751cb815e472c230525f837a07dc92f881eada70be404a56d18f8245329bec64326f94cde18b933706255b3e0108184ad9b166410180dead97006401282aaad93166407056c787820ab2b62c7c107914d5e8ac9356ad871f4c0a483f0a93b1f44a4e4be7880e) (ReplayFast.packedGroup 6 0x3fda34bc6971f192ae60e486768aa701ec10085532746344c01b87430eee5dac9fc887f1106245c88189111572480a9fcd3b51fcd4e8eb399780a6371d0418951af83ee5ed2806c7751fc9344e3ba8fe5209e4dd47394ab98a0a1eb4bb893752ef5154e2a99780915f101c1f84553840201ecafb87770e8609ec01b80ab225621fc44189172206244428287ad2ed65de4bbd4201915e080403d85531b4a36a40b280e9014e13bc2a89111013a2ae400a82f1060a4dc48ac8ffd245a1b447a6825f033207244cb9563067a048468948af84024e8cbc0420180f600dc100945b115e3e347ff81a5201a593a457d7812ce6080603d82011f1a3fdc34bc1a50afa3e3401b80a924d224b49e285a284035e0493786970b3601ec053857d2e820da439e91af0aa222bc98d820127f20ebc1d8919884033cfc7a18f77063e080298dc73d06d25d042cd805b041a084c1088d771e8623bc18f973f22564514a0d85b50d5a5cf2457c59b00f6029c1b491af0afa00dc8d5931b06360834055914524d22d9449688aea137010484d46978b3601ec02d8037014e13bcba083690e7a46bca308fa11ba2064c054899724d216d4496964f2096084c108855111de5cfca0d941d2e7a1f8c34b861ca8c31cf41b4974102da166c02d857d0eee258c3b484bf0e161544a30821902c20524a738719013643c4b9a54e78c3a187c2da86ad2b06480aa30c551097e084434f869b1c0e506c1f893278fc6187a98dc36904e64c9a457cfbd2c9e41ca348d5532319080635b914480f701ecbdb91d52a0208047b6465d8c564c6a185c04528c1080605294e700f622bc29897b72f620394a8084ef1bba3784830974b09f2019c2ca8bfb214614a483b94d120b61c3438385d50bd2178c0ec820122b218c42c594a30fc60c2c82a9325115a22a42ad89530e8e1a42185d59706161972a73c07b2f6e0394bd188af00f614c4bdb80e521b2539c2cd91d509fe464cba0836922c651c406f96cd29a200740319199075e10fc1f894a30f221e0c3f185ed0ba61872a29c04122214756b3e91d4a67b162cb7348af80f65edc07295011bba3784a298013007e59f47308f6d115e076406c80db0b36418499e90550da2071cba3825e915f540403d97b728a659f47b680e50026526c82d8631008a3f4c01496fb20aa565c36881c7063655fc082819b077a05dc45788ab029e5d7aa29d50100f65edc07291d523263db482a97bb20ee40fcbde90612f7239840188587020a067499785bf28a6244c7e9889d025e0ef4a38900ea8a718ac05284ef265e243484988e928a64b2a99ec0e520ee40fca4d933d20b55ef68ea8f6d232641541b480e520ee40fcb6680d901be416c02d859b1cc2418499ed7ab2df64cbc341933caf77540403d97b7232641548ea8f6d03b25beabdcd79d00f55edea808edeaf6b44bc21897b3837615bc0c4533da67a5bb2993c73d23320c4c19793268ec71d8c3935503af52540c992465d8aee1b440e3955d0ae2197429257b1807e4442bd2d6731cad540603d97512a025e94bbf57af8d5e5eaebd5932eaf5b17540ec96b0acfb004c00a80e503ee06e4b3e57a5af02540607297a301ca4754bd2801d06d251c4a808962af57244c85f97a98c5616fc0ce8654a8ef0574a3b546186765182bd3c7d30f9e1a92bd2c0e522c522be0cd810504be099c0ec84c102ee22bc45589011136119c09788030b6a19dabd1c01322c55e86739979f8ee239d2bcdc0e52f355e7601f855122215e6e1b496ccaf3323bc0ae809caf2f06f494a925eaf2b014c4b35793aa4e59dabc8c6bb1de55e3e903910892cf00c44b38078a14716548514967a9ea147cb4d813712cd5e3631c81f4af17421c8b957898e66248a8bdc59922f55e160fb922cae8f059c0af925cae8b1f041e5532bac6e0f2c3de8676a4270bc42a888ef2d86468e3e6861e9a27154404e8c6b060a0f1a2a9c0e900b60594995407b9a26468c2a9978500f63fe28fcc19502a60ef48fc407b9f52398403d905b24263f4c16b803102a601f443b88791152231ca228f6d23a6403c18e83bd034e0a4c0068126a427054ca2b90550aee57f480784c7034e484cba28f6ca42707749099444ab8f13bc48b90a711d1514e39895c680f739847d4803100f6513482a49419282176aa26c03102a64cbc2df81a928a501ee7d486cb02a6513483097471fa60b5c03e887710ea21e448b807b1eda0834a5985d50bca5bb481f407b9f5201ec029944b207d5d1eba394caa89b1b2c2bb8de11bba5134a56887710f23cec7e982d700f63db410681c1124e207c2e685c500464fa203dc1530322041403d8129077a16d4b98900ea89b012c029944d207d5e1e2598838af0b3b7c2a9d1a31a26154cba85783867e1d9aa5ec5e10f35154e2a994bd2eff4004bbac77120055da60ee86310d1d52f62a98f8d1c8652f4b6ad6731fed52f62be976904524f163609002a6f3014c2be8031125a24ac497890f122e440c9338505225a4de403c5393857a25b22a9c553189b1ddc7de459f8d763ef22a9d76b0b3e154c62649679052261c4b34c4d989a1dd4b2793930a2e5dd4626944b27271ddc83794fd20a131364979103189a22847ec48fd8b360da44b196d501c1154e2cf976b2f06154cb27877500ce145ca2497748aa71dd4b2793c502a65dfc43b887511fa))) (q (ReplayFast.packedGroup 6 0x8ae3608e748447088c11594a0afe3151479057c9a12a5f22bf7c8d7069951bea379582afdb01349add3cf0b0656cc063814f0d5a4d6aa3ad54d28ea47aabf5c04d2a9a160ca3a90b0afd339d4ad986ad0ee21ad47398e6d267a165c31991bf1cad5f9ebee8f36afcb3f4c730828d28055f8e168839aafc342548f557df90ea23fa998cf371c3e3c9c783933d218a0a3479086fd11fe15f4998912caa2f163c31881eb2a2d314662d884d18a15f763b88f38afb7078ca3557d9841e25eabc1c6fd2f055f5ea8f95bf28d642741619119130e58e2beac3f106b20e84be9c4b30ed55f1e1ab835b28350d661ac97c6afa31f443e6872caf9f0eb41d882aaaf9b166410680daaf970764be4c33f01955f1e1ae83f0aa370d541ce513fa27e546aaf9c1c32be55f1684e874d2a3d5f0e83c839caf8313641d05401a0f25002457c3ad115d5edebdb888caf7f02ac934892d10fe42542c1941d257a089cad951bb86aa46eabded1b7003a4212bddc91710fd5ee61a99166887f10fc8db528f876a4a3abdbc90f271d5ec62c1892d125624bc934909522064b0c95e8221279d5e962c7914aaf475e8c82185351cc55e8e29985391cb510fe1af919912c60cac3fe843eaef7245ca7a5779875e0ec418c577186a60e7ab63c3352d8d5db66e385351a2d52d607696cd06b61b3c10197a7293601942cc94b495f3100c57c54b5a9464d5c26f94b4aebf460400e835f2e8207f41d79198ae9703b4ba3c3532d994b36076928b09ba0d4c1cc511fa59a447c969573d83f64a5ab9dc58d11d15cd619a839aae4b0d54b90c32b07355c7e19591b6ae3b244c44e8130addb1bec39556d5877a2eaab3ec01d002e025ab37c0610a5958563c88816a7671bbc9d955f990262054592879b0b8a178c94a85b3003614a29d9c707276556d617a95b4a62b4c5499755f785ce0d3c1cc54a1809a5282ae7c7cf0ecd56dea51861f0fc62da2a9dc0372a754506487892b125e141484a91032281560e43b888d134955fe3688ab88c5b18b44b9555ba6e24162a9dd14b23d62234934890f0152047c2815501875a0ebc24854e786560e62a30c1d90b514f062a293c0a8a700dc28286e122d950768c7926b279d4de626e9378a5eb03d417a92f4a7ff45a40ae53fd83f606ec21891eea7f32da44b253a586aa0e6a9bed37d03194e8e3708508a6f71524ae75379866a0e8a9b6c72f0e5a1b7437d535b83b2098299ec5930e124312928d269121e445a91fc2d12c2944362e6910ca33b18e40e1867898df130411c4951863231fc928492385fa45b2460c199267a4d6a451c6fd0e551d4e359966e8c5f18fc91f42018aa2426a03dc20100f63fe22d4c1bd2e3101ee100807b2ce65c7a14bc7e3083505d6318817a82b714d447f4133aeda01da03dc133040201ecba58e61207e4dd47e9815b20c205d414b8321201e46bc7b6852180a600dc05084ef033204149e680a9132e1eb443f891710ca56dc16086d7077723044b086e8852f00dc2c393751bbe376c05084ef231e44ac43f88832d1216ec2e0891712224154adb96ed0a0a1b542ea89230dd2457c474896120b618bc43941759cc2014c9e38fa882b740fc9ba8fd300a600dc05084ef0e8657dcafc912b10fe220c48b9103122223fc03b850526f60b543d6858512da14842d281370bb624fc4a886e90dae5db2099c20100f605d49d380e90266151c83b945303b207dc82d8fd31eda0c7c95f413382ea059407493a7043e016c037820100f600dc05084ef1bb6377c6ee8de1207e416c2c285512136444404e8fd3002a0b441788305063e45649d2919d01b241842b3925d026654ec2ea936d015e221c43f88831196245c39a815b052e3db4bc281f5031a41540dd93590612505480783c70ea60ef463742978e8a5b9a0adc89b0b0a146c2918009000e0a5c14986e50dc614041dd812902b6228c2d48872a6db063c0cc81871ed92f8e64191668aa7064c5f18552a337133411c42378d72133411b47358e6a18bc474417582ea466a91bc7df0f35466e100971e82eb05d42a8919aa38718e40c6519b80f608042cd80a7246e466c7e993b5110a22f433f81d91f52418c0d28b652385466e6f08ddd1f525c949ff8f6c8aa7064c9fe41758b3601ec1008fa91bc23774053905b0aa2154c7e993b5110a22f4b8e8175029e069411781d92e7505d61008fa900f6029c6f08ddd0aa63f4c2cd8175246d42362f3953a82eb4ed443f90931bc2377402d81d90422083410988ef1eda027404d819301a6005c082919b02e9344e106843e8403344cbbf82010a665b54689c2010a6614e43ba8d132f4a39ca689cd13040214c43ba8777211a41d286fc7b90df542362ca805b2119344e3bb820112cf14cc82847c78f8e556c36246978b2a14c4033908c8af71ad473a455380b6426cb909120840301ec10085530d2e259c2bd85810afa15fc8008d131fed259e72189671fee59ccbbf4967aefe00dc2cd896721be14149b6890ca1bf1d0c86f937911064dec881828d11fd437e4868915122e21f4b4b88ff2d36100414690dea6f3166cafb8fc1267621d49b6c3690e7a245c3b486fd2d2d45f6496892f26da4de24b3c74300a600dc055912b228a21fc44189172206244428289670d6a400a8b2d3711ff9344e8b28ffe8d2f154c100807b014e03fcbbf869722fa) (q (ReplayFast.packedGroup 6 0x540635e96d8a6b71afc829533186560c4a877c78921dd4b162b3855d252a469433c52b581d6016c1a980d90a620c0c04e876d07414a9e90a819f036e3dca90acf53034240428bed4830315450617a804104e64a9cada51178b8a16ca867d6d10555356e17982e707e1355e1a895cc97eb076c86792c496cb11b40c64b55a65e244c85f889d0b7e5bec08297a903b256bc094499784d22192460c771202d16ee1de8bda89a315f4a7140718526001c0388126857f00dc8a0892c84fb15f401b80a1125a24ac4979269121e440c99d917d0a0a140cae387ad0b6e5e22058c0b104fa0c0c15f84d10b763ea40d2915b279a21fc44286e1122e22f42a888c1201e1ca437e90632a3e132c81f945b20b62d6c0f18234918344ac2da968920aa00dc1958b548b77160c8a2980d0b761b0435b88c089a302c413e82bf006e13bc18d84d11f5206949b88997279a41542da86e116aa403c19197fe96ab15448ad887f212642540d28b6520b64f5c02c903f29ca2d525b2c6330d96516c81f93d3237e3db40e1929496ab418c830905b288a208c7b681c32c7a300a268c0b104fa0afc277937116aa13447d881a522b6265c9e6887f24d2425448b892d2b66593cbfb906728b6411a5aac03716ca21fc4419269212a245c488892d0a0a2d542814b65a2b656ac7ca44d1816209f415f803709de13444cb80a9279a21fc9349095122e24b45aad5b32fee16ecb2786c1118341cc436d45b20a116ee7d0945b16ca3ef2268c27d0b060c6c0c781a503323cfc2dd84d1121916ee31c831b0b7621fc49595b30d5a53ec88b45bb8b060c6c268d0950c7245d4be583bb886256c215fd1fd016109f679391fd1e0260248ad9269125a168c11dc6c11e7102c6058823b04fa38c48ad9269125a5fcc730427d816208ec1b888c1009a00dc2778371278e3ea4ac18583009a4f1c9b88fb11b0a360401b827d033206c42818f3f1f2a047cc0f94a08477387c78093c70096014c8ad8f2124d251244968f312c9e3c9a058c2bf0b7600dc27780a106e202ac895887f1106440c48885050f5a02c44368e60816300dc0558883122214143709269125a44ac2da821f06e26034ad986ad11820eec72b854516aa02c40de8e29276239b431992970476592a058cbb115920e541c4839301622f1c5ce886309a12d562a28d231a4a1ab40c781b10cee3914afc8e750e0e1ad49818e6c918300dc055912b1106244428287ad220621fc27780a110db5074026954d080204cc15cc281057116ee15f80371c3e3c9cb448f2d015644ac441910312221b4428286e110da2fd478985bb0b0215fc2be92151e6d16eeb448f2d225600dc055888322061b4448885050dc221b42dd85c1228a2d540de8efd11824ad442b8f389183041401b80ab1106226c8818d571ab613bcac0969b024e012c79083bd289251447988f372f1223025aad6891e5a44ac01b80ab1106440c36889110a0a1b8443685b5252a19dc40192b52b025a6c03e804b1e420b442a2872f0a5218045aa52b5a28a00dc0558887120244ac090846710c63ce25fac4dd03923ce43b88f3717ea15fc2be92159e6259d47904bf5806e02ac44189110a0a440c43f89172256451443186b517ea5e54bf8486d831e06c408f8f132d3601f49988f2105a21c1c95a42bfa42a21b41dd82bf26e2415215fc03709de0dc4ac182bf09ba4dc48a5c1b120210eee9b88e66857f063c2c1803709de0284026935b0a0a140c3d6811f02324f3c8a5887700221b5c14282bf077521b601b84ef06e254044368e61201e06c4ac1d3cd2b06265a436c03709de0dc443693cd132e02a443f9269125a5fa4ac1c0a91106440c43f87ad01420134a0193cf02660a34c0c486d90da06c4722486d8b060c6c01b819903623d4c6d68db10c721b4413e97e50a0509f6026803709de028448a890f10fa560c9e7954d04fa045443657e5809a063c01b84ef014216d408f81190cea4f3c8a5856310ee0cfc00882690625540601b84ef01420dc426e81c92a024f344cb80a90f5a21fc44191032fda3984bf2804d28064f3c099827b3033055c15c57ed806e02a4934892d1106440c43f8917212a13bc4cb93cd2b665fdcbf68e751cae218c2a28bf4aa03072418d84dd2a0260640e4831b09ba5404c0d86d10b06072426e831b006e06649ad8503023e6074a508d79303f07648ba535b809a243448a8911212a21f4497935ab03b013426e9501006e13bc050811f02324f3ca50914b10ee076419f801104c20e6c134815f2d2641e2c0dcd251902066471458199bc206646408f6ca42b3c9c90a8f1306463c1ca6e97e6a66335746ac85b5023e19dcb4d8f210a8a57e2640c6390392320290acf2726e23cb40e484ef0da2485477e8199279a265c2da92951e721dc479b94dd266148560e484dd1aba356418d8639190310c4640818b102620540108111242a0c5ac0bd6f91cca1ad47355815918e0a4ac09c6bb10165b7ac08c80b23b1592e367964ab01f15bc33d4f338b023ccac06c0370156220c488850524d224b443f8917212a44acbfb95b2b017425448b97f6b01316042be8f3729ca3c8215cc2b90dae233ac03c2770631601642c8cc6b007184c5aa58019016196abffd5b51fa55ff62c694a0afab5544bea57fb8d8241babfcc5490a515fdebe297d6afeb1dc47de57f3ab66) (ReplayFast.packedGroup 6 0x5fcc0eb81852db607642b5933322b6221485f96ef0b6a5fc2999c3b10766050403385d5004e5ac4014933312a55fce0d680eb07c60f540b585310c4a1adc2bf867f22b654b443f88850b6a249485f875310065fc40a097ad2fd15fc6298879907c617b4bf6c6d30c315fa61d783ad20ee459c1c4838f0925343607583af076618e4b6c818d0382070c0ec8d49031e1adc01980a9110a22f4118823502a634342658d28956f00cc55b530787620ecc27c9306afcb0704b6c57cf8afa14dc02997cbab4e523abe3c05b25215e560309290ae3b15840c656ed875e0eb45628ac308862b1ab74c10527dd5b6631c96daad830f641f284e4ad5f1b4c31048a7914e4c92b50c7c10f35597e82f86b320b1592e3b89020ab9b06a476455af86a6539e19583baa22f0f0426c841a8787178c88b42ad87861bd4156543d8ee241baa06c5d50b6550262b3867aa6570bdcbe752dd8b6a249a95ac54b253316d45b341078df2041a935d71d0a05445e0889116a277102c99550098d4e17bc3554e35841a0382083ce3501d639840838e3525b9041e0838e352542409271ace3503e53e0e31f820d201138d671a95cd0a66014c9e397f48f4b24b44979269121e440c96187a524cd3dfe08893d49c6b38d408392a11d9938d671a95a12b9938d608392a11f3538ce37b91f28b0f1bdc2a5872e820f03ac08385871c663dfc71a95211d5938ce71987711d6138ce0758f832a4238e22c3c10709fe539c2c381f29a87014c299892d125624bc487891722061414b4b80790dc21bf416887268b0f041c2c395cd169b14cca454587820e161c0758e328b0f014c29980a1007a13c42c3831b06463e541a993711f620eec79f8199020a4b0c9e6887f050a21922c3c053014214cc01e84f1225602ac89d887f1106440c4888505045f0a040994107820e3f4c075822f09871dc471e422f83e656847c14107a81a041c11797f484ff152c394422fab4207ce3b88ef2820f3ea40838ede82370774a2286312569041ead7940d1a8608bc0a98d43034a0284017805309e2041c18d905506a652a443f8883110a440c44d88bd00ea09fc080810520c63db435f930d086208c42b796ae820f069401780af1106226c27880a100a621fc0a9910300ea09fc0818105001a0b6416996a1110a42fc45e85870186377c82a90630d7e08c411c84c3118a22d40f9965f0ea6058c39a87331012046c083422f82a606940178053201e075ca048323077a2d341c4929924d6221c44188850a62232c480889b117a2f04098800d0b6a0a64370850d0a2615742b18013002e03840ec8319045e08c420e84cb08ca192c82c4d43a87a403c2e585732c960c6c6ee8de106a6152c8f986f30dda0eec2878b25002a004c00b95f12d260c4499884330ad21e6c0708d430b65592e0d281530b960284017805309e202bc443887f1106232c881889b295a01d4298827f2b3e040400681050dc20a6408d85cb2b3e15cc37986ed1bba37847b68b2503865a540c59153176550f62e5805306464a64441889b110e232c0178153077a49ac5e08531001a50f4acf540dab9a5032b21c01527a957e618885630e82005c98851c588624c341888569238957c6a0f93d52b055736075979eab8f10740c655b18ee23942ad7cf9b01d639348128ecd2b4314dca45526ba53249aca5654e78df2539aa90c5352915539e812940d25bb14d402994e6820f221c43f88cb10ca0a4c083810325b9539e7d493c71dbd50360758e60a813403c0eb83bd1586575c559540586564c325a6cb4d2bae2eaa966c40305b90eee31c81c3077544463de83ce973b0ca4966434b8086153488840eb81d62e741a58dc4a29714c4aed4957a392255a075c0eb00b642aa5cecb9d00b6452c948c4f7008645a28a5c34b1b813afe31881dd032602842c585530152003c43f89252dd21d1c3474e9f806a5682458c8b112ad34fe021854d2836025a696ca31051e28f2637c79110312e7637c8b9c978300e40d383bd024d2e768fe80eb00b642ac181834b204a3e6c76681a52296456c44288bd0aa202740a7816928364a441ab903107421adc637499b877a0a62464c1b1077a2324057434b8df20d2a2ddc8210d410d2e2dd834b1d5e35246a6940d2f8e016c07580dd0ad24ab22ddc6f90b76590c1a58ef08b7747f4181827b069613fc07585bb0a6202740b4899b0b32516c69f96c10a660d5c1ad878b1a82506a4cdc0eb0b7614c404e816100b6026400b827b069613fcb21940506a64abc5ce856901b23a7c19583192bae4d6425b821902fa2f04299899b201d2f0675f899b877a069c5e045bb9a5a09ec1a5805b01d6154404e90ad02c250141a9856901b24cc418c95d7096e08640be8ea51d86266c2dd4d2d8b325012695cd2d1a560fc29ffc0412f9d34fe69f8d3d25214ad645489530d1d461eaeb809ca297016c075835b01b212c41d0513f86a6539a601c1b322952f6e7008e0307e1022e04593fe978f44fca7e434b8aa20d2a5ced40506a6461a1a5d1fd06a613fc95a80eb00b603742cc856901b20c0c04e816102d242b4a04964300de0dc4061977926620c643c583c716ae4d6425b83f104320adc0be8bdb18062f1c5ce83f509520d2ca9082e2ab07204caf852b586a64ad23c5c7cd0fa21e043c596eca56b03ac29892b500b642b406e85692661))))) (q (q (q (ReplayFast.packedGroup 6 0x19c6e897c71a46012c6b8831b1b260cc46a44d938056364a6b8c3b1075a35c257ec10909ee02b41d883ad0766356407580ed004e012c0338d231ba22bf46cb96a31a9200ac6c9831b05ee0aaa57ec10909ee0ec41d9802700ce37440758d23009600bc57e831b1b261be46a44d938afa14dc055887f110649a448b9103125a147403b85a30a9617540a786ad0c32172c595ce070d7637ca57ec0eb0212348c27b83b10766009c0338dd10a6e02b40768d730a962bf2084c1091ab22cac0248043015a0ebc1d685831b26348c6cb8dab23d6223493493b5224a4b0c6d2831b031e13742484dab87620ebc19f8d5306220d141958da49b27011c6a44b2b808e35240248d9702122cac6ac4d8f83f60632038c00900e12cae5958d7b864636ba595cb2b0b0600a4055887f212a47ac19f8d53165f1dc47034b2b8086348a084c0430212348a41dc1f703091e5e357968c8213004c05687970f260f841ef83d507c604246d2918101da2f6ca4d883b2562374438885370a962cac3a58b2e9ae70ec41d7831b06a60c426b8c6f7056535961d883af2721354e1d883af233238026a7cd592a7e47aca728d229a87166c84291ad01bd34f60188d429a735ddcb4b4d298d7a00ecb4c85bf0aaa53fa68fc57d2a51347605e8563249d2b7e5c180b315bd34461f083df07620ebc18883170e7a0dba5a6c77517b502b605681098eee381a056cda50212360c0568d58956b13dc02391688cb70cdc022932a815b160c32d8ab503b6064c0568d111a3a2d348ad4d1d86360ec41d781791ba2018468e831125220cfc6c680cb212e53ca68ec31b07620ebc01a80a910fe5f241884d118b06196c55a81db015a0c6c1ef83e302da0854053851700b24f4c69b8003005200d49f78d1102f236348938d929a230f841f180f700da3442056c3df07c62ad40b682150cb6064c0ed8583015a21fc93490952126443c49680c728d62fd400381770c462d3468e85a301621ab468f8db5252e36f268fd795224e372a68ec65b156a064c056858303b621fc84a80c7009651ac88785311ba225946fc4d11937a45a25a6cab503b6196c0c9887f0b064254063804b28d6443cb118d112892347a55acd1d169a016432d8583156a21fc84a8d28956b35dc056818f156934de29980b09a3b2d3402c865b0b060ec41d7831b0aa635dc6918ab502f2063c6cb8311006a0cfc82680a88aa7029c2c1806f005614dc07b97b10aa6168c11192c2969b35dc5a6865b156a063c8ad887f212a348c0268d1d2c452d3632d8b4d10fe35dc55a818f015202b4014803506364c1c0bc8d8e969b2d346e88d371aee0ebc1d991c29a6f0f7c1f1945b04392d3684a8583169a34a60638d1da7ae0764682c3af076635dc8e68df8969b196c02580011ba237cc0d680a9252222146e090bf2e36516c6fc465b969a352432d8d05007e4c1c68e80591ba134762c19095018e07646bb83af076606342b094269a0b196c2c18d051a3a01346914d1da12a0ec41d783b3018e42c40ec833f1a0f47440c64d05969a35246828d1d0cb642542c183b1075e341c02690b1067e074419c83108cb734146a48b4d10ea225c45b892b128a34a432d8d1d956a35da32dc18f0cb635c468e81bf009a36aca568153005a14c429c8dbb16ce467c2da8d93077a04c232dcd772c9214c435e818f075e0ecc69b8b670b6a195432d8623031a076411a88591c0d34de6e088a11a4534a64958d051a9200fc98394291be63744a7e8dc0933700e44cd4d27a192434c19c81d09a0b35245a683df07c65f942bb82151a0a21d469394271a0d349ebf2804d02a652b4ac085312c9a3592682d7e50b06425448b8d0503c635cc3198d0f1a0e013485886cb252e35a429b9697237e1d342cb8d7a9a1f15dca134d05a8d64af46b48d0d1a0d2d366828b4d1a91343601f9306969b37cc2c18105169a4fbc6918059007e4c1c6e84d059a9215dc5a694271a452d36a1994350a6214e42da8b671b812ad61ef83e3075e0ecc0c294832db51a3619481788aa700ac2c1887f11064254881947482f30bd49ff41098212360a085d269121e21f499d41099b4a04240bc85531bf25994346810b0a6e3742085c10b1a191a366e88d0f01d6341468881a50afa2adc3608d288aa705e40848da501d61a3455a8b4d0aa6343c69145538aa634f2687d48b1a912d3655a8d0f1a72522c6da4ab59266343c29b8db4926714e4873468da89637e22a9c0eb1ba22d3469141798df23692084cda507be0f8c33f89330432042407392bb20ee05e40ee8d7b020e35a20bcd0771a1a03ac1ea83e302d6054c55a410987be0f8c33f821901d60ec41d98d770212042c6868d2709f2019c014802682170ec41d797f082130ec41d7800f2fe6459c1af8d4f0ee2354a007c63103ba1adc2bf802b1d7e154c0c9800f02160424961887f110a49a484989252dce22f449681790d1a1a3c3f782352c9e127442688270a6e26cc49e85dc9a4f1adc6938ebf1a0934360758d27020e3442499c6b71b4a34346f993332cee24b4497893324d2251c43c9103117e456ca2b86f9035200b40a994ad213e5b8c3a9823900a6076422d88031a7a5fa469b545781d63414a2b81a91a1e4ad40b157f39a7a041c6a797f186be4662999c6f91a9203ac1f183d502d614c468686b70afe19fc1d783b3035a) (q (ReplayFast.packedGroup 6 0x25144a79095117e2f74065504d83724f0a75fc5b50f2d3a262f6861a9c0f0414a0b4e018df201ea099c02d026537e636e852a9be71b749a24dd180f603e232dc37f0cb5372e0eb91ee9b7b18fc27c968097eb22a484a8bf49b77016cbe64db580c214ac38a80989b57223448c97c49b4b14c4b264d9783f648b26c9cbf7002650ba6c7c20d0d4d35ee9148d4e9aef068496140af805602ba6b9c05b2d9135c60ed946a9ab303ac0584cf981de434a170c3bf11c60b8209fc13f1ab2336c4268cf89ab3212c4318ce8827f217c42e884519bd04f609e813f01b5354e760819d1d11353e27b85732989352606e84bb01b534e602093ed01351a663f684248d271a6434985709a4706840544553805614dc2a9831b2f7d341629b857d29552f6e35f919a969b03cca8a41458b6205140894b2f808a5302595c1c124f52c2619694c695fb0134b234aef815a36da561d4a3040a4da494b4ab5896612b440043b187620ebc19483109077160c8f5481d8c7e0ebc1d98d8e8cb714e48958037231e220c48885050f5a440c43f89171a72056a1f1c5450e121cb21f0c5c112d905e61d883b309f257b20b9c1bd2db10426280812e80db01b40568dc10212348c08b8d5902e6352492d8d0d1be6374429983e11b4a05e4a9f952511190f860848d2323fa02b20b9c1091a4602b48fe806d1b8200dc0848d23022e35642c183e107be0f541f18da502f22074055887f212a353c5a6411781d601ea084c06d1b8202b429c81171a92042405881730b0215fc70094891bf105ce08b8d4900da370408480ad0a7202c40768173031e53cc934892d10fe424c114865b1076076410193a11bf120ee08b8d4900da370408480ad0a7202c41f083df07aa0f8c9308b2f17b5196e05683b31aee07dcbc28d050d5e37ca084cda500f604246ac887f0b0605e4bf04173822e35240368dc10a7202b41d783b3016205cc41d8d7682e701b46e081171a9214e405880ad02e6365c94583af075a137419a849082e701b46e081171a9214e40588031015a0ebc1d68d730156220c488850502e636bc26e832b092105ce1d6819f15865bb455f828f07222af208bc1731b4a045c37c8d58822f02b40b98da501e601b46e08583009a045c48689151222425443e892f018e560411481d9029e1ab412f81c71655045e026858302e63694056865b1b2e01b46e080310a72499c28285b5022e031c0ec8ab51aee07ac6fc8aef038e4cbc6f94aefa65e37cc2bb96a6956b0ebc1d981b90309045e02680a3006214e4277888f22065604aa68281022e21a20b9c06d1b8200c429c83b1075a0dc403d8d590b0601340bc90b1111a223c48791030a0a553437082d105ae47b46cb41099a9220748c7406d95de05cc6d281790b06028c0618109015a2c246f9806d1a462ad46a494f710fe4254983953e956b0ebc077857524763434346818f038a3744a9f8d771b5e13c444681050c5623ac43c8731249e365c1de8039025e16d4959406d961237cc57781731b4a05e42c180c302120f841f1806f009a00b4858888d24d2251c43c88a929ee352455a857500da14fc28785b515fa063c0da80c1066636ba57ec0ad075e0ecc6a98afd1aee0614b6d81fb0c465d646fc4afd8c562bf432a4d53837207146bb95091b5d2c2657781731b4a05e42c180c3021202b41f083e30ae62c24691804d21622234a1785cb0da249a403695490cea2ad40c792c31a912c2657781731b4a05e40618109015a496c9838d492a7e00cc44692690156207618d8d1082f30cfc1a28d5282e704240b9942f103a05e46bb817315de04240568df30c5606746b88d4929ee21fc849910f26ee37e40ec8b090b6a14fc367850f0ac24a5a584c109103a35c45848d489ae315d4a124b0982f235dc6f9862b2a5a2bf635d8e06903b2bf440e8df295fb05cc084942e903b05cc0bc8d7715de02b40798d49034203d469192c310fe443c6fc8583009a425406381d921620cfc1d883af0d9e17948aa831882f305cc5778583021213dc05683b1075e0ecc013804b103a0614b6c817903b237cc07980c72b36352240ec109260e348c27b83b10766009c025816d15de160c05683af031e06e40de8d491be64b0c43f9095018e07640c68d050a7e1584977879682f3042427b83b10766009c0258aef0b060ebc86981852db235240ec8df32b36031a0b9caef0186042427b80ad07c20ec41f183ad076635c40bc802700da05cc6bb868d1a92207456196d9036637ca40ec3ad0f261e1c0dd81bd1b5e37cc40e8b191016381a346c575037248ea0b9c3e107c62bbc061810909ee0ec41d9802700da05cca148d4882e735c41d683af02f22c241f083e315de030c08484f707620ecc013806d0d1a365c6e8805909e2160c056803502e621fc055831b15fa35ea0b9c0a3212a42c4063833f02e623a439897789ae32bbc061810909ee02b41f083e301ea551a0bccaef1ba2030c08484f707c20ec41f183b3004e01b40bc832b1b5e05e41de83291b2d05e65778583015a43240bc8d491b2e364c57ec03500b20ebc1d684dd0922063c054887f212a36ac8584aef95fa356408484f707620ecc013806700965f1c05683e107aa0eb46918dd11b4a14dc6b88d97060e00bc16b807910ee49a49da8d4901ca434c57781c51b270ef46d74d71821213dc1d883b3004e) (ReplayFast.packedGroup 6 0x230e07594e28cb7196c80588c3202207a48038bfb1c8a010c0538db31b5e0d2c789805923fa3fb4a7b887f212a424cabd90b9067e40548b995750e7a10749658f53087a4d1498891510aba1dac9468f7f21e12fee2be8537258649a449690ca9187196c805857d03d2401c4618e450a6e00ac02992c310fe220c48b91030a9649fa4afc5cb2461230e0f49127200d196e32d8f9503d2401c43381991ea5219e0c7929f1805196e10f8b5683d3517c72281e91d86196c7ca88672a42402a433c1e91d86230c496926910ce53ca461c65b1f2a517c722853926de07a476180b12c9e512c809486783d23b0c5ab865ba8be391429c936f03d23b0c0588db31b5e196c0fe90148cb7517c722936f0a7207a476180b101da196cba390128cb7517c722936f0a7207a476180b101da36c46d6865b202259dc13e88668cb71b4432d4867a55e402a32dd45f1c8a14e42c081e91d86196c2d1892d24d24dbc05880311b6636bc94986d7acf23d4a32dd45f1c8a4dbc29c81e91d8602c40768db31b5e1ab49498f530c6243dc32d81d920ee402a0f4c95f1ea60294a2f8e450a7200c42778db11b5a3f145fd892d125624bc48790952742440c2828f13279e553402694972af6100415d81e903ce041446180110dae0a044334fc59f8a3e549d08f1329fe404c94186ad28be391429c92670b6a5f0ca6fc63329bd53fe35a9016a7431be49b75283a8be391402685830d5a4dbc7e28f9501e614e4018890f2506071c9d04f11a12a245cbeb4bfb9f8a3e54a2f8e4526de0dc429c82292b6615fc7888f1317f6404a7e2d45f1c8a4dbc4af8f531f8a53fc0ed94969f8b257c7a9936f0d6e1af4b76495fa8be39149b7853900623f147ca895f0d5a1af480889270b6a054cb8385032016245443e969a92bf5d64a2f8e451f8a3e549b7853912be039c78996992b655d66a2f8e451f8a3e5429c818f038234a4808495fa8be39147e28f950a725d64ad9964f1e26257c8095759a8be39147e28f9526de14e4018892f220652b4b83805320155a66497910328be391429c95b89f8b517c722936f0a7200c427780f323aa06e4789932d0146160c0268fc52d321ab42d1892d125624bc487910324ce1414117c22f00f15a66a2f8e4523aa3c4c026858303724dbc079853900624a0c48792670b6a249c2df9010a8bf5e2408b97b128be3e54bc4925b2f924044488892f2eb1517ea2f9789022e3c4c2c196992f7e5e547a996ed29c55efe08b97892f615e56bc481171e26160cb4c90112a3203c4a71545f822e3c4cbdf892d125649a484a97cd1fda517c7618037276a02aca798fc506365fa4805979518055fa684e9115067e46a480a5795af7e24b493497cd1fda517c76193b51f8a010401b80ab04e6243cbc485050dc20c6c15982af0812480c2da94f316ae0f2c0b285470da21edc310545f822e3c4cbe68fed2f7e24ac84a892d121e160cbe48f9503c651aca2f9794af9b5efc4959095125a243c4549789022e3c4c0588ec301e25f247ca93d70002140c2df90112a3251147a957c9af12496cbe1d32f20215efe08b97892c9e3e54b3b901124b65ec676180b129c55e5680594e520295e26299900b29ca5dee4609014aeef1dd480a5759822e3c4c2c190caa92f160c026949704515c1eb838e4501d603c478995190b065a64808570782a6228480886390df23c4c2c194a1169607640f186ad252e404ab76d011202615dcb76900b28b6391429c943328963c4ab76c5332dda509c72256eda86653fe37c8f12a7434e8480854e3adae3fb2a60c68320254e0e3b58765067e1bf49c1536fa9fe3fb2960c33f2581196e80780310a6e16146d98db11b5a36bc3d294e32dce3d4cb768f1301623fb43ba865b0d065304a86465b806214dca358c6726de196ab76d29300f55b9e29b85850c6259e487b887f0d065deab71c58d01464254474800b27ad4846a2286b70322054c9084d7386d208346b956d984e6433ab64c53330194c1695b93950aba4c12b54c14f22415a9e030909aad4703bc0b285512d655a362a7919e97eb24b45fa892aad03076c5c55647805e0b5c03c50cba742168a0a8c4a708020aec0a890caabdb15dcaa7c1c723815526073807aaa8f0b5caa7553f8d7a00b40a98b16a307242c8c28013230654a639d9310a3c30cfc8f05525a2fe018c1af97072f85542629c9370a67300c4881891126725532852c02f214a55320c1c59b030553feb6b900e84ff45dc37e82d104fd2c5e2be8537162d429e3b2910918c124a629a96668b6f13c401885350a06141485a90a70b6e16f4bc4892892bb06b4a548885117a2572a60c919123a49a443e8895276a19f2a41c5ef028151d62669016a8af14d497154178b8e143a9ffc53126e14c4e19f93128307458c39e8369003a007c2b880df030646629f6c58f28bd09f629a827ca7431aec80b536986565aa2984c04326112d5601d8b54a49b0cbc926533b836e3a7a999c46d062d483e90782aea65712f441a5307802a006c04c52ef803a005c04c52918b7e2b2a91ac31f1fb148a625784bb04c9340e42f8d02a3db2114426883f19cd340e42c8d02a39b06a49f151ad83d64c94848946aa3375bbc0d6943b129e0004892d1c9294d448e1999156a1ef00cc9bb91232cf1439e0729234a13f069487b915a97bb078c35786250caa))) (q (ReplayFast.packedGroup 6 0x4c9ea519326a1b300fc07180bc9a93078c9f6413d8b36016c86c80970132352409e9608a50b053c30f524b8b0624344889095122e24bca3595bf0d06168a4cbc997063142361aa924a9a3b0cc468e507f8ff220ca5aac5bf2a592d4e358952c85ff06745aa421b8d9618cc2f28965252e2d4c034821a85db0594ae882ff05da423410281ff2d86468c83f508daba2059407a97a704ca4a1426b8097211a41fa14dc563295d050e87884bf042e0874630814303150a5633584871035001614d800505291ffe3ff9336aa973ddc0f18efc997332e42218cdc98831e0c3c786fa987730ec3a78c40aa531a6c10c49b5930226d272cc5191cb153fe1f283d7060d53c60f58c66a9d3160c5fa9648a9c751aca4a84d0a66b00ac99a951ea9bf1cf46a7417981c605e2a61c5d50b1a06b46d7510f8326443c43f82e4a72f4e5c8489598a96318fc94b546d83662adaa2fc6cf0c7e5cf2a2ed32511625ac2a27c3bd1615506602393a1a42215d42cb9230962f014c58b539fa40e353a3f5d1bf0eaf15bc97144a980ee494443b405583b6160c08281910d6e5114887954b02364eac45688b70fd612a43ab8891046253a49eb815500aa26ca9bbc165273d4dbe2c1803b01525a949e68ab726d3602c43f53018ac248c2957c02103194a9ea0d88810fc654f2941c09d013249fe02f941aa4cb566c84e523189ee51b498852118ac654a267dc36d210919063218641251916b62d785ad031532963f4880d2aaa44e2649c4b104960872646c84d19f5322e22f8453194930e621e8950986b159c2b48800986730cc6458c350d12324a619cc8d18661a0461c4c8d8d061a146464ca9888a117422b8ca8a3ef01842a18043265202642fa87152cdd47c6b27949527ad475e27880530a6e5af28c2c57501c648ea859c02f05ae42ca87ac0430a86018404d50a383ba48420bcc17928b9423e10f8106a02b0da4bde5011865257da805c3632e7d3ee635e8fb8a00f007ca784fed8d9a537a346c0ef0d191a662528698855b0bec15643c38c820f0a4cfd7c7133d1a462cb86909f2b019c85140cf8026033a7a9c73d26d13c4e20196289afb02b46be4ddd80da3772761c19d23e103262c480c89c8b02949804db3807247da6d8c02d289d07a60f4900e99db1fe42b84bfbb00a33b2561c1e324c9219e082819d27551b5e16b802b276a423c44180092c21196e87a94f283d307a4803865b10ce3914021942f20221b5c7ca865b03d2401c4338e450a86018428b945b202615fc5618ec316ae2fec29485d51b5e3c4c0758fec9b5f475c44c887f29852fee2ae85952ca23c4c2da919a9587196c4338e4528b6404c312857f03d2401c2a180430dae3e545b385b50352058c4a290951586164c2ca90151e26078cb71874901952b0e7ca8db31b5e49048eb8f1290cf196c4338f1300ce145c6d8486783d2401c32d86d71f2a0134433977a918759b444848678a7e145cbb99675024a004c80985d5285e226480846d783d2401c4338ec30dae3d4c0dc90d301e6538a36bc8c31e262fec7228ac320261b5c808959903d65792461c1e9200e219c76186d720222b0c80986af0c4a15fc32d91d501ca3d4c83b81d9264a22a429f89532bb5219e5fd8e450dae404456190130d5e18942bf865b0a2e219c7a992a71aee21fc9348925221e24b4789967700ce14c4bb9900b11864052865c1f701da41da805c0ed2bb5219e32d851710ce36c6bb9977a90cf2fec7228ac320261b5c80881e9200e219c96186af0c4a221485f86550b6a196c29f8db10afe004c033850f1e2647ac19f91852ef536c65fd8e4503d2401c446926910ce4b0a5fdc65b0a2e07a4803806102ca4c2407a8fec95872fec32d81e9200e36cc6d78db11d8615d429f86cf0bca2fdc98190830a1e01ac36e85cf15861c4c30f4db18dae40445fd865b03d2401c6d98daf29ee21fc84a853f0d9e2fdca98930300963c4c2c180c703b24a5c2b0863d0a1e37cc2884bfb8cb607a4803801317ed1b5e32d81e9200e1b5c6c990128daf07a480385730cb6145c5fd8ec30dae424c6d88f1300ce1b442e594b11ea618c49bb81d920ee03b47f6cfed2ee65dda36bcbfb1d8621fc36b4fc581ea42aa36bc1e9200e15cc32d86d10b9650bca5880290dad36c65fd8ec303d2401c2b990930da2172ca5893971ea52fee32d81e9200e011ca1748c38eea3fb232dc1e9200e196c7618047201636cc6d788c32566449c2da901117f63e5435e8db11f8a50647894fc583d2401c805865b1d86230c2ba9127256616d48088bfb1f2a1af46d881a90a9a420c37685c70b9e011c27b8db31b5e0164a1d901327d240543ba8fed060603c404e80990c0e17d402f871109d536c68088f9503523d4c0e8862b21a6195407189451e2642546b84bfb808e15d46d98daf2622449c808854d01de41341a581652a5e3d4c789809d2cfa01748d688ef08721d0480983190d9e48a2461d4e303d2401c32d8ec311864bc47ca48c3a016391402985370afa5f2c0f490070cb63b0ca1190108cb7402c32d8f951186568472248c39f2a029c2be81e9200e449c0eb915b10fe42545fd8f5311863c4c02c80c72af64f5c0ec833f202618fc0c3801b00425dec0f490070a9a010c6d98daf0b2e405c3bb8fed0606026c899968512f620c46d6c5fb0d552fee01993d31e26) (q (ReplayFast.packedGroup 6 0x95c562962f15aa26b456c4bb7980a305c60c8c1b0f5a1f5c4c89135229d2e466148b91183226b46124b8388161edc1e549b397922e0c5e18bd717aa2f3c5e687ad0d0a2104b1289ad13662f4c49e96390c022f2a325d171182244ec8e88d5309624114975809305ce2ee40f496e327ea192a4dac9b50ef1192eb1b96ad0f5a19dc5db966d0c963ff2b36cbf118522e444d6966d18495b8e17391d122e2304489d809303d258dcb56971d06424fd433b8bb71dce192cb718ad6935b211c4d6571da3a245c4608913b01262afcb71c25709cd2ee65dc81e8acdb477cb0b4bb9a2e2304489d91d1208a0b9c20596e31771470e3d187a9184944ee12781cc982330442bb913b049e45348e187c12bae0104b36570786e65c1a89dcc112e3a096c89d571d8126139aacac4032b29304640d91d11aa612c4975809309ce093c12b96371596139c127825704b6102caeb83cb008a1edc05d8aed159e2b5c3258c112027214c4208c26982358bc8354b9198322e443428c2897d730945c88ba51822404c6054bb797d62edc60c51719aa612c404982e722e215bc0c4824f09cd59b6b36916aaddb008418c56798d661abc7c3566d853e2d8405e562f959e2aec3428ad8935b1f5c4d6961ca2e3411417391712bad47468e8940981264fd612d84e6a5231574a0451d18126139c0c78d53096241141738257252206140c4802123a14a460c7913b2bae1164834c0451a392cc60c78b3120d148560da900e967b06c40f44aed8aba15843534ae5acda2cf4576868115c92cf634186851679354e2058d52a08b102c2578d539aa622ba819c243096208626adc4af059622ba607c24325212ede2298bb6973f20f460d4b93869e09dcae18318971f2144ab4478190a241123b6cf1b01623a02153c96f0e01024e04982a72cf20dc4173963708160eb4aeb83cb220a09ec3c0879d0f6e1db4308816b09ae095c12185ff2946356c15b921517262e7c6128b8f181e2eec60b8bef0fd258e4229864b2c5e20425cfcaf917322e945ca8ba108a6214c80b4b93980a30245cf8c0b10a62e4a3b6c40b07961f04ada95d68127024cb3c824f03a2470c0e695d70aee023c8634093acf20b9c81993f5011e024c8a687c12bae0cdc863876d270e5c729fad03305ce102c8e193f50ac20624121816aa387102c8e153f5965e575a819d679081640ccb9e521584f60dc41c396eca067102c1e587c10f6e1e0c3c091052bae0a9cb3c853105ce58dc1d6825b09ae090c12785a91ab647bc0c48837242a17fc9fa831b171250748358eef2d1240cab71d1df2d8948560c293872bad09c613882ae9aa71e041e542a79aa6102cba282a69d8b157c2b586749aa70bdcaeb42a7acf20a9c30a8726854f0a9cb3c840b059a0e74472c257011e05aa153c18f072a5d1c12d974d22760b9cb3c8531072a0e1cba384d704860a9c22cc8e5242a23946a942a7831e58dc2d4818923de159c2b0856f18c2575c06f974d0ed60a9c22c96e31dce06d480790170ee23b12b71c0b103625b8aba6d32d2bad5d1eb3c973f88165cf62a8816aae0f0aec57c56ed957a2b2c5608ad515a30aec96684030f462b42b71d00503663af2b5ec563301d59e6b3c95d6ad5b2ecc5f4845318155a6683c872eacf345343db96790816095c1ca914102d559e617b872f0e5a0a9c166839cacdb2d1c59b868915cd58a619491deac2307a4aecc80b205555a66128845185150768228857107e306a822cc2510ba3062814ce65208a14d4814529189624a42975c7cf096622ba680c84710a6340216dc4032ec20b6a166c4af0fa20b344575291983e08528e1c24f02d545f68a8816a99ff075c8e181cc91cb06c40cd88e498b720f462d4cfd97d62fbc4238bf299eb33fc67e884119e9307e8be81849773307c5f68453177143f60128318982719443278a8a85cf0b9caeb4c0d80565072598c6510c9e2cc25c9d2cd0f3e43f43eb42e7895a0b9c0434b8997122e4c606868918352e4e342868318252e265c58b890d022e4a922c06506ae0362173c24f0486095c12d84ad05ce0ca49225255a0d22b3c3258acaa0d32b5c59a864d1689404e09c8f2b880624e2173c4ad08160f2c3c087c1075a5d341734c338e9a25b2173c243049e102c1e587c1095a1e04457878329ae0b9c12b92eb0f6e1e14882825b227609ccb1b814f075a061c2b3856f2ad218fc9fa90db24aa0cfc16282cd24ba0d8c16582af0052576430b8531186607a47958ee71d9a06d49484f2b864245947f94c339866404c79581b5176e2ef43258bb29e5741a473297a51e5557662ff852b0bd90b9e173834f270e436c2b78186a4ab12b420383ad0f9e4d6445782772aee495220ac41516c20234aec48d991e6236294cc5312531267e071899ea58f059496352f382ca519a4bbc62b12ee1abc97956098aa25822995c533034a4dba461c1e30d66230cb38475f8ade1aac3af932aa24b44944a7560991de4a0a4a9c1e30c4a160c35e888d12a65ab406548bfae3606a44a788bf046157de2999370abcb06a4a1d52dda5ba140aa57c5e512ca52bc94b40558b0613bc08d882300a952be10294ae9b5f16346d755338146425447480c70c4654caaedc1e32ff92b0e2c68ac2aba31d1489655b78a6a549c268538380b216249c15225a95206b4912559b802e4c62a57cb6b2b6d) (ReplayFast.packedGroup 6 0x2fe79e80bf1d1e064475142718552586c3e6847d08d202646ad91de811b1804309860d010a102c87686150f9a024c2348257048613541858165115e2dac37b808d22aa4932096ce111db614e4764408d89aa11fc2408469011a09c409645ad9d16067476442718cee2cc45728c6103122c02096c6771662419a046c47f0902023433b8b3120522b22046cabb159a1a0c5674085811a18340469565012611f4205808509ba134c0b5827105ea182c45787d10e550216046956504f616d4049847d08fe11a424084410816053c04288bb025a16b40b586070bea087c12187628f4304e434188b28ec70ed43b187a1168a2c845758b3b0d0605c42518139116707c445a88b3127a23cc2ed877b084d1e863278b3f15ce2cdc58e8b430f4205c425187cb02720e9c3f48c1b22724bac47a82b7120a231437484030daa2bd41638b408ec72b5c56a8acf10a62e3477945ad812611f404680850f86182c3b14271808209c2096c09308fa0234ab28c2108d2102c1d6812d1bee33f2096c12d012611fc23e808d2aca021445d87c3184211a4240840b008201240b585d30c0e090c2d68bcd08fe2c1456a4bcd96022f34837412d812611fc23e808d2aca021445d8c211d6e30846a2808d0f8655942da809308fa11fc234840b029e0ed41d691df249a12bc1668d5b24ba55dc2b4873f0e8222bc73e8ee90f360b142d685ab22da3a3c2978029020a3b4c0968bb7a22a2ece84a88969177011405c4085811a5594049840b04ae2d840b5808522d91f5e0cb968087db15842ae84b109661aaa119c5830a72528205fc1a91d0502366f7808d1842024c119825b08fa11fc234848107da02e460c80be87db2cc477342339bde02341f68c21012611f423f846909021304205814f076a05ac8be87d71bfa3a947738ecd176600ec2df81a9180e04c45db889b0d5a22ec4a482332e365ea40ec8eed23de3a426fec03f01712ece7528ee71d9a16fc0d48bb29bdf102c12b816b010a2d840498def0f6e45b41e64def84ae2d841f6872e98f326cca6a87e718f135d60d981a51f31304607f811701f52e360198b8c811b0fb40468c1104ae2d843974c11881635d412d816b012611fc6088d7504b61ab41f684c1029e4e5401981b32b3a02a444292231f35192e25884af0c9535d6049847f09022cc46084bb798162fa46048bb72c625884a754cfda49a477c8b6873d095e0b1492e836e992b0bd460a4c1187da3084049847d08d2304481585130a1a306600b95c898230fb4610809308fe56745828243184206947d84b0588fa11fc2348b03031206142b794f89607029c5804aff8fd2109caaa89b2811b029c1f68c21012611f423f84690902102c3e687b7011a184c57f8b3102d60f3412184d50d5222bc1759387030a40acace8b01ac763dca57fc08d0816239612b816a811b1edc1f6809308160f3402087d7011a45b23ebc7b7012611f43b1c40b18320f321f6c61507da154404984dd18210fb620588e507d917fe1f284e887db17fc3088c21012611fc2408b3107da4bacb9f824309aa1a945728def115d0fb620583e507da13a2255c9a9132a1f5a1f6c40b012611fc23e8c210c2217fc582848116620f941218c95043e0fb41e68d7515fe1e0c255867f106d0fb6049846907da15a492643ed8816024c23f847d184218442ff8b0509022cc41f28243192a087c1f687630cfe1a9435187fb0c7620d41d68aff078a5dba57fc3cd1aea1e745818b0115fe214c173476387ca102c8338ae5106e58f43c183cd05d61c2c3b1923d21ad325618580bf079a15742b087830d4620dc572906698cb31941668c94960b2c140498481184211fc2058cfd1b5b01bc0b54cfd99fa184403d85511c8203f45984cfd8c22152c71f8fef011e2cc2582c6111842024c23f848104ae2cc47fe4add80f63fca165ccfd04ee0b2c18844ab96062c045828add15fe20f42554d75a46a3b9a67ec2772b860c5a610c09308fa308412d86110c2611a4240847f0c0e5af46528cfd1aea1caa67ec40b060633f26bac2cd0629324e2588c9301d613a267eccfd09d1354e01f958e99fb12bc18a4ca59842096c6084c21812611fc24086772aca11fc240846905d219e460ec56324990ba62b7924c84e30ba41384c1b98362b9c2518b1c98372b9c5a28b43163a2d1c0b8879f107a32922d7c1eb2a05044e0a281130b5e185a60cc2fd182b48f484d4bcf8f9a1f4c5728d751bfa2ee65e78bb89823102c0b54c059b5a1b4a45fc6b3117d2cc6598925497db06740cc8eea979f2f245e58171179b2b3c4298ad697972c844298b1c97932b9c4298aea97732b5458f817115d12e7e567885315a92e467f18fe10ee23f425c6c1b329ee4eec09847c784b613a2255c7e70d0a12ac3e344278946109a56cc9a9132a1f624d9c455101d0b9e3eb921f0d89024e04982e708164332173d10505cd26b656587a315a9192e02d80d885cf58dc17392eb1aa612c48e89171182244ec205864b28ca50245c189b317da2e346108c07183a305434291c3135926ce5c1940922e2304489d91d11aa612c497582e72c6e2b644d98cfd1722404c5cf8c16976f30144298c08936758dc8e89171182244ec5c189b315b31e843d68c089367024c273963705ce4bac6a9849b096247448b88c112276192ca049045081651944d98b83176e)))) (q (q (ReplayFast.packedGroup 6 0x36da174c1c521a50b7e19f82dba12a55ea166c69f097e052441b87910bd9090e48580130a8204942b1873b0a1e14442d5928c8403129c09a88e681270134ac24081881608044728201081602040b5408d96862d1441e8b46810b158c3a0931081030214049840b01020c2c87640818126090c174808d0102021420590ed059a17d4b0d847f08d2120422082db05be2ee4240846908fe586c22082db05be2cc4220832716922c8457b8b3515d6128c21184030f465a0c3ed4327864e2f2c429879f0fd210a42528af4864f2c7c59987e908521ea4aaa881085bf2cc45f697b51ee90b6e16d8b9f15ad0b36042840b21da09ecb0d80930486087c174808d010211f423f84690902110416f8ad715aa2b1455e8acd15762afc3cf87c508060e9c09c84a30fb65c1c4c88ac111ce0b3415e8ad285bf0b7c58e8b1f16422c6c5708bcb0c9e1a0c5f68f7523de41aa16fc2df15ce2b6c5748aeb1792100c327876285bf05c425183270f420b7c5a2432796760b7e3f482de85d3080465242df82e2109c47a899505be2d0c5a28f1315e90b7e25187a115e62ce459d840310a61f72100c16504010b6e5988acb157a2b5c4d68ad5158a203cb10959485533e2cb3c8f8884e357ac7664201864e024c174847d08d2192420583ed012611fc23e82e911760b6c04282a9116602342348481075a09c460f801b040109c605f86770c160264941805f04e20b7a16dc40b01260ba404282a91166023423e847f08d212041d682db0bea182c19383ed01324c1c607805f030a4bac352869909a62f3c941469989d2192625791de864f102c049832705d112ae27d84f70abe19e42e9432788d211f41934425884a1e0460b442590ba215c61242db8816024c174847d08d20c9c1748085055222cc0468081075a0b6c25785510c2e1f4c94142db81260ba413d88b300de0234040847d08fe120416d43ed81d6192c27442db95822af456b89ad15aa2b3c55f83730576214c16d432590024792174c40b21da0212046c0852c360232138c199034a357a046c3250816024c234808521da0ba4205809308fe11f412d85fb010a43b4154816b04e2023405f84690c22062c98383278fce477a192c09308d211fc205808521da181c24096bd24990b7e69581911a5d0a2e27b86fa84e337f4078958f018213a41f686d2811b0234138809308fe0204205825b0fce2b52138c081012611fc3038469090211041928271174a2e6442884ab166d09c6049848108fe0204303832508160234234844105162fc41388b8f185258cc3f6899084e3096c25784e90bf609c4875867f17d50a2e049848108fe020412d8607081612bc274846908820a2c1a792ea85170c945c796331602264c49a8b36811b024c23f808d172e024c240847f17aa11a45e187e901022f4c3cf825b0882102c16f899111e20a2c1b884e909361092145c25b012611fc0408bd309022f543cf840b1682120423f8bd5056e0af49758bd117ae1f4441e88af09a6400a046c08d0c0e0204049847f08d21204205828a864b470c3cf8c0a8517096c14584e909660dd48018b8f2ad220fc613428b88820dc4269828b184a2fc46058ba523860aec192899105bd0c9625088f111ae2b6434c834d0fca1f64614428b901a30245058a0917de2e8c8e187e90942438415d88f711f2237446a89ab069a0c9419388110ea21d24145864911d24cfa406c851101a2e648709555166d2036789879f132226644c988f1130224d48708851160220343bc87e50fb31d0c41a408d84b60204049847d08fe11a4240840b011a2eec5de8bad172a1f142018abf0fce2ea458287d913211f9e257838f09d11f6689a83a7229e128415d8bbf11ce17ec1388bb502722e02252c8f5132a0b7e20187da811b181c040809308fa11a422087d9167e02346228c8518e63c4c3cf88512c4226ca046c40b01261104234847d0102096c30387d9167e02143d4808d09664bac27482b706e209c416f8851094a3c4c201899911a60b7413d90ec894b310c57f8c2a85bf023497582b701020214049847d08d211042058c4718ea1fa461b842711ea2344876816b04f601bc16f427184b61a6c649816a811b1ea4040809308fa11a4220808d18ea326441f84a513621d3c3a58c64811b214404689a91346265447891351e26312c62187e704e2109c61547d98c0e0204049847d08d212046248c97190e31dc20187a3171a326c422882713221f625c6c0930902096c303847d190e020464b87a3081612cc97584e9056e0dc45a0cdad21fd2cfe322825b0ca231146428c731e2621443f4899111e244d42138c3104e2322434d86d29167586c042482791e244d445947ed8fda1294478913515b2209c5ea874b059a308a59bc7e9101a470c3cf8c08960b2eec7898bbc96032fc45f98be917de1f9c8e184ab10192b6625084249167024c2408441094a1fb421394d92c3a209c0b6867f206630ec166874b187d1d8e3cf8ad9101d09c6a6c961d02da19fc819408d8f5231e2040c085012611f423f8469081643b41548081183a0302040c40b011a024c04290ed2c36185430686130c0205ac1388081116611fc2408677160243cc87684e909621bdc3528763171240c2580c093010a102c876961b0c2a02340b5827101023044459c7cd09a60e3c457871321ad1d8e6ba95cd1d39) (q (ReplayFast.packedGroup 6 0x18d431b928d0a1a17445744aeb834a066479f818f25361b442b386350b96567c0c786770dda2bac6b48d6b2b052bae2e5959f0dda15cc2878013031e14a43e98ddd2e1d1b5e18f86d69363066457589b095e71b4431994ae95d3159c2b78b250e0e1b7c00e852a936306940cc8f3f0da22ba40cc8033034a3cfc579818f13623d3401981991eb63bf4290926715eb047c1ba9578936301bc0538af301f202ac93489b11df92bce03d8f5a95d306940cc8f3f065613745758ae901da5dc2575c5391eb52ba60588f5a95cf0f6c1eb821c93030cc4139898122d52b8699980c095b712b4257919895ab12bc18c4ad388e60c5a566c85114e9239616b802f11c92b2e082862b0b7e4cbc48689132126227485f9506958b15f429b948e958306fc19c9156957f1fcc8d24abd8aee030255dc2bb06f24b323acc2c30eb24462505c0ed2f0a07dc00d80d89413160c06394952c91194e4898911217e24bc8ae86528437086ca248591200d26ce48a887d121a4254bf549b18b0659ea4d6c54d05db1b3c17649318d5e189449849a985ea325497790cf01391d5e2cb890d0eae0a0a4d1c30301ea4a040ae49778b6a596a3ecc0610a92026a3afc53726e514860268583006214e499143eb925659da1e2c43706a2341a188c48309c90b2eaa09598842b1bdc2a586a881af08547cd803b06360ad475280d103d20c747c0837100f6035c02282cb265e14147d886e10aee45ac05e82fd01f90b2e18d82b51d4a03440f4831d1f023ea41b882151f3601ec78080d7121a245484a887d0eea3eec1bf83752a9a427471894e51f41085606881e9063a3e0413982b51d4a011418d86f722d62d3c15982fb26b9035e1b880d6828f56640f5863125f5035e29880d7233e3e6a06bcfa90a62011403d853301ae3e8417e806122d646cc04d86f52299035e7188fa901fa14e48648f9a81a30ad475280d11f020c6c06b8f01028e3e6c10a8e311f520dd449a421581a23e0418d82b51d4a051c7cd80d71e02474c79f8d531f5208547d842838a66243448891bf125e1ab42684215807a13bc0528105033a16fc4bb8fb528b63e8402c8533265e24344898865113a0a0c09741479f02035c78091d31e7e0dc48649157031e072c7d881050072051c5b385b51f5203f42c189771f6a011c2ba8d831b0e516c9888fa10e8213c402c8ec2828f43241b8854d01f9035e1b8807b1f36152c1b8807b1f363ea42ba90c91b06361c5b381470ad2035c08741479b06361ca1f856f021e0da4b95410f86260c5413c84332689034615a8ea5063609cc022810f2bd20342087c99304e601148e98f3f07d60f94087831706220b2c2b48563067e0d8408080c11e0208540c793ab028a1d7c7da410fabfa3ec4139804523a63cfc0a385210565034608780d1028f107437095fd1f62474c79f86f71f364b2c90e92d281a3043cafe8fb104e601148e98f3f1b06361c1b88317062215a42b685630ade1cf419f814701823eec0c7810501a23c041b793ab097a3ed435586a7028a1ab4013804b217222344a397a90dee3e6a068c273062e15b418880451a3a264c6c18d872a9203443788f9a821f57f47d8899304e601148e98f3f1b06361c1b8916b05660f148f28521062e347439f879b06220bf407e80d1abde03440874521833a04141da841d08e64b2c8ab88ab1f36226c2df803b025d0ad618f832103d23e043ec852105692666088937c8a43010449142b5864207a418f8f810fb20c6c71882b51f4226647cd853513460cfcb9390db1e7e1cf42908fba93473e0429a93711f6200cc4d180152be63cfc0cc852101523eec43f91ab212a427478049a38a6a4dc47d88d831b0e5d948b682d105d6056c43b887524d24254a79909d03323c0479f8c8322e92666718831b064207a418f8f810fb20ad47d08053009245b47d482d10a6e23fc1ba877510ea3eec84a91ab2af63c0215ace3104e6360c6c384f91332493489790db083a10b479f833f0332268c7cd80490a822f7cbb2916d0aba2da415a814b0a51268ea79887f212a424c96485550c6247ac7da944b1e01266639e8fbb0ee63ef23ecc6e1063e3e046c08d8506e23ea437b8f9b00f61f6478089991c611f6618f8f8100823ea437080a706e200dc03d8c111e020bf49bd8fa10a66016428283750fb126662c18037063e14e4a3749938e8210cc926410f821e009a4c0d347056524d629c804d2672223cabd492980f603f247cc03125fa5532387c06b0e1e14aa47bc77512da5a5a478c9292a992396026954d111642e246ec0f11a4d235e0308547214123562cd95249177100493948b381465cea457c4ad08de139241ec4e52c3212b40c441478976051a20ac4bb2e510a8623f8be6853b094c05981d68277093420a8b61053a0a8409d48278f6e10341e6414b829655ba040c13b0101203e23f8b82901b11eca3d47ed81ce431a3ecd1292af51f16181937a82bb057402f805d2f31057604b809905e205723d0c53522591e7e08293f08f031b8496947639a8234346e3475180b2598a1d9c5b522a10ebe1d783b30c7e2d7a34cc6250d5e32b2327c19303b62aea324d433253250d2305d42f0b57004ca2843b186a60ec2252c06d1b3d0b6e02682da885347b46818cea884f03cc86444238b321b3410191b088071accb5843ed9a0233d2193c1172f8e) (ReplayFast.packedGroup 6 0x23c483a48958b6e1db480184ed183e0adc2b6856509f2410c771906501de398c01888951fae23c616b88f0912b307c15b84ed1dc603bc731803109f2410c2b689e1111a223c48791030a0a553437082d1112927868f0909c912b13b48b58ee28b6f028c061876d2006307c15b855f09f2163c4f0806f11ca4d4c07c888d111e2254487910312361dd46f590431bce3f5c2db954f20b127863b6900309da0adc3ba8e6301de3b8a3b6c4ed056e03cc77944ed983e0adc27c876d018613b407a97a3016113b63b680c3183e00dc05380a1056e15b42b5855f09da009400c801f0aca008c80180f90f3a162402c8acb13c2278c0c78253047a53cc9e8888710fe220c46590951136427488a833f20ca46e418984770636405c58e922d20b25a242df911f0a62026c16882fd1fae0ef46d98293801a0a4a58ec56b0aca3dc484381eb0d4e417a4f1c9e115961db43ce80590b12400c60f80370ada15ac2af80250aca008c4f194f327a221fc0ec9095030e427488a8f71067e41940f591b90626417c36786a72c0a09824f1c9e11bd237b415b856b0abe13f401181b1201e18dc0d9818720b2092458049e195960adc60f876d0f3a2c7c8018bcd014e030c07c8533031e400c2b58023163a06c4091811f0316405c4f289eb08d211c404889e913c60df44f04bcd8a6600dc281912b121a0dd4aa14b1f8a664dba565c0a70eda030cac482b693e304844f847dd8ada157c2b281b1163e09bc80b479d89f241423b6cc1f014e0adc27b84f90f3a03d407697a30ed91e7660f86c980f63ce215bc4f7206e0adc801855f0032509415b90030d921f743ce80b11de51e7615b9003003e15948574297a9460a5a364c2b72006007c2b284f90d923b8c3ce90af01611e768fe97a28d930adc173d0030abe0064a1242b7843e157c27b8019003e13e436482b71dc6409c8c880bb20b22f340e28f71202e306437297a2856f1b2427b801f056e0b9c7678e510dcb05942a8952e85cf1b2415b82e71c321f7461142e78fba0adc2af8019232202ec0dc81c5202e308c60e42b78fba1b242af801909f2307c01882b71db2464405d9049031e06e40e28acb1ecd0ade3ba8c1f0fba1b2400c82b704f60b9c83791911de50b9e029803109ee13ec32285bf265e272c48689150ba6245c43e879d0f7e5a5c03c939313a10ade60f87dd1fce01b43ba857d139201bc1b8821f05ae42d44df887710ea440c39087230e3653fc4878917125e27444ea89d32aae4cbca7a84d10dca53ac17385b50baa1ab44c886810c3625ac4ec815f02ce44643e782b707e1307e27b90368fbb13dc27c8c21183d1b2627b84f9184e1b243ee8c1faf46408429b8e508fbb1f7427b903726e241ba3eecc270d9239d436887dc932b554470647dd80560dc42b5855f09ee13e481b905124a201ec43b8c1f1e720dfcc0646c9984e13dc27c90272086398cbd193751fae272461589b709f2410c27b9027043e15ac2af80250032007c011815726e2416436892512c1e21dc364815b12b60b444ca87dd13aa182438e86750562483c9c24c2b89f2410c02984f7204e00dc2b5855f029e1844254955a984f3084611c5511391308600c801f26812b2e5659016983f553447f8f24983b38ac7358c198336306260dce0b2b05306601d8aca982f00dc19093210155303e2cc91f498170f6c8984c0980c25fe2603ce8d033a3b6a4a9c771200121be2b985cb10dd174631984f70ba217244a94bf38f0a31ba5f8c1fb23dd2fbe35d98008b0b161402c81e3018e2fb69f0920497870f641e59454977f2f0c0d38bbe97d706cc6564be9ad1619622d9c013002a178c2d985670a512f9e88693d497af1f3430b4bd5adda062a505c35314152f4e1b3873d06320c4c216833c97a310f49578c38979f15040924bcd9f5a06e47714bcb8fe249d25e4c273065e580a5e1cf93177e06d475140d181a23e325dfcbbf034a06a47604bbf9f263a6a5dec05d28e52eee31f85991b1d2ea6257838b09d1238e3d58289077e238c5d44bb9858630ca23fc47f21f505f60be84b710192ed612791da975b103c1c884e097530dccb134ba58a9a45ba5c4c251048e2e225d1c8ef0aa254f25cfd3f701c12e664ef89fd172b04845004b8f8246047c4f249fb93f627f41478a06970718dc5c18e9c971b04745064b8383223a2a5c0c02123312d8612b90a896bf04d49a14b49880e11f42714b45a26e5c425a1c0352b45254ea1b92328e8f18942c180a30d7a254ca9187490e8e032cb05868e893f127c15d83fb27d52d0631086190fbe52f259fc6bf30012cee445954c9673402cb424b3787ee0f4a59ac80d06312cce3e991a296630d549984b218406098231bc1990c6e38a40cc8f6d163f2c740d2819923fa3cfa58ecb0503322c6e3bb8f7c960b06647a64b0382ca1544368937704ce12c40ae46378c6e06647b64b01aaba5c3c2e2958295ef0cbc8d44aeb8fa61f4429349b19e921ddc7ba46378c6e23060d98b028c6f06940cc8f3f0362063c4d886372dae3d1231bc6371ea214e46b08d63016207f44608f548c6f35846b1929b0c6b18d431b8afe936306940cc8f3f0066063c4d88aeb2536172c31986352afe377457b8f771efa15fc35a914295ff4a348f94af7863635e47be95830ee21ddc13c8f7b236e3d32575c9b10a6214dc5754ae98ae6))) (q (ReplayFast.packedGroup 6 0x12aa523c56b0abe28ec12e825b148e2cc633d86050b6d291e51d84f70b5a308c4fe8c9313bd28ee2b5855f09ee19e42d68a0f1383215c502446f8ada0094999856d004a11bc523883d191213740498b311482215c4e08a3a96635b7424c843309ee009400c8dc51fe63b348f2831f1f921bd41594a478ada0094652483d948e024c2b684f7004a2b84257883d082630aa41ec09309ee2b842b68a47004a2cc404984f715c212bc2b2856d107a291c0128019003e008c40d8d0d072a0e1c3b594c90d96275442e960e907b291c049856d09ee009441e840715c212bc615cb3109c920f6049883d148e30ac68644af8ada159425797d2907b20f4523809309ee104c5708d071a01343604984f71a022b82683c56d0aca0c441c397d29a03291c64ac025236d2e0e1ca88c095c340943b89034907b2e0c41e8ae0970732545238ad5012613dc5708b83141e215c3098a04992b291c56a809309ee2b8441e8b83141e27f44ef8857140a324e3028b94907b104c3e6856d0ad6157c2b296db107a09bc64a4ae1948e2b5404984f704e2308a56ac55f003202ec1ca80c0948f024c2b584f70046139c523960708d612140c58ad509d2104c6118f9b03223d6a56ac56d004a2b52523c56d004a291c27484af0625291e2738a470ada00942374a4789ce00640128413012615b42af8ae10ada13dc012831708da10c46494a3f9482214451f4a29947628a45238a5711c62a7a4e0c25d138132262af8019191133f634d90f099eb13dc2d686d1170523063f383128b5b23042d6446f88de0c5a652c469062d32563ef91e499272e0c6114c898182094405e4c878f76174a642ca31012531e6632871d13d231cc04d80731c8d31de0b88f5098eb34b4144828d14b131ce53b809314621c4c42b8a7318df29bc28c85f914d93196534871d14612b2e5658a869897312c558884f153d312e42d88431541312600c801f21d1311e4318a28988b217c5064c4398863fa42668f8e988713242658f84987f138c2378485062d30ee07c89d5108a2762516ca2f10a228b261bc7cf0fe24792619c615012930c638f82aa9497292c4288a4c98570e542db4c278ad6157c30686130ce52ad62b6856b08262ad42724c2198422a744288a9e9847283c4288a0c9843215c42e8aac983f29fc42b8a86983b295c4278a5e959b2b34426885f155d2ea6426885915612b3653c884514e92b2e03989f4946323c45668a7691e3217c42c8aac8f3b217c54e45b793aa21444eb42b7ae0a195a049c4f7206e1e742db82b709f2024c73a88f11f79024e0498ef28fbb078c9e845b789f241440498ef3175216dc80b8093056e3a9c0d88093056e3a9c83184f715963e722dbc2b70126418c056856b0abe13f427b84fb14623a9c6c48f9d0b6e3eccac18acb031e1f74886867a95972c7c08b8f028b6f418c04982b714623a9c2db84f726e23e72518c2b7012613dc5d48ecf14622b2c7754a31a0c613dc0498ba91d9e14cc6aa82b7015a157c27e84fb2b0628c4446892d09a21ab48ce8e95022e35c47404a3189ee024c767803b1aaa0adc056855f09fa008c454890f0a0616d4af88a311dde511474a4ba989ee40dc8318533034a4dbc08b8f38963b103c5d44acb9d4e347c7714a318abe13f427d95832d29278e1e98700938b49a49da8fca932b425448b97c4926b0b1c388474b93a61d2c4ec48f1af46522a049c09320c513b623d83168773048c5354309820a162402c93ee85cf1f0c1e7422da81e29aa049c4ed2006157c27b84f911e20c2411690c7165e03c404990211ca23c6c29b82e7038250cc7ae42e79ca214dc78d902f158a24bc88195b8812713b4801855f045a2cbc0c790c701e20cdc18488f109f25e8c0498d2905cd024e27690030abe08b486380f1066e2cbc18488f1004a006427c81c101263c94710805302a64a8cac2409389f25e8c01280190126396c7158d710076223448792a48127009400c92a302a6024a173c4f92f4615ac01280190aca41247978e6b00b200c48f8906b05ee0a0c9c782ae845b13dc81b822d09da400c17380f107720c242b6802506260cfc7f38e75126a3ce2116c4f909da400c17380f12f460ee418488f10ada0094189833f071e28d47f3803d1cea3ce4abc8225045a525a1dcc4ed077111162228a3508962942222c445088628c24b3c44b089e2902173c4ed05cd0c262af8019003e159407380dd017a431c1c383090672271c4e290170892110c4eb9111138523c615b8fbc912b157c00c80bd090602ea3b6c0192bcd13b627b84f909da259c81b45b7856e13dc27c8fa30a663e72276c4f7206e13e4828877506e20adc2db8fbd1fce41d43b695fd09da405c2738031098e39d42a88a688b6f16dc3b6c57d0eea0dc415b856d0aca3ef403d907520de3ce4a4792e3125516de3ba9075007a13b63ba84ed06e20adc056856d0abe15947de807b1e724b8c02c9383121a47c428190730b6a20aca0f804f23c913b62b6856513290ade27c82b7183e13b444a85b70eda039479c476d89da1db460f84f9056e22542db807b1d012256bd180ef1dc614cc76c45b789da3bcc15b80ef1cea1e744788c1f112a16dc3b690030ada159401889e32a9a21d4971907493c700c429085050dc20b448b58fe691e313e4828876d20060adc60f803d01de16dc2b685651cea) (q (ReplayFast.packedGroup 6 0x8fc53a866f0cc62a3c0c7856b004611d40c583cd023e27ca1e6c7bd075a063c2af84fd09ee13ec205914d079a560caf18d67033234ea23ac7bd0fee11d440c43ff8ada00942e1437d89ee13ec643881b054615b401283ff0fee0df42e1c48b062d0ffe54782a3102e1ef4155437d951e0aae0918a5a854708fc04983ff06fa0a8c1558a310cd6170c337c8631539170e049885f05450aae2e182a306fa0ffc04982ab0cd62f2c1c0c863109a2a82155c2ab05460ffc0498381270a170e151809307fe170c155866f07031bac42c83808dd7009400c8c31056519be1ff82ab0ada23c2155c2ab104e0aac151837d07fe024c375866f0cd61ef488084888dd715b40128ad28cdf2c0c04942ab847e024c1558a3105560a8c1be83ff012619ac332c8630f3912262448aa110922a72244c861109e2aba155c4890556170c5e583ff06fa19ac15180930ada13dc2b28c470e321d9457045c38f9a0df41ff84fd09ee13ec0e4844395de560a155c4890f620ffc1be866b05561b84151809309ee110c3c98d8d1032123c63a44438f621f3427e84f709f6560c8f28bcb0fee30741478fc30886298c4278a668913122452e82a306fa0ffc2e186651522309c50145c3812613b64318a9e891320f415142ab85460df41ff823f01260aac51889f9154a296442d8a9b0cca184c4f88a8c855713f427b866b0556437c54d886115450aae4fc886315350a8e11f809309fa13dc15182ab0df627e43dc8a30855708fc53882a306fa0ffc11f809309ee13e41558a77146240747e4848914460a3c1468a51147628d2244c23f1846024a155c56d09fa009427d866b14de212c42e8a7914ea1ec45e590e30cdd0a8e1ff802500320a8c1558489091a123c15942ab8556122611f82a314e229dc3d3827b06fa19141ff80931462215c53785f90cca29b453585a50dd6170c4b442ab86fa0ffc11f80930cd629bc425885d14f22f2c53a42a386fa0ffc11f809305460aac33587b9103229bc3f883bf909629e2155c23f012613dc00c801f09f228c438f8c2718f2288a151c27b06fa19141ff823f08820aac247848908ee0a8c53b8a5114c2288c3d587e907ea0efc43889ab10210aae1ff823f0ada13b415588f188e64932155c093004a0064155871f146113b62b6847b24990df61ff837d0ada08fc47884ed14ed23c627b8093172a3f244789611047e2cc44fc8a711846288c147828d1825308e38c872314e629a442b8c6e982728d42448a50972b024c401823f1462024c47884f72c22200c11f856d004a215c53785f914da2e54569c48915a52e5611f8093004a00645ca8c6514d21c8c1584b95804a0064639851905621c64539437d907a0df2598c09310062c0e11f8a3091e313dc27c901c907b2164049437d8ada0df41ff84ed9036123c01284ec86fb0df4478809286fb0ffc41e838106f928ee244961693f313f427b8a3a87030e0452e89f9153e18145488a478c26280e09089f493f3218c049438189124e121bec83d09ee009400c8a4113f20df415782f707023fca1bec27b1482024c27e84fb0e3e1c4c3d98a2f15562ea41fd837d057a1f24871886305ba299454f88cd074e127430985f911ce27d409b8a9693f30ffc27e84f7140627e451dc7b30df5280e2b6802515a6585a4fcc83d154a290427b8a5d05223f2241ec3ff0ada009440d87b1102e1fdc337c48f062d11be27e84f70df61c7cb6543ff847e024c4ff846f07fe2834337885b109e283c50887b129b519be33789fd07fe28349c287cd075a1edc8f28993104d19be50283ff141a11bc27b84fb0cde277c41e8a0f0f62174c5ca483d876a0ffc506846f047e27fc04984fd09ee13ec40188432c22284424a90e30f6a2e52337c3ff0c2628321ffc46f047e27fc04983ff10aa21844248a0f140a2844a6d90990f761ef44fc8a0113fa04844ef866f0da619fc34a91a1140519be5028259137511be11f89ff0126311411f89ff012611bc4318a0488df08fc4ff846f0f9a13f427b84fb0cc6184c50089df0da22bbcac19385024227f2237c0930ad6157c33c8a0f0cf621543028a0c847f20f411f846f0cde1b4440d466f907a08fc12a80230ad6092c0c3855f0032097405d846f012613dc337961108b2283a337c2550abe09742b58b30847f19bc11f809309ee291c570466f907a28ec128824f08de024c610881b0cde44145818a57173327bc0908a8a960721744ea423f812613dc570883d08de44f46ee8bcb082612cc2af8a3b04a2093c11f80930ad613dc58185f30ce658444eb4b038f9e15ac012801f0aca008c351814d21d60fc483c9132947711bc41e80930ada15ac2af84f70aca008c51d881b0cea1eec40c87f10fee062c581824723622b84257876b16a20cfc6248b9901ca5512581c56b147611bc2af881b0cea1eec40c87f10f261e2441e801923222c0c5ccc09309ee2b845238b9912c630ea5ccc5652375291e2378565095e104c8dd84e2947711bc41e80930ad6157c27b80250032007c61087cd0826291c05d8a3b15c25b6c0fa84af07e2138c177920c948f008c2b5883d048e061c0498c21082611bc2b684f70aca28ec079913d27521dac570446f907a024c2b5855f004611bc23e848308d612140c58a47112a095c12e8c210cf212ac5cc8c13171e2a42609c4f7182640aa255c56b0f6a) (ReplayFast.packedGroup 6 0xfde1ce833513f20c42150c123049e104c87982eb0c0a08fc2b5855f003e15943f380f7072a0384ac8869b2cba1b4c389867b05420fd61fa83f70a0228dc5218a2504b6294a155c019003e0aaa1fbca49145628f412d8a5887eb289c5228a3904b629521c8c605047e1c7c1cb831193a2272428089ca85d7093c209812307f6024c0128019003e008c3ce90f305d60e5c1c842eb849e13543da860d05d6048c209809307f61e7425984e5088213f427c847d07ea12ac188846f0e52420442b89ef07ee28a223ec4fb09fa1ed4871856d004a11f418b44d581260bac60f8123049e104c1fd879d21e612cc272856b0abe19cc26a89f9066a1bac3d9856b09fa13ec01190e308fe062c56a80bf1381135611f809310ae0a8e1518a8a85d7185412784130c12048c04983fb0f3a12cc272802500320bac1fa847d0e461c74157882687eb215c52b42eb8126215c5cc425b87ea238a12ac1eb1e7d093e64282e3047e024c42b8a6f0c0a17e4309860f14d629b44f48a690a02169409b8a710e3e1c4c6398a2314e6177420082bd127e25c446987030ee658aa125c56b0abe181433d8847017d048e17180930246212417181230cde048c17185ad0c0a1fa44ff8a6b023e27a2091c5ad0ad6157c091860504aa097433d824f04b6092c3c986cf21a1096e1fd89d88497137426a82550046181400c825b04ba092c20987cd004a007c27c85f9029a0fc41928b49104e0bac30782af0e2626ec4e589cd1392274c3288519208d0c9619289e513fa047c52a4325823a280409089de849f095401180190abe097405d856b0496061c35684590b85048e2d683fb0ad613ec2b284f902460f9c1ef84b3096212b419284d51542299c50e86a70f6e17b452f8a99089e5302091c24f0b5a104c271856d004a1db418b846d0ada009465280930b5a12ac091476d849e16b420984e309062d2425580930247215c0918a048723215cb07424f849e024c1fd879d09ae16b42098019003e008c1c8883510721db45c990ee8edb15ac2b281ff2c7d0e462b68c95070e43f4127c09307f61e7426e85ad047e15ac0128019003e159401184f9210e43c425c8d9703f643148db8187072a0e4412780950eda1c5c60f479d90ae2a823b6c1e91016399c29a90468cdf094c4e345ad8b5a214404945c38b86095412e89ba8b87009400c801f00462814128960e8b5b0b8c53a85ad08d3308404943fb81260fec23445ad84ba2752276c11f141d12765078a91023e27d2192c56d0ad60fa4256832488eb09742744469908a20fc55643fb9042024c1fd84690c0a11d4210849d148e2972210c3ad0841127641f809288eb20fc5484469907e212c54f444394fe181453d44218f9a15b42b587b723ca2004234938487f70b8c2d6809285c7024c171882117510e9e548850115490b8e04984c1146220f4558809309fa13ec210871f0f661c4c51790e3155613b41fd8383057a29943e485f90c260e9c24e8a9713ea04dc47388cd05c6183c5654421907a08fc0498aa509da183c54385010c0a2a421e6ca89154e140454943b991b20d321bec4bf21150aae309809a8547140454d412d8abe063c423856d0aca4e143e683ad0f6e47941378637104e08fc27b801f09f2184c3079121180e04b408f8a7b0a723842096c4f709f227b44f585bf0259048e52b8123151504765c78a55023a27b211fc093047e0a8c15583b908ea0f3421084430c0a0df2221c093079a110c1518475108629742e1811d13e9170e155809307720f3411f86130841110e15182ab08ea08fc528811d024627a43068a6a8843312c53c8a77108229ba1e6c3b9047e024c1e685c3077f0e041df43cd8f3a0aac3e684fd09ee13ec3b684430eda1e7433182ab0c261ec423a82a3031e08fc049856b0abe13dc00c802310321fdc0c5866f017610841e68c4301ce1b2c10b476d8da21e72337c6371d7a066c74545c38f3a11d415582a3031e15ac2af867514ae183408e89ee879b063c011856b030e13dc21083cd0cde293c08e89e688eb15b4012876d08ea216c2e1881a90b71db415583ad0f9a13f427d8811ab064e123b6c09307722ea41dc823f012629e42d6c83f14ed0ee615582a3031e08fc049856b09fa13ec011876d0b5a29dc1dc87b721c6062c408884990ae29ba1dcc23f0eda16b45288a7705560a8c0c7809309fa13dc27d88492c22125487187b507711db615584f70f62370461b45ad8126216415185ad05561db43068a5d109f048c548476d907a1db2424c56b0abe19e4302867a8edb0a8c2d689f5023a29722d6c2ab0546063c2b5855f09fa13dc27d80230f6e438c0c588110cf216b415582a3031e157c3b691c12c2d1db62af82a3031e1db2276c85909d9211e41395e32709204615582a3031e157c41393852bc633d2244c48924c50aae11f8093055628c23d3c56b0046062c67e8186855708fc04982ab0f4e0eb43de8c3715990ffe1ff881a8fd309644e347a7854608fc27b84fb0f4e29443f48123190e29aa3f4c093047e0a8c40887e914f2211c53786630771204627b8dc08fd31fc43e791e50f760ee23d3c85f01251e7640d82a3031e157c27b80190f3a206c151818f0ad6008ca77479dabce16b2337c44718ed0f36509812314290df6549812314bd0aae151823f012629d4337837d0cc62a3c15580930546)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa2c15080930622092c566825d07f615b42b284f90902139c1c7876b2d821082240c7b909fa13dc0128019090a12048724689891a5b2a24dc345076b00dc9cd42a185160ed4150849a876b0a2c125856d0aca1a2412e872f076a2c743b5468985161a0604983118f8e0c44557449b8912024a150c2a110b6126a331c66315421ecc50e46638cc628643408a168cc71a143448a9489370a2c1fd43b58e5e1fa439242a185420a2c24d83cc85171c3c14583b50e5e092c171866309660e5c23a475992665db2387c3b508d1198e171840f0e5d114622885350a663982228ce570a7240fa1dac4f709f611443318093076a0a2c42f82a088a30ed426084438cca024a1dac7cf0fe217e4145838b08860ed452c850114aa216c22880928bf313f427d888088a3217452b444385160a846ee874a876b1fc4145838b1bba1d2c11684b30126217415187f507690f2605f8442876b092c12e83b50c3a021c3878441090a0e5c14888e0851721c41e4846905160b8a1fcd08106250bee1c683128517092c259825d01922ab41fc845114ca0a2c32f8b511482259c2fc428b8192092c12e84b3076a11040b882fb21a20df41458a1a85f713dc62096cb05f60bdc274428b87f213f433f8695152e04e4470893904f62a443df828a88a3032427e84fb0ffa438c8788cfd0fea1efc33f8a1b152e468454841718192092c12e84b3072a581c2358b611816283c3d38a6513ea05c4a948a1a8793032452e82e30f9e211c3fe8a650f822ab427e84f9080e1d6422083c928ca09ec1528a41145e1cb4228837f2102283c526961315a22a423acc40709661f3c42387fd14ca1f943e08aad049613f427c80930eb23084840825d149613a41cb828b145e2b6413d88f511a22aea3acc4070496024c610825d09d20e5c39645f9a1f228ba221ca010a02281a1d2c7b9186d0e2e1d28a7f115e0e2c6ee844287172a241d2838b14fd0a26144824a85d70e3c1754443986e024c3d8885d15090a261c7828904950e961d28a8508862a2424dc8450125110e44a83a5150a092c049885f14d20e5c12e840f21e50e9635683a5151203242218a870c2623221d2c8950e322a0c3e4841704960324543861313d6024c38f85f9109a2a0453e8a69026e0e5c12e8b1d220a13a45218a5309360b0c3ac83a5166d225644a88af81922a1a44ac895150a1ab4125856d004a184c049844311922a244268a6904ba104c3f388af063123264f587b1186e0eb40908a52912b1f543978093019221145438a8910e31ee4257cddd186d0a865478a850a022a8a125c09310e20a8412589c71386217c4ea86050c2612bc4e5424b84960eb43de8c3701260a844e3884d13b122061d687bd0f35115e22b8a3290e321c4049417d82fa0c5a332c66514de217453a487190e2273a1dfc3bf070229ba438c2a110c6271a430c4f709f6174a3e3c84b108a2a72150c7c70542024c42589ce8f8f377412587c70f7630dc4ec42a18542272c125885b89ee13ec331c663190d1f1e15089ca8e971eec61b471b8a6a397a1e8c3d121ba20a2188c84510ba2a82150c24b09fa009400c84fb003e008c04983110f9e1fc4150960f1bba21743cd87b113a90a861258311213226f448489cd027212cca64867f0fe21f3c15084fd09f637743cd87b11e562752188c23f01260a8416885b50ada159427c89d90716273c42289d50c261f1c30785f9136e0c444e489cd00e61c4c3b289d30e963962257c121136d0e2e4258092854316d412589bf0542048c4ec8093047e21144ea87230e3e0c42150c9bf0b6a12bc150840f049615b40128c3e854315b42b2838b0ed21c5438d82a0909300dc9ce484789fa13ec1d696a0908707a4ab195612b1520f603d90248fd313f427c893485c70b8c0648a7687f703241fd8ab08f8f006400f8c3301311ece3418a9889c7087c271447d807211f23cec56f296d0efe35683be88df1ecc237476d80622c4a39ac77712a51c3e20887c68e07117464546eb909a340a337c0370a09194637b8bde8bbb104c87945b78d96269a2d6c06b2be9154e2c9870e824712cc70940c99006048a045c02b019101c618292128003000403840838106022a271c0c30aa5135601d926a88fb0c8c464417382e63202210d7d111010fde0d48d2887eb00b4b4f4391865245021c3c58b0e690b8601791f8855706bcb85424f82e64a4a125c9d70247024c428812282e308840b88f3e8247024c125812314960e4412589d50246093c144c56d004a0baa091c24b049e048c1c789d48247092c0498123047e0a2403789290b6d0a26125824f01260fec15584b3024613a42038a5b0f5613e427e90811552103c51682bd082227cc1f984e708820b8414483868723092c127809307f60aac259812309d2101c52d841113e6103c51683f309ce11044718387947e581c5c642eb872a0c4a155c851155d0a86188823e84970bac302824f08261f3409183fb047e092c55a84e507be12cc8f287b30c1e0f32125c2eb0c1e092a148cc75145628841488a1e84970bac302824f07f6092c2108a9314be184c09089f6849711041758605049e104c091823f096643cc1c8824b15aa225405994d30fce1bac4fc83f48497048c12782eb0882104c879823f07220aac30282a107ee0e1c18882eb049e12cc09187b308de534c3d3824b1375) (q (ReplayFast.packedGroup 6 0x2ab43048019054500963ea8091003e1814301828a803f0064125801f0966009414480c104ba023c23a84e7012603245208407081e28b42208aad21f22972060c025012300642344025803e0064125856d004a0bac0648a910966092c2ee8b6104a213b44fa408f82e2139a00fc3fb0033007c0488019077e024a00cc019090e092c128828909cd008e82386bd1f4100660118091003e04b4125856b0abe00640498311077e1f343d8808f1bba479430480c10cea09bc508884b1409008e011855f00320304199811d1035008e011811d81223b14048801f025a182434040238122007c096824b0126008c12b86150911008e0498091003e04b42b6856b004a00642b28023023a1a9c0c3826106221c8c38b871d0bfa1d94331910505622e444fd8291090a116208ec093075a092a048c091025a441400f80930c1e2b32048c12d003e092c2b585650122094c33585f7023a1b4c355856d004a05f208ec66b091e0a72048c12d0c22180c192408f890a197a00fc12d0a62092c2af80250032007c2b284f90f9e1fc42fc808f01221ab484c811d04ba0a546ee80c10f4e0e9460882b3072e0e3c14880e101623ab47558e791d0a3a5c0ed94e2823b024484c808f0f9e1fc42fc8023023a1104178881b210e19ac40f411d825a024430780930fe2023c3e785f90abe00640f4822d102a047406082a10f4e124487886cf017d04760f48091213215ac011847b031a0474091422d8f9e1fc42fc84fd09f6438cb1694da8247092c129866b039d04760488093025a17dc84c86ad011e1f3c3f885f90a62200c125855f0032007c01180c104a619ac369881b29b615443ef861102461e1c0a6811d106208b482a8fa9289a3982116c4f92eb6168c1168e671a7a411a08ec7cf20f220d41cd841b06b1024612c8019011e1f3c3f885f9004a04b408e87210566092c048855f05f601ec0f48dd101fa53fc06081b91912203417842fb849615b401282fa85e311145308457149d0966096811d0e46092c048808f02460e5c22141238496157c00c807b1ba203f40e280c0823b0ffc04787cf0fe217e4b65811d0ada13f401284f907f21c9a08ec4fd09ee437a047c7f1025a023c3d88bcb102e123c304860f1d89023e04987cf0fe217e4096824b05e2048c047809104b2121424786650542564c08e42598f9e1fc42fc824b0ada13f4012801909f2206440d87bb0f721c9c4ee908101660c6476287a7210d048e178807b0fe2092c49480f901660964123812321a24c5c24291a684b304b4125892901261f3c3f885f90cca0a84301825902390bc604987cf0fe217e4096824b072a3774332874b0aa21844178881b091e047415042f18126092c1ca86650aca0e2400f909901c21b4419680f68543283442f89fe845b16fc99786bb0ca504b61d3828b05e20e0430984f9071608b414582a10496097436897a3081a1814096811c87030a2c27c838b05e208b4bd182a104960f341e483bf0702095c12386630be6441408e824b23ce170c3428a10879b092c2b585650d4e0eb612383be85e30a841458019003e0eb404d871f05e2024c145824b0c0a097424c42f18516006400f83ad013615b42b287190eca092c15080f501d21ec43e68ddd23ca1fdc01284fb05e2024c1df96b512a10eb60b282a0874f0a2c1ff82a2845b0a2c15187b105420e2c1258019003e13e4128824d04a6024c116871f01360efc3ac8c36845b0a841258253047a0944151809305161ec41c5856b0aca0efc61b83df29921a8c2f9822c85470b8c2b582a1049609442af825d0cf2095c14584f709f6032415187b70ba6032424e42a3941e0a2c52e84ab109d0a86145838b0496006400f84f9074e0a841fd82e30bba0e5c04d845085430eb4145824b0ada009415182a108262302150c4af01260a84240828a85430eb414582a117960f32150c48d05410f3604983bf0cd6206a151c0930516092c247865f10362f2c33583be845b0a8c431822c87930f2429985391ca90f2638d903c874f0a2c1d683cd07ca0e9c25783c8874f0a2c30680c90f9a0e2c27e84fb1bba203c3cd846f0f620e9a257c28b05c60ffe3d884ae87cb1f3412584fd09f602cc60883951bba0b8c3d8879a879b0a2c30680c9075a0e2c12587930f060f2461b82e3074e1774407839508dd0f2614586130c1a024c1d6824b07f653341e4846f0542197c1df43c981260e2c1e6884b05450eb66ee828b07fe1ec41d687cd0ad613f427d80230f3630dc3fb818b07ca204c1e482a193f211bc19a82a08793024c14583c909030efc302849887930a2c3d8838b0abe006424280c110c20f221f2c28b07fe1ec461b83ad049615b427e856509f2120420984e70fce0e5c32f84e50ed611bc1f2968689030ffc14587b1186e024c1d6848089330e2c116884d079912061df86130c0a0474206c9ff109a2842137c56d0abe159405f826f177d0ffe1d6828b0716092c27e84fb01920fec17184b308261774272839508de12641d387b521c50eb6145824b0ada009420683ad07f60b8c5c185dc875b0a2c1d687cd09fa13ec40887cd075a13f427d87b70f361fdc1ff41a38346403a150c07b0496157c60880fd2bc60cec17e868885170a84145824b09fa13dc00f856501260fec3dc8acd062209742408397163a103c23a84b101c203f417e86fa8903) (ReplayFast.packedGroup 6 0x16d45f78fbc89cb0c6c191908d236e13940f446fb89b20efc87844e5885a0074272469d86060d3c1a892a68d27165c33246898fa21f3439546858426084427d4681964a199200cc019177919e600c8c0e8cef006455f413b803204ea040c0190101052e00c814a8cd7006434940838032020a332c0192369198e00c93c88cbf00648b4465380321fca308c01929890b2600c82c88c1f0064a1b45fd80324fa22fcc019216d15c600c8570804f0064013448b80861bdc49140c98a9e1bdc13a82fd0bf25acc8ff9395182a10142b085632c6e0324205848b24f24d1441688008bf3153c84d45dd885a0d9418a45c38d4617542f085230dfa1cb496f876881a3042c17580d10b863e6a2e9c63f16ca465a272c303236e005c59c438b9f723eca068c2eb09ca15f47c68f9b01a20e2c150853322564514780936910d50bae1758ea489cb3e6c27282eb02163a942e1c5331ab238c22cfc30328cd13962cf84e51f09167e1758ea50a12045c5ab8b1f1e01157ea46918688e714cc6ac4389867237f417a906908e6473a04cc30301310bae1c482eb021615dca138e3089030f3c58542eb9f4200641c485770abe142491d818f2a323cfc17584811e020164082873d298a3ed4257d54126d50e262af84af25d20e222b6c54d25660fe61fc8b0a87133e842af84af21920ccc00c84810abe12bc869818f21920c6c2ba850905d63ec40f483890a9e5a348ff8b671f021b8437985b527920ef41e78fb50c4a1abc32a8b11129a181c465809d05a200122b2c81b2b5912ce84391ba895f142425984af1f4215947cd4099a15a026404e8d5724fd15962b28fb08ad70bd41c883a28acb14ccb3f9427031e15742b085bf265e24c41418fb489673e8424084af09663ec22afc3a701e214260858e3089fb0f3cb0b95d70b9a188227dc8ef167113e635a8fbc89ef14ccbd544ed96e20d044c3911889cb1ddc7ce44b39f3614cc259932e897724ac84a91e2896714cc3ab924b1f6912be1758f0087133cfc78080ad235a361c1c444aba006127640586bb245e56ca048c1eb0121126625d911d06dd12363ff8316890b4c7c96a42eb8df21204242857505d611a4864448980321904908857085d7042c240848501c60baa243c1b512610bae00c8d090aea166c05682ea890b1204a76810b00f638b2240d72b1f1911d643c88c7261511c618097c0887f0d7c2cd80df22fe0074aaf873d0632018c83c91bb087e0e843fe820d21a111be4a4889b000511a6199818287f3173c1e743e585a204148eb43ab805e014c278892b054a24ac1fd89170f925a5a146c7d12b9d066619c958e82170f9414683ab005e0e9c7d0857d0a6e01bc75297f51f76042c07b8f0101623e6c0cc918f2286303443f86ad029e245ca7a854b0b964d8a0cccea506360c8c846951b03d210c41688f3f0332500a085d7f51f763a9401780530afa14dc0858f9b07f2463c8a1887f11061ab422cc9172206115ea7a80770a96257a1fcc0190ae6166c752831b0646423480a91b503d210c40ec862321ee3cfa085d7f51f76166c752810b2d2e1bf4862410b9232042c48e43e5851a0eac1d38fa10afa14dc7528d851b023ec41f28fbb08ae3c041fd83f888af3a9401784590636115a22cc57d0a6e167c8a144578b360d7c75283230e7a43140f4930d0dfa3cfcb4b97bb1aed0f967d88537020e3c04a9c8daa851b0a34a1183e4851b0f941d583a71f423e6c1d686f9051a3c02222c67505364a54ab58b24851b028c2bb802f00a615f429b84f1045e168c356828d08863ed492585030b6a249c33b8f3f028f063c0a344438eae511ca0f428d9f7a006440185370afa13c402980a3045e168c3568d870aee00bc05686b510c63ed42cb87570c6653148df87f30a0a140c39c887511f6443403c80772e620a34147811f08ce07a2117c02f125a24ac497890f22061414117850282670a04099441b8336051a206c68329e90ffe29b899512550f961d583a71f4214dc05683e5075a1d0c6c38d851b023ec437c8f0107f659dc1c443fb814600bc029857d0a6e13c4496892b125e425448b9103213a51acb4b94f500f20b0c253813905b223142ab88b512ea1c0436c88eb2a4618ac0f843e59f4215f429b8fb107ca0fe62cf85a287cb14dc496890f07c90bee17d932e87cb4cbc7cd43cd8d5e51b21e4c053212a245cabd97832d2d0efea058b9e875b5fd47dd43abafea0e9c7c094dd1f750e9e6268f8c874b4a74afe8047072f1bdc4c0438f83624b0a1c5c07b1f350e26a0c8fb485ab0b5447b43818b460c9635d90028623141417dc99512190b8e00c8047242215d41af859b05c50bc62cc923085d70da439e82e38ae215d402393110ff61daa158c59723750a961d483ab10c90a8e0f5858d03424f42150c2b52af90a763df9242852b18ac4c7429186664322145c0e505d10a2621e931084df0ef4ba4899a826300c4284412b9fe201ec78540038262000c095425980b216249f7800327a5095e00c84b9279243c2125c409054a5b1211fc01918c233b441b422d8a6e42ca0bec63917a905c603085932ff104b621881bb02475b3c18c411d8d3a3182064c4712c6d03060d687dc81271f4c5eb4019803208fa00fc1e30e8d006600c801f05c5024635794e2811f15f426893490a3d009602c8898803f032400f8019004a))) (q (ReplayFast.packedGroup 6 0x3c449c409789120884068809709da1834137805901a2153c5b385b52bca034444088f50a9e2d9c2da80ad013e06a44a9863f0bf2223443c8771200603c41818ac1013a21840f445f98aea47fc379854f16ce00fca35909d03b20cfca1385751b52253204fc88111ea153c2ba86bd007e02b40d4893f12a618fc2fc81d928d6224445e8231029e257c078809e92bf36a4a0c49538aea509c7ff45f9815a17e42cb873b231a4c4249fc575284e400247ac8dd1e99220635e94e9253224fa137c5750afa02b42a791ff16ce1bb437985b5110209bc5ee81af125109be056854f0aea47fc37686f311022d9c2da86e1007e5e0413786f3015a51ac84e81d9067e23d44a986911bf5254e0ec8575015a253698885c717a109be4468879118e09ba440c6bd16ce16d449f87750afa22040d48bdc927f35c4a1c9742910315d444048f5aace1902440cf7b1af223c47bb460d89da025c02c80d1091208840568d9b0a9e2d9c2da88811f8203c418190ab21a6027402f818f28763f7ca0c860d084122062a78b670b6a15d402c857d0eea3f940d496e917ba3d0c3318fde89db0344244809711ea0164110857d09da18b47f980f12dd23d6c4408939867206fc6fe488183d20ef42cf95d7206e206caec8b188c5b016435e8533110200f4a7e94e3011e47c4496892b03be243c84a89170a064274adf862d2c6924d60a7859e89db034447a8777206e1dd42998881007a53f449684ed28fd24ce68f903491eb347c7e440978912088447a857501a21af404b8933284e3c32499c0d10d7a025c3d8c7771e71025e2a78b670aea47fc01f80e300b6482c04b87150f6109be1378929a3a607a2491cf071b36153c075813d201a3f0247ac4890442034447a8d1f123b3c5c0758ff291eb034447a8d1f29da3c5a47ac77511e9242601f8f171b8a490247dcd1f1e2d23d679b811720691ca678381171f91122611080d10e521222478c5970cca183c85e4729815a3f6439485750a9e47fc47894291ff923c65b385b50dc215d46fb877520da1cf4478888d10f222a4463941920ce09bca2281e923a63dca137c039063a09ba478c05927ae35c483385f91ee51ca68158533007a23447fe830311ce24b4495890f122e1414a8f86e10dfa154439448e78a6615f4bfd85a291a31ddc837448989120882387c00d133512260568df71e5a03ac08b8ffd2056153c09e877520d90b260ec89ae8443034438788d10912088416448d3958206fc07e90d2859302b406880c31c9a34942ba804711ce234c73987751c860cb4974854b26220b245b386430b3a50fa164c63f0a964c443a0843d062a0c5c1a78351071a008400e8421031a1f8c10482c891cf01642be96e91c51234e2ba86bd015a23c47218ac103d206bc47397db111a251c46948f18aea030c1b880fd21a6063c0df81e90b0a239e3318e6c84430164a9f41e1958a24ac84a909d122e5a5c16187c90a6e15f4a7a892f220624b44a3949303be078402c91f101461af4278802f2a9a4f3c15282d904424fca471c35f051923863e487cb0a351226068870f11a25f3c0568e4d1c3e34942448e43020e0b8c739448981a202b4b8b80470aea34942cd88e10a622d9c28885b5091250647148e071cd9238635e857d0b4624b44a381a911a734942a5941916ce501c73648d18e1e03444688fd911a6399a137c1a704dd23662cb95532315234e0178537205650f483688d31586419a469cdf7015a5062468c70f1fb223440568df71e5a22bc171902a91a303440568e671ffa40ac3ba906d1ffa08b4881892f1bee14dcb27941920cd1c3e0688d1f0e1d232670f884f820e39ca387c0d10e1e0dc4460853300b247c442784d10d8215f4733885b10ea52b2460c6f91e5922be83681071e591c3e68f85330e1e1c74457805923e2213c83384d1115e00f43a185330eae399c7fe8747a4ce14141168f1110e91c763a38fbe8e1f1c3c29988af00b215f442784d10e3a5954460887710ea089c4879095122e2654ac297d724cd213e4278e66918300f463382d71ff922be03d8f2c914b202c5f24895802a5212440c53329fa00f48a34871ab62393a430c14f1029216e84a8917132a4274add951f2b7e0b0ca5d484f80a614ccad34847932a21d240ac3bd0005204e0d78b3e9023131ca3a480f86d20c4a406ceb310031ddc76747ff91321ff69f1943b0baa1fd62da87f3829e5fb23f4d3e105551f9e3bb8f1a8fbb1ddc7e547d5805e1f1e0a98b168f6f1ddc72847b5ab4e2b123d9cfef0eee40ba3d8c6070bea13aa3d3c31d077a1e1e40584668eb31dc478d474b883a5cca3a3c7771fb904f601f80e302791c9e75b87771dd513b6a7e892b122e4254299805923e2282484e951f09da56fa32bc8070cad1c860528fea8e3b39a43ba8e408e373adc3ba8ee88e1f3f6c3ba8fbe81a303447d0408186060ca402091dd04e62f24b49953d01021a74b9a45098b2e183a1d3c62511f90bae602897a81a30e9c1d694dd01a1042e2a786f7272a1ed418187e30c1a448469c923d066a0f2a068c3a7075a0344284854f06065f44075804305d60dc408580ad1e023e0401a84e50156221c43f8883110a232c84a889b217e51ac38781e92e3e5c9400e84d316711c3e8938fb1036600d41de870f0dc211f4002800d04d6049c09a88a48e1f449c7d8854f272a) (q (ReplayFast.packedGroup 6 0x245c17e86bd2b7e154404e8b2915e2184c3038b2d1e562c9a47bce7f022e3b3246cc0d1115e025c2fc808f11b22b1470b48d9925e440c06880970bf2023caef8e168217042c2c348d58a9e2362457c0970bf2023c773471b8aea198a25dc73d225d0f862a89282811f034446a808f0afa0f848cf853109750f8606888d5011e01642be83e1115e14ccb748f5b11ee1c6c7f948f7915e239e2998880915f15f425dc4bb291d0f861f087b58a6614dc72643e180b21ed4457408facd21d0c13d97fb00b240ac29995b3011e24b4495890f212a4274161803b2aae0f8428248d5acd23cec06880ad11f63cb4b34902b1bee1ff4aa4833711a91ff603d902a8e370cdc07888e68bf317e404b871b0ffa3bc43ba92a11d751ff604b85f90e3603447738d1f1d991c6eb34871b0ffa03442be8933115e347c78b80590eea3fcc19b80f12dd23d6c473c09f0ad522be68f8e4c8ffb1c6c068906d1e5a40ac73387751ffa03c447390c71256158c84a89e08e370344029953f287a034483686bd0c1a40d22fcc0970ffa17e438d80490dee23dc70b4829915e45ba2fcc0970ffa17e4766471b81a2014ca9f80970e361ff6b348829123a1ff4bb18e4c923b5f3c068490980625baa414d669105240aa47bc54f00b60bf446cd395013622be8b6963724351c6e77481070e35218625c91ee909f15d48154829818622bc03d444390421d9a0efc59b0cc9025e06880970886077c31647f5a12a245ca35909d03b20cfc35185d5259d1f569ea939e85c3166c067c573019d077e0ef80ad1d5e0b842be80ad1a9a3b3473f85730b96449c2a591f31c2e143c37686f30a6e00bc00a81532942576c0ec8eed0d96507caf889a085c3166c2be8d4d1d9a15cc2e591270a9647cc70b850f0dda1bcc29b8053002a5774592887529c2245c170920683bf077c3608ef283bf3abc3a181df0faa385c08b8e7e8c5b110c27645f990c23bc2221c097009e17e21e8c91d1c990b86a0694f48207508c3168d9d11ee3c22067c6330cc9013e06880cf009e508c02c882920625f6c446888f112222a488188bd288a57744a6884f2a3200fc0788ff3206e078cb9c81a712a5013e02c8743015a14cc8f8810303be00f435686c120e614cc2bb861111b2110c39c873b009e4434b9888188207016429991f11fbe18cc2cb86cb237e24ac26886c11fcd033e0568103019e1fd4427859b224e154448440cf81a20f44081853700a6257c3fa80e72cd652b4a8a80cf10ee07a4170894c92bf040c47a9423110124e636594b303b25d7481b48f78aa204f2440c777206d040e06883d1020622042bb8e01284e387a440c07b108f1ec478648298aee204639e8610820714cc3a1857d0faa1b0435b884706e21de44bf893d1022014c2bb95492cd6545400981e90176063ca568153077a21dc43a84d510f2245c5e094f5020620a2423c07b10210f4649f942307a21ca471c43d18a661d0c2be80530c1a0f44360877912fe52b40a9890510ee21d4ac2890f122e499c28f85c120f90f46299857d00a6183435b94ad02a621dc43a9585121e245c933851f0a3a170483e88f707a225822fcc09701a217e442388810aee24e44278775284e23d24a9d5ff03d12536a118f5a927f508c7e448478bf2034449f8577129a257ca138847007a14cc02c91f11cda1b2c115853329c613440ed892d12a638a24afc0d10bf224fc4a6803d0eea14cc02c91f11ffe1b2c9e2853329c613440ed892d1e9a254e48792dc929b1dd42bb8fc1108e509c71c48478a66211a49fcfe503be1b0483a4311807a14cc18841df8a6601648f8803d29c6134404781df125a24ac4879095122e140c282909d2b7e1b8c1618829130e1c0249cc537108f016442394ac85c321e41704861820e01ea2fcc5f910c21fd444081070eea23d6a118ff29103508c81a48619c020cb479b87751e191ff608b87fc8bf317e43fa86f9284640d43ba8ff2909f508c72647f5a8463c5a2fcc7f50aee03442998e011022387c2a894271aa63c340f484c7077a0c7463d85f918d5204601e853300a652b40a98877162e21e448786ad0d6e499c79885b52e62249c0f482e11df91ff6427807a8feb3c1c7f29423020e01ec7e447c79022400c26581e88d0b192c5d6462da84638fa306c0310f8d0ece2ea81a90c19083e31f873d2332601c010801d031a083c69f42218dc20eca0f0c32b0862569204bc221012e03447738eaf0c5a3b34276974f1d7603447578ee703c2385c2a78d4d00b215f405686851d223d4c0f481af0d2a3bb4012c7fd00491a561aa9575008648442a782b1105613ee9a284fb22a11a1602c96e88c1b50ec3fa93e289f7165c3b4876b0e161c4c418941b0c3a1a5431044ed83e63bc2244c37110860cf4306436ba8d642740ec833f04272e040c6421186561a7498640bf80b649640ec97410a9e084410988ef22de053c05f823084df166c02d80eb015a18fc1068d43231a33ec1b584ec8443025c06880ad1cfe3b9c6a68eaf1a3e3b341108e1700b6010c1378ef109124964105820709f518360f481d7098e0ef45d78bab0bf3101c1e344edad0a506c47785e7021a0532244c59b01a23b9c75782211c2e1af42be80ad1d221cf41b484891dda5d4c08d448980b649640218d4d0d0909be7738eaf0442385c07587751d75088635e87d4813f) (ReplayFast.packedGroup 6 0x2441fc96691fe50fe61fc96691eb50fe6b3483f91e2e3cec28ec77520690fe60ce81050c5615f402c87752c1a4bfa178c6bd01a10a4e01c81b5063a0ef4149831d077a4c2a041c091014e145c04780831fe63d347e082f107f207a41458f0c87f311041de83f901ca3c32178c2f1095707a423ac1c522450bc60ce862b0955020e0538517011e024404182f11eb63bf4072828b0ada3d0a178c083014e145c047809105e211d2240c57509010bc60ce851d1e0e011c2ba854b16ce16d42e785c7126201b46cd8fdf242e0bc228ec51d01ca0a2c2b6d6d7077a0fe228fc3cf0b9e1f045a743f98a960fe45b3451d833a15d42a58b67210616d42e786ed126201b46ae8f3111e21dd479b447588ea5e743f344758fba1f9c23a96770eea40d4bcd903088eb24bc881822d1c9909ae1de847510ed020e0538517011e087c048808304d603bc7ad857505d23d0c240c1e923fe153c1de86f3090109ae7ad8e291e861dd405183ab00da35e47bd967728323dda041c775014e145c047826b008e147407782e900da07a40418fe51c060ef42a7815d16160f5c1e340838a3a03bc17491ad03d2011c39e851f111a2464a35909d2a3e56fc0ec833f0dfa1754041856d077a3f7a28fc62b033a07a44a388a925964acc2b685b52a0914768d687750a3e21dc28e451fa35a1dd42be84f111521c8496587ef075221d428ec51d1fca551c739451d80da1274aa38fdf1b36506224ecd25283239b21d4d095122e4274a8f83410db21c044b788ec84d7029c28b808f012209ac01f80ef033a18aca3882b983d2127481b426ba35a1dd40a6ce4d1f9240d481895470b2e1cf4b334083aef2165c3b787cf210e20c418c980702ba008400e8083029a51da048c0a70a2e024404741f1a8d64274a8f95bf094e0b0c09c81f1297222d2048c09104d60ea40798337218e3dcc2ae85610a3a399c460805300760414052837109e208cc4d9906724ce141436785c1237e21d4495958100f213440ab84a30572004228ec03b020a03cc86385610aba4cb40c78045066e045c17a8f2d095e419c14185050dc248f49a643a984d60b064688ffc84d70244022806d04d603cc19b952b265a07a40c782c100624cbc2df8c19136624c47bb94b51df90b0607990c70ac21574996818f008a54ac0f4932f0b7e306448689311c523ddc08b86cf237e3bf2153c90d122e5a5c0188053122a21f403c82bd2b0215f4a7a81370a422654a5d426b812201ec1358f4d07523bf43ba924b1ef61d5c7bb426b8c5600ec99785bf020a067460c890d122607a4849889d217e071419d92cb025e4b4432c409185823dcc13580f3058202440528105118213c40298fd9045e1344018832d1366499c28284a3002209a41408079263221d44ca906c84d70b044d8809100a60b0410f84f1014a041403d8ffd1e5a3f64119822f09a200c4029857d216a0b5c3ba877710ea475c362891704da09ac4ad82a70a3d08ce0828031095e492c0f59267023e08ca160c0910062014c036857d05820dc4079932f121a2454488891710fa24bc28f851d2b0201e42689677026e0af435d94bb064a265477f94b51ef1128e44689192fed0b0604882c1265e245443e807b1e863bf4aa38f4c858300c4029857d09e2029499785bf020a0674b7d9315121a244c48a93512126245c152889d10fa1b6c965851f0a3a36c43f784a30f921d14160813702ae155c39b4091812223ec4b3d1fd1ccd12be02c84ae91f70244079932f122224bc26886bb1efa0c9660c96f705fd024604888fb12ce4e9c7fe83251dee4cbc48689950eae3d3a4b3ce231c820c9619284f691f7024447d8f492f263d2a47dcffd09ee1abc7ff409180f602444b388fb1e5a25c477e496792ce1dd47bd87570751259e4b3803f01de25c47ec94710aa24bcc0f4948d289d25c60b280ef0d9e5bec60c897092cf399c3ba932f0eae39ca048c0911e62259cbc98efa92cf5ebc796409181223ddc048896701de059483384f72df63064356897183b207a40e2825e92cf3994b7c84f68123259c04881eb29c625a635a906e92cf492c1d4d32f1ee50d0e472857d005e551c16b90a510ee21d463383a904da09ac4639095122e001484e94f52d2e0edc1a187cb0272278a4afd25b129b145c499c0a7012d24760dc91fa91f738743bb8e2091ef1d1c26848d5863a07a2457d4dd20591d1e01885210e8d216e6ae806d0d5a099c12f84b10aa205722dec031014624b449583ab121e425448b92670a0a4274a8f85bd177120a67868e1f045a3c1a400c5330a6e392a3f6c6ad2cf51836a3e91c0872f0114afe823b253a0e5a2fcc5991c6908ee02285770bf20cdc3f695fb05ee034411d860d1c5239346b8853300765edc954460d8a6e1834a198f5a8c1b016429991f106e215f430686c110b621d4adc423b9c3e3c5c11d860c8bf301142bb80d10bf21a2607e95a88bf3011419895fb00f6532c04ece4d1eb6428c818408f812e17e404788d9013a537405682fd0dee153c34480c901f61bdc2a7939505fa010402d882885d7010437b82fd11a9027646c80d1115e025c2fc808f013a53f440094dd1d650276a6e88f712564254a3581d92fb615f45fa80c305fa010405680fb11f614c4299809d1a763a2c76583e10c7e165c41882ea91f723dc06180fb125642542be95bb2fb6)))) (q (q (ReplayFast.packedGroup 6 0x14c45b390830f7e15d49e181c5079e1a341828f4c8af70414963812f05a2227c4658004893b053429880a70a2e023c145806d01de2d9c84187bf0aea4f0c0e283cf0d1a011c24e8305a35a0a762ba93c3038a14c484181e90dda03bc0238b670b8e059496386e52cfa0c1438a871f00ba15ec367861f16660a745d18085087248a418c457b8a2e3f7c2f683bd161e146458a449d80da35e40ae81652622021421c967d06321dd41b38f7a851705342ba80a70a2e023c29b849d1c86387c145857b2e2d12760a6853116ce16d484180a70a2e023c29b857d00da390c344847500b238e471481e9007246b40ce8105077a12740978bb321711a2602c81b922ae16d43df8575008e474c0f48d251c7206d4320931100720ef42e3830d271a30e4080833f025e2ecc8584283829a02740538517011e06e4a16414d829a02740538517011e475479686890506053404e80a70a2e023c0dc967f013a06e407991d51e2e387c9978915122221f4497969b09a259dc0a786ad0d76097c0fd8f348d130a0c0a6809d014e145c04791d503721a2401f80ef1e2e4cbc488892f02ca216c2684689813a029c28b808f23aa0a0c0a68f17255620a232bc1b901e6434a17dc0eb1e0d0a0e04e814d014e145c04781b921a603cc8ea8846829b029c28b808f029a0a0c17d8481a87a41b217dc09d037203cc869821f02da0bec240932f090f2434925899503e11206b3f8e4c85f7087c1cb82fb0afa12021cbd035054f1dc481b4283813a06e498e814c846710f41b5414d829a01b404e81b904660a0c2ba8047054e3ff46d4900107fe59dc9888fff087a2fc2153c21f013a05b405187751fca41b411683ab10ea59dc0f8d095122e07c2141c233029a0a0c7f98ffd20024cbc3b8924b054d0a0e119814d04d71dd47f28397206908ce0a6809d04661a34b9b4233813a08cc721904d0aba15843444233829a02743ba8e7320da40d4826932f0aba1584925828320e105363a1809d0372087c119814d0aea455c18d91d30cc607a41358fff1ffa369c6d186571f8109ae1358fd928f20d0a135c0470aea06d41358fdf256a24c2135c02d045a0b5c1de826b10ee0034c0a414d84661d0c243814d0e3a0e5c815414d80de1d0c10f85bd1b8636fc7e4814d0caf0fecb3b45bd8a424cba243c2330e86087c2be8ff31ffa12062de932f0b4659dc35d82a6872f016405184f1090108ce04e82330d1a390c04e82330d1a15d43a180a30afa13c48e9866303d239b473381b50d5e59dc312892d125623a44a38657075108ce04e81b9072e15742b085630d12474c0f4823301de121c42781b50aa22b22119ce671c9a4cbc14182328d133ff47f9932f24960a0c7ff44878eee4b8c486932f20dd0e5e04e904d1c9a474c33182339cce07a473685bf090d02763448517013a08cc037839701211a2628b8933013b027493e80908467027404882330aee1a2486380f11c511a2604882330d12253204ec09d04663d32344d25b1c5119de39c910c8af703940c144698e722c021d2c1c70aee3fb42cb8677229108ce2348233043e145c0538097074a0242234c0910466087c28b80a7012e15dc23490c701e20e5a234c09d08fe027411981db1fe64f14a7142338a2e0344048823321aa13fc04e88f48467145c06884690122071c92d809d0aee011459791931c863fcc78682331ffe3fb42da9557054e1d5c39a44698a2e034404e809108d212340f4847f0122071c92d806d013a15dc7218ff31b5208cc7ff86cd1602400c39f86110e6912365a681e888d3024428b80d1038e15dc2348b09013a11fe56e8f0c88d3066c0828091038e15dc2578b090122496c04e8e431ffe3f047f9802d1fda0ef42da812f120e555a04ec09d2846024204ec091091a11fc23485770af611fc048805300de11a428b80d106e215f403d809d02a6577443a887b122e22f4a7a85d5127115ee022806f06e21a2223fc09108fe0e94246c51708d224ca23fc09108d22534afe851701a20dc42bb833108fe436403d8e4c88ff011419880bd23820dc407e81e905fa131c8b591cf0dea11fc2a88c4f06fe31ea234c4691635120611788f688d302440e3857708d2470402384ff00da15dc082847503d2066c240826b127d12060cd810521ce496c71c8e1f1a4a00e41de84af1cda3fb42da8d7b025e2edc73944698122071c2bb91c101220dc42bb848101ca01ecacb84690a391206048925b0afa12347268f171f9200b4472848102991236052925b0aee12342bd8f070eea08cc7f288111fbd15ee02984f1045e1dd426887770e8e3ce2246ce1f0eea39cc39e86111cda07ac2bd94e289030b5ca784091814e145c047848d0122020c24080ef219217061988fd889030244246827b01de33e40e28480891b024497880831ee602440418e671ffa11d40828091008e15d404181e9033609acb348fd88573165c332873d091909ae16b822d063a09aa048c0912056020e0538517011e0ae49788082893b127473942b9814e145c04780911eb6020c04882b887f303cc863856306160cdc13993370f060bdc8e796f507950ae68fe819d020a18ac2788e4d00a600b419686f907f20ae42b6c7591e310ae6278862b020a067415c952b038a005ca6385631c8a0c5c19f841d213a424496542b9833a18ac15c43f986aa1cf472240838106) (q (ReplayFast.packedGroup 6 0x10c41b5407180e207fc0a6820f1fe6153c02184a500b215f46d48fff2422165ca7b887f212a42c419f836f8ed61da4415870509f5083e03881ff029a083c7f9423b836e6042107c6af0c4a129402c857d1b523f0401a82a31e9a53dc43f9095122e2494858833f04761754aba8233268a0e02038c14d03fe0dbc4408071067e4992038c06d0186013c28b807101a203ec12c81ad07920ea43bb8e0b1efa083c218848887931ddc839407187524ed401a831f10fe1ddc83986cf00e10ea63bb8fe68703153c9ca864118d24a32038c57d00b2153c0b28b33212a51ac0ec80430146013c278873d2ef255d4038817b1ef2024411981bb262245cc2ae90f10ed505ee315817b020a10744cb42338c8608ca1b7c1ff029a220433f80590a2e153c1b780d1035a1ffa1b7c7770a9e01b40218059009e15f47f38e0b276a00d418f9211110e21fc1518901212a3df4858946b067e0dec0ec95750122063c0dd81e90e9645ca0ffc04f2ea101c62cb854f008601640b286cf246202742b0882b15da1a840ec81ff040a01c42ea8ba328d61f8c44786211236142c451852286c71ddc1a1c04f1de5048ebbc9575062a10cc04e4091824610f49a280908477148c11d868a8123010c28793950ac20244946423b8dfa110a0a6c14d0476390a1a0c7f712a108eebb5814d80b2028c3a1857d09e214dc0a6802b0476063c9619403266a4f4443f88830f920af484a8917054a440c85894f500ee129c1bc8139117508ee0a6804f018603e43a1823b1ffa1d7c7ec42b386f24d8211dc5370afa08ec1c08d05005614dc02c80a30afa13c4496892b125e0eac9349095054a440c6c5867c8477145c68280d1005614dc02c857d047609ac2d186ad2cf649a4691918f03e20dfcbef426b925a24bc9349103231e0dfc8bb423bacee1abc4959143212a4d520a6c5370e86013c2be8517012e087c0a68ea91d6e34c469983fb0701053602787270e86145c04b821f04761ddc0a6423b8a6e0164051857d09e2551c01782d7075621dc43a8c672cee425448b81f1216244b4a7a81e70e420d0436c83a90e021dec4a08972829b013c7584103a94602769a28b4081071fb4068404f8a2e020c2bb804f013a040c02290c724ee03c411d4103814e145c0a68102845b566ca15414d8106029c28b81c7012d040e04b804f24f6020a04ec04f0106011c08183372bf6369404e41038106013c28b90d51265013e027814d045a14c429b85331c7e145c053808324b6025c17e920b020657f4159826a8207013c299822d029a145c04185371c7e496c06880a7012e57f40f481a7094a15dc081826b03823d1c08284af10223fc2135c22d029a013c2998517014e020c29b8e3f24b609aa159c1c1050709cc198803f05fa0abc8e786f507962f0c1eb836f263648848ef426b96b2025a0a6c14d009d08b6041804f045a449c473422d809e14cc29b87b7029b14c4b268082809f020c04e81c1029a496c02785772382029c28b862c829b020c04e81c10aee47040a6804f013a029c28b822d23aa18b20a6c083013a07042bb91c1009e145c0538083029a439c316414d829a449c041404f810602740e085772382020c28b826b24b6013a135c083013a145c13591d5009d09ae135822d845a020c04e81c10c7215dc0538517050616d433a86d1012d0a0e78b882900764d3a135c083224e020c04e81c121a618e42bb826b03be03f2135c08304d60272116c083013a07042bb91c10106257c116414d810602740e08639029909ae0e0929e845b020c2bb809d038247041418083013a070431c816d0aee029c28b8097043e08b47f986d10cea16d42439556845b145c0538097045a39343ba8e731a4a020c04e97e5038218e42bb86d10cea16d42e285cd2aae17f49258e6c845b09ac0168517014e025c041809d038218e42bb86d10cea16d411685212aad08b6041809d038215dc31c8517014e025c36886750b9a1714bf2857d1f92371416b822d240e319c43a857103b2474c1e48187031207a446a876121c600841a186e10dbd0a0e041809d038218e4061814da1a64a6c07e40918222061a047c7fd1e59020e14183f900da0244041814d008a09ec0538517011e06e48ea829d1e5a3ff46fb8e67005a50b481587750a4241b428285c104e6470430686e1056615841b38363055e102497b43f9810605340538517011e5a8c298919f10010a7607981b926590a0e0a680a70a2e5a8c0474083814e145c04780832d460532041c083029a029c28b88d901e64cb40dc83f88107029c28b88d905061ed414e82830106475424ec7b108fd0a7614187b5029a020c14181b900b215f430691c1067e1574858888d111e4254487891b12564cbcadf85a32cee1754356950b2061045608a8010851703c48634283829a467c2988282829b0a2c14e814d0a66145c053808f0a6e392c07792f3007e40bc7e39471200a5234b088564853b0534298908316ce1efc0538517011e14dc1458e6719f207141e7818f0d1a01b47b9849d020a12bc14e428b814e145c0a6808f0a6614dc14592f10af747f4726428b8516053429988e71fe50c16418876a85170c14145849d80da029c28b814d011e03bc864831b0aea4f0c0e2818f0d1a14c45b385b521061b840f48923069600e41de857b1df90c160538517029a023c145806d093a) (ReplayFast.packedGroup 6 0xf42160c13900e2145c06882c106360c8c78b834d83d20d4c076950e858347f472685371bba00d40559269125a3c5c81594b52cee40c209cc13900e20b0419180ad0a2e034401a834d09c64f4c1dd836b1b8a139472643bb8ae6449c2e5854b03d238a428780152be50dae01a93d309c60c8c28b831b1b8a07a47268f5b0aa257cc1dd80150d390d3618d851701a20d341b585730b96152c2878017236d0dae1b895a107a10d3628b80d1069a449cad088c8869b40d40838f1686871dc472742d3912a571a160c035015621fc84a8139015a145c0688071009e0b042b9912723e6172c2a586ed0a1e005416984e32fb651ac0ec8e6d0c661b2ca0f93d52f4e471c57f95830fee33fa169c54b0ae6172c287801523e61bcc8938035015649a449680ad0a2e03442be82d32286593c3568093068623243ea8e6c8687220c881887f122e014c22b42d38a6e15cc8f986ed0de6449c05688c91a4a0b2470f42c1806a04e4056851701a201c42be82c105a6450c360903685a700d4055887f212a51ac0ec909d067e5f6c27180590a620e9c726887f122e15f4181878b206218cc36585970b850b0601a80ab10fe245c09c851701a201c42be82d322861b04160912d0dfa0d0cb308f1a868715b4083903885a70dc429b83d0858339440758f1a84db053c14c4139858209b409c4299877a06c4001426d8a960daa09cc07105820d0c01a83710272393409a831b064607a46e284dd02e63d6c050903715c246dcb92826907c904d602c8035014213c40558c0d26fe21fc4ca82d905a6425448b82a5213a51aca8f84a7026a1f24939413980e20c0c09c831b06465afc0f4413980e2016401a80a106e213c4055888710fe26544659095122e0a9484e946b2a3e56fc19f84a70f920b0c09c92db09ba07a41a688db12de231488c8701076e09b414c43438a620dac1a143f99bba0c0c02197d113450dae2b98ddd006a1b448f985cb0de61bb4049850f164a005c94d8673031e0724054887f212a427419f80931bba2fcc1a08818868714dc2bd42c185820d0c0388ddd006a0dac18883a707930d7c14681fc874f2b8481b436b9bba1b44075836b0b96152c04981fd2f410dae0758e4c86870b040388ddd006a47f470f8f170623014c368857d23e6172c2a586f30dda024c592929b031e4b0c43f845911050b0629b8071023201c407680eb0b4214dc2988ddd0da25e840fe87d30fa213aa08cd1fd1c3d01c61a1807102310a16278836a8233013c75d407180e20d0c7e0407180e20d0c27f851708fe5b24142811901a10a1627f932b08fd046629991650232400439e84ff08fe2c7c3689003050a0b047ff4285963e063c299924b0d6a480c26885b512564a54971411989fe14cc23f8b1f00b200dc05084f1062236ac142890f0022046490143438eee0e9c1a143a9820a12ba16ad57d1106440c43f89170a6644ac43587ad05aa056a1d3c3a900e20c7cb6487770d9109be0d280d080e309bc038900104de5dd21b5c8e9122e5742160cb0503624ff40f4415f82ce057c444426f8eea01c43bb9074829b449c70d407180e202fe4408ff280e305340388517017e449c1608e4304de0d8ead080d08583152c2b985cb0a1e004c893804f04de03fc8b18e1f0ebe3c1a137c06d0a9615cc2e5850f005247cc37686f3224e1b440498b25238e19cc0c781c90152220c88188290b36194c40c40bf829a01c4027851700da0d8c7fe826f00863c34a7b834b10fe221406888bd0d7a0b0405f8ffe858315f435e892500b60e9a137c51704de03446828e4284df01b4137804f1ffe36a41608f0c84df15f41378e4286c701c40a6836311a2145c1d493b506d6034444288bd008601b402786bd0eee0f2483980bf1e710f262be851707524ed41b580d10eee1af443f89250c4a3ce402d88fc86d70d2c3d84363829a0dac1b183c90d763f9a1e4c7770afa38f429b946c86d73f643af8e6686c71d7cbb5426f8a6e0f3205fc26f017d05360278ecd0a2e025c0a686d100e2013c2b985cb23e6152c04986f30dda01b473f82c98b361a020a6c071009e203428b8097009e0d8c73d8eb7009e0d2c7078d35094a053475c82c18d9e0b020a6c5370afa189435796771256245c492912d0dfa0532160c2030e7a49644d7801d00ca203c5e9833d08d6528c23b8260829b1cf41b4859b0cfe1dbc41090f105921a3a038c2c100e2449c1e48ff306d6154489380c3009e145c1fc80d101f6013c7e49031276a00d418f86330d9621fc9e9958d212a3d6c0a6833c87f30dac893857d1f9240c49da887f0e7a0e021b5d12706d63fca1e5d66301a10dae893851706d60344bed8777138a22321b5c06d0aa2449c02c81650da22ccc3bb8fcb276a21fc84a946b26d607641b58f5c879301c41609127009e20321c0c59700b2425448b90b128d60cfc0ec876925b249b21b5c639037a48b42d481f5112a10dc47742c180e207fc1608ff3094a013c06180f900b2145c8f9854b0de61bb47218da90a6e2c949e380d10da24a6c0e48843067a5632160c2c106d61d7c3db436b8fba0b062b985cb23e6152c379850f002a01b4160836b0ebe39b469287d486d7172c6cd87d51fbd0b0602c851705821d7c18f93b12cc638a4b2c80d08583016428b8e390a6e4f1c9cb80d12cb23d0a107c04f1dd901c603882c0829b))) (q (ReplayFast.packedGroup 6 0xdc409c94f3026a030c6ee8fd903e236646ca827d2ced04d60768134827314cc2be887f1106245c8818911225a056cb4d92030cde0af420086d50f5a233a099c12300e200942998d591c71048e01281232a42048c8ad8071004a14cc6ac9269125a08ac2684123804a145c068812302662d0c03880250a6602c4abe831b069904d60c78053006e14cc3d2863709a207dc92f86390d5a097c2ae814f095104ce2998053014213c443f8883220624440ad9203026619ba091c071004a14cc0588d5926e2048ca7986371416399a091c0250a6601c40588d591bba21fc4419269122224b490184d10b6a048ca5a981682471ab407697970c6e52d40918105026a34840fe8e6f0ee239c209ac917212615f427886b527f65d9c0ec868324c2146c3a28e768247389c35a8e2a804b048cad08024812300ac0298537014215f443f888324d2245c881892d225a53d403b91772c9e168c09b8159057a1b0416e94bb119a0a1486e85a70bb50096038809102463f2409a81391c72152c7ec80251fbe366c10f80ad22b621fc84a909d067e3f9c1b787711fc904e6048807105f638e2012c1ad004904d610f80ad009e15f409a8059027218cc2b9821f0a96449c8f985cb0d96342c376850f283e19d400a8029034a4f54af893d115fe07340ec9410827304e48938e3682731d4409ac573043e02b40a6912723e6423c68586f30dda0b2471d402580b2087c33f802482470244091813500e2377428b80d1048204e42be807106e214dc108802b00b20284278887f24d2245c152912d0f92022a120d1fd1c7105be376816e826b048c0388ddd0a2e0344048813503e10846a7b8fd883e33c1ca5a8fde826b145c0688ddd026a07c429b857d079a3f620f8d1fd1a16386c0fe84c31c7505be0e48b00826b04d471c81398a6e00ac188413580de03ac0a6412381223f2208cc8030d310246038837102de046409c80350afa145c048853709c6034409a831b0646048c1ff96770b461aec22196f703e20b441cd835520e9048e18d851709c6034429b854b0afa37dc0f484dd0422419c367943d20da0d54081873d073e09040914211818619fc1088f732b32425449589690b45084626e8f532a6a06ec218859d092e124432987bd102d02460b7854b00e2046402c8139006a15f428b809106360c8c13c80d127a608440d686bd294e4f4443f888503b2078c84a88bd213a0cfc21581e91c5239b431f81e088573774181804303d25f441cd84c109a6136411c814f2a790846191854b1bba399c0218df703d23dcc04284e5042109e68fe8e6723fa152c6ee8059014215f42788d2503d210ac73686cf27fa38a4691862b10fe4254474909d0e620cfc18a8313021e10cc216827704f2115ea518b408857137415186af0c4a38a40dd83e58862125c4018bea812305bc08c813908ae121c0d6803501564f4c44290bf117a221c480807101225e847148e751ea60f940f44091806a02ac43f909527a651ac84e833f018610ac6ee854b06065f441b7821f03b2013caa595751bba010c908854b1ea6075c048442b8a960c0cbe88043035a00d405593d3110e24046ee8517010a10ac7bd9075042207a4244c3bd09961e1a215c035015621fc84a946b213a4f4cbed8ddd0afa152c18197d1008602140d695bb094e028402c84f1054a245c28b8771068e1d343a4852311d21f2c2d386290bb624ec4a188f30aae10ac7be821103d20ef426291ca890f399c01a80ab10fe4254a3581d9213a0cfc6ee848709021a441b74487806a02ac43f90952fb6419a22bc11902de01c409c845700e2145c06891fd006a02ac43f909528d6076484e833f110a42fc02c8487020639b41518e291ea607a411d8e7482071cf4aba854b1bba1a440814487a3fa5e8222bc51712ce0342081c6cf0b2e0ac43b4882b10621c2c08142c1a7fa18da0b7c119027200d403883710afa145c160853709c6034409a831b064605bc1ff85a32cee1aecb7b8443207207c416893a483e3500c47f81a103e221d2221c537014215f42788dab24d202a432388eb0e921d1484e911b22590ffe05083ff075505be191851709c6034429b8035014215f480284dd205e1dc48168f532e3e5c947ac826905a2500c633816f23ad0b060388119027240ac02c8035009e15f428b85791c9a47f406881ad27a64f447ad81e3206240dc3318ae0823301c409c81190582110c6ee85171a0a0344a5a80ed08ae2d0c8c781e90636544222bc5370afa49a449685a32cee1aec83944439bba145c2408df703fa0d8a160cf2d29ee14dc2be9269125a168c35d8f3882330b0409c844300e2046422b803501d6087c2a58487091239b4ba0835f0b36152c6ee89632aea4314418882b0e164d141df83db0fc65a6494685e127aa185c00d869b24b11226a538885217e22f443f89250afa1af41dd8e74890f03ac46444598b320bbc18083be88af01c40758e66888701c409c82c1088604621b7c597008648442a5836e88873cb4bee8e1f0a960c0cbe88ddd08861a5479b4443806a3cc42be86bd0a96529c44290bf117a21fc49283bb1e710dae5e081e88233145c06881191bba47f4bcf83c91ce50b0609c807106d60b021f2c6bd17de202c26590c304710eee0d6821f0cfe5bbc3a986250b6a20fc42c868b047217543f9436b86d63414815436b86e2) (q (ReplayFast.packedGroup 6 0x3d407c92a11ff903d607a80f9009e00943ba8e3320d903d603680f900f2013c0ac80250a2e04d437b95a101a203d4961918f031e06c431b831b03d204dc26e96c705ee0e6ca4e835f06b25e347964137acb23ff209ac07902b204d40f480f5071d04d60128275009e1bdc03680f902b201e40298537009215f413587770b461ab407a92c30c6e04d42b98245233a172460d4135ae263cb207ac025009e1bdc0ac807900a614dc2be80f481f301e429b857d02b2014c02780250dee53dc07ac87f1106245c881827f2259023e4c99344810307c40274079811e0094950804f80f205640408537004a013c041918f01223fcca6e83a681230dfc1ba88ff11164272041c1590056014c29b80a1004a09ec2be84f110fe220c9349095122e0a94881909d11c245dc1bc808a80ef05648c7802b00a614dc050802504f615f4278892b125e425448b82a5220623844d2404f80f20564040802b0a6e01dc012827b0afa145c027887f24d2245c49694f50b4617543568f171b8a020c1b8809101a2457c12790312dce3d6a041c88108fd013e040815925862cf40408159258601e4012804f1e2e09c48d7863680f3020429b815901ea030c058815901ea2c7c0c780c3010200ac29b8079009e15f428b80f9026a24b4a90808309a104d60ac80810a6e243c90180f5026e5dfc2da815901ea2c7c0c7808100a601dc3d2811f09a256043568875252a0a6ca2b40f5850202041b8813902b201dc69b81350a2e0d8a040c08101e9042e26e827306a65a4c5ce901126620bcc2b493568103056404080c31a6e023e03c8e4300f25daa040c15900f200940858d3703fe083c46440778102023c03b902b026e05640618d371ff904de0ac8b1f005614dc5e68af52d9101de0ac8081011e06cc29b8159258601dc1599402811f056c03c8081011e39441a18079011e009409b94dd1c7d04de04780790f6d023e0ac8b1f011e4254a3581d90c6e145c5e380d1036e0094bda81e8811f14cc0ac890d1256480c32684d0810300940478081026e3c541078081026e3c540478025020e22ba09bc15903fa023c1b881b300ef056401580530a6e0284012827b0afa4b0c43f888324d2245c881892d29ea44b48bb80772cee0af4200813705ba23344b590dd0bb61df431382850e0107f604080f580f23932040c08f06e237740ac80f504de04e469b8df7010207f4240413982b2009413d813929e509be07a815b80f2399a085c07b1c3d023e085808f205606cc0ac410b82161ecc0ac857d02b614dc9619269125a168c35d903682b701e43db8e3e821700940ac807929e609ec08580f51cce0b5409c410b80f203d4733815929e6220c8818533004a09ec029917706fe04e207ad5f702b102fe2b986628103145c1374079804a01e495080be80f3056405f80eb1a6e009417a837102161d0c036806f009e145c03c80f51b8a00cc054887f24d242546d5909d0a620cfc194808107220e6a07ac2f504e206c407a937903d1042e13c8159017e0dc4037815b004a0bd4085427983fe02fe05f8279004a1bdc2a782fd05d610149c2872e84f302fc2458024817f02fc13c815905022c7c13e8b3d004a36a40ac8b1f00da145c0d280d10c6e5ae417e80410aa20594890953d00be136c1e0829684fb0564b648533004a0bf4020827c850301ec24e4279817e09e40ac8533004a0bf4020808f2d9209f6190837503d24274446890f28a5023e0ac853326e2023a13cc1590a6645920ffd4dd004905660ff802529ba0562120d3851a7108ae40581e882b3013c0ac8ef08423010417e86f722da55b49c28586841f0bdc5ce41f19c6600920f7c1bb086a06220f6d0870d55066e884823f0ec9056e739900108e640d20a6c82d0ecd04ce7a981e8812f18ac87b40799a6e0f42038c4bf19f500960278071004a3aba038c07900e2009428b8097026605340ad416f820a066c097414d809e05bc0ac802f00a614dc02784f10d9a05340518ef10eae07bc93382110a0905be77397912b6d056e0ad816f00f204cc28b8025012e087c0f6804f0a6e15f46a38d4b1dce3bcc1fd86bb0b4507be2cb87ea83db377402786cd03da15cc2a591f30b961bcc049850f002a4f549cf8ef083db013c766416f80f201c428b8025012e05360278ddd296a39fa03cc025026605340b7820f014600bc02985370afa13c492585050456425448b82a503e24274a35912d29ea13440f781ed0f920b0c343892d125e23ac881875500f2446416c83d2845714dc017924b0a0a499c051805309e2084643a892b2d3601e426882812b96128a0b7c14d014604cc29b8517004a025c10f804f0afa08441158ee502de0eac2d186bb1ddd05be027816e845704cc28b8025012e08ac0518537043e013c2be82410d6a168c1d58ee6848314dc02782412cee3baa120c0a3043e013c1d58eea845714dc027899507d63b9a108c025009e3bb428b8025012e053409980530a6e3774027857d04221ad42d18ecd1256596484a936b1d2108467678d5523e6596437986ed1d2a2c940829645059507c684a8917081a51aa0a6c14d009e01c40128517012e056c6ee8ef11a9a07f20b7c7711ddd056e0128159809e07ca0a6c025009e39fa099c071004a145c04b804f23fa385a091c16f23e5009601281332a42145c0688071004a14cc05881230266) (ReplayFast.packedGroup 6 0x1fe0ec84310bee032a010c0a300423b7c812903f09de00dc2c4805900fe4ff47b68637020a53cc43f90952126219488a909d04d2418419f91990e7a0e0420e92cb20a901fe76f90250b12403c03f83212b56126c43f90610cc61cf41c0857880ff3b7c8078321076a126c19f90610b2e170a010c1650bd63b7c82a902520b640fc368802101f23db2010d03f00b2030c03f905b1bc2377431c81bd03ea052c80796b922ea57cc0ec8015004251ac44692692afa4ed418d8fd302e6580c17c824725d9052e0de81b1182e076412f8261245a5c640a590f1085517de19f8bd48bd7174476f902502b6416a2e8d0630ba214da239c6210c321f8c2f384732aee49e41f888ef002e44ca2edc58327a11746012886c8b930be49c345c38e7a561c8b945c1806a59022dec5831e6516c631286b70352579432a800b128a007cb298593200109f67218ff90d5e15fc13e8ff28a373fe435b847f0a363fca2d3cff90b3b00947fb45378156400a28dc1e3292d09be99480610a86146a135c7d10a5902ae13780ab206d066e1b4978b12c502ae03d8f390a6e02ac83190731cea14e402691f11f7902ae83180250b3a02ac2bb90510eea066c83a40aba0e616748318537004a37742bf8e0b1cea414477980310a721dd4026852120ea4e0493385930e123f9c2da8275015609ac11486ad157215142519582815707a4026832101564dfc43f83792fc1168e2638ae28b430bf43ec43d195b60f422cec26f206e41bc831807b0a6e3ce473a85390b7914de831853709c515f68b591cf23a65b422bdc58d041d15b6012904684df09bc83184e3804a4142137d07320c609bc023857b09c603bca178575133e5394b2885b50afe1dd4b95856d20d915ee137854116ce420c379857520c60f54ae2456d83522f7479b426f84de418c3ba942f0026514483a45658d5e1adc7d84537a9ca5712107c02b041d09be29b8ef320c63774839906f0c4a1dd42b28e0b20ea3f9c2c987090486595c13745658a82012437b8ebf0a25154e190918e8a6f418c83986af20dd146e28d91f70bea4adc2ae85288a5f18e42b989da8a570504bd691668a4f1574b28408f9a22023a271c57509c5148e3258bb48a3759442ae80430a8636d428944fb834e263222fc1530dad052e010814a87c71514384845f07c512762a496a688bf1c9416886e108bd0f562e386510a821c242c98bcf0aa62bac2f983e3060e0f5490482430939066e38485930e7a066a275c70f178113962a4966f0c021cb20bcc03f02f1138e8ff91f72ca113863e887cd0e490e2e1c58c8d19b9136e31b8ee9033a3a4a268c58f2861131683f88330ff615c2261d37d0042112a09ac1350356196a25ac539228912ce29c932e8853202c21444af9686430411d44a98b1e4254b5588b2894f5664b059516894b151417583d28947178c293436d998e213467743058b360db418244018bc2100224fd70317c512762b390a6891714e448442b98cc60ae221fd741087d11763cc845c8437151410d444b8f22112a200c5990801052e00a814a8723215c1c8438b90b20e2a1fcc54f07f10e26078838888bf14e447c425b88be096a243c63b0bd511ce3e98ba288c755c45a040558d6e0152087d779021d11763c68be688b715cc2e8437786ee127a22bc54515e5114e02089a8843754c410d444b8f1230e2221c54115d110ae12e8b8882770e4c09d43ed8d5a0fb2214c1b71959103687884b50ecd100610192e087ff03447cf414b8b62052c2f642c985920ffc200935b1f4d0eae42b83aa880b3174420885318bd0b26164965f1f59100635c86b11f490ffe3608fb90d6a3eba1fdc5d51b5d0aa615486b71ff50fae591884d168d0f4e5b4946907e10f4602084e123b65b4a1e6c0151a350f06924900e85ab154c16a41f983f20b521d5c85d10c6339a1c1c85d19e10dee1c1837b06f22e6a1c1cb9707062f121d4c3a919ee217c66e43a990b2215c4288cda8723218c4258cea871720fc42b8cde86df14bc2fb852a86c7114c22e8cba869b3244647885518f90d0e62e8c5b18ad0c4625f823e85f700dcb7f42f3841633ea175c7d32de10b7616e8cb919810b7616e845b089e32ea16ecca7089232c216cc2d918da1c0c659844b197d0b6e8f684290dd6214467442d9898232a463642d5ad862da495c42c9aa020e2a15ed0a31ead0ace8518ef8854b43248ab81b901f90a6e0da894a852f12fca644293809a0a8a142c06723010a0640582ab09960764ae3846284ff463c9bf887f06f20b6a09ac1e3035604d213ec5392a4e08a2137c57f006a4ed418f887f228614c4492826f024909e634f852e84df17543454245a8a201a41224255836a6042122cb6920f21f8c1f142238d9e115a107c04d018107fe8a5967683fb1af40ed950283e312cc846415b8c4a1ac45aa4159864607a209cc35d09ae0e7a09bc1b50992202c8ec89030f4d04d635c9708822b078c12a40f98c6e0ea207ac8ef2d09024626686bf0469022e69194a71e7d020e2038260810321e4463829280f34edc9924077a01e1f1c91c8f86809f006c0c240258102145c2be80790a6e056407a8083258600ac03b85a3044603448c78091063603e40298025009e0124050827b09e237d46f88ffd1806137437b82f701165cd4157833f04d20454abc40f5804a013c7198025009e))))) (q (q (q (ReplayFast.packedGroup 6 0x16d40f485750ca201340238645065a50ac0c781d103da50ec2de820f809a011c2ba8fdf1bf60ef4988808502a610f4001831505be225a0f6c54116ce16d402385751b0e4c44042843d1b7a0c547da833f0d5e1894abd94390ca90626bee804d1bba0ba4107822303e600ac07b85810c8a2efc96193d110fe221485f8581212a47ac19f81d90a7e1d0c0f481890b22126c5fb85e515d6004c00e808524620c642b081ec8313160484a91eb0056145c0c48d851b020e7c7da43e583ae2b5a111c22303e50f4e29f94168447083c1748ddd0446081495081e91e0e0eee79884af1e710e7e3a78749124a06dc05085810d5e189434c868b282a19543d488070b4a25e427a89888447088c3b892a11fcd088e102804d0056028428b85810ee207a40db8b4306464f4443f9095124a47ac3a787491c0a382483994150d5e189434c868b09ea13cc5f087a9100e26244bc420f83e6088c07b82e91bba5f742a0858129ee21fc84a91eb0ee20cfc1958471073e134c7de8e0b27f2083c839429383765c52111c2e91bba08143b8907303e600ac26e86af0c4a088c0dd832b07c9088e0158f3905263df2102c5410b222fdc2f286cf15d601ac1118205264e0f4a174c77109c50b8e19b842683cb4b2c20e95f90629046607982e8818f0a9c063811905c60eec0f286f91de107967dd853f2cca05042ea9071295221fc49281ad0d7a00ac2bf86250d32100c34581e5107e26d4a6743bb821e0b8e15382e3018d0bc600e971e85c7046484480d105e2009417186f91da90b8e01282e3209600ac1dd8f630c5610bc0f4842920a110be012835f05c6412c6ea859b1bba1cf4b8f91bb0656177418a82770df61164b9243bba952221445e88832206221c48081ad004a0d7c2cd820d0c7e038400d9051077607a4140831b20290eee106859b06be038400d9197009618bc01585d308ee054cbf1807485c700946ea859b1bba0b8c312857f004a191476a94a9035a52ac43f88850a62249445e90bf0caa0eec3bc897f127a46ec410868b12f21a3a08cd75f023107fe076835306564712099c57f0d5e18940ff4119a562043a081c57f0d5e5ac2063c2a70b9217f430c81031de23774063802b009a00948278e030b0608542da81b30f2e4f4483881d90445031e087802b009a19146ee8e031fca031c18d832303d20464838822327fa076426d85da823313741518f7b037610c424b81b30231031e701804d0b0637748c7887f212a031c0ec822320e204cc83a42238b221b3c5fb85e5252e004c8aa9300826700ac2c1804d231e21fc84a80c703b247ac19f82a3095e3dec21781e8821f009482741038bfa1834a6e802b004a01342fb8fcf20a2040c82582a3095e04cc7b141038b0601346ee8025005617dc087918f10fe425406381d923d60cfc081410f8a963f3c6ea831b064607a41aa873d2aea46dc8468f53021e09dc21684331ec6088c151904a8c1b00942e48ddd0c1918660128f21267a3cda2fec5c91bba03dc2fe86191f76090c06846198c32062477846198312185e012860d84863b522fecf37004a3c842fbcddd0487164c29f8aeb0e12090c88482448b934bc46ee85c9033a04142fb80d11e020b2c7dd8d870ba23ed22fbc6490bee428cbe78f311e4235742e845f7804a3c8c35e802d02a614fc5b385b50bd75d0ca0993d88ba314fc5b390830aea4c0c2848df28b9337742e48f3f1dfa01340128153239a17ac2e88f648bd73decb3a8f768b93172406897cf02a63c8402691cd0ba2413a2e4c5c90bd610d47dd45eb809a011c2ba8153239a10d47019071010a36f22e8cdd52832412a2e4c4351e6d170e0428591246105fe196908d045a05fc33245bd8c7e1644575943e886b59d421a449b8b22126a21ac593081a1514575440d8e12164ca28824500360d7420691090ece15bc5b143cda32e47bc08883cd270e10d4b5045a7804a40722c3cae12071148e0dc931c89374f9ca24442f83c215bc096442b804a4cf4763427986be459c033859b0e1209e43b3438186a614aa153c2a707010ed6012933d20390e06012901d267a40d20c4c6bd02a6489426094f71106440c43f90950066013441d923f00e904360c48187085e04342e4436789ce206c8ca434b98c62f140598b06812b016c342852301290be60d786b303c62fb46a44269867e1cf409642418b22183a0bdc5811e1d05962bf85bc82bb0c840f4414d877a06c4093414ba9f24e3207cc6b520a103be01290188043008407785d102963fe2077c0210b4d032e35d86b520cd0086010806101961742010c5d10eee008489380210a9e40fc82a80ef2d1a0bf437b816502f609042c340ef8ba2444c81f80210a9e37846ee80430ba20594077815d258e59f45e9857521064c4438a8367029903be7e9905501de3b7c07c831f03d2206c19e880b099206dc923417b9dbe0d2c79394f710fe425484e9115067e2bdc83040f99dbe00d418f80a109e20d2c7938059276a21fc84a909d28d6445419f81d920c21cf40bd812d1ed9008601080f904c3009412fcff70ba2052ea72873481f300843bb85d080433fe4010803f01de51c4010925b20aa1744807881b0992202c889900f1bc23774077803f2d461b942a88fd3003a157c0ae83bd15b632ca03fc63900fe45d2010c021107a3c9a010c5d100420184065d4512225) (q (ReplayFast.packedGroup 6 0x411a121c20f00523b9c01285391daa3bc42c082431d4a1af4a47892b124a019ca24854507023bb2121c02525623b5210ec025043908b61fb80d0843b1dc476c420f805214e405884ec83930764a58417b8c4a59dc254892a8117115c10d402980523fcc014808b02f600943058ff682f70724014817a839300a404580251b263fda045c02901163ff2014c0290392083c0128e46841f0724014933d10e1072601481c90311042e076810b251507266ee824300525e82049c6370362024a077c10503d605dc45895168053022c01481c9041e087411680ee84d715dc30885090d961ce48868926845b15dc39e822d0c2207040e380d1004a0af480d421d84d6087486a80d1004a011c37c832d0e7a57ec6a782b31e3d09ae6ee9423004a37340238575065a423421380d10c920a247b0421d804a1be478e420fa67a072601486f90052022c0e4820f004a592c80f420fa84615b20e4c029011637741cb8047285e3cb4b348047285e4bc40e48fb102a62b0429f8575008e143c2da942f1fb207a41de81a70006225c19685bd212a59c410741c9808e50bc0e486491ee50726023942f1f6100a6014821d039259cc2d3421d8052072410e8025011637741e4908901a2411c170904b001e09ac7b14293907e211464b41c980520ed410e8029011637740e48293048603440c38025009a37542e5857323e6152c379850f2cc6005482585cb0fa9072614983550da2172c2b991f30a960a3437686f30a1e2c9422280170ce607245f98819240e47a2149c2430ad90876014821d085509ae2b982238c72077a10ec5f7029100a601483a682cb56bc0f441338d96574a049c1e909ba024a014c029004a413c3b89050805300a404584811bba1654b81844329c215040a0886f0bc61bcc90b40298116377401481330ada05940c3c0251e4105960a4802b009a160c31986cb238e063c96193d110fe076484a97a710760cfc2e58573283e47cc2a586f30a1e005400b93d512a21fdc57f41338052022c0998d931e5904ce04580291b2605940998fb1034a588c0ec81db09363dca0b9c5910a822bac2a085730b22116c307850f2b3e0054243928c82cb364c7734029811600a40128f21029215b402681650796596401293971ec50596012904a8293009476a4029811637740144093865605ca014c165012612042b985cb285e14fc43784ed002a004c01485b32fce013437686f3030e05240e695830446063c96193d110fe045484a8fb529223dda0e6c7d304d5061e0e486d1030d024e24085730b9650bc29f886f002e16cc0f484ed071e21fc84a86f32fce20ec049833f0d5a0872049c1e9071e21fc84a883b067e0a4c07b8b5710de1bcc376853f0b9650bc2d98017002615cc04982a32fa20e7494689510896454c0e68222854714fc38a836f0a5a15a43e985e906324a3421c907881271bcc0498acf251a112c0e64293a85e21bc379853f0b9616cc00b85730da20876049928d08860d04339418781262c0494a8df8829318e40e19695030e529425b821d07de0524ac186dd0a59088e33d929105d62c92065c56520cd025e065906e8117022c04b8e42826737741024119809231c437885f10a2102362a5928d0a19022e04b859d0116025c7f9408b812e022c844966502f5022e04b81190b26022c02385750c8a377409980fd0a822f3c5b38aeb0bde17ccb3a921126220aa44ce86530ff602348014133811615d46ee854121062d9c10286f307a9046604b8f0d012e022c09980fd219215d402380bb02320ccc32281d08233022c2ba8ddd023215045b385b51f1a16c47ff4133812e3c3404b8ddd026608148008fff0d5e3d3425385368267025c04582a5026640040f6c7710a6d04ce0dc85751b7a0c3c5f8408b83da022c75d8f0d009a160c2c98ddd1f1a52aca54853110fe2bac84a90b1067e460a045c1ed0266088c1498f0d0056022c43f90951f1a50c47a642939cf63a1c74c804d2dd1088e75d8f0d02f6013401581b3093607642ed41ed83da088c7868ebb005601341518f4c844737741028ffe83db07b411196751ffd088e75d86250d5e15fc2c9873d121615045e787090036004c0258aeb0baa088c0f98f0c8447377443f92c3231e063c0db831b271a07a4a7d931083e7425449290b10d160cfca3141ed9bba08140bdc7350a6d04ce2c1817a812f025c0998189804a395a0a5d26911525d5ca534133854e025c6ee979f048639ca08cc53f0b7a2d9a081c1bb09ba0cac218829309221ef440b87410295031e0ed8294812f0a9c06381190df20a9c063811905d207cc04b97b903b20624bfa40978a7e05042ea966501da41dc0ec90cb02061abc7bb80971dd9040e076907703b2432c2c081ed03664b0c081887f0ee22494099907283db3bb4a2e8e90820724b44959269124a4b0c0818eec83131af40a9909e82330ba40c481ed044604644698f010d7a14fc5b385b51dfa00b40a985ea84473774174818903da4bc402385750c8a50ac0e892a1008e15d4a15818f25e214fc5b385b50b7a3c040f48f071e62054c1de846f02c507b60c482e91bba160497881ed0672234c2a08b670b6a455c0c7804d008e15d4111943b05be0e7e2c8860f15d64c4216fd6e91eed088e8ab818f008e15d46c38f3f26220214082843305960c5c7da801d17ed07b6978854116ce) (ReplayFast.packedGroup 6 0xc545ea940520f504ce00785fb0c0e149c604400b801e035c778800f01ae03e4752808f001e035c00780eb0a8601847768e7f003e002c181916f029e473207cc00f00c23f1401040d78a8603c484191f716cd025e03085432609023ea2d800e81171a9c352863b011500a623a8028811718f408c402981fa0a42011c21504ea4d12007c00f0052008c012926e80a30394a4d402380a2025c739800f004600a2028c0510116011c2ba800f005205942a0806d073d022e007802902ca59d428e4051801e00a40288165011605ec099816501f20c7c18d85410b222bac036817300560134061837106ea55ec446926901ae3f649d986f7011e1aa206bc06d294e081406b413382ca04cc0bdc7752cea3bc2099c15d02ca03e68c7887f212a20ec9a985410b222bac19f806d0eee460c83a408b9d9a022c4469269231e58040b28ecd005602a4160827081174d4c41d92c12069014600780290046003c0148165012e512c79b400f80a2059400780251cae025cb3a8e72804759d40b2400f812e003c099817b004603e40b286330aee009434980ad209e380c04540f982ca03e40128ef1031359d476a4023801e05ec099809702ca00c429c85210a0a1b84012818903920de4aa69103125e56ccb3a8022839301342c180252162223c84a910312565534ad982d12782008a0c4c28920d905ee0078165001e04cc0c4852124ce16d47f680f9004a05ec76a40f9809a14e407c827e82f737740bd4189801e04cc04b852124ce00940c485bf208d062629092672cea16fc8364133801e04cc0b2c3710eee02aa099c00f06e201ec04b80251e4259d479b412b8036012c9f29196812f025cbcf40f9806214e42c1837506fe2cec8f540978eea003a03ed31b2c52535c1cc405180a2003cbd0933d03110146721800f801e00a427f807d01f200a4007807d2006025c02881c70aee00c429c84ff08fe3ffc35a95b3292e24b40f5890f1e9a5adc28140518052003c03e84ff00a2400c29c8ebb08fe369c6d18fff0d6a56cc15f84b481f33e3428d8ffe812f003c7fe807d001e00a427f827d1ffd01f600780252efe59d47fb40518b0615fc095400f80a21be40288097005214e46ee807d01f20094099904b1daa003cb278f63125a49a4a7981ab02c904ce6ee8029012e014403e80f9026614e40e4964f125a49a4a7981ab03d2003c99e820f0ee256bc7bd420fab5e3df20e4d673030f41c43b8907282674cf427640f98266034429c83c92eb6061c012904b1baa1b44127863701f22ada0c3c3c909d9051e2b480de82674ac4b3983ac80fb00a4099802500fa051c76a853905ee4f1c8ad81a5000e220c9e6889b0dc24a3c1fa414780a2377403e80972e060d4c1948273255a58a40a3931b0ac61cfc365910d160211eca0f407d826600940148539030e3b547e793c722b6054c0d2800711064f34881889b07ea0a3c03e4187a89601420a3c35304e65ee48ef931b1a2504ce0288ddd296a0344033828480a304cc1968029012e04cc0a381c9030e01440a980450a7209cc798848b2c9e1b8449782af22065b92028c18702a6009401885391e62122cb2790a3125a24bc43c890f2206140ca56807d0b6a1eb40038051041e474c77e420f86d607a477a8f0515f2069c0e089270a8a600c6004187865a061c78041c9828e04cc04b80290392013429c91f10062054cadc9433169621dc356890f0a0616d44938f76839304cc19680970266051c2bb81870392011459795fb031e3cfc08282cb1f69072601480970266061c0a3804d014614e42778f811f6a08bc27c95b2830f15dc0e394c6828f051c04b813324fa086c0c341478052025c099927d006214e40a3858310ee223449693cf257a56cc113821b01a1051e012927d006214e448785030b6a086c36580d1124e50cc7b14133805214e40588e7f026600a40a3804d0a723bb48f88ea4828f04cc04b8029028e05240148ddd03923bc20a3c5390e86052477686d10a8a3bcc41186b5094e33bca4b8e9126b25182099c0290a7202c473f8025012e00a46ee8133028e07240a44133812e00a46ee821d1a9a04ca0bdc6cd0c6616448c58456828f354476b813382661b2c2db94490bca151425f81d916d211343f19284812f083c37c817b012e009499e8f20812f025c0bd820f005214e46ee8147039208b20a3c0251bba03cc29c85230392051c7b141c98e12164c2a283e315d6128c3ef978f0489051ebd586bb0649025e0bd820f0052025c012933d1e39025e04b82430b06009401885391f62411c0a99433169652847b986ad0391025e079827920ce025c7ec829d028e4cb204bc04d014614e4277822f012e56ca13cc0252ef9090e29c804d048508a6bd58efc82f75f9c240820f005214e413c822902f62284bc98fb682f700a429c83f7009a14e4277817b1f6908a6014820f090209e411482898a720fdc7dd4285a8920342114c029041e120413c804d0b0614e427784b3121a244484a892f2af6592411480d10e921ab42c885e52a6509e607980310a720cb44d9932e84873ec48f89066828f051c7b9420f841e00a41219509004a14e40589047050a09e4151857f20cd09e629c80b1004a09e48234243841e4cf40a4420f841e00a41219509004a41b482385810512512c151cfb1019608a44969269034a53ca144c0252562))) (q (ReplayFast.packedGroup 6 0xa0e005905884ff002c829427d80163b7213cc00b1f4d09d60058e5e84e3002c724426f80164092130c00b2045097e0058f96849f002c6dc42438016417211cc00b20ad08be0059064845b002c7d6422980163e9210ec00b1ed9083e0058f6e83fb002c7a041ed801635b20e6c00b1ed507260058f688387002c7af4199801641020c3c00b1ca505ee0058fcc82cb002c7684149801640ea0a2c00b1fe9050e0058dc8826b002c821413380163972093c00b1c5d03e60058d1881af002c7e840d180163f5a065c00b1d59027e0058fd4812f002c6c8408980163ad2036c00b1e5101560058f26804b2b7c616400f84ee07b2006c1b10019002e007800b004a05943bb886c803f202c1b3400b841e007c007800b01a200947fb821f00aa304424e4055801e007c0128ff7001601b40a2401f801e002c1078117003e34dc02a81cd1e4101860ed93d080ab002c00781cd003e03448ad9269125a221485f88bd034a003c10781171a6e002c17a80550ada1af49de86e12dbe4144405885903d208e419a814f247a448202ac20f001e045c00f8d3701a2002c030904b1ba637546e7915b110a22f443f9095034a0bd403686cb00aa0cd48288771209e03e413a81d903b63d8c0e183cc80c3003c35b81e32cc6032c84f4055801e002ca6e8096803f002c068800f041e045c00f8e7f01e2520419b80ad11ae3cb479086bd0a6615ac0df8228803f003c005804101a2009403080550aa2083c0fe801f01e252040e496a7037e3d8a030c00f001602b40e6814880ab3b9c07880608017003c012825f001e034402a800b041e045c06b805501a2003c00594e50606456c43f9095110a22f40d2945b0112061c35b81e32ab208d419f84c12e41002e007820f022e0c0c0128f210b06374c6e78089043e01bc8ad81a510fe221484a88bd217e56ec005904b0d6e443c0f1971b1ec6556411a904703860ddc5bf9051028621345d3400b801e083c08b80251e42029c005809f0af215b40fe8f6320a21dc4331904e81f31b042c195bb001e01bcaac8235067e13041bb885907362e842478c588113083c0078117004a022479080d7a9ca5f9a044c1e901f2003c107945b29ca160c0d594f310fe4254add8885117a221c465803700de035c19183bd030e1adc09a81e32cc63814704808881af003c10780d7026a3f9a044d55901125c3207cc20f03d206aca799269125a221485f802501f215b49de981320a103e610781e9004a027c825813520a1027e007802500da0ba4099904e81130ddc044405580aa0984007405581a2003c1078117024e015473f80f9007e03c404f86bd1dfa13dc1174055804a049c107800f00aa00fc0788199013e01840fe87c51ec501863e2904680ab049c10f800f041e351c6a5814900c2516c77694511de20154748817b003e3b9a0bdc00f0606516c2a38d4d041e045c036821c824f049c0f4800f041e045c005817b0e5239fc01f80f1045a14cc117c7c51e4108b61de820f0b7e06bc007893509a905ee093820f0b7e07a435e800f03fa0fdc298801f007e03c42af87c5004a003c7e7859f077a2c443038b0c803f003c10784ef00da0524748945b086a3bb400f8ef0824f003c093803f01e205ec3e2856c824f003c0a4806128a213b207cce7f01f23cb2068c22d001e03440309451075900361de80370006049c280800d08f908b600791fd001e00847c6420f8016009480e90370016003ca728ae0839b01842a481cd0082168417a83292b6a477410796d0843b539caf99175069e22545738414828b00fc2d0854900c2073417e893722d6473c2be96d1028a2dac60496850ad210b4927420f808216846ee82732d26506c1a785ac83db1c341a782ce839f07ac7c841c981e20cdc229417b9a1e003a0b9c78122d505a61c4856a826715442cb86330d96462c86282b10e161c144158831221a506c239410fabfa00fc19895fb050503e601f81988197012cb5440ad81e215dc86340978aa20bd402095b50652477437a938517861082047c2f5008256d419496d88017032c005802524de3fda045caed0115017e13983310571002e005808f00be07a2047c00b29ba003c04780eb012e009479080f91e0e516c1dd408f801e02b404740d7a8b63f7a047c00b29ba035c007800b012e00947e7858301f2023c0688035294e221c48081ad297e0dc43a181e9064613fc037853d123e2614244877881f3002c00794e5004a003c893904681af002c02fd71f04ee007402f800f1bba010c2a783032fa25a12065c00f015b5394005405f865610b4846405d8a9a010c18190ab0b3e1bb4be8805f00ba05a4a0d879b24220d64bea882d08760e8498b8c34812f003c6ee800b2852185a047c00b07f2003a005c00f224e002a03fc1c300fd002e047800b021d023e3b884e30017002c047809702ca400204bc08f03da002e07c800b1f62025c005808f01f2003c0758f2d20ce078c065854300c20c0c8b7814f213d025e005800f01ae3b9a005c08f01f2002c04b8fbb001e03ac0d680610a863cdc838919b0b6a59442ae83fb0a51025e04b80f92fe9025e00780eb2fce003c2a18061060645bc047800b035a1af407580d701f204cc04b8217039e1f5caa58b8a812f03e4007854300c20c0c8b780ad09ca1c340e6816102d20fc404b826f008619040428351086e) (q (ReplayFast.packedGroup 6 0x2bea02fc4510161010604882a6803309bc00c806b0b2e00c4026806f018659d4157845100820c3ca45937101620a9414282a30d9e18cc9c091bf056221fc43a842d250e53ca020d675055e162403784510b2e37741a0804d00fe0a8c05d82a50d9e0104142932f121a245484a91bf10fa42c42b09647067e0ac457b805e81770d04a219433050a09ac10e407f80de59d42288ddd068201fc152804101e6148c14281a7043901fe0378451055e054ca2181950d960a12035c2a900fe0c3c153806b02b60a12035c0c3003201bc03f830f05524e5c10e810d0546374405d858d1bba0d04018806b02220abc22881d926ea5284a9b82b1023e10b2086cddd016210d4228407f803202ec154804d054e043415785930a8a1c24a2881250026175403f82850c4a1ac42d7821d0e7a474c0f981e9128a095203fcddd06821b442bb807f02ba0872086c01905520a9c29a810d050a18948d686b1043a0a6c494410d803214d415480bb02720a8c2c68031021a08740f5841b18ce07a416b95fd056104362bb80190176071c3688535055204e41518ddd068200c403f89270b6a059c28386e1039621d484a8afd03b245d408641cb803202ec1548139054600c4026954d2c8e0b448b582b082cf14d42c68031009a4c8a09cc58d1bba0d04277927d050a04e415785930e1209141da9109043a1cc40ce81ce827314d40e582850c4a4cbc0b3890d043a425448b813915fa54340f486830535072e2468b2b0836087205dc2a91bba00c403782a52ce22b0c461888d08a214d414292691152456ca22830f043a02ec21a82a2837f0824b1f41a798320bfc26e81e882a351ac84e93cf02a255320cac5970a6a1db4217887482cf07acb7d41118da206f431c85a9245a07d4878801b02222b94a2885ec82bb106c4a940bb86e2030c03780fd02ba16ac2bb80c30176516405e81cb022a085cb03807715c505761ff815d026901ae368945100d6006c2a28709006206f491681d903f24af40b387e3111a099c310890f081e16d49d1872a82bb054c0f1967127c208da086c2332589006600c82b280ff109c493873b0ced01063678577038e0e9423483a280330064137403789ce206c5ff4019803200dc0538329008215e403f8021050a0abc15285bf00b20fdcaf2840080ff029c2bc8037050a16fc8fe82a507ee466c200404180320ca408680a70042304401b83411bba0a8c15782a50b1201648ad83f7034a598c43f863927a21cf4154909503b2165c365807f2c7e25ec0ae807709ce582457d80410679043600c80c3016214c46ee8329060647f415782a500b2456cb31887f05524254a3581d92fa2165c31986cb0d4e0434351882b0e721d742f0879b0fbe1cb2086c0590b121fd200cc32906ba00841878019050a0a8c15782a50352162402c96e9043a043415891d3003f235415182a503d2131c142801f054d04360d482af00b216fca1d82a90b125ba410e863f23c606a42df8ddd068222344488947121e22f496986e1054e024440981d903d20cec0df810c80330c3c0108577055e0a9402c830d10220ac401082a5054600fc06182a903c64f5c44688a9288a08740e095ff03d206540d384c7077a2e149298018861b15dcafe81e9034e017c15195fd03d20aa42c28b5b0a6d00660f481a7007e030c0e086392bf606541868bd900320ef45b680d703c62e1a1aec43b29ba0c3c14282b10b7e0d04078803f1bba0c0c8fe859f07c20a940a7835d03520e7419c81e9054e0ef423788128877343c1874439a4f25a12194d4e5056504561948114874715dc3084081810212aa09cc1b91bba03cc19c84dd02720e8ca63855d0ac2158c0fa955120f10fe61fc802088671e14b0a442fa37e15bca2b442d8e7a10b4895912f02b910b631b96a4885710c410944278c7215c220ac98f0aaa4f42206c02b27a5100ea7281488803198c154428185020a9a1fdc197035a0b7a194c1db06510fde15793d304390fbe390888d29210f8e09380c311a61e7c71443d58b5e38a2055d11301550f3e60c821c83e716340f941198fa6046204ac48301290ed6b3a840c84d75f9413543b189920ed2007c06b001d042e1d8810a879b59d424d40ab86e202aa1e5cd65087d0f263c8845c87831e4c22543bf84ee4eb21ddc63b08010a060d78280813b152c04e43b5836a1e9a1d6c599077d0e9e329881683df190c0f741e1a80a15bc0f043a1ac2e0b621cfc00b102a07a208ac11504f10e661918b43110e220c465889b072f0a644bb870f029b00d40a6438f838207a40ca84fa869700bc02682d7271106562bb83cf0f7a1f0cb9640258882087c0ed8195004a2d141a5432983c6073203ec273065201f2005c00b078101de00580768713002cb7041a38016068a1c0c00b180d0dfe0058762864f002c1934379801648521bbc00b1c490dd600586c286df002c6f1436b801634521b3c00b1a2d0d660058dde86ab002c830434f801635ba1a0c00b1bc10cd60058dd6864b002c770430f80163b7a17bc00b1b8d0bd60058faa85d7002c6ed42e980163852170c00b1d410b7e0058e8c859f002c77142c18016379215fc00b1bb10af60058d7e8573002c36342b380163982158c00b1fa50abe005903e8553002c82d42a78016418a152c00b1f510a8e0058ff8851f002c29d428980163682142c00b20a9) (ReplayFast.packedGroup 6 0x220c44d88871202232c153821f1bba11042a5812704f60ef4191835905d6010414285732cb21b448f98397043a1b849cc815704024e5c002895900e60dd465a404186820c8c1de827b036211042a580a70c8a202c12a881b08ca0aa420e86cf18fe01040ea80fb0c7e4d14231818d029e04040a64127a5420ac2092c54b29ee2d0c043c2b1237a0a1202fc10d0176013485c90970aa5003e137805f010e04940078019012714dc88982a2801f09bc0438341001e2234934809329e5003e043826f0176017c09282a9272e08740de863903ea0a9c08688230682377406180b10b1e00648f592bd067e076404980fb0b5220cc21b9079001e2e9ca51807316b9021e137805f09de04342c780190176013401980a7014615e41538285036653dc43f8883110a425484990bf23d60cfc09380870551049e367945f0bca090410e879d0195017e06180bb00de017c086858f054611441a2953a824b04342c780bb28be16dc31b8166821b00641aa40fb8f061e3c21e84c2819f1e0c1e040cb820a4b2c9008868819310c4bd9812c817f06cc5f440bb810647f415940878c4a1ac4b91408380420aca03fc1e926764eec1cf406b86aa041c1574035879e09ba011c2f5020e0ffa00cc019006a01ac01482b300fe0c3c0118637005a08740828ddd040a0abc2c484f1009a028ca6f82850c5653dc43f9095212621948589313259101fe00c806b1bba0d04a0c406b8552008c10e803500320fe41598105272e0c3ca11810d050900a60108ddd1359008e01a80192cb200a4035807f0b2e1b3c40e81fb0c7e5e9c353882b050a0a8c15394f7110e24049fe802303d20ec4158407f805200d4035802100325964154828505660a9c2c68625006606cca7b86b12a6e21fc21481d9212a07a4134938a80d7006401a806b0b2e1b3c0fd863f2a1606fc093918d0d4e178403bc82b00bb37742a5805c80d700a400c80352cb20a14a7b8885217e0a1415482a7047601da02ed575251a48dcb4c404197ca0f1caeb80828053006401a965901860c3c14285750d1a195c0dc8029238207a428f82b1036a0ef40f48285054e206c4524035854a01ac03f808700ba006401a821d05460abc0ed81931b260a140a588b9008100d60358035010e01742cb80190b1208740ed819304b2033c05d406b80d60174b3a82ae80d70a942c4805d0c7e00d404380a700fe030c07d8019017e06b41a08ddd056652a4a9b887f03b2425484e8233067e10ac011956300d500d603f805d28b6032415280350032449c043817f050900d602e945b00fe00d4064d271028900d615280590b12021c0ae805d0c7e029c03f80c301f606b406480cb056200d418f85c127a221fc0ec9095213a0cfc215806b867a01aa065c07f054503260ae8087035a162400c9127014e01fc06180fb00ba03248ad84bb04e621fc0f481d7212a131c09583d1158d032604380a700fe030c07d80191bba0a24064408780ba0064043805d0032032c187967502860bdca0c40cb8196049400c830f008e0652065c05d00321c6c065818900b9032e02e80190e36032a09cd3451efe31c2065c13905d201fc0448059018603f40928645035200b40a981650976032c16b807510f622f45ed82ce82cb07a40eb84c7158e48ac559413980ba0064a2d813906fe05940a19418827304e400c8043024a05c40cac0590b12069c0ca96e903d9069eb74834e832b00649d0805c830f5ba410e417180b2162409c81252dd20b7a09cc30f00ba1c6c00c41278c7e5f62043c2bd1afa04e203fc2a5010e029c00c805d1bba030c03f812702e219140e98187032a03dc1a0821d055e193c29f8bf7226e0b5400e955e832b516c06381c2830f021c02e807f02e205fe12c821c824f01fc043801900ba05c410e8259024e0aba0b8c019043a0a148938d9305661034157407f810e029c061807f01ee3d4c0f480bf035a191440d82a710160f9203fc05d28b60abc00c854d00ba3d4c0f48087017e06b405382a7101601fa0b3c1d92a6d02fe02e8285017e00620aec01902b7449c1424087803201746ee8087057a04e6a0c82e0810f0494043830f0032191446e8ddd00ba00642a58597003204e457585d08273006409c8649069e506209cce290612061a093c2f117ed021e02e830f003215d42cb817e80ff19140eb81e910362b5c03f84cb03b22ffc6e59197095a2d440438894824b00646ee805d024a01742cb80cf0031049677383352831040e3fd9310817754dc099405d854a017405d8103022304540888275039a00cc0d2804d082904462c681a522b654dc43f909306ed040e154805d0176040c2bd82b28207017405d81e30b1a00640d296632a6e0164099852f030d02ee15280bb00ba0aa40818751055d040e00c80430a9a466c2da850f0aba530c0b840bb80ba0064893827f2cc60164201405d8176040c02e410d833a0b2a081c2a5050a024646182a880bb02ec00c805d0b2614fc57594e505d2049c1b382750266011c2ba8b67210606a41e985b50b9e058c9048945212619041bb405d856602ec081805d054a0aa415782a3050a0a9c0d481e301224f84a35405d80324acc2e785c70a9a420c2ba80431bba2374078805d0179040e0b2805904fa02ec77382e1003215341d9889881770064a11830e80ff1fa4a354077820607a2035c4e700ee)))) (q (q (ReplayFast.packedGroup 6 0x46c0149157112222dc41281d1292256ec11a844107c6015c1fe84ce805300a4138402d854a001c0168ddd0682017a016c00301220aca014c8c304c1001e003802903d20a8c08682a505f2000c154400780320a8c00380aa8053043415183450052474c0168f3f0006219c13c402da3a604341518345043a001c43382a88053474c001821f021a0a8c08a93ed111a22a4001821f022a0e2497c821c803f00b40a9942107e9000e00c83550b1e0d0401482a51bba0184061800328b61794159804d003e09bc277854528922dac00e8031043a065c0ed83ef090a1cc420e831706320cb41998499054603f4b5a85a303d100c6001801900c2516c1598029054a0d542c791d3079a07a40ec92bd112222f415582a6803f15d402385c28007018415780030662007c01882b301e205a2018c061000600a415294412cd209ba00fc061055e000c1988029054a030c00f82b301fa4324a20826e803f00a415282a3018e22344878061055e000cb3482fd02e609ba001c34100520a946ee80610c8a0ac400182b30062474c0f481af00be007c151405f8aa200fc19680f1013100c600c835500b200a4152858f030d000e02c801906aa163c01482a5030e00641aa8029054a01642c783411bba01848e981e9035e51041378575008e4c442a58085087a2d9c0a983bd0b6a0d2c00182a3112e0cb484a930f062900a60028007061d003e7228177067e0332003c007054600a400c86cf001e0872014c0291bba1b3c2df803b002207a460c853105da00c426f84d708a2164457593f8806300a46ee86cf0b7e00ec00881e9183214c4176819d020a18ac079821f0cfe00c4132814f0252225c44d909312924b2c99297a90cb2079c224844f10160ae44ad893d08a219fc28b85e5252e177c2b08caf218e575a018c0290d9e16fc01d801103d20674082862b021a163c277821f0cfe028c0ec9503264a197445588ad2126226c2ad8945025e1ccc32c87ab077a202c15c895b120a1ba2008c19d020a03cc0e284dd04c6099c0ec814f114d003e07981fb03722fc400784b915d9001e00c835500be4d4c449897d111a243c43c83450b1e00a4018804d000e517c2f2859109de1b3c05185bf265e4b4c29893030dfa01d44758731043a04140ce8011025e4bfc14382b080eb156431185bb0eb5017e1b88082800f0dc4010802900320acc018804d043e19fc0038dff06de06642c48535265e243448a9095212621f485881512c8e0cfc965809f06625782003d353111a243c9978535000d00a6137802900320d5403096690562017c023857526a60b5c040888c80c30014187405fa5e20a8a014c26f00520aca007c1b92a262472006d217255900262e28f7e800f1dcc09a4005800a001c0078009111a49a400682a104bd0026003800500be445400480c707fd002602f800727da076485c804b00c2003c00282a500120d146a4812304e90026a2d85b7001209c202fc019000a0bd4006d15b10fe4254063800780320d54003800505490026a2d896527fe04ca003c00f04de003402c8007009600248ad8885217e220c44d887f212a221c46581a500c2001401980a701860a8c15982af0162048ca2d8547067e0aa4887971b043a0a14a7381e900be0ac4191899b077a042202fc08f27bd0036b3182a90b1e456c43f909521620cfc01981a527a20764441889b110e24046ee80610186017c31f82a3056602c42a8830303c207a403a82b1064600341de814f044a0b4c2304075860615441a095b5011e4ab437086ef0dea225490b93bd07920a1202fc58f00be0872030c061054600641aa8005054a4f2c9a9406180c2003c1374061800a0a9406180b10a6a0014053806f01ee013400c803302a6456cb31887f11064254849910311364f6c03a82d1018207a400683550b1e47ac95e833f03b2018403e8451079a0aa2060c04d22b621fc84a909327b600641aa858f23d64af419f81d903c20872030c17b01ae0f340fe405f834a00cc030400f800a0a948ad887f212a003c13d82a5018e049c151400f800a0a94007915b10fe425406382a3056203ec06082b30646017c0f440c780320d549a9834502460aca060c01906aa0014152800f22b6221c158858f10fe4254add88831136240446580c7043a0bac1ac81b30c8a00cc05380fb0566017c0f481d7077a04440a7815502460d241a385571242049402c946b0182076411282a9244e372a092c2b30a9a13fc157828f265243d41c98bb08247521c84e82a928b60aba02fc3411bba006402f411189d6088414c40fb80320d5400282a522b6220c44d887f212a031c10e858f0366191405388c302a654dc8f582a903b20cfc31f81e103d2075c9d7814c8193152c2b485632622143c3fc900880bf0cac021854b010a017c043c3512d21017e19583bf060610e4a0d87e30fb21082020c5c71efd003e00282a5050a449c15981530b9615cc1a08ddd0a9647cc043850f0dda0e6400a81e92be657c40884005801e00140f48ddd0682010414285730da2048a020c041000a07a400780bb021a0cac1a08ddd0b1e06cca7b953710fe076484a909323d60cfc06481e504390106007854b021a02ec0268041054642e4446926929ee021a020c10d0b1e02ec97382a2800b017c151810d0b1e02ec007812510fe425495e81d923d60d1c19f8885217e) (q (ReplayFast.packedGroup 6 0x377441a9189097a004c00e951d262100be017974b15b900be1b8803280475d2c151800304061b3c352934b0c7a2bb4ba583bb1bba008c017811900f6161a017c00308461b3c5dd8023041e080c35285e5033208e4117934b0c7a188c57697a72e960eec9d382b31bba027c017832500a2004c03d93110b0d00be01780a500a613c40d08d2326ea21fc441858711364a3404685b50be604146d9952d017e200c1f640238ee60a9a001d79b06d25b348bd801d1aca5d0401c801b004618fc0679161049a094c0014023a2f6007492b8023065e359410189af2e8200e42cc90870d9e022a01cd489006701ec137402d85b2124c0f440278c6e0e02011d48904061b3cbd39259135e359400e806524ae2f4c19e846b08ee528c5904003aaea0272000c0030046041c0008148800708e400182f480431eec1d34015805a07a41598025002a038c08b829104dd0056159802d03d2008401380250b3218fc106918d00b617e41d7843106ca0d84b97818d002a03d2013c0390156009c15940218566008401e828480430c3c1fd80330152220c442889b217e087415980210b6a00fa01dd1252ddd00e61598025022e09bc01c8327061e1534ba0813c80730acc012811704de008489385b5006600e44418885113642fc01d8285043a00fe9ec949f044e0a5201dc03b05660084012811704de171c19385cf0b6a449c01c8885217e00fc903805b05e6010c01681e92eaa0da42188207300e03d201fc3352dde0afa01dc2b31ae6009201cd4f7050900b601682b2806b5c0c0a1402d804a00b41588211007500c6a11826e805b011414281af0566008401280eb04f6110410f803101c600b40eb82e7067a5b52018c2b30882087c01a804d006100d6012805b01d6008410f803f00aa36ec01c803504de1534b4e93092192482c38f8607012a14dca7693bf107204fa01cc0390049015601281d10073045c8c2826e806300842da802500b601546dd93dd077a00e416f81d9006101361598285004216d499d888311360094075802d009a09ec22081d700ae09bc17d85310abe107a02bc0210b6a009402d826d2611015613e8ee7004a03ac0448137059d01360d581af1dcd0116159803d804a449c01d402d8882056418e80888003009413781a9000201ea001c26f0006009408b82b328820aba001c26f0b7e00f4001802d056605e4a2d83252d1e090a016c00300ce16542df81a902a651340168163129e4724a548325117e0764aa480da807b09bc012811705661a5ca26402d8a6200b2001c00300d900ee08b826e806b045c012402daa62090a010c025022e00841374029854a1acc1544021a566056c01480430a9e143c2ae8563061e0094be380430041009e01280eb0545008601280eb00420a94012805b068200b407081d9004e082c01a402783b200941a0802d00b603d413b9807004e060401ac295043900b602d836506c203d2014d127004a03ac010805b22a215340b08ba50e3e5abc2a681610bce1872012c00300a9007e411858b0d72046a00cc32b077e021c1f840018df203ac159821f061e456c43f88832126226c000821d26ca5114965932504de0aa420e81d92cca26bc03540018df20c3c8ad8885117a03ac159815306a6087c0008355020e0abc03397b90bf2076415486b304610006187915b110a22f4441889b110e240446581530c8a53747a982b103d201fc1de814d064616d42df8001020213ac13793c70dc214c428685610501001600e939080070014187801900060cb41519113054d000e001828500320d542c7801f04f6030c012821d038257ec8e99157002a00fc13794a5103e0acc21b81d9009a4af4447910300520a940a9838f295a5aec10d845080530064001828516562474049402580060a1400c8355003e0094009803f008e0acc1378029054a49f415188e50a6211444b280aa80530acc082819128660b2c298845112ca0aa2012c003050a041400c83550b1e15dc00f95ff017a2af40f4818f038e0ef41528025056650c45d983f4804b000c14281c7054a076c00f81e9077a063c0b6801906aa09ec06180f105460d1426388d5004a031424c86ad185e154427e401f800600141588019050a0c3c1aa8577008a00a415283312bf6087400f80c709a20a8c14582b2803f0ac40018285000a0c3c19880452bf6087408285772382063c1398029054a0064061888d111e21e445491032b7a0aa410d82af00b2007c15980ad021d00a61588005061e000caf6828480231a7c430400f8c7a1fe42b8400787b60f9c03484a480070014187800f005a00f40148007000616fc15480350076087400886ad0b5d00ee8e9803580060aa401685bf001e00f4003802901e6043400c864503d20ef40da832d006a08740dc94c70172158400a818b26b20a9c40d8823101630a201ac1eb006301e40b7402d8052001c978826e801f00a4003800f05620b8c137400f89fe13bc0038029005a07a4079810d0b1e0ac419b829d218e000c01a8379071208742b1803b055214c40f5810525ea0acc026800e805b03cc18582b08053000c15282a9005a0454003864500522374b3f81d101e200fc19c80bd0ac61acc1df80870062540c10e40319bba093ca0d859e8053230c359802d035204541c4800706e204342c7864506ee38a407c836b07aa0cb4456909301de) (ReplayFast.packedGroup 6 0x38c01240358b32009200cd5d50049005e00083d90bfd003692b80248003009400b975f004a005c958800080130e2413f8631039100060128001002e0d0408582b08003009401c801701da377407582b3001a00ac15784f100a6006401a863106820d4c000828503420a9c25781e909ba0cac89f82ef060204148ac803a800300941a9854b002e03b46ee8001001100661aa8001043a009400680170006255415784f101d60acc01c801903d20c8c0cf80a105d60d64137845105f63a7c424887f11061eb43718917070e226c3d094f50dfe17642eb877f020a4afc0ba814d02ae4d0a00cc025002e13740768ddd06820d4c89f82ef0602456406f80d90ad2018c00c403b828e391201cc01700060aa200bc2a5002e00d6000821c803f009408181de802f007c00b82a90c6207744c7800c803f0d54000821d004a00d401c96650552007c1534035801a000401a826f05520874172887f124a0a9c2c588230d725da201cc74300d100d6012944b002e01a2011d7410049005e01280351bba0d7c00b873d060a4a2438583ac802f00d46ee83db07ae1f8c1808039002e152c39696990e0a008a00bc025007216d4180835f002e0e6c18d800d04de587c01d4039804a512c01a8ddd001a03ac1598039007614c4152948b055d00ee012830106be005c1cd831b001a09bcabe888312221f8c1eb83db2896377401a80eb056600acb4c86e108a2141201cc0250fc60f5c1ed85990a965a64379803925ca4844b219206807300942a587e307ae0f6c1af8001105601749ea801b02261a6c8424023804a4d142858678802f009426c859900760e5400081f0801b016418740098da215cc2e591f30a1e1bb43798013002e2c9406e96fd238e19cc2b48b34800f009430194828003009400081ff054e009401c8023000e00040f480091bba07dc076924500060034a5196fd003600741e24039804a00048ea830e80470a9c0128001000e07dc076802304ca1ab414280250002000c0f481f701da03ac159880b06a6037c06c8569003a0c4c154831b0c4a015a011c0250002000c003800903d200346ee81f701da491426f84d707e2018cae0400d866a0afc2578096801300944c18000800f00945058001801201a4153802500a2534407380391bba3e5438680670b2a01d425287e32896002441c80070a8a05043838001078601ac02f803f061e13642088395001a149401182931932214464d400d9bba07a419182b1055a003201fc2db027e008e33380228073009400080090b2a15147ca870d00ea37740038067094a16d42e581410bea173402c802504de0c3c3f1806b1bba41e407582b300be4db43708131122a472488b803880130094b39802506be000431c8009007e258c8788297042500fe01280091bba0d7c146859b00f2000431c82a7007e01542b1876b251243c438587130e2e084c105805e80ab00941118000807f0094000863903be0094004803f06be0a342cd80010c72158c3b590f121a2084c03682cd082201540be866d0c350156012856306be18e43348bd4807f00941b88ddd06be0a342cd80790e86000431c816d00520b6c878821304160df418890790fca01b4334866107e600fc02a8c9f199e339c62a8cbf0f4601da02ac85f00a901de3ed84a105765fbc4c84055998633cc612811f088e2df40f4840b092900fe42c8851193a2ff465e8c530942115415d83b922710026012835f051a00042cd86391bba083401f86cb236200242fc897b105601f400d8b9f0fc20a9c40f8663202a19c41ca802987560ea2000c0250002083431f802925760154012820d06be42140098ddd0c7e16648c68079008203243b5830500ed00a60008025289601a2000c02500fe016400082c901d60acc1548285061e189404081e909a61364014406b80d60092014c0251bba01a4014859500ce0d5c2524081805610a4153407f804a00044b190f100760e54846403b87960092000c2a9004a00d403f86d31bba03ac15980012ce63e542a281410bd21c3403a883907e21f8c31085b500b204fc1678283045a00ac01d4075804a37741eb835b093d0006153803500fe0b243698ddd000204fc1d49107086653243f8807d07ce1eec7444001804a00d46ee87df000243c403a8833106e01f41058795133101d687887e3006a190c03a90eb00d201b601287f91bba166c944882d0e1601b2000c0250fbe1b4c164808106da152c1f580e70af20e2c1d3859b0001020601286d3059201fc04080eb056601cc62883eb0e320e343b3806881032dcc4268b7a80ff00941a9802501d60a9c040860100fe18540a0806881030b2436983a9027e53241f383d702d501fe01280eb083200d46ee859b00f205aa03ec0250f36481c382928880f300941ed83e7040e2e7a014c02501d60acc142806906aa0a9415480290a8a162ca5489570a5501d601282072e5d01b60128c83173d00d60128035020e238c160406b806a041c160406980d60092030cb4f0c12420a02fc4e12801016637c802480af06dc01582b680ab15e40ef405186a60092026c1df004900fe012820d0b324b5a01ec19b004900e6ad581e88067495c23c9390805f1ee428a40238ca642ea001c025005e000c36780230f9e377410185992cca00cc3c7863d001e20bcb1f815f11120f6438891788067000c01184b90f9e))) (q (q (ReplayFast.packedGroup 6 0x2c00680050006017412990f1092e125420480d3053e43b416387248023152c137400f807e001c006800f0e3e586c3758029061e008c3e7806b000e1334005800500b20ccc01286d31afa00b4a0c84b8801f0c3c8418024800f001c011803f004a0034014871f2106003c03d80c501121c6414282eb06b20abc18781b329ee221485f801110ae20144048cd919ae1b5428c86e719a225842f988730b723332008c023050a33748ec86bf0552000c152400780460094007803f001a1ab400885b50c0a001c2f782db0f9e03146ee8285055e006466a85190026339200cc023055e0a146ee80c50f9e16d44288cd30a32338c009c7150e0a420c9a2830f105654b431282a88023009401f800d00462d9c03582d1000a031410a8ddd050a0d04187806d056253dc18f888711be0e1419f80110a26484438a80c28023004c021808300dd003e01f807b001a332c067826f10a23324309871f0c0a2dbc3548cc50242209c655400b8046003c03581e90992004400581d5010d0046011806b03d213240028059034600dc142400f80460044007800500d607a436984c900b2094c00580868023000c02980110c7e02e404f8035017a4864012934500820232008c0110009003e0028019001e004600f80b0801f006c053800f00a65e9c04c863f006a006400281e9016201bc049921904ae004401280c9005202cc042401b80460064006804521e201540f482c9004a0b74023857504964d7a00cc00300a2006487880448033008c0028059001607a4035801900360c8400d800500ba01ac264800d05a202bc44388df12020e143b983ab10ae1c6438f9247197e30f45ff8ce519c2119c09d87c9058644643d7896d076e2dd45af89748037008c0028059000609f43588ee68033008c002806b03d2132402c800b001a2fe466e82dd06c655cc9c2834c802b014400181bb017e43c44198837030a006c038400d818a00340018015000a01fc00c90f10052091c03e40198e7a01a40018005049201f487880c6801b02c400a800d0052005400682db00461f3c002806f0da6009401a80470aea003c01583df2621003600680b100ce001402b806f004a455c2368060801b0014006803900a9003600680231bba00c4002806f0da60094a0c80c4801b02b42088015001a0064039803b007a00fe2a58024807b215c1c1403b800a00fc033803b194601bc199806b06e6324201dc0ad080e001401f8851196e328412d8057191d007e03785750049006600c8b7910a22dda00cc85710ba2df2006c4b1002a003408e80ad0822001401d806701423774018801923a6009410c96f30aea50fa00cc06f00090056002805b002a091c02740158046001402d803f00d6005402c823d00a2009c1bd4015800a016c01d8025002a01542ba804b00c50056012800500b6031400a806f0aea011c00f8018802b008c0ec8015007208a405a803d131601e202dc08f00b643c4030c07d01890156002806f00a9016e047802500b6011c2ba80c5003f025c00f405b8006009401a87cd000a01bc02d8043019a022c32f809b01961064051401980c21c4c00c4037804607441158036811f01fc062408797fe202c142406380461b4c0224057800a01bc1998066809f104c056404d84e60cbc043404b81521312015c02b0e7a19aa022c391071500ae11f800f106900362028342800b0014062800d003a0242002c063000a434c012400586360114026830f015e21fc849888300c626e4015808f00d60314036809100d21cf4002807f0096015c878895d014a02d2026c023011e018c0058027013a06a417080510862013c026409d8366023e011828480c7008c03180c500da023c0ea81d700a201a402b408f818a11dc002c0050121018e05b8333013a031202ac0bb0161013604780510ace0152022c05b01220312018c3dd07d2018a011c023018a00c2011c07b04de15cc04b80230c6a0132018c031045a000c0554031808a01ec035803104de15cc2e5949923e61b84167845f01a102a618890f100f900060548000819f033c5fd40d388120a7c02f40cf90c6215c6654085810a0e8203cc01505c101be037807880bf01bc02f409b81360aca066c54d0565032e0b082b28087010c159405d80ba0aca01cc0390565016e02d82b2814b0294065401f8f9e007a064c09f0271031e036876a810301a4040403d807a01aa062d11300d5030e0368768818301b43b2401980da0062007c035001d02fe02881ee817b00d430740b9806a463205ac00300a63cfa04dc05b013502c600a82a4807b0ad4170402580f609ba000c001007900160028024806700cc0124037800200da056c001221502ae000853680e301c401240a9ae260092053cbbb0049028e444802481430004605409f875e009204ec183004902667c18024812f35940124095a35e009203dc025000201ea049c0b5004902468b18024811f5c04012408ba3120092044d3670049021eaf78024810b000489e4083a7720092040c00122e501fe4b1802480fb26bc0124079800203fa03bd085004901d6070802480cb0194012406d8b360092035c001054501a61b4802480cf00042734063800213a202fc001060d016e02d802480bb03a4012405981ca009202bc0df0049015606d802480a70834012405183ee009201fc0d3004900ee06a80248073) (ReplayFast.packedGroup 3 0x6002800d000e103c004805d048e000402f8065058a01dc0624001804600240028059000e002c128825d0002003ca0e8095004d003e0118009000e002c002825104ba016400a8027084900060048003000a016401286f7001a012400580070e461c642888563001e5e1c00a8000801f0304062400b8012001402c8007001a2d442568081018900260038031002e019c006840f01423774058804d00bd001e012806b000e133400680050022105c38f87230e320a9402e80090d52143402f8563058a030c06240098046003c001800b0b6a1814022801500120a145a982a8802301ac00384cd00f61bac00882a50052)) (q (ReplayFast.packedGroup 1 0x8c000881b018a0014001806d000200cc034801d00ea0a5c03f4005800a00e402e80548007008c00180350002001403780250aea011c1d38021005d) (ReplayFast.packedGroup 0 0x54e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41957 : (runProg 6 (evenMask 217) (s41957,get4 s41957 0) p41957).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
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
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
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
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h38 h54 h56 h74 h85 h104 h108 h116 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s41957 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3155,(R (R Z7685 u54 54) u118 118),(R u1 Z3 1)⟩,⟨Z758,Z4156,Z758,Z758⟩,⟨(R u27 Z1402 27),Z5154,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2259 108),(R (R Z6702 u54 54) u118 118),(R u108 Z2259 108),(R u108 Z2259 108)⟩⟩,⟨⟨Z172,Z3373,Z172,Z172⟩,⟨Z887,Z4568,Z887,Z887⟩,⟨Z1539,Z5462,Z1539,Z1539⟩,⟨Z2388,(R Z6900 u128 128),Z2388,Z2388⟩⟩,⟨⟨Z406,Z3603,Z406,Z406⟩,⟨(R u116 Z1033 116),(R Z4810 u8 8),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1726,Z5862,Z1726,Z1726⟩,⟨(R Z2616 u52 52),(R (R Z7079 u54 54) u118 118),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z656,Z3829,Z656,Z656⟩,⟨(R u56 Z1216 56),Z5058,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u37 Z1961 37),(R (R Z6337 u54 54) u118 118),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2930 121),(R (R Z7408 u54 54) u118 118),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3211,(R Z7740 u128 128),(R u65 Z31 65)⟩,⟨Z778,Z4264,Z778,Z778⟩,⟨Z1457,Z5182,Z1457,Z1457⟩,⟨(R u108 Z2275 108),(R Z6747 u128 128),(R u108 Z2275 108),(R u108 Z2275 108)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3420,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z921,Z4672,Z921,Z921⟩,⟨(R u27 Z1564 27),Z5569,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2429,(R Z6938 u104 104),Z2429,Z2429⟩⟩,⟨⟨(R u10 Z475 10),Z3660,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1109,(R Z4847 u8 8),Z1109,Z1109⟩,⟨Z1789,Z6012,Z1789,Z1789⟩,⟨(R u116 Z2689 116),(R (R Z7142 u54 54) u118 118),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z680,Z3868,Z680,Z680⟩,⟨(R Z1252 u120 120),Z5081,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u56 Z2028 56),(R Z6464 u104 104),(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨(R u57 Z2948 57),(R (R Z7458 u54 54) u118 118),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3267,(R Z7774 u104 104),(R u65 Z64 65)⟩,⟨Z808,Z4364,Z808,Z808⟩,⟨Z1500,Z5312,Z1500,Z1500⟩,⟨(R u101 Z2320 101),Z6823,(R u101 Z2320 101),(R u101 Z2320 101)⟩⟩,⟨⟨(R Z298 u69 69),Z3477,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u27 Z951 27),(R Z4754 u8 8),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1606,Z5691,Z1606,Z1606⟩,⟨Z2455,Z6986,Z2455,Z2455⟩⟩,⟨⟨(R u91 Z548 91),Z3722,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1154,(R Z4884 u8 8),Z1154,Z1154⟩,⟨(R u116 Z1847 116),(R Z6070 u104 104),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7312 u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z706,(R Z3992 u8 8),Z706,Z706⟩,⟨Z1344,Z5102,Z1344,Z1344⟩,⟨(R u10 Z2137 10),(R (R Z6558 u54 54) u118 118),(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨(R u121 Z2981 121),(R (R Z7509 u54 54) u118 118),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3283,(R (R (R Z7815 u54 54) u104 104) u118 118),(R u65 Z118 65)⟩,⟨Z826,Z4472,Z826,Z826⟩,⟨Z1521,Z5417,Z1521,Z1521⟩,⟨Z2366,(R (R (R Z6860 u54 54) u104 104) u118 118),Z2366,Z2366⟩⟩,⟨⟨(R Z352 u69 69),Z3564,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1013 u52 52),(R Z4772 u8 8),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1653,Z5741,Z1653,Z1653⟩,⟨Z2541,(R Z7014 u104 104),Z2541,Z2541⟩⟩,⟨⟨(R u108 Z600 108),Z3775,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u85 Z1186 85),Z4939,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1891 101),Z6250,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2849,Z7364,Z2849,Z2849⟩⟩,⟨⟨Z732,Z4060,Z732,Z732⟩,⟨(R u91 Z1384 91),Z5121,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2197 108),(R (R (R Z6620 u54 54) u104 104) u118 118),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u108 Z3094 108),Z7559,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3170,Z7700,(R u1 Z10 1)⟩,⟨Z763,Z4177,Z763,Z763⟩,⟨(R u91 Z1422 91),Z5162,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2263 108),(R (R (R Z6707 u54 54) u118 118) u128 128),(R u108 Z2263 108),(R u108 Z2263 108)⟩⟩,⟨⟨Z181,Z3380,Z181,Z181⟩,⟨Z894,Z4588,Z894,Z894⟩,⟨Z1543,Z5480,Z1543,Z1543⟩,⟨Z2401,Z6921,Z2401,Z2401⟩⟩,⟨⟨(R u1 Z417 1),Z3616,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u85 Z1070 85),(R Z4826 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1737 u38 38),Z5972,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2626 116),Z7108,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R Z668 u69 69),Z3835,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1230,Z5065,Z1230,Z1230⟩,⟨(R u37 Z1971 37),(R Z6348 u128 128),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2935 121),Z7428,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨Z35,Z3234,Z7754,Z35⟩,⟨Z787,Z4288,Z787,Z787⟩,⟨(R Z1472 u21 21),Z5192,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨(R u37 Z2284 37),(R (R Z6776 u54 54) u118 118),(R u37 Z2284 37),(R u37 Z2284 37)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3443,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z929,Z4700,Z929,Z929⟩,⟨(R u27 Z1571 27),Z5596,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2433,Z6947,Z2433,Z2433⟩⟩,⟨⟨(R u10 Z481 10),Z3670,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u85 Z1122 85),(R Z4861 u8 8),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1813,(R Z6026 u128 128),Z1813,Z1813⟩,⟨(R (R u116 Z2696 116) u120 120),(R Z7150 u104 104),(R (R u116 Z2696 116) u120 120),(R (R u116 Z2696 116) u120 120)⟩⟩,⟨⟨(R u10 Z684 10),Z3876,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5088,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2086,(R (R Z6484 u54 54) u118 118),Z2086,Z2086⟩,⟨(R u57 Z2952 57),(R (R (R Z7465 u54 54) u104 104) u118 118),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3271,(R Z7786 u128 128),(R u65 Z71 65)⟩,⟨Z812,Z4400,Z812,Z812⟩,⟨Z1504,Z5325,Z1504,Z1504⟩,⟨Z2335,(R Z6840 u104 104),Z2335,Z2335⟩⟩,⟨⟨(R Z323 u8 8),Z3491,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z973 91),(R Z4758 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1621,Z5714,Z1621,Z1621⟩,⟨(R Z2461 u44 44),Z6995,(R Z2461 u44 44),(R Z2461 u44 44)⟩⟩,⟨⟨(R u91 Z557 91),Z3745,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1168,(R Z4901 u8 8),Z1168,Z1168⟩,⟨(R u116 Z1854 116),(R (R Z6090 u54 54) u118 118),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u56 Z2810 56),Z7337,(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨Z713,(R Z4012 u8 8),Z713,Z713⟩,⟨Z1355,Z5106,Z1355,Z1355⟩,⟨Z2148,(R Z6572 u104 104),Z2148,Z2148⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7528 u54 54) u118 118),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3321,Z7835,(R u65 Z129 65)⟩,⟨Z830,Z4516,Z830,Z830⟩,⟨Z1527,Z5432,Z1527,Z1527⟩,⟨Z2370,Z6872,Z2370,Z2370⟩⟩,⟨⟨Z384,Z3574,Z384,Z384⟩,⟨Z1018,(R Z4781 u8 8),Z1018,Z1018⟩,⟨(R Z1657 u128 128),Z5751,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R Z2563 u52 52) u54 54),Z7025,(R (R Z2563 u52 52) u54 54),(R (R Z2563 u52 52) u54 54)⟩⟩,⟨⟨(R u108 Z611 108),Z3782,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u85 Z1190 85),Z4982,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1896 101),Z6258,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2855 u120 120),(R Z7371 u104 104),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z738,Z4080,Z738,Z738⟩,⟨(R u91 Z1389 91),Z5129,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2205 108),(R (R Z6626 u104 104) u128 128),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z3112 57),Z7633,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3183 u54 54),(R (R Z7720 u54 54) u118 118),(R u1 Z18 1)⟩,⟨Z768,Z4188,Z768,Z768⟩,⟨(R u91 Z1426 91),Z5170,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2267 108),Z6721,(R u108 Z2267 108),(R u108 Z2267 108)⟩⟩,⟨⟨Z186,Z3386,Z186,Z186⟩,⟨Z901,Z4616,Z901,Z901⟩,⟨Z1547,Z5492,Z1547,Z1547⟩,⟨Z2408,(R (R Z6929 u54 54) u118 118),Z2408,Z2408⟩⟩,⟨⟨(R u65 Z450 65),Z3635,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4831 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1761,Z5994,Z1761,Z1761⟩,⟨Z2646,Z7119,Z2646,Z2646⟩⟩,⟨⟨(R u10 Z672 10),Z3858,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1238,Z5071,Z1238,Z1238⟩,⟨(R u101 Z1995 101),(R Z6372 u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2940 121),Z7435,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3257,(R (R Z7760 u54 54) u118 118),(R u1 Z39 1)⟩,⟨(R Z799 u8 8),Z4320,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u85 Z1481 85),Z5213,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u37 Z2291 37),(R (R Z6790 u54 54) u118 118),(R u37 Z2291 37),(R u37 Z2291 37)⟩⟩,⟨⟨Z284,Z3449,Z284,Z284⟩,⟨Z933,Z4732,Z933,Z933⟩,⟨(R u91 Z1585 91),Z5601,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2438,(R Z6958 u128 128),Z2438,Z2438⟩⟩,⟨⟨(R u10 Z485 10),Z3692,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u85 Z1127 85),(R Z4869 u8 8),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1818,Z6053,Z1818,Z1818⟩,⟨Z2700,(R (R Z7164 u54 54) u118 118),Z2700,Z2700⟩⟩,⟨⟨(R u10 Z688 10),Z3882,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5092,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u121 Z2106 121),(R (R Z6523 u54 54) u118 118),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2973 121),(R (R Z7476 u54 54) u118 118),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u56 Z3275 56),(R (R (R Z7795 u54 54) u118 118) u128 128),(R u1 Z91 1)⟩,⟨Z817,Z4428,Z817,Z817⟩,⟨Z1508,Z5366,Z1508,Z1508⟩,⟨Z2348,(R Z6847 u128 128),Z2348,Z2348⟩⟩,⟨⟨Z332,Z3510,Z332,Z332⟩,⟨Z989,(R Z4762 u8 8),Z989,Z989⟩,⟨Z1631,Z5725,Z1631,Z1631⟩,⟨(R u108 Z2474 108),(R Z7001 u104 104),(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨(R u10 Z567 10),Z3750,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u85 Z1176 85),Z4908,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6096,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u56 Z2816 56),Z7343,(R u56 Z2816 56),(R u56 Z2816 56)⟩⟩,⟨⟨(R Z720 u74 74),(R Z4028 u8 8),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u27 Z1374 27),Z5110,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2160,(R (R Z6590 u54 54) u118 118),Z2160,Z2160⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7541 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨Z149,Z3339,(R (R Z7846 u54 54) u118 118),Z149⟩,⟨(R u65 Z859 65),Z4532,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1531,Z5443,Z1531,Z1531⟩,⟨Z2375,(R Z6877 u128 128),Z2375,Z2375⟩⟩,⟨⟨Z391,Z3589,Z391,Z391⟩,⟨(R u116 Z1025 116),(R Z4789 u8 8),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5786,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2577,(R (R Z7034 u54 54) u118 118),Z2577,Z2577⟩⟩,⟨⟨Z621,Z3789,Z621,Z621⟩,⟨Z1201,Z5003,Z1201,Z1201⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6270,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u56 Z2867 56),(R (R Z7376 u104 104) u128 128),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z747,Z4100,Z747,Z747⟩,⟨(R u91 Z1393 91),Z5136,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2251 108),(R (R Z6661 u54 54) u118 118),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z3132 121),Z7647,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3206 u118 118) u128 128),Z7735,(R u65 Z23 65)⟩,⟨Z773,Z4228,Z773,Z773⟩,⟨(R u91 Z1430 91),Z5176,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2271 108),(R Z6730 u128 128),(R u108 Z2271 108),(R u108 Z2271 108)⟩⟩,⟨⟨Z190,Z3413,Z190,Z190⟩,⟨Z908,Z4648,Z908,Z908⟩,⟨Z1551,Z5507,Z1551,Z1551⟩,⟨Z2416,Z6934,Z2416,Z2416⟩⟩,⟨⟨(R u10 Z466 10),Z3644,(R u10 Z466 10),(R u10 Z466 10)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4836 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1773,(R Z5999 u104 104),Z1773,Z1773⟩,⟨(R u116 Z2682 116),Z7135,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u10 Z676 10),Z3862,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1248,Z5076,Z1248,Z1248⟩,⟨(R u101 Z1999 101),(R (R Z6391 u54 54) u118 118),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2944 121),Z7447,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R Z3262 u128 128),(R Z7768 u128 128),(R u10 (R u1 Z43 1) 10)⟩,⟨(R Z803 u8 8),Z4336,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u85 Z1488 85),Z5221,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R u101 Z2311 101),(R (R Z6803 u54 54) u118 118),(R u101 Z2311 101),(R u101 Z2311 101)⟩⟩,⟨⟨(R Z294 u69 69),Z3470,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u27 Z938 27),(R Z4741 u8 8),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u91 Z1592 91),Z5636,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2445,Z6977,Z2445,Z2445⟩⟩,⟨⟨(R u27 Z531 27),Z3716,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1135,(R Z4880 u8 8),Z1135,Z1135⟩,⟨Z1831,Z6062,Z1831,Z1831⟩,⟨(R u101 Z2738 101),(R (R (R Z7171 u54 54) u118 118) u128 128),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z699,(R Z3979 u8 8),Z699,Z699⟩,⟨(R u10 Z1319 10),Z5096,(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R u10 Z2124 10),(R Z6540 u104 104),(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u121 Z2977 121),(R Z7482 u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u56 Z3279 56),(R (R Z7807 u104 104) u128 128),(R u1 Z101 1)⟩,⟨Z821,Z4448,Z821,Z821⟩,⟨Z1512,Z5401,Z1512,Z1512⟩,⟨(R Z2354 u38 38),Z6854,(R Z2354 u38 38),(R Z2354 u38 38)⟩⟩,⟨⟨(R Z347 u69 69),Z3538,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1003,(R Z4767 u8 8),Z1003,Z1003⟩,⟨Z1643,Z5733,Z1643,Z1643⟩,⟨(R u57 Z2499 57),(R Z7008 u128 128),(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨Z582,Z3758,Z582,Z582⟩,⟨Z1181,Z4915,Z1181,Z1181⟩,⟨(R u37 Z1885 37),(R (R Z6158 u54 54) u118 118),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2824,Z7356,Z2824,Z2824⟩⟩,⟨⟨Z724,(R Z4048 u8 8),Z724,Z724⟩,⟨(R u91 Z1380 91),Z5116,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2188,(R Z6612 u104 104),Z2188,Z2188⟩,⟨(R Z3074 u52 52),(R (R Z7554 u54 54) u118 118),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3353,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4552,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1535,Z5453,Z1535,Z1535⟩,⟨Z2379,Z6887,Z2379,Z2379⟩⟩,⟨⟨(R Z402 u104 104),Z3596,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1029,(R Z4800 u8 8),Z1029,Z1029⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5851,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2587,Z7059,Z2587,Z2587⟩⟩,⟨⟨Z642,Z3809,Z642,Z642⟩,⟨(R u56 Z1208 56),Z5040,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R (R Z1957 u104 104) u118 118),(R (R Z6284 u54 54) u118 118),(R (R Z1957 u104 104) u118 118),(R (R Z1957 u104 104) u118 118)⟩,⟨(R u56 (R (R Z2881 u52 52) u54 54) 56),(R Z7391 u128 128),(R u56 (R (R Z2881 u52 52) u54 54) 56),(R u56 (R (R Z2881 u52 52) u54 54) 56)⟩⟩,⟨⟨Z753,Z4124,Z753,Z753⟩,⟨(R u27 Z1398 27),Z5141,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2255 108),(R (R Z6678 u54 54) u118 118),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z3142 121),(R (R (R Z7664 u54 54) u104 104) u118 118),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3158,(R (R (R Z7686 u54 54) u118 118) u128 128),(R u1 Z5 1)⟩,⟨Z759,Z4160,Z759,Z759⟩,⟨(R u27 Z1403 27),Z5156,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2260 108),(R (R Z6704 u54 54) u118 118),(R u108 Z2260 108),(R u108 Z2260 108)⟩⟩,⟨⟨Z176,Z3375,Z176,Z176⟩,⟨Z888,Z4572,Z888,Z888⟩,⟨Z1540,Z5463,Z1540,Z1540⟩,⟨Z2389,Z6917,Z2389,Z2389⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3604,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u116 Z1034 116),(R Z4811 u8 8),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R Z1734 u38 38),Z5872,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2619 u52 52),(R Z7081 u128 128),(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨Z660,Z3830,Z660,Z660⟩,⟨(R u56 Z1219 56),Z5059,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u37 Z1962 37),(R (R Z6338 u54 54) u118 118),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2931 121),(R Z7410 u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3219,(R Z7743 u104 104),(R u65 Z32 65)⟩,⟨Z781,Z4272,Z781,Z781⟩,⟨(R Z1468 u21 21),Z5185,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2276,Z6767,Z2276,Z2276⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3432,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z922,Z4684,Z922,Z922⟩,⟨(R u27 Z1565 27),Z5570,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2430,Z6940,Z2430,Z2430⟩⟩,⟨⟨(R u10 Z478 10),Z3661,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1112,(R Z4852 u8 8),Z1112,Z1112⟩,⟨Z1791,(R (R Z6018 u54 54) u118 118),Z1791,Z1791⟩,⟨(R u116 Z2693 116),Z7143,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z681,Z3873,Z681,Z681⟩,⟨(R Z1253 u120 120),Z5085,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6481 u54 54) u118 118),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z2949 57),(R Z7460 u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3268,(R (R Z7775 u104 104) u128 128),(R u65 Z65 65)⟩,⟨Z809,Z4384,Z809,Z809⟩,⟨Z1501,Z5315,Z1501,Z1501⟩,⟨(R u101 Z2322 101),(R (R Z6826 u54 54) u118 118),(R u101 Z2322 101),(R u101 Z2322 101)⟩⟩,⟨⟨Z300,Z3479,Z300,Z300⟩,⟨(R u27 Z954 27),(R Z4755 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1616,Z5705,Z1616,Z1616⟩,⟨(R Z2457 u44 44),(R (R Z6989 u54 54) u118 118),(R Z2457 u44 44),(R Z2457 u44 44)⟩⟩,⟨⟨(R u91 Z550 91),Z3724,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1156,(R Z4886 u8 8),Z1156,Z1156⟩,⟨Z1848,(R Z6072 u104 104),Z1848,Z1848⟩,⟨Z2806,(R (R Z7317 u54 54) u118 118),Z2806,Z2806⟩⟩,⟨⟨Z707,(R Z4000 u8 8),Z707,Z707⟩,⟨Z1348,Z5103,Z1348,Z1348⟩,⟨(R Z2138 u44 44),(R (R Z6559 u54 54) u118 118),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2982 121),Z7512,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u56 Z3284 56),(R (R (R (R Z7816 u54 54) u104 104) u118 118) u128 128),(R u65 Z125 65)⟩,⟨Z827,Z4488,Z827,Z827⟩,⟨Z1524,Z5420,Z1524,Z1524⟩,⟨Z2367,(R (R Z6862 u104 104) u128 128),Z2367,Z2367⟩⟩,⟨⟨Z380,Z3568,Z380,Z380⟩,⟨(R Z1014 u52 52),(R Z4773 u8 8),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1654 u128 128),Z5744,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2551,(R (R Z7015 u104 104) u128 128),Z2551,Z2551⟩⟩,⟨⟨Z608,Z3776,Z608,Z608⟩,⟨(R u85 Z1187 85),Z4953,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1892 101),Z6252,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2850,(R (R Z7367 u54 54) u118 118),Z2850,Z2850⟩⟩,⟨⟨Z733,Z4064,Z733,Z733⟩,⟨(R u91 Z1385 91),Z5124,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2198 108),(R Z6623 u104 104),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R Z7560 u128 128),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3174,(R (R Z7702 u54 54) u118 118),(R u1 Z11 1)⟩,⟨Z764,Z4179,Z764,Z764⟩,⟨(R u91 Z1423 91),Z5163,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2264 108),(R (R (R Z6708 u54 54) u118 118) u128 128),(R u108 Z2264 108),(R u108 Z2264 108)⟩⟩,⟨⟨Z182,Z3382,Z182,Z182⟩,⟨Z895,Z4596,Z895,Z895⟩,⟨Z1544,Z5481,Z1544,Z1544⟩,⟨Z2403,Z6922,Z2403,Z2403⟩⟩,⟨⟨(R u1 Z424 1),Z3620,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u85 Z1072 85),(R Z4828 u8 8),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1755,Z5976,Z1755,Z1755⟩,⟨(R u116 Z2627 116),Z7113,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R Z669 u69 69),Z3839,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1232,Z5066,Z1232,Z1232⟩,⟨(R u37 Z1972 37),Z6355,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2936 121),Z7429,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3251,(R (R Z7756 u54 54) u118 118),(R u1 Z36 1)⟩,⟨Z790,Z4292,Z790,Z790⟩,⟨(R Z1473 u21 21),Z5193,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u37 Z2285 37),(R Z6778 u128 128),(R u37 Z2285 37),(R u37 Z2285 37)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3445,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z930,Z4704,Z930,Z930⟩,⟨(R u27 Z1572 27),Z5598,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2434,Z6950,Z2434,Z2434⟩⟩,⟨⟨(R u10 Z482 10),Z3689,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u85 Z1123 85),(R Z4863 u8 8),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1814,Z6038,Z1814,Z1814⟩,⟨(R u116 Z2697 116),Z7158,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z685,Z3879,Z685,Z685⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5089,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u121 Z2093 121),Z6510,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2953 57),(R Z7466 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨Z88,(R u56 Z3272 56),(R (R Z7788 u54 54) u118 118),Z88⟩,⟨Z813,Z4412,Z813,Z813⟩,⟨Z1505,Z5326,Z1505,Z1505⟩,⟨Z2341,Z6842,Z2341,Z2341⟩⟩,⟨⟨(R Z324 u8 8),Z3495,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z979 91),(R Z4759 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1622,Z5715,Z1622,Z1622⟩,⟨(R u108 Z2462 108),Z6996,(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨(R u91 Z558 91),Z3746,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1169 u21 21),Z4905,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R Z6091 u54 54) u118 118),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u56 Z2811 56),Z7338,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z717,(R Z4016 u8 8),Z717,Z717⟩,⟨(R Z1356 u74 74),Z5107,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 Z2154 108),Z6578,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7530 u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3322,(R Z7836 u128 128),(R u65 Z130 65)⟩,⟨(R u1 Z833 1),Z4520,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1528,Z5433,Z1528,Z1528⟩,⟨Z2371,(R Z6873 u128 128),Z2371,Z2371⟩⟩,⟨⟨Z385,Z3575,Z385,Z385⟩,⟨(R u116 Z1019 116),(R Z4782 u8 8),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1658 u128 128),Z5752,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R (R Z2567 u52 52) u54 54),(R Z7026 u128 128),(R (R Z2567 u52 52) u54 54),(R (R Z2567 u52 52) u54 54)⟩⟩,⟨⟨(R Z612 u74 74),Z3784,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1193,Z4984,Z1193,Z1193⟩,⟨(R u101 Z1898 101),Z6260,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2856 u120 120),(R Z7372 u104 104),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z739,Z4084,Z739,Z739⟩,⟨(R u91 Z1390 91),Z5131,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2207,(R (R Z6627 u104 104) u128 128),Z2207,Z2207⟩,⟨(R u57 Z3116 57),Z7634,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3194,(R (R Z7724 u54 54) u118 118),(R u65 Z19 65)⟩,⟨Z770,Z4204,Z770,Z770⟩,⟨(R u91 Z1427 91),Z5171,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2268 108),Z6722,(R u108 Z2268 108),(R u108 Z2268 108)⟩⟩,⟨⟨Z187,Z3388,Z187,Z187⟩,⟨Z904,Z4620,Z904,Z904⟩,⟨Z1548,Z5493,Z1548,Z1548⟩,⟨Z2411,Z6930,Z2411,Z2411⟩⟩,⟨⟨(R Z455 u74 74),Z3637,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4832 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1762,Z5996,Z1762,Z1762⟩,⟨(R u116 Z2675 116),(R (R Z7125 u54 54) u118 118),(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨Z673,Z3859,Z673,Z673⟩,⟨Z1239,Z5072,Z1239,Z1239⟩,⟨(R u101 Z1996 101),Z6378,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2941 121),Z7438,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R Z3258 u128 128),(R Z7762 u128 128),(R u10 (R u1 Z40 1) 10)⟩,⟨Z800,Z4324,Z800,Z800⟩,⟨(R u85 Z1482 85),Z5214,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u101 Z2304 101),(R Z6792 u128 128),(R u101 Z2304 101),(R u101 Z2304 101)⟩⟩,⟨⟨Z287,Z3462,Z287,Z287⟩,⟨Z934,(R Z4733 u8 8),Z934,Z934⟩,⟨(R u91 Z1586 91),Z5606,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2439,Z6972,Z2439,Z2439⟩⟩,⟨⟨Z512,Z3696,Z512,Z512⟩,⟨(R u85 Z1129 85),(R Z4873 u8 8),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1819,Z6055,Z1819,Z1819⟩,⟨(R u37 Z2712 37),Z7165,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u10 Z689 10),Z3883,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5093,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2112,(R (R Z6524 u54 54) u118 118),Z2112,Z2112⟩,⟨(R u121 Z2974 121),(R Z7478 u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3276,(R Z7803 u104 104),(R u1 Z92 1)⟩,⟨Z818,Z4432,Z818,Z818⟩,⟨Z1509,Z5370,Z1509,Z1509⟩,⟨(R Z2350 u38 38),(R Z6848 u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩⟩,⟨⟨Z334,Z3512,Z334,Z334⟩,⟨Z992,(R Z4763 u8 8),Z992,Z992⟩,⟨Z1634,Z5729,Z1634,Z1634⟩,⟨(R (R Z2485 u104 104) u128 128),Z7003,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩⟩,⟨⟨(R u10 Z576 10),Z3752,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u85 Z1177 85),Z4910,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1878 37),(R Z6098 u128 128),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2817,(R (R Z7350 u54 54) u118 118),Z2817,Z2817⟩⟩,⟨⟨Z721,(R Z4032 u8 8),Z721,Z721⟩,⟨(R u27 Z1377 27),Z5112,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2168 u74 74),(R (R Z6591 u54 54) u118 118),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z7543 u54 54) u104 104) u118 118),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨Z161,Z3341,(R (R (R Z7847 u54 54) u118 118) u128 128),Z161⟩,⟨(R u85 (R u65 Z862 65) 85),Z4536,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1532,Z5445,Z1532,Z1532⟩,⟨Z2376,(R (R Z6881 u54 54) u118 118),Z2376,Z2376⟩⟩,⟨⟨Z393,Z3591,Z393,Z393⟩,⟨Z1026,(R Z4791 u8 8),Z1026,Z1026⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5814,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2581 116),(R (R (R Z7035 u54 54) u118 118) u128 128),(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨Z634,Z3791,Z634,Z634⟩,⟨Z1202,Z5005,Z1202,Z1202⟩,⟨(R u101 Z1936 101),Z6274,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u56 Z2868 56),(R (R Z7385 u54 54) u118 118),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z750,Z4112,Z750,Z750⟩,⟨Z1394,Z5137,Z1394,Z1394⟩,⟨(R u108 Z2252 108),(R (R Z6662 u54 54) u118 118),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z3136 121),(R (R Z7649 u54 54) u118 118),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3208 u118 118) u128 128),Z7736,(R u65 Z25 65)⟩,⟨Z774,Z4248,Z774,Z774⟩,⟨Z1446,Z5177,Z1446,Z1446⟩,⟨(R u108 Z2272 108),Z6734,(R u108 Z2272 108),(R u108 Z2272 108)⟩⟩,⟨⟨Z191,Z3415,Z191,Z191⟩,⟨Z909,Z4652,Z909,Z909⟩,⟨Z1553,Z5508,Z1553,Z1553⟩,⟨Z2418,Z6935,Z2418,Z2418⟩⟩,⟨⟨(R u10 Z469 10),Z3645,(R u10 Z469 10),(R u10 Z469 10)⟩,⟨Z1095,(R Z4841 u8 8),Z1095,Z1095⟩,⟨Z1786,(R Z6000 u104 104),Z1786,Z1786⟩,⟨(R u116 Z2683 116),(R Z7136 u128 128),(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R u10 Z677 10),Z3863,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R Z1249 u120 120),Z5077,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u101 Z2000 101),(R (R Z6392 u54 54) u118 118),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2945 121),(R (R Z7450 u54 54) u118 118),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3263,(R Z7770 u104 104),(R u10 (R u1 Z44 1) 10)⟩,⟨Z804,Z4344,Z804,Z804⟩,⟨Z1489,Z5233,Z1489,Z1489⟩,⟨(R u101 Z2313 101),Z6804,(R u101 Z2313 101),(R u101 Z2313 101)⟩⟩,⟨⟨(R Z295 u69 69),Z3471,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u27 Z941 27),(R Z4751 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1596 91),Z5656,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2449,(R (R Z6979 u54 54) u118 118),Z2449,Z2449⟩⟩,⟨⟨(R u91 Z541 91),Z3718,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1138,(R Z4881 u8 8),Z1138,Z1138⟩,⟨(R Z1840 u44 44),Z6064,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u101 Z2740 101),(R Z7299 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z700,(R Z3980 u8 8),Z700,Z700⟩,⟨(R u10 Z1321 10),Z5099,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u10 Z2126 10),Z6546,(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R u121 Z2978 121),(R (R Z7486 u54 54) u118 118),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3280,(R (R (R Z7809 u54 54) u104 104) u118 118),(R u65 Z115 65)⟩,⟨Z822,Z4460,Z822,Z822⟩,⟨Z1513,Z5402,Z1513,Z1513⟩,⟨(R Z2355 u38 38),(R Z6855 u128 128),(R Z2355 u38 38),(R Z2355 u38 38)⟩⟩,⟨⟨(R Z348 u69 69),Z3539,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1010,(R Z4768 u8 8),Z1010,Z1010⟩,⟨Z1644,Z5735,Z1644,Z1644⟩,⟨(R u57 Z2506 57),(R Z7010 u104 104),(R u57 Z2506 57),(R u57 Z2506 57)⟩⟩,⟨⟨(R Z590 u44 44),Z3760,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1182,Z4918,Z1182,Z1182⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6159 u54 54) u118 118),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2832,(R (R Z7359 u54 54) u118 118),Z2832,Z2832⟩⟩,⟨⟨Z726,Z4049,Z726,Z726⟩,⟨(R u91 Z1381 91),Z5117,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2193 u44 44),(R (R (R Z6617 u54 54) u104 104) u118 118),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7555,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨Z165,Z3355,Z165,Z165⟩,⟨Z883,Z4556,Z883,Z883⟩,⟨Z1536,Z5454,Z1536,Z1536⟩,⟨Z2380,Z6889,Z2380,Z2380⟩⟩,⟨⟨(R Z403 u104 104),Z3598,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u116 Z1030 116),(R Z4802 u8 8),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5852,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2592 u118 118),Z7062,(R Z2592 u118 118),(R Z2592 u118 118)⟩⟩,⟨⟨Z643,Z3823,Z643,Z643⟩,⟨(R u56 Z1210 56),Z5041,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1958,Z6286,Z1958,Z1958⟩,⟨(R u57 Z2924 57),(R (R Z7395 u54 54) u118 118),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z754,Z4128,Z754,Z754⟩,⟨(R u27 Z1399 27),Z5142,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2256 108),(R (R Z6680 u54 54) u118 118),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z3143 121),Z7673,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3161,Z7691,(R u1 Z6 1)⟩,⟨Z760,Z4164,Z760,Z760⟩,⟨(R u27 Z1404 27),Z5158,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2261 108),(R (R (R Z6705 u54 54) u118 118) u128 128),(R u108 Z2261 108),(R u108 Z2261 108)⟩⟩,⟨⟨Z178,Z3376,Z178,Z178⟩,⟨Z890,Z4580,Z890,Z890⟩,⟨Z1541,Z5478,Z1541,Z1541⟩,⟨Z2392,Z6918,Z2392,Z2392⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3613,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u116 Z1035 116),(R Z4812 u8 8),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R Z1735 u38 38),Z5954,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2621 116),Z7086,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R Z665 u69 69),Z3831,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1222 u8 8),Z5060,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z1969 37),(R (R Z6339 u54 54) u118 118),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2933 121),Z7424,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3231,(R (R (R Z7745 u54 54) u104 104) u118 118),(R u65 Z33 65)⟩,⟨Z783,Z4276,Z783,Z783⟩,⟨(R Z1469 u21 21),Z5190,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u37 Z2278 37),(R Z6771 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3436,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z924,Z4688,Z924,Z924⟩,⟨(R u27 Z1566 27),Z5587,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2431,(R (R Z6943 u54 54) u118 118),Z2431,Z2431⟩⟩,⟨⟨(R u10 Z479 10),Z3663,(R u10 Z479 10),(R u10 Z479 10)⟩,⟨(R (R Z1117 u21 21) u54 54),(R Z4857 u8 8),(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨Z1799,(R (R Z6020 u54 54) u118 118),Z1799,Z1799⟩,⟨(R (R u116 Z2694 116) u120 120),(R Z7144 u128 128),(R (R u116 Z2694 116) u120 120),(R (R u116 Z2694 116) u120 120)⟩⟩,⟨⟨(R u10 Z682 10),Z3874,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5086,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u57 Z2067 57),(R (R Z6482 u54 54) u118 118),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2950 57),(R Z7462 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u56 Z3269 56),Z7782,(R u65 Z67 65)⟩,⟨Z810,Z4388,Z810,Z810⟩,⟨Z1502,Z5318,Z1502,Z1502⟩,⟨Z2329,(R (R Z6836 u54 54) u118 118),Z2329,Z2329⟩⟩,⟨⟨(R Z321 u8 8),Z3483,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u91 Z967 91),(R Z4756 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1618,Z5708,Z1618,Z1618⟩,⟨(R Z2458 u44 44),Z6990,(R Z2458 u44 44),(R Z2458 u44 44)⟩⟩,⟨⟨(R u91 Z554 91),Z3742,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1158,(R Z4887 u8 8),Z1158,Z1158⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6080,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u56 Z2807 56),Z7332,(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨Z711,(R Z4004 u8 8),Z711,Z711⟩,⟨Z1351,Z5104,Z1351,Z1351⟩,⟨(R u108 Z2144 108),(R (R Z6560 u54 54) u118 118),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7519 u54 54) u118 118),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3317,(R (R Z7817 u104 104) u128 128),(R u65 Z126 65)⟩,⟨Z828,Z4508,Z828,Z828⟩,⟨Z1525,Z5428,Z1525,Z1525⟩,⟨Z2368,Z6869,Z2368,Z2368⟩⟩,⟨⟨Z381,Z3570,Z381,Z381⟩,⟨(R Z1015 u52 52),(R Z4776 u8 8),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R Z1655 u128 128),Z5745,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2561,Z7022,Z2561,Z2561⟩⟩,⟨⟨(R u108 Z609 108),Z3778,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u85 Z1188 85),Z4980,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1894 101),Z6254,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2853 u120 120),Z7368,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z734,Z4072,Z734,Z734⟩,⟨(R u91 Z1387 91),Z5125,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2201 108),(R Z6624 u104 104),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z3105,(R (R Z7564 u54 54) u118 118),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3180 u54 54),Z7703,(R u1 Z15 1)⟩,⟨Z765,Z4180,Z765,Z765⟩,⟨(R u91 Z1424 91),Z5165,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2265 108),(R Z6712 u128 128),(R u108 Z2265 108),(R u108 Z2265 108)⟩⟩,⟨⟨Z184,Z3384,Z184,Z184⟩,⟨Z896,Z4600,Z896,Z896⟩,⟨Z1545,Z5487,Z1545,Z1545⟩,⟨Z2404,(R Z6924 u104 104),Z2404,Z2404⟩⟩,⟨⟨(R u65 Z443 65),Z3632,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1073 85),(R Z4829 u8 8),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1759,Z5986,Z1759,Z1759⟩,⟨(R u116 Z2630 116),(R (R Z7115 u54 54) u118 118),(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R Z670 u69 69),Z3841,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1233,Z5067,Z1233,Z1233⟩,⟨(R u37 Z1973 37),Z6362,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2937 121),(R (R Z7431 u54 54) u118 118),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3252,Z7757,(R u10 (R u1 Z37 1) 10)⟩,⟨Z796,Z4304,Z796,Z796⟩,⟨(R u85 Z1475 85),Z5208,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u37 Z2287 37),Z6783,(R u37 Z2287 37),(R u37 Z2287 37)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3446,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z931,Z4724,Z931,Z931⟩,⟨(R u91 Z1580 91),Z5599,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2435,(R Z6951 u104 104),Z2435,Z2435⟩⟩,⟨⟨(R u10 Z483 10),Z3690,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u85 Z1124 85),(R Z4865 u8 8),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1815,Z6040,Z1815,Z1815⟩,⟨(R (R u116 Z2698 116) u120 120),(R (R Z7160 u54 54) u118 118),(R (R u116 Z2698 116) u120 120),(R (R u116 Z2698 116) u120 120)⟩⟩,⟨⟨Z686,Z3880,Z686,Z686⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5090,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2096 121),(R (R Z6521 u54 54) u118 118),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2954 57),(R (R Z7467 u104 104) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u56 Z3273 56),Z7789,(R u1 Z89 1)⟩,⟨Z814,Z4416,Z814,Z814⟩,⟨Z1506,Z5341,Z1506,Z1506⟩,⟨Z2342,(R (R Z6845 u54 54) u118 118),Z2342,Z2342⟩⟩,⟨⟨Z326,Z3508,Z326,Z326⟩,⟨(R u91 Z980 91),(R Z4760 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1626,Z5718,Z1626,Z1626⟩,⟨Z2465,(R (R Z6998 u54 54) u118 118),Z2465,Z2465⟩⟩,⟨⟨Z560,Z3747,Z560,Z560⟩,⟨(R Z1170 u21 21),Z4906,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u108 Z1859 108),(R (R Z6092 u54 54) u118 118),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u56 Z2813 56),(R (R Z7340 u54 54) u118 118),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R Z718 u74 74),(R Z4020 u8 8),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R Z1357 u74 74),Z5108,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u108 Z2155 108),Z6580,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7531 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨Z139,Z3327,(R (R Z7840 u54 54) u118 118),Z139⟩,⟨(R u1 Z840 1),Z4524,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1529,Z5441,Z1529,Z1529⟩,⟨Z2373,(R (R Z6875 u54 54) u118 118),Z2373,Z2373⟩⟩,⟨⟨Z387,Z3577,Z387,Z387⟩,⟨Z1021,(R Z4783 u8 8),Z1021,Z1021⟩,⟨Z1659,Z5772,Z1659,Z1659⟩,⟨(R u116 Z2570 116),(R (R Z7028 u54 54) u118 118),(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨Z618,Z3786,Z618,Z618⟩,⟨Z1194,Z4985,Z1194,Z1194⟩,⟨(R u101 Z1899 101),(R Z6262 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2857 u120 120),(R (R (R Z7374 u54 54) u104 104) u118 118),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z742,Z4088,Z742,Z742⟩,⟨(R u91 Z1391 91),Z5132,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2222,(R (R Z6628 u104 104) u128 128),Z2222,Z2222⟩,⟨(R u57 Z3118 57),(R (R Z7640 u54 54) u118 118),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3203,(R (R Z7730 u54 54) u118 118),(R u65 Z21 65)⟩,⟨Z771,Z4220,Z771,Z771⟩,⟨(R u91 Z1428 91),Z5172,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2269 108),(R Z6723 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩⟩,⟨⟨Z188,Z3390,Z188,Z188⟩,⟨Z905,Z4624,Z905,Z905⟩,⟨Z1549,Z5500,Z1549,Z1549⟩,⟨Z2414,(R Z6931 u128 128),Z2414,Z2414⟩⟩,⟨⟨(R u10 Z460 10),Z3641,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4833 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1763,(R Z5997 u104 104),Z1763,Z1763⟩,⟨(R u116 Z2677 116),Z7131,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z674,Z3860,Z674,Z674⟩,⟨Z1241,Z5073,Z1241,Z1241⟩,⟨(R u101 Z1997 101),(R (R Z6389 u54 54) u118 118),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2942 121),(R (R Z7441 u54 54) u118 118),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3259 u128 128),(R (R Z7766 u54 54) u118 118),(R u1 Z41 1)⟩,⟨(R Z801 u8 8),Z4328,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1483,Z5215,Z1483,Z1483⟩,⟨(R u101 Z2307 101),(R Z6798 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩⟩,⟨⟨Z288,Z3463,Z288,Z288⟩,⟨Z935,(R Z4734 u8 8),Z935,Z935⟩,⟨(R u91 Z1590 91),Z5610,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2443,(R Z6974 u104 104),Z2443,Z2443⟩⟩,⟨⟨(R u27 Z518 27),Z3701,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1132,(R Z4874 u8 8),Z1132,Z1132⟩,⟨Z1822,Z6056,Z1822,Z1822⟩,⟨(R u37 Z2714 37),(R Z7166 u128 128),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u10 Z690 10),Z3884,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1307,Z5094,Z1307,Z1307⟩,⟨Z2117,Z6534,Z2117,Z2117⟩,⟨(R u121 Z2975 121),(R (R Z7480 u54 54) u118 118),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3277,(R (R (R Z7805 u54 54) u104 104) u118 118),(R u1 Z99 1)⟩,⟨Z819,Z4436,Z819,Z819⟩,⟨Z1510,Z5371,Z1510,Z1510⟩,⟨(R Z2351 u38 38),Z6851,(R Z2351 u38 38),(R Z2351 u38 38)⟩⟩,⟨⟨Z335,Z3531,Z335,Z335⟩,⟨Z995,(R Z4765 u8 8),Z995,Z995⟩,⟨Z1635,Z5730,Z1635,Z1635⟩,⟨(R u57 Z2490 57),(R (R Z7006 u54 54) u118 118),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u10 Z577 10),Z3756,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u85 Z1178 85),Z4911,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1879 37),(R Z6100 u128 128),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2819,Z7351,Z2819,Z2819⟩⟩,⟨⟨(R Z722 u74 74),(R Z4040 u8 8),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1378 91),Z5113,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2170,(R (R Z6592 u54 54) u118 118),Z2170,Z2170⟩,⟨Z3052,(R Z7544 u104 104),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3351,(R (R (R Z7852 u54 54) u118 118) u128 128),(R Z162 u8 8)⟩,⟨(R u65 Z866 65),Z4544,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1533,Z5451,Z1533,Z1533⟩,⟨Z2377,(R (R (R Z6882 u54 54) u118 118) u128 128),Z2377,Z2377⟩⟩,⟨⟨Z396,Z3593,Z396,Z396⟩,⟨Z1027,(R Z4792 u8 8),Z1027,Z1027⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5840,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u116 Z2582 116),Z7054,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z639,Z3792,Z639,Z639⟩,⟨(R u56 Z1205 56),Z5010,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u101 Z1938 101),Z6276,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u56 Z2869 56),(R Z7387 u128 128),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z751,Z4116,Z751,Z751⟩,⟨(R u27 Z1396 27),Z5138,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2253 108),(R (R Z6663 u54 54) u118 118),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z3137 121),(R Z7652 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3209 u118 118),(R (R Z7738 u54 54) u118 118),(R u65 Z26 65)⟩,⟨Z775,Z4252,Z775,Z775⟩,⟨Z1447,Z5180,Z1447,Z1447⟩,⟨(R u108 Z2273 108),Z6736,(R u108 Z2273 108),(R u108 Z2273 108)⟩⟩,⟨⟨Z192,Z3417,Z192,Z192⟩,⟨Z910,Z4664,Z910,Z910⟩,⟨(R u27 Z1554 27),Z5539,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2424,Z6936,Z2424,Z2424⟩⟩,⟨⟨(R u10 Z471 10),Z3651,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1106,(R Z4842 u8 8),Z1106,Z1106⟩,⟨Z1787,Z6006,Z1787,Z1787⟩,⟨(R u116 Z2687 116),Z7139,(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R u10 Z678 10),Z3864,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R Z1250 u120 120),Z5078,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R Z2009 u104 104),Z6456,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2946,(R Z7452 u128 128),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3265,(R Z7771 u104 104),(R u1 Z45 1)⟩,⟨Z805,Z4348,Z805,Z805⟩,⟨(R u85 Z1493 85),Z5266,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u101 Z2316 101),(R Z6805 u128 128),(R u101 Z2316 101),(R u101 Z2316 101)⟩⟩,⟨⟨(R Z296 u69 69),Z3472,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u27 Z945 27),(R Z4752 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1597 91),Z5660,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2450,Z6982,Z2450,Z2450⟩⟩,⟨⟨(R u91 Z544 91),Z3719,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1147 u118 118),(R Z4882 u8 8),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6066,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7301,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z701,(R Z3984 u8 8),Z701,Z701⟩,⟨(R u10 Z1324 10),Z5100,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2134,Z6550,Z2134,Z2134⟩,⟨(R u121 Z2979 121),(R (R (R Z7487 u54 54) u118 118) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u56 Z3281 56),(R Z7810 u104 104),(R u65 Z116 65)⟩,⟨Z823,Z4464,Z823,Z823⟩,⟨Z1515,Z5415,Z1515,Z1515⟩,⟨Z2361,(R Z6857 u104 104),Z2361,Z2361⟩⟩,⟨⟨(R Z349 u69 69),Z3540,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R Z1011 u52 52),(R Z4769 u8 8),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1646,Z5736,Z1646,Z1646⟩,⟨(R u121 Z2516 121),(R Z7011 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z596,Z3762,Z596,Z596⟩,⟨Z1183,Z4920,Z1183,Z1183⟩,⟨(R u101 Z1889 101),(R (R Z6160 u54 54) u118 118),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2843,(R Z7361 u128 128),Z2843,Z2843⟩⟩,⟨⟨Z728,Z4051,Z728,Z728⟩,⟨(R u91 Z1382 91),Z5118,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2194 u44 44),(R (R (R Z6618 u54 54) u104 104) u118 118),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z7556 u128 128),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3359,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z884,Z4560,Z884,Z884⟩,⟨Z1537,Z5457,Z1537,Z1537⟩,⟨Z2381,Z6895,Z2381,Z2381⟩⟩,⟨⟨(R Z404 u104 104),Z3599,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u116 Z1031 116),(R Z4803 u8 8),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5860,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2594,(R (R Z7065 u54 54) u118 118),Z2594,Z2594⟩⟩,⟨⟨Z647,Z3824,Z647,Z647⟩,⟨Z1212,Z5054,Z1212,Z1212⟩,⟨(R u37 Z1959 37),(R Z6318 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2926 57),(R (R (R Z7396 u54 54) u118 118) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z755,Z4140,Z755,Z755⟩,⟨(R u27 Z1400 27),Z5145,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2257 108),(R Z6688 u128 128),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z3144 121),(R (R Z7675 u54 54) u118 118),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3168,(R (R Z7694 u54 54) u118 118),(R u1 Z9 1)⟩,⟨Z761,Z4168,Z761,Z761⟩,⟨(R u91 Z1421 91),Z5159,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2262 108),(R (R (R Z6706 u54 54) u118 118) u128 128),(R u108 Z2262 108),(R u108 Z2262 108)⟩⟩,⟨⟨Z179,Z3378,Z179,Z179⟩,⟨Z892,Z4584,Z892,Z892⟩,⟨Z1542,Z5479,Z1542,Z1542⟩,⟨Z2395,Z6920,Z2395,Z2395⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3614,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1036,(R Z4815 u8 8),Z1036,Z1036⟩,⟨Z1736,Z5966,Z1736,Z1736⟩,⟨(R u116 Z2623 116),(R (R Z7092 u54 54) u118 118),(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R Z666 u69 69),Z3833,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1229,Z5062,Z1229,Z1229⟩,⟨(R u37 Z1970 37),(R (R Z6340 u54 54) u118 118),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2934 121),(R Z7426 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3233,(R (R Z7747 u104 104) u128 128),(R (R u65 Z34 65) u69 69)⟩,⟨Z784,Z4280,Z784,Z784⟩,⟨Z1470,Z5191,Z1470,Z1470⟩,⟨(R u37 Z2281 37),Z6774,(R u37 Z2281 37),(R u37 Z2281 37)⟩⟩,⟨⟨Z247,Z3441,Z247,Z247⟩,⟨Z927,Z4692,Z927,Z927⟩,⟨(R u27 Z1570 27),Z5591,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2432,(R Z6945 u128 128),Z2432,Z2432⟩⟩,⟨⟨(R u10 Z480 10),Z3666,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R (R Z1119 u21 21) u54 54),(R Z4859 u8 8),(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z1812,Z6022,Z1812,Z1812⟩,⟨(R (R u116 Z2695 116) u120 120),(R (R (R Z7149 u54 54) u104 104) u118 118),(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩⟩,⟨⟨(R u10 Z683 10),Z3875,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5087,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u57 Z2076 57),(R (R Z6483 u54 54) u118 118),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2951 57),(R Z7463 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3270,(R (R Z7784 u54 54) u118 118),(R u65 Z68 65)⟩,⟨Z811,Z4396,Z811,Z811⟩,⟨Z1503,Z5324,Z1503,Z1503⟩,⟨Z2333,Z6839,Z2333,Z2333⟩⟩,⟨⟨(R Z322 u8 8),Z3489,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z971 91),(R Z4757 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1620,Z5710,Z1620,Z1620⟩,⟨(R Z2460 u44 44),Z6992,(R Z2460 u44 44),(R Z2460 u44 44)⟩⟩,⟨⟨(R u91 Z555 91),Z3743,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1167,(R Z4888 u8 8),Z1167,Z1167⟩,⟨(R u108 Z1853 108),(R (R Z6089 u54 54) u118 118),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u56 Z2808 56),Z7333,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨Z712,(R Z4008 u8 8),Z712,Z712⟩,⟨(R Z1354 u74 74),Z5105,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u108 Z2145 108),(R Z6570 u104 104),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7525,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3319,(R (R Z7834 u54 54) u118 118),(R u65 Z127 65)⟩,⟨Z829,Z4512,Z829,Z829⟩,⟨Z1526,Z5431,Z1526,Z1526⟩,⟨Z2369,(R (R Z6871 u54 54) u118 118),Z2369,Z2369⟩⟩,⟨⟨Z382,Z3572,Z382,Z382⟩,⟨Z1016,(R Z4777 u8 8),Z1016,Z1016⟩,⟨(R Z1656 u128 128),Z5750,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R Z2562 u52 52) u54 54),(R (R Z7024 u54 54) u118 118),(R (R Z2562 u52 52) u54 54),(R (R Z2562 u52 52) u54 54)⟩⟩,⟨⟨(R u108 Z610 108),Z3780,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u85 Z1189 85),Z4981,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1895 101),Z6256,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2854 u120 120),(R Z7369 u128 128),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z735,Z4076,Z735,Z735⟩,⟨(R u91 Z1388 91),Z5126,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2203 108),(R (R Z6625 u104 104) u128 128),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z3106 57),(R (R (R Z7565 u54 54) u118 118) u128 128),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3181,(R (R (R Z7709 u54 54) u104 104) u118 118),(R u1 Z16 1)⟩,⟨Z766,Z4184,Z766,Z766⟩,⟨(R u91 Z1425 91),Z5169,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2266 108),Z6719,(R u108 Z2266 108),(R u108 Z2266 108)⟩⟩,⟨⟨Z185,Z3385,Z185,Z185⟩,⟨Z898,Z4612,Z898,Z898⟩,⟨Z1546,Z5491,Z1546,Z1546⟩,⟨Z2406,Z6926,Z2406,Z2406⟩⟩,⟨⟨(R u65 Z447 65),Z3633,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 Z1077 85),(R Z4830 u8 8),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1760,Z5990,Z1760,Z1760⟩,⟨Z2639,Z7116,Z2639,Z2639⟩⟩,⟨⟨Z671,Z3854,Z671,Z671⟩,⟨Z1235,Z5070,Z1235,Z1235⟩,⟨(R u37 Z1974 37),Z6366,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2939 121),Z7434,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3253,(R Z7758 u128 128),(R u1 Z38 1)⟩,⟨(R Z798 u8 8),Z4308,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1476,Z5209,Z1476,Z1476⟩,⟨(R u37 Z2290 37),(R Z6785 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩⟩,⟨⟨(R Z272 u38 38),Z3447,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z932,Z4728,Z932,Z932⟩,⟨(R u91 Z1584 91),Z5600,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2437,(R (R Z6956 u54 54) u118 118),Z2437,Z2437⟩⟩,⟨⟨(R u10 Z484 10),Z3691,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u85 Z1126 85),(R Z4867 u8 8),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1817,Z6044,Z1817,Z1817⟩,⟨(R (R u116 Z2699 116) u120 120),(R Z7162 u128 128),(R (R u116 Z2699 116) u120 120),(R (R u116 Z2699 116) u120 120)⟩⟩,⟨⟨Z687,Z3881,Z687,Z687⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5091,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u121 Z2100 121),(R (R Z6522 u54 54) u118 118),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2955 57),Z7474,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3274,(R (R Z7794 u54 54) u118 118),(R u1 Z90 1)⟩,⟨Z815,Z4424,Z815,Z815⟩,⟨Z1507,Z5363,Z1507,Z1507⟩,⟨Z2345,Z6846,Z2345,Z2345⟩⟩,⟨⟨Z331,Z3509,Z331,Z331⟩,⟨Z985,(R Z4761 u8 8),Z985,Z985⟩,⟨Z1628,Z5723,Z1628,Z1628⟩,⟨(R u108 Z2468 108),(R Z7000 u128 128),(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨Z565,Z3749,Z565,Z565⟩,⟨(R u85 Z1175 85),Z4907,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u116 Z1860 116),Z6094,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u56 Z2815 56),Z7341,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R Z719 u74 74),(R Z4024 u8 8),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R Z1358 u74 74),Z5109,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 Z2157 108),(R (R Z6589 u54 54) u118 118),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7536 u54 54) u118 118),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨Z141,Z3328,(R (R (R Z7841 u54 54) u118 118) u128 128),Z141⟩,⟨(R Z852 u21 21),Z4528,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1530,Z5442,Z1530,Z1530⟩,⟨Z2374,Z6876,Z2374,Z2374⟩⟩,⟨⟨Z390,Z3579,Z390,Z390⟩,⟨(R u116 Z1022 116),(R Z4786 u8 8),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5773,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2571 116),(R Z7030 u128 128),(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨Z619,Z3787,Z619,Z619⟩,⟨Z1199,Z5002,Z1199,Z1199⟩,⟨(R u101 Z1901 101),(R Z6264 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2858,(R Z7375 u104 104),Z2858,Z2858⟩⟩,⟨⟨Z744,Z4096,Z744,Z744⟩,⟨(R u91 Z1392 91),Z5135,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2250 108),Z6656,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z3123 57),Z7646,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3205 u118 118) u128 128),(R (R (R Z7731 u54 54) u118 118) u128 128),(R u65 Z22 65)⟩,⟨Z772,Z4224,Z772,Z772⟩,⟨(R u91 Z1429 91),Z5175,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2270 108),(R (R Z6728 u54 54) u118 118),(R u108 Z2270 108),(R u108 Z2270 108)⟩⟩,⟨⟨Z189,Z3412,Z189,Z189⟩,⟨Z906,Z4644,Z906,Z906⟩,⟨Z1550,Z5506,Z1550,Z1550⟩,⟨Z2415,Z6932,Z2415,Z2415⟩⟩,⟨⟨(R u10 Z463 10),Z3642,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4835 u8 8),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1765,(R Z5998 u104 104),Z1765,Z1765⟩,⟨(R u116 Z2681 116),(R (R Z7134 u54 54) u118 118),(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨Z675,Z3861,Z675,Z675⟩,⟨Z1244,Z5074,Z1244,Z1244⟩,⟨(R u101 Z1998 101),(R (R Z6390 u54 54) u118 118),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2943 121),(R Z7445 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3260 u128 128),(R (R (R Z7767 u54 54) u118 118) u128 128),(R u1 Z42 1)⟩,⟨(R Z802 u8 8),Z4332,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u85 Z1487 85),Z5219,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u101 Z2310 101),Z6801,(R u101 Z2310 101),(R u101 Z2310 101)⟩⟩,⟨⟨Z293,Z3469,Z293,Z293⟩,⟨Z936,(R Z4738 u8 8),Z936,Z936⟩,⟨(R u91 Z1591 91),Z5635,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2444,Z6976,Z2444,Z2444⟩⟩,⟨⟨(R u27 Z522 27),Z3713,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1133,(R Z4876 u8 8),Z1133,Z1133⟩,⟨Z1825,Z6058,Z1825,Z1825⟩,⟨(R (R Z2722 u21 21) u54 54),(R (R Z7170 u54 54) u118 118),(R (R Z2722 u21 21) u54 54),(R (R Z2722 u21 21) u54 54)⟩⟩,⟨⟨Z691,(R Z3976 u8 8),Z691,Z691⟩,⟨Z1318,Z5095,Z1318,Z1318⟩,⟨Z2122,(R Z6538 u104 104),Z2122,Z2122⟩,⟨(R u121 Z2976 121),Z7481,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u56 Z3278 56),(R Z7806 u104 104),(R u1 Z100 1)⟩,⟨Z820,Z4444,Z820,Z820⟩,⟨Z1511,Z5400,Z1511,Z1511⟩,⟨(R Z2353 u38 38),(R (R Z6853 u54 54) u118 118),(R Z2353 u38 38),(R Z2353 u38 38)⟩⟩,⟨⟨Z336,Z3536,Z336,Z336⟩,⟨Z1001,(R Z4766 u8 8),Z1001,Z1001⟩,⟨Z1640,Z5732,Z1640,Z1640⟩,⟨(R u57 Z2497 57),Z7007,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨(R u10 Z579 10),Z3757,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1180,Z4912,Z1180,Z1180⟩,⟨(R u37 Z1881 37),(R (R Z6157 u54 54) u118 118),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2821,Z7353,Z2821,Z2821⟩⟩,⟨⟨(R Z723 u74 74),(R Z4044 u8 8),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u91 Z1379 91),Z5114,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2181,(R Z6608 u104 104),Z2181,Z2181⟩,⟨(R (R Z3073 u44 44) u52 52),(R (R Z7545 u104 104) u128 128),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3352,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4548,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1534,Z5452,Z1534,Z1534⟩,⟨Z2378,(R Z6883 u128 128),Z2378,Z2378⟩⟩,⟨⟨(R Z401 u104 104),Z3594,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u116 Z1028 116),(R Z4797 u8 8),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5850,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2583 116),Z7056,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨Z640,Z3805,Z640,Z640⟩,⟨Z1206,Z5039,Z1206,Z1206⟩,⟨(R u101 Z1940 101),(R (R Z6282 u54 54) u118 118),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u56 Z2879 56),(R (R Z7389 u54 54) u118 118),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z752,Z4120,Z752,Z752⟩,⟨(R u27 Z1397 27),Z5139,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2254 108),(R (R Z6664 u54 54) u118 118),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z3138 121),(R (R Z7657 u54 54) u118 118),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3210 u118 118) u128 128),Z7739,(R u65 Z27 65)⟩,⟨Z777,Z4256,Z777,Z777⟩,⟨Z1450,Z5181,Z1450,Z1450⟩,⟨(R u108 Z2274 108),(R (R Z6745 u54 54) u118 118),(R u108 Z2274 108),(R u108 Z2274 108)⟩⟩,⟨⟨Z193,Z3418,Z193,Z193⟩,⟨Z920,Z4668,Z920,Z920⟩,⟨(R u27 Z1558 27),Z5540,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2427,Z6937,Z2427,Z2427⟩⟩,⟨⟨(R u10 Z472 10),Z3658,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1107,(R Z4846 u8 8),Z1107,Z1107⟩,⟨Z1788,Z6010,Z1788,Z1788⟩,⟨(R u116 Z2688 116),Z7140,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z679,Z3866,Z679,Z679⟩,⟨(R Z1251 u120 120),Z5079,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u56 Z2019 56),(R Z6462 u104 104),(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨(R u57 Z2947 57),(R Z7453 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u56 Z3266 56),(R (R (R Z7773 u54 54) u104 104) u118 118),(R u65 Z62 65)⟩,⟨Z806,Z4360,Z806,Z806⟩,⟨Z1496,Z5305,Z1496,Z1496⟩,⟨(R u101 Z2317 101),Z6819,(R u101 Z2317 101),(R u101 Z2317 101)⟩⟩,⟨⟨(R Z297 u69 69),Z3475,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u27 Z947 27),(R Z4753 u8 8),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u91 Z1598 91),Z5661,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2451,Z6983,Z2451,Z2451⟩⟩,⟨⟨(R u91 Z546 91),Z3721,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1148,(R Z4883 u8 8),Z1148,Z1148⟩,⟨(R u108 Z1846 108),Z6068,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7304 u54 54) u118 118),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z705,(R Z3988 u8 8),Z705,Z705⟩,⟨Z1329,Z5101,Z1329,Z1329⟩,⟨(R u10 Z2135 10),(R (R Z6557 u54 54) u118 118),(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u121 Z2980 121),Z7506,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u56 Z3282 56),(R (R Z7811 u104 104) u128 128),(R u65 Z117 65)⟩,⟨Z825,Z4468,Z825,Z825⟩,⟨Z1518,Z5416,Z1518,Z1518⟩,⟨Z2365,(R Z6858 u104 104),Z2365,Z2365⟩⟩,⟨⟨(R Z350 u69 69),Z3550,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R Z1012 u52 52),(R Z4770 u8 8),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1649,Z5737,Z1649,Z1649⟩,⟨Z2537,(R (R (R Z7013 u54 54) u104 104) u118 118),Z2537,Z2537⟩⟩,⟨⟨(R u108 Z598 108),Z3763,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1184,Z4924,Z1184,Z1184⟩,⟨(R u101 Z1890 101),Z6236,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2847,(R Z7362 u104 104),Z2847,Z2847⟩⟩,⟨⟨Z729,Z4052,Z729,Z729⟩,⟨(R u91 Z1383 91),Z5120,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2195 u44 44),(R (R (R Z6619 u54 54) u104 104) u118 118),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R (R Z7558 u54 54) u118 118),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3372,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z885,Z4564,Z885,Z885⟩,⟨Z1538,Z5461,Z1538,Z1538⟩,⟨Z2382,(R (R Z6898 u54 54) u118 118),Z2382,Z2382⟩⟩,⟨⟨(R Z405 u104 104),Z3602,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1032,(R Z4806 u8 8),Z1032,Z1032⟩,⟨Z1712,Z5861,Z1712,Z1712⟩,⟨Z2613,(R Z7067 u128 128),Z2613,Z2613⟩⟩,⟨⟨Z654,Z3828,Z654,Z654⟩,⟨(R u56 Z1214 56),Z5057,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u37 Z1960 37),(R Z6320 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2929 57),(R Z7403 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z757,Z4148,Z757,Z757⟩,⟨(R u27 Z1401 27),Z5146,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2258 108),(R (R Z6701 u54 54) u118 118),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z3150 121),(R (R Z7679 u54 54) u118 118),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41957 ok41957)
