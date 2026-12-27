import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s44065 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304359002305) (lf 792723699739787300) (lf 57349)) (node (lf 6912548903) (lf 1026927928967725100) (lf 6912548903) (lf 6912548903)) (node (lf 1728707) (lf 8265096202707324796972) (lf 1728707) (lf 1728707)) (node (lf 15504007335) (lf 135805658841156) (lf 15504007335) (lf 15504007335))) (node (node (lf 14161207443) (lf 3244331) (lf 130849266335812) (lf 14161207443)) (node (lf 11142328850567662002214) (lf 1080980471888609364) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14966972615) (lf 9298167925027583557696) (lf 14966972615) (lf 14966972615)) (node (lf 130307497500845) (lf 8781370831999322030092) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1286173) (lf 3342685) (lf 1286173) (lf 1286173)) (node (lf 16443154597) (lf 9371702679952213475356) (lf 16443154597) (lf 16443154597)) (node (lf 12691900407449786056728) (lf 9372081032898448162936) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 2007251) (lf 8781370836397368541204) (lf 2007251) (lf 2007251))) (node (node (lf 6509830175) (lf 878300893584719896) (lf 6509830175) (lf 6509830175)) (node (lf 16980123805) (lf 6862963506918730334248) (lf 16980123805) (lf 16980123805)) (node (lf 8265145767599913156766) (lf 1112479278651703328) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70926889607277) (lf 84667764604954) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 1409392645) (lf 141303419248833) (lf 999889283538616356) (lf 1409392645)) (node (lf 97318121824421) (lf 1135014320159031342) (lf 97318121824421) (lf 97318121824421)) (node (lf 1035941177416278210) (lf 9150611975841031946284) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 16175112393) (lf 130853897093200) (lf 16175112393) (lf 16175112393))) (node (node (lf 86321931657349) (lf 3424567) (lf 8781650087062056714310) (lf 86321931657349)) (node (lf 62125695688745) (lf 1135030264486920288) (lf 62125695688745) (lf 62125695688745)) (node (lf 8043744303020015894674) (lf 9371981927318366765128) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 110621361578709332567834702) (lf 8781442889593360089100) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 88521223397517) (lf 3424615) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564839) (lf 9297942725255005323292) (lf 1564839) (lf 1564839)) (node (lf 16846119067) (lf 135799081828364) (lf 16846119067) (lf 16846119067)) (node (lf 8121131061) (lf 9445525680646158417940) (lf 8121131061) (lf 8121131061))) (node (node (lf 123708011454623) (lf 900827138327379996) (lf 123708011454623) (lf 123708011454623)) (node (lf 4228341807) (lf 9371756729744811786280) (lf 4228341807) (lf 4228341807)) (node (lf 6510321745) (lf 1112519960582537248) (lf 6510321745) (lf 6510321745)) (node (lf 141304224653533) (lf 9445795899922336022554) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13490266265) (lf 3293453) (lf 1062946276330995760) (lf 13490266265)) (node (lf 3959808045) (lf 954870335869190202) (lf 3959808045) (lf 3959808045)) (node (lf 1695949) (lf 9298113871936450363438) (lf 1695949) (lf 1695949)) (node (lf 7449976939) (lf 1153057310131617900) (lf 7449976939) (lf 7449976939))) (node (node (lf 5838725143) (lf 3178821) (lf 8781713150650979549278) (lf 5838725143)) (node (lf 106114751783085) (lf 1144050657881211000) (lf 106114751783085) (lf 106114751783085)) (node (lf 1761367) (lf 9150621005030519259220) (lf 1761367) (lf 1761367)) (node (lf 9372022478413690945710) (lf 999876089399083020) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 121506572181645) (lf 3457393) (lf 121506572181645) (lf 121506572181645)) (node (lf 8120639529) (lf 8412670146501176623132) (lf 8120639529) (lf 8120639529)) (node (lf 123709890978005) (lf 806234503185203220) (lf 123709890978005) (lf 123709890978005)) (node (lf 16443416757) (lf 1153002877057892372) (lf 16443416757) (lf 16443416757))) (node (node (lf 1351717) (lf 1080971123556745246) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 8265096200508301541416) (lf 1581121) (lf 1581121)) (node (lf 1153045214564941984) (lf 96761587064880) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358887647) (lf 8781442900588476366880) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1687710) (lf 3391773) (lf 8781641067768174051376) (lf 1687710)) (node (lf 59926403915789) (lf 1135014321366990912) (lf 59926403915789) (lf 59926403915789)) (node (lf 6241755205) (lf 9150539925943575281722) (lf 6241755205) (lf 6241755205)) (node (lf 68726792429613) (lf 693631312992616460) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 12416393365) (lf 3178833) (lf 12416393365) (lf 12416393365)) (node (lf 434227) (lf 9150593950447406153752) (lf 434227) (lf 434227)) (node (lf 8120885321) (lf 9371981935014948159574) (lf 8120885321) (lf 8120885321)) (node (lf 141303419363565) (lf 6493947549655459119124) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12819112095) (lf 3375485) (lf 12819112095) (lf 12819112095)) (node (lf 1126004372998078618) (lf 9298275991627431346204) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690001951) (lf 1153057304226037780) (lf 53332690001951) (lf 53332690001951)) (node (lf 2056315) (lf 6493992588950267789338) (lf 2056315) (lf 2056315))) (node (node (lf 99517413531813) (lf 1026927928699289640) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953526433) (lf 9372062974519473537064) (lf 12953526433) (lf 12953526433)) (node (lf 13134604257418382426148) (lf 1071955129416925232) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 70927023743073) (lf 999887084515360800) (lf 70927023743073) (lf 70927023743073))))) (node (node (node (node (lf 286727) (lf 141304358904033) (lf 8781442902787499622436) (lf 286727)) (node (lf 15503532199) (lf 1116999921515298860) (lf 15503532199) (lf 15503532199)) (node (lf 97926090784102505085681668) (lf 9150539918246993887276) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870067985174806694) (lf 999907980940656710) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 29139004497941) (lf 3457325) (lf 1071977664975962180) (lf 29139004497941)) (node (lf 131404458762415) (lf 1008923977362178134) (lf 131404458762415) (lf 131404458762415)) (node (lf 1827023) (lf 9372026958916594040896) (lf 1827023) (lf 1827023)) (node (lf 9298240007368015970476) (lf 7305649320498383061004) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 15944730714125) (lf 3277151) (lf 15944730714125) (lf 15944730714125)) (node (lf 466983) (lf 7379472334386467536924) (lf 466983) (lf 466983)) (node (lf 6241869851) (lf 1112470481216372748) (lf 6241869851) (lf 6241869851)) (node (lf 2023635) (lf 8117306064141126238228) (lf 2023635) (lf 2023635))) (node (node (lf 4362346525) (lf 1008913529116033048) (lf 4362346525) (lf 4362346525)) (node (lf 16979959965) (lf 9150359772062875484200) (lf 16979959965) (lf 16979959965)) (node (lf 9371950412022486253726) (lf 98417028661280) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 14020102025499227553884) (lf 1071941381092048922) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 4630683653) (lf 9482770506746634698944) (lf 8191345250811324891172) (lf 4630683653)) (node (lf 11879653543) (lf 900827139937992756) (lf 11879653543) (lf 11879653543)) (node (lf 44535120453701) (lf 9298276000423524368428) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369576617) (lf 999920075568562268) (lf 15369576617) (lf 15369576617))) (node (node (lf 117108257235077) (lf 3359035) (lf 1071977664975962192) (lf 117108257235077)) (node (lf 35737416605737) (lf 1117018065000661092) (lf 35737416605737) (lf 35737416605737)) (node (lf 6241820693) (lf 9372081006510169096264) (lf 6241820693) (lf 6241820693)) (node (lf 140203907735783) (lf 990868890010025996) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10537361557) (lf 3195245) (lf 10537361557) (lf 10537361557)) (node (lf 2023591) (lf 9150422815860589019164) (lf 2023591) (lf 2023591)) (node (lf 68725987057755) (lf 135799081926668) (lf 68725987057755) (lf 68725987057755)) (node (lf 7852564565) (lf 999880487445495828) (lf 7852564565) (lf 7852564565))) (node (node (lf 123708011454617) (lf 1026927927893983260) (lf 123708011454617) (lf 123708011454617)) (node (lf 8523341871) (lf 9150422822457658785832) (lf 8523341871) (lf 8523341871)) (node (lf 53332555735073) (lf 98417297096740) (lf 53332555735073) (lf 53332555735073)) (node (lf 16980549869) (lf 738678305187987488) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 109962438312068) (lf 3178773) (lf 8117459201921619902512) (lf 109962438312068)) (node (lf 1342130966965354530) (lf 1080971125435793466) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1695939) (lf 9372026949020989390894) (lf 1695939) (lf 1695939)) (node (lf 876643) (lf 6493920523659648335884) (lf 876643) (lf 876643))) (node (node (lf 10671546515) (lf 3293509) (lf 10671546515) (lf 10671546515)) (node (lf 132504104607919) (lf 7379454317788934766616) (lf 132504104607919) (lf 132504104607919)) (node (lf 122609976631495) (lf 9372026969911710318676) (lf 122609976631495) (lf 122609976631495)) (node (lf 62129856946225) (lf 8191345237617185357836) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1302559) (lf 3473779) (lf 1302559) (lf 1302559)) (node (lf 12416622745) (lf 8265105201110486532124) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218653) (lf 98416223354900) (lf 139103322218653) (lf 139103322218653)) (node (lf 1040503) (lf 8707863083279293595668) (lf 1040503) (lf 1040503))) (node (node (lf 55528894308389) (lf 878296496611885096) (lf 55528894308389) (lf 55528894308389)) (node (lf 11806492703664705568816) (lf 9298113868637915480104) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 15504023779) (lf 891811144321777712) (lf 15504023779) (lf 15504023779)) (node (lf 9445881521099734106302) (lf 990879885126303776) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 3288604685) (lf 3244321) (lf 9445732861622180626480) (lf 3288604685)) (node (lf 130304007577765) (lf 1008916280780783688) (lf 130304007577765) (lf 130304007577765)) (node (lf 6241755149) (lf 9298276008120105762874) (lf 6241755149) (lf 6241755149)) (node (lf 110016382146554406048989228) (lf 8191048000041778364428) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 32437673631771) (lf 3293521) (lf 32437673631771) (lf 32437673631771)) (node (lf 1466531) (lf 6346436651858344083484) (lf 1466531) (lf 1466531)) (node (lf 8120967253) (lf 9372081014206750490710) (lf 8120967253) (lf 8120967253)) (node (lf 17248952557) (lf 8117261028144852451348) (lf 17248952557) (lf 17248952557))) (node (node (lf 14966579355) (lf 3473789) (lf 14966579355) (lf 14966579355)) (node (lf 16980123835) (lf 8264916051025648255006) (lf 16980123835) (lf 16980123835)) (node (lf 69825364418591) (lf 806241100657721370) (lf 69825364418591) (lf 69825364418591)) (node (lf 8523833435) (lf 8191093043734633545754) (lf 8523833435) (lf 8523833435))) (node (node (lf 125906229469349) (lf 1116999921246863400) (lf 125906229469349) (lf 125906229469349)) (node (lf 17248559265) (lf 8264952087519248678956) (lf 17248559265) (lf 17248559265)) (node (lf 15906676963) (lf 108863664209988) (lf 15906676963) (lf 15906676963)) (node (lf 70926889590881) (lf 8191345248612301635616) (lf 70926889590881) (lf 70926889590881))))) (node (node (node (node (lf 1204357) (lf 141304224751841) (lf 990882084149559332) (lf 1204357)) (node (lf 1035923583082487970) (lf 878304193596047406) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 1630279) (lf 8412679162496524402732) (lf 1630279) (lf 1630279)) (node (lf 15504023721) (lf 1112519963132674118) (lf 15504023721) (lf 15504023721))) (node (node (lf 83417800140907063963435012) (lf 3375413) (lf 1153043558988234820) (lf 83417800140907063963435012)) (node (lf 1071961176731410598) (lf 1117010368419266646) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7584096337) (lf 7896161336625625464904) (lf 7584096337) (lf 7584096337)) (node (lf 62129856929895) (lf 8707601870102859120652) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 51129505521685) (lf 3514795) (lf 51129505521685) (lf 51129505521685)) (node (lf 1515699) (lf 8855211860285916020764) (lf 1515699) (lf 1515699)) (node (lf 104576584825608357357961242) (lf 1112477078286237708) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1859795) (lf 9445471637450629873684) (lf 1859795) (lf 1859795))) (node (node (lf 53330676293657) (lf 1135014318682636312) (lf 53330676293657) (lf 53330676293657)) (node (lf 1135012671697289372) (lf 8264925063722461151272) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 70925010329693) (lf 1112497970349654048) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224768221) (lf 999883785980477466) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 1351813) (lf 3326211) (lf 8781650068370359042084) (lf 1351813)) (node (lf 11879653541) (lf 1026927929504596020) (lf 11879653541) (lf 11879653541)) (node (lf 1646791) (lf 9150422825756193669166) (lf 1646791) (lf 1646791)) (node (lf 16711753897) (lf 1112519964609069148) (lf 16711753897) (lf 16711753897))) (node (node (lf 7822122132367603810436) (lf 3522875) (lf 1153043558988234832) (lf 7822122132367603810436)) (node (lf 62126769446957) (lf 1117019164512288870) (lf 62126769446957) (lf 62126769446957)) (node (lf 121510330785941) (lf 9150548947436481200212) (lf 121510330785941) (lf 121510330785941)) (node (lf 131407411994799) (lf 1152998479011282956) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14832345243) (lf 3162479) (lf 14832345243) (lf 14832345243)) (node (lf 4362543157) (lf 8265006121918684200988) (lf 4362543157) (lf 4362543157)) (node (lf 53332555767837) (lf 1112511163147206668) (lf 53332555767837) (lf 53332555767837)) (node (lf 16712114405) (lf 891794095449096212) (lf 16712114405) (lf 16712114405))) (node (node (lf 1008911880453079192) (lf 1135014318951071772) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12953575583) (lf 7822284270745919422504) (lf 12953575583) (lf 12953575583)) (node (lf 8657838113) (lf 98417297195044) (lf 8657838113) (lf 8657838113)) (node (lf 2089087) (lf 8781388857392947822624) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9887797121271134789636) (lf 3326229) (lf 9445624775231123537968) (lf 9887797121271134789636)) (node (lf 3288702989) (lf 900827140743299136) (lf 3288702989) (lf 3288702989)) (node (lf 1925315) (lf 8265096207105371308084) (lf 1925315) (lf 1925315)) (node (lf 16846266603) (lf 8117234002149041668108) (lf 16846266603) (lf 16846266603))) (node (node (lf 1253401) (lf 3227975) (lf 1253401) (lf 1253401)) (node (lf 132504104607913) (lf 7896161310237346398232) (lf 132504104607913) (lf 132504104607913)) (node (lf 1108007568553853078) (lf 8412724221582542372950) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70926084186193) (lf 8707863078881247084556) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10551816850933027127318) (lf 3375481) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 16711688377) (lf 9298167905236374257692) (lf 16711688377) (lf 16711688377)) (node (lf 8265136760400524181660) (lf 81371847065620) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2089207) (lf 6051252716781923729434) (lf 2089207) (lf 2089207))) (node (node (lf 88253503491431971867082756) (lf 878304193193394216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11806492703664302850080) (lf 8855401018067335692328) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 59930162520133) (lf 96765009854512) (lf 59930162520133) (lf 59930162520133)) (node (lf 2105473) (lf 1153009474127560736) (lf 2105473) (lf 2105473)))) (node (node (node (lf 149536802865164) (lf 3309861) (lf 990900775847247940) (lf 149536802865164)) (node (lf 11611185293) (lf 1117002671837872200) (lf 11611185293) (lf 11611185293)) (node (lf 15906480269) (lf 7896161332227578953792) (lf 15906480269) (lf 15906480269)) (node (lf 139104396091627) (lf 6051252709085342334988) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10404368998033204142098) (lf 3227993) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363716797751741530148) (lf 7084306414808068325404) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 8120868889) (lf 9298240000213807661152) (lf 8120868889) (lf 8120868889)) (node (lf 1153054011731837104) (lf 6051252713483388846100) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1318945) (lf 3408255) (lf 1318945) (lf 1318945)) (node (lf 12550774941) (lf 8855392005370522796062) (lf 12550774941) (lf 12550774941)) (node (lf 105785658228184424395685918) (lf 98416626106394) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 16980598971) (lf 7305703371390492999706) (lf 16980598971) (lf 16980598971))) (node (node (lf 6641602578041397330052) (lf 878300894926897196) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197630113) (lf 9150449846254446313516) (lf 141300197630113) (lf 141300197630113)) (node (lf 134706081079461) (lf 16576544836) (lf 134706081079461) (lf 134706081079461)) (node (lf 70926889394241) (lf 8707863089876363362336) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 1597587) (lf 141304224555201) (lf 891802891542118436) (lf 1597587)) (node (lf 1333091880732508196) (lf 1026927929101942830) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 98531217821735768226848834) (lf 8486511174787770613804) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16711999689) (lf 122057803939920) (lf 16711999689) (lf 16711999689))) (node (node (lf 86321931657363) (lf 3506485) (lf 999907975236288582) (lf 86321931657363)) (node (lf 3288719405) (lf 1035951072684589152) (lf 3288719405) (lf 3288719405)) (node (lf 14430150867) (lf 9371909869724328706120) (lf 14430150867) (lf 14430150867)) (node (lf 69826572574767) (lf 792710505600253964) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10478164982626875818004) (lf 3457381) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 2023609) (lf 7379481341585722294300) (lf 2023609) (lf 2023609)) (node (lf 14832853147) (lf 1112485874379390988) (lf 14832853147) (lf 14832853147)) (node (lf 2007157) (lf 8117360107336654782484) (lf 2007157) (lf 2007157))) (node (node (lf 106113677910173) (lf 878297595318222876) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362592315) (lf 7084360464600666636328) (lf 4362592315) (lf 4362592315)) (node (lf 6510338081) (lf 1112510064977739808) (lf 6510338081) (lf 6510338081)) (node (lf 16980599005) (lf 8191345245313766752282) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 4764917767) (lf 3178765) (lf 891809487940780080) (lf 4764917767)) (node (lf 12416589993) (lf 1135014320561684532) (lf 12416589993) (lf 12416589993)) (node (lf 745551) (lf 8265096203806836424750) (lf 745551) (lf 745551)) (node (lf 1117019166727536808) (lf 1112519964743286878) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 7822230220957885309060) (lf 3440961) (lf 8707863122861712195676) (lf 7822230220957885309060)) (node (lf 7583703081) (lf 1135039060579942512) (lf 7583703081) (lf 7583703081)) (node (lf 1098999269653364884) (lf 9150593983432754987092) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9372026984762366017710) (lf 8707754992490189996044) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10805813389) (lf 3285391) (lf 10805813389) (lf 10805813389)) (node (lf 4362543145) (lf 8855337961075482624028) (lf 4362543145) (lf 4362543145)) (node (lf 105180088500219139439820828) (lf 1112519959240359948) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 16980549845) (lf 990873288056635412) (lf 16980549845) (lf 16980549845))) (node (node (lf 11208532131) (lf 878307491057238046) (lf 11208532131) (lf 11208532131)) (node (lf 17114325179) (lf 9298023796645367906344) (lf 17114325179) (lf 17114325179)) (node (lf 141302345490593) (lf 1112511164757819428) (lf 141302345490593) (lf 141302345490593)) (node (lf 115457138711704186634616894) (lf 792721500716531744) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 112161730035853) (lf 3244315) (lf 1071953475720052784) (lf 112161730035853)) (node (lf 7315234829) (lf 1026927930309902400) (lf 7315234829) (lf 7315234829)) (node (lf 5436448837) (lf 9298059835337991585850) (lf 5436448837) (lf 5436448837)) (node (lf 68727060930661) (lf 9445399575458545303564) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10268893333) (lf 3244363) (lf 10268893333) (lf 10268893333)) (node (lf 1080969475564880044) (lf 8412679151501408124952) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8120885333) (lf 9298167937122211463254) (lf 8120885333) (lf 8120885333)) (node (lf 13577380161132323242032) (lf 9445795892225754628108) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 10805829787) (lf 3473785) (lf 10805829787) (lf 10805829787)) (node (lf 1531963) (lf 9298194926834138529820) (lf 1531963) (lf 1531963)) (node (lf 9298167940976408625308) (lf 1062947928283119636) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 13872528070710259515448) (lf 720660608143589402) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 99517145063587) (lf 954855485616971816) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115691323553) (lf 9298167911833444024360) (lf 106115691323553) (lf 106115691323553)) (node (lf 64328745918501) (lf 999897535378866224) (lf 64328745918501) (lf 64328745918501)) (node (lf 70927023841345) (lf 8707755003485306273824) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 10134659219) (lf 3457321) (lf 1153030364848504900) (lf 10134659219)) (node (lf 1062946280693858444) (lf 963886881576763476) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449747535) (lf 8855401031261475225664) (lf 7449747535) (lf 7449747535)) (node (lf 132507057823917) (lf 720652911562194956) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 981871590655615122) (lf 3195229) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12416622757) (lf 8486258964412544385052) (lf 12416622757) (lf 12416622757)) (node (lf 8120770585) (lf 9298276032309361573990) (lf 8120770585) (lf 8120770585)) (node (lf 111830139851395718072385586) (lf 720657309608706068) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 53328528793629) (lf 3211649) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953493661) (lf 9298239963929923944478) (lf 12953493661) (lf 12953493661)) (node (lf 140202699612375) (lf 999897533902471194) (lf 140202699612375) (lf 140202699612375)) (node (lf 16846250171) (lf 8707655920994969059354) (lf 16846250171) (lf 16846250171))) (node (node (lf 8412526040113556504708) (lf 954870334929666092) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 581699) (lf 8265042159511796252716) (lf 581699) (lf 581699)) (node (lf 61029808136231) (lf 135804584968260) (lf 61029808136231) (lf 61029808136231)) (node (lf 70926084087873) (lf 9445795903220870905888) (lf 70926084087873) (lf 70926084087873)))))) (node (node (node (node (node (lf 155653) (lf 141304358969585) (lf 8117360116132747804708) (lf 155653)) (node (lf 6912598055) (lf 1035935128222482476) (lf 6912598055) (lf 6912598055)) (node (lf 1859779) (lf 8412670155297269645356) (lf 1859779) (lf 1859779)) (node (lf 16040911047) (lf 140754065293380) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161240211) (lf 3260715) (lf 140746078945348) (lf 14161240211)) (node (lf 11879702695) (lf 1117009268907638868) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 9371954901322555981888) (lf 16040714439) (lf 16040714439)) (node (lf 9298240007368016167116) (lf 9445453618654073847820) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 18143888236565) (lf 3162463) (lf 18143888236565) (lf 18143888236565)) (node (lf 16443154581) (lf 6420241642551826022428) (lf 16443154581) (lf 16443154581)) (node (lf 12691900407449651839000) (lf 98418102820912) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 2007219) (lf 6493992585651732906004) (lf 2007219) (lf 2007219))) (node (node (lf 53330676293663) (lf 878307490654584856) (lf 53330676293663) (lf 53330676293663)) (node (lf 12148121757) (lf 7084324435803647606824) (lf 12148121757) (lf 12148121757)) (node (lf 9371954918371161194654) (lf 806241101060374560) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70926889492573) (lf 990876586591420442) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 2483134469) (lf 9482770506747171700960) (lf 1062939679261327396) (lf 2483134469)) (node (lf 11342766245) (lf 1144021519413788718) (lf 11342766245) (lf 11342766245)) (node (lf 1035945575462789314) (lf 9298194935630231552044) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16175112361) (lf 135805658841168) (lf 16175112361) (lf 16175112361))) (node (node (lf 99516339658901) (lf 3473719) (lf 8781713137456840015942) (lf 99516339658901)) (node (lf 4362477615) (lf 1144037463741677664) (lf 4362477615) (lf 4362477615)) (node (lf 1744981) (lf 9298239987019668127816) (lf 1744981) (lf 1744981)) (node (lf 110620845065368920025317422) (lf 9445525676248111906828) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10805813403) (lf 3457383) (lf 10805813403) (lf 10805813403)) (node (lf 1564823) (lf 7379535384781250838556) (lf 1564823) (lf 1564823)) (node (lf 9224371956933029675162) (lf 891811141905858572) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389566565) (lf 891794094777991188) (lf 8389566565) (lf 8389566565))) (node (node (lf 106113677893785) (lf 954870333855924252) (lf 106113677893785) (lf 106113677893785)) (node (lf 4228341791) (lf 7084387486198430908456) (lf 4228341791) (lf 4228341791)) (node (lf 8657838173) (lf 1153057305031344160) (lf 8657838173) (lf 8657838173)) (node (lf 17249050861) (lf 6493992592248802672672) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 11275534468) (lf 3326221) (lf 1071953475719954480) (lf 11275534468)) (node (lf 1342104577880981538) (lf 1008913531397734458) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1679555) (lf 9298167915131978907694) (lf 1679555) (lf 1679555)) (node (lf 893035) (lf 5682263784414951669772) (lf 893035) (lf 893035))) (node (node (lf 10268893331) (lf 3195205) (lf 9445795937305731367006) (lf 10268893331)) (node (lf 132503030849709) (lf 1144052856904466556) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839151175) (lf 9298194957620464107604) (lf 5839151175) (lf 5839151175)) (node (lf 1974385) (lf 1062926485121794060) (lf 1974385) (lf 1974385))) (node (node (lf 14832345237) (lf 3482023) (lf 14832345237) (lf 14832345237)) (node (lf 8120639513) (lf 8855392004271011168284) (lf 8120639513) (lf 8120639513)) (node (lf 121510733455517) (lf 1112479277846396948) (lf 121510733455517) (lf 121510733455517)) (node (lf 9298276040562678857908) (lf 8191345242015231868948) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 55528894275619) (lf 1116999920575774750) (lf 55528894275619) (lf 55528894275619)) (node (lf 35737953509409) (lf 8486457129393218813992) (lf 35737953509409) (lf 35737953509409)) (node (lf 140752589668512) (lf 98418102403120) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304358887615) (lf 9445525687243228184608) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1687726) (lf 3490077) (lf 9445723854422925869104) (lf 1687726)) (node (lf 11068532859376786243596) (lf 1144021520621748288) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7315497029) (lf 9298113878533520130106) (lf 7315497029) (lf 7315497029)) (node (lf 59930162339885) (lf 7305604284502109274124) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 12416458905) (lf 3211601) (lf 12416458905) (lf 12416458905)) (node (lf 483379) (lf 8855464059666025971736) (lf 483379) (lf 483379)) (node (lf 5839069209) (lf 9150666042126304673878) (lf 5839069209) (lf 5839069209)) (node (lf 132507192107185) (lf 693635711039127572) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14966595743) (lf 3391869) (lf 14966595743) (lf 14966595743)) (node (lf 12953542837) (lf 9372062967922403770396) (lf 12953542837) (lf 12953542837)) (node (lf 69825498701855) (lf 806232304564568090) (lf 69825498701855) (lf 69825498701855)) (node (lf 8523849851) (lf 738675005847797786) (lf 8523849851) (lf 8523849851))) (node (node (lf 95119098552453) (lf 1035935127954047016) (lf 95119098552453) (lf 95119098552453)) (node (lf 17248559289) (lf 9372080988917983051816) (lf 17248559289) (lf 17248559289)) (node (lf 13134568224772871192612) (lf 1112519961656279088) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 70927023743041) (lf 1062937480238071840) (lf 70927023743041) (lf 70927023743041))))) (node (node (node (node (lf 286739) (lf 141304358904001) (lf 9445525689442251440164) (lf 286739)) (node (lf 11745419427) (lf 1135014320024813612) (lf 11745419427) (lf 11745419427)) (node (lf 97926681079912863791333380) (lf 9298113870836938735660) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175128805) (lf 1112511167039520838) (lf 16175128805) (lf 16175128805))) (node (node (lf 46731190542357) (lf 3506477) (lf 1153042459476590660) (lf 46731190542357)) (node (lf 16040468655) (lf 1026938375871692886) (lf 16040468655) (lf 16040468655)) (node (lf 1958095) (lf 9298276011418640646208) (lf 1958095) (lf 1958095)) (node (lf 9298226494919463764140) (lf 738667310071709708) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 51129237069845) (lf 3293535) (lf 51129237069845) (lf 51129237069845)) (node (lf 516135) (lf 7822194192156302082076) (lf 516135) (lf 516135)) (node (lf 6376087635) (lf 806229005090111500) (lf 6376087635) (lf 6376087635)) (node (lf 2056419) (lf 8191093040436098662420) (lf 2056419) (lf 2056419))) (node (node (lf 6509830173) (lf 1026927927625547800) (lf 6509830173) (lf 6509830173)) (node (lf 864793395117523100) (lf 9297933724652820332584) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 1843297) (lf 87968916733984) (lf 1843297) (lf 1843297)) (node (lf 14020088513050675347548) (lf 1153006175592677402) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4630814725) (lf 9482770504547611443392) (lf 8707854084876131860516) (lf 4630814725)) (node (lf 1384615) (lf 954870335466537012) (lf 1384615) (lf 1384615)) (node (lf 4899528773) (lf 9372062976718496792620) (lf 4899528773) (lf 4899528773)) (node (lf 16712081609) (lf 1112511168515915868) (lf 16712081609) (lf 16712081609))) (node (node (lf 117110136316053) (lf 3391803) (lf 1153042459476590672) (lf 117110136316053)) (node (lf 3288703017) (lf 1135032463510175844) (lf 3288703017) (lf 3288703017)) (node (lf 5704818709) (lf 8265105231896812109908) (lf 5704818709) (lf 5704818709)) (node (lf 132507192058031) (lf 999876089398984716) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 121506572230805) (lf 3244397) (lf 121506572230805) (lf 121506572230805)) (node (lf 2023575) (lf 9297996768450533867548) (lf 2023575) (lf 2023575)) (node (lf 51133398294557) (lf 990890333708189708) (lf 51133398294557) (lf 51133398294557)) (node (lf 7852564533) (lf 1062930883168206868) (lf 7852564533) (lf 7852564533))) (node (node (lf 864779649745649816) (lf 1035935127148740636) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 8523341855) (lf 9297996775047603634216) (lf 8523341855) (lf 8523341855)) (node (lf 70925010313249) (lf 135800692441124) (lf 70925010313249) (lf 70925010313249)) (node (lf 16980549853) (lf 8117306070738196004896) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 13423149208) (lf 3227925) (lf 8191246178216592326704) (lf 13423149208)) (node (lf 1342130966965370914) (lf 1116999922454822970) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1794255) (lf 9298276001523035996206) (lf 1794255) (lf 1794255)) (node (lf 1007723) (lf 666609715228344332) (lf 1007723) (lf 1007723))) (node (node (lf 14429642899) (lf 3342661) (lf 14429642899) (lf 14429642899)) (node (lf 106114751766697) (lf 7822176175558769311768) (lf 106114751766697) (lf 106114751766697)) (node (lf 1108007568553951430) (lf 9298276022413756923988) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 70926084202577) (lf 8707854071681992327180) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 18144022454295) (lf 3506547) (lf 18144022454295) (lf 18144022454295)) (node (lf 16711622837) (lf 8412724189696705167388) (lf 16711622837) (lf 16711622837)) (node (lf 121510330736797) (lf 135799618699284) (lf 121510330736797) (lf 121510330736797)) (node (lf 974951) (lf 9445732846229017837588) (lf 974951) (lf 974951))) (node (node (lf 55528894341157) (lf 878297596123529256) (lf 55528894341157) (lf 55528894341157)) (node (lf 11806492703664705568800) (lf 9371900844932887904296) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15369789603) (lf 1112497971423395888) (lf 15369789603) (lf 15369789603)) (node (lf 9445881521099733975230) (lf 999887084515262496) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 5436088333) (lf 3277089) (lf 8781713125362212110384) (lf 5436088333)) (node (lf 11879686285) (lf 1026930679290298440) (lf 11879686285) (lf 11879686285)) (node (lf 7315496973) (lf 9372080998813587701818) (lf 7315496973) (lf 7315496973)) (node (lf 110016824881924623630434348) (lf 8707556834106585333772) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 50031738724379) (lf 3342673) (lf 50031738724379) (lf 50031738724379)) (node (lf 1466515) (lf 6420223628153316507676) (lf 1466515) (lf 1466515)) (node (lf 6510256153) (lf 9298185957018279116896) (lf 6510256153) (lf 6510256153)) (node (lf 16175177905) (lf 8191048004439824875540) (lf 16175177905) (lf 16175177905))) (node (node (lf 14966579351) (lf 3539325) (lf 14966579351) (lf 14966579351)) (node (lf 12550840493) (lf 9371720695450234617886) (lf 12550840493) (lf 12550840493)) (node (lf 105785658228184424664186958) (lf 1112485875318915098) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8523833403) (lf 8707601877799440515098) (lf 8523833403) (lf 8523833403))) (node (node (lf 125905424130181) (lf 1135014319756378152) (lf 125905424130181) (lf 125905424130181)) (node (lf 106115288670369) (lf 7822257251347178405932) (lf 106115288670369) (lf 106115288670369)) (node (lf 130307497681061) (lf 135802974158916) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926889590849) (lf 8707854082677108604960) (lf 70926889590849) (lf 70926889590849))))) (node (node (node (node (lf 1335429) (lf 141304224751809) (lf 999889283538518052) (lf 1335429)) (node (lf 1384489) (lf 878307492130979886) (lf 1384489) (lf 1384489)) (node (lf 56630151028807) (lf 8855401020266358947884) (lf 56630151028807) (lf 56630151028807)) (node (lf 16712081639) (lf 1153057307581481030) (lf 16712081639) (lf 16712081639))) (node (node (lf 83418980732527781374738436) (lf 3391797) (lf 1071986461069115460) (lf 83418980732527781374738436)) (node (lf 1450033) (lf 1135024766928781398) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298487368) (lf 8855392028460266979400) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 69826572574827) (lf 8781388846397831544844) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 51129505521677) (lf 3375461) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564857) (lf 9150359765465805717532) (lf 1564857) (lf 1564857)) (node (lf 14967087323) (lf 806234502648332300) (lf 14967087323) (lf 14967087323)) (node (lf 1859763) (lf 792714902841458708) (lf 1859763) (lf 1859763))) (node (node (lf 6510092321) (lf 1144021517937393688) (lf 6510092321) (lf 6510092321)) (node (lf 1135009372759752860) (lf 9297942731852075089960) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 53332690051105) (lf 98417028759584) (lf 53332690051105) (lf 53332690051105)) (node (lf 17249050875) (lf 1062934181703188506) (lf 17249050875) (lf 17249050875)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 9445732855025110859812) (lf 10000375941)) (node (lf 12416524453) (lf 1035935128759353396) (lf 12416524453) (lf 12416524453)) (node (lf 647245) (lf 9297996778346138517550) (lf 647245) (lf 647245)) (node (lf 1117024664420122824) (lf 1062971569863491678) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 7822230220957885309074) (lf 3350935) (lf 1071986461069115472) (lf 7822230220957885309074)) (node (lf 7583703085) (lf 1135033563021803622) (lf 7583703085) (lf 7583703085)) (node (lf 134705007206549) (lf 9371909876321398472788) (lf 134705007206549) (lf 134705007206549)) (node (lf 140203773485231) (lf 891789697402585100) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 88521223348365) (lf 3211631) (lf 88521223348365) (lf 88521223348365)) (node (lf 3825639465) (lf 8855301932278463594524) (lf 3825639465) (lf 3825639465)) (node (lf 68725987057693) (lf 1062947927746248716) (lf 68725987057693) (lf 68725987057693)) (node (lf 16712114389) (lf 8117459186528457113620) (lf 16712114389) (lf 16712114389))) (node (node (lf 1008911880453062808) (lf 1144021518205829148) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 17114341567) (lf 8265006128515753967656) (lf 17114341567) (lf 17114341567)) (node (lf 70925010214945) (lf 90167940087844) (lf 70925010214945) (lf 70925010214945)) (node (lf 70927023726687) (lf 9445471644047699640352) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 94568470126724) (lf 3490073) (lf 990888681219424304) (lf 94568470126724)) (node (lf 7315267629) (lf 954870336271843392) (lf 7315267629) (lf 7315267629)) (node (lf 1925339) (lf 8265105214304626065460) (lf 1925339) (lf 1925339)) (node (lf 16846282987) (lf 8191020978444014092300) (lf 16846282987) (lf 16846282987))) (node (node (lf 2214797333) (lf 3260743) (lf 2214797333) (lf 2214797333)) (node (lf 864788446912544936) (lf 8265096191712208519192) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 9076798001593970114710) (lf 8486511197877514797142) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926084186161) (lf 8781650055176219508748) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 86441664369572614550798358) (lf 3408249) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12416524441) (lf 9371954881531346681884) (lf 12416524441) (lf 12416524441)) (node (lf 9298167940976811344028) (lf 135799618797588) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2023655) (lf 6493974574551758274586) (lf 2023655) (lf 2023655))) (node (node (lf 88255274378863047984037892) (lf 864783491928686632) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575601) (lf 9150548923247225389096) (lf 12953575601) (lf 12953575601)) (node (lf 59930162520101) (lf 135801497845808) (lf 59930162520101) (lf 59930162520101)) (node (lf 70927023841401) (lf 891800692518862880) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 149538950479904) (lf 3375401) (lf 999907975236206660) (lf 149538950479904)) (node (lf 15906218149) (lf 1135017070347386952) (lf 15906218149) (lf 15906218149)) (node (lf 1695823) (lf 8855392024062220468288) (lf 1695823) (lf 1695823)) (node (lf 132507057873069) (lf 6493974566855176880140) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10404369013426366930962) (lf 3277145) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 11363716797751741530132) (lf 7379454319987958022172) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8120967241) (lf 9372026976508780085344) (lf 8120967241) (lf 8120967241)) (node (lf 1007733) (lf 6493974571253223391252) (lf 1007733) (lf 1007733))) (node (node (lf 18144022470681) (lf 3441023) (lf 18144022470681) (lf 18144022470681)) (node (lf 16980074669) (lf 9298113863140357341214) (lf 16980074669) (lf 16980074669)) (node (lf 140202833862871) (lf 135800021450778) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114816747) (lf 792718202181648410) (lf 17114816747) (lf 17114816747))) (node (node (lf 8412526040113757855906) (lf 878304193461829676) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9445602264933327044768) (lf 9298023798844391161900) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1099008066820260004) (lf 120958292295748) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 70926621089889) (lf 8781650066171335786528) (lf 70926621089889) (lf 70926621089889))))) (node (node (node (node (lf 1597603) (lf 141303956250849) (lf 8707755005684329529380) (lf 1597603)) (node (lf 1333096278779019300) (lf 1035935128356700206) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 98530627489893313900199942) (lf 8855446056262632734764) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16711999657) (lf 135804584968272) (lf 16711999657) (lf 16711999657))) (node (node (lf 99516071190675) (lf 3522869) (lf 1062958370958999622) (lf 99516071190675)) (node (lf 62125695688749) (lf 1080987063388209219) (lf 62125695688749) (lf 62125695688749)) (node (lf 14295916691) (lf 8855446071655795523656) (lf 14295916691) (lf 14295916691)) (node (lf 69826438324327) (lf 8117360102938608271372) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10478164982626875817996) (lf 3539301) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1564851) (lf 7822203199355556839452) (lf 1564851) (lf 1564851)) (node (lf 16846151899) (lf 76970377764876) (lf 16846151899) (lf 16846151899)) (node (lf 8389599349) (lf 8191147083631627206676) (lf 8389599349) (lf 8389599349))) (node (node (lf 123705863954589) (lf 878300893853155356) (lf 123705863954589) (lf 123705863954589)) (node (lf 4362592303) (lf 8264952085320225423400) (lf 4362592303) (lf 4362592303)) (node (lf 70925010329681) (lf 999887084515123232) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224719085) (lf 8707854079378573721626) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4765048839) (lf 3195149) (lf 96762392510512) (lf 4765048839)) (node (lf 12416589993) (lf 1144021519816441908) (lf 12416589993) (lf 12416589993)) (node (lf 876623) (lf 8412670156396781273134) (lf 876623) (lf 876623)) (node (lf 1117024664419893416) (lf 1153057309192093790) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 1237015) (lf 3473729) (lf 8781650099156684619868) (lf 1237015)) (node (lf 7583834161) (lf 1144046255204073539) (lf 7583834161) (lf 7583834161)) (node (lf 134154714497172) (lf 9298167936022699835476) (lf 134154714497172) (lf 134154714497172)) (node (lf 8855513644349823500462) (lf 8781541968785162420236) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 121506840682637) (lf 3309935) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362543129) (lf 9298059818845317169180) (lf 4362543129) (lf 4362543129)) (node (lf 105181121531399715726917660) (lf 1153019920293822476) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 16980549813) (lf 999880487445594132) (lf 16980549813) (lf 16980549813))) (node (node (lf 15235063971) (lf 900827138461597726) (lf 15235063971) (lf 15235063971)) (node (lf 12819226783) (lf 9371810772940340330536) (lf 12819226783) (lf 12819226783)) (node (lf 141302345474209) (lf 1112518861339328548) (lf 141302345474209) (lf 141302345474209)) (node (lf 115457101795695841518534718) (lf 8117360113933724549152) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 918828892453707908) (lf 3277083) (lf 1153018270220681264) (lf 918828892453707908)) (node (lf 26941055082509) (lf 1035935129564659776) (lf 26941055082509) (lf 26941055082509)) (node (lf 6241787981) (lf 9371846811632964010042) (lf 6241787981) (lf 6241787981)) (node (lf 62129722662957) (lf 5903651734897633214476) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10805780631) (lf 3260747) (lf 10805780631) (lf 10805780631)) (node (lf 1080969475564880040) (lf 8855401009271242670104) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 5839167513) (lf 9371954913417183887446) (lf 5839167513) (lf 5839167513)) (node (lf 13577380161132323012656) (lf 9445804899425009385484) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 105014166282395) (lf 3539321) (lf 105014166282395) (lf 105014166282395)) (node (lf 11585104751532957909018) (lf 9150666010240467468316) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1826911) (lf 1112518860265586708) (lf 1826911) (lf 1826911)) (node (lf 17249018101) (lf 8117288053041151606810) (lf 17249018101) (lf 17249018101))) (node (node (lf 125905424130211) (lf 954870334661230632) (lf 125905424130211) (lf 125905424130211)) (node (lf 141300197744817) (lf 9298194933431208296488) (lf 141300197744817) (lf 141300197744817)) (node (lf 59930162274341) (lf 1112511165563125808) (lf 59930162274341) (lf 59930162274341)) (node (lf 70927023808625) (lf 8781541979780278698016) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 10403094675) (lf 3522857) (lf 120952453726276) (lf 10403094675)) (node (lf 1433647) (lf 1008922877850550356) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 9371909865326282195008) (lf 6375989319) (lf 6375989319)) (node (lf 139104396091565) (lf 8117288045344570212364) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 981886983952629915) (lf 3244381) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12416622741) (lf 8855193845887406506012) (lf 12416622741) (lf 12416622741)) (node (lf 12691900407449786155080) (lf 9298276037806919712880) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 2023669) (lf 8117288049742616723476) (lf 2023669) (lf 2023669))) (node (node (lf 2214846489) (lf 878287699444989976) (lf 2214846489) (lf 2214846489)) (node (lf 16980123829) (lf 9372080983420424912926) (lf 16980123829) (lf 16980123829)) (node (lf 122610245099679) (lf 1112511164086730778) (lf 122610245099679) (lf 122610245099679)) (node (lf 16846119099) (lf 8781442897289941483546) (lf 16846119099) (lf 16846119099))) (node (node (lf 8412526040113757855876) (lf 963877534184423468) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 680003) (lf 8412616112101741101100) (lf 680003) (lf 680003)) (node (lf 13208400242012121219110) (lf 129754385449028) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 116061638510497148659695712) (lf 9445804910420125663264) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))))) (node (node (node (node (node (lf 286725) (lf 141304358969569) (lf 8191147092427720228900) (lf 286725)) (node (lf 11342766243) (lf 1080958476085649452) (lf 11342766243) (lf 11342766243)) (node (lf 55531042054213) (lf 8486457131592242069548) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911015) (lf 108863664291910) (lf 16040911015) (lf 16040911015))) (node (node (lf 7748434236364146507923) (lf 3309867) (lf 999920069864292420) (lf 7748434236364146507923)) (node (lf 131403519221927) (lf 1135023667417153620) (lf 131403519221927) (lf 131403519221927)) (node (lf 1695943) (lf 9150666030031676768320) (lf 1695943) (lf 1695943)) (node (lf 9298240007368016167084) (lf 6493992581253686394892) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 18143888236557) (lf 3211615) (lf 18143888236557) (lf 18143888236557)) (node (lf 9002839869819446395028) (lf 6862963500321660567580) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1794139) (lf 16576446515) (lf 1794139) (lf 1794139)) (node (lf 2056439) (lf 738671707312914452) (lf 2056439) (lf 2056439))) (node (node (lf 2214830105) (lf 900827138058944536) (lf 2214830105) (lf 2214830105)) (node (lf 16980025517) (lf 7822194198753371848744) (lf 16980025517) (lf 16980025517)) (node (lf 9371954918371161129118) (lf 1112485875721568288) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 14020102025499227619436) (lf 999883785980379162) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 4630618117) (lf 9482770506747171700928) (lf 1071946878650286116) (lf 4630618117)) (node (lf 11342766245) (lf 878304193998700596) (lf 11342766245) (lf 11342766245)) (node (lf 1035945575865442498) (lf 9298239971626505338924) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16711983305) (lf 140749501890640) (lf 16711983305) (lf 16711983305))) (node (node (lf 117108525703317) (lf 3506487) (lf 999920069864292432) (lf 117108525703317)) (node (lf 62126769446959) (lf 1035953271707844708) (lf 62126769446959) (lf 62126769446959)) (node (lf 5704933397) (lf 9372026963314640552008) (lf 5704933397) (lf 5704933397)) (node (lf 110621361578709332567638062) (lf 891789696731480076) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 121506840682651) (lf 3539303) (lf 121506840682651) (lf 121506840682651)) (node (lf 2023615) (lf 7822257242551085383708) (lf 2023615) (lf 2023615)) (node (lf 1810525) (lf 1112497969007476748) (lf 1810525) (lf 1810525)) (node (lf 8389566549) (lf 81369229721620) (lf 8389566549) (lf 8389566549))) (node (node (lf 123705863938201) (lf 963877533110681628) (lf 123705863938201) (lf 123705863938201)) (node (lf 8523341883) (lf 7822257249148155150376) (lf 8523341883) (lf 8523341883)) (node (lf 6510321697) (lf 806241101328810020) (lf 6510321697) (lf 6510321697)) (node (lf 17249050845) (lf 738678304382681120) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 13423018116) (lf 3440913) (lf 1153018270220582960) (lf 13423018116)) (node (lf 1342130966160048162) (lf 1026927929907249210) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1794253) (lf 9298194936729743179822) (lf 1794253) (lf 1794253)) (node (lf 8255299691) (lf 5903624713299868942348) (lf 8255299691) (lf 8255299691))) (node (node (lf 10671562903) (lf 3227973) (lf 10671562903) (lf 10671562903)) (node (lf 106114751783081) (lf 6198817661073102192664) (lf 106114751783081) (lf 106114751783081)) (node (lf 6376054855) (lf 9150666041026793046100) (lf 6376054855) (lf 6376054855)) (node (lf 70926084202605) (lf 1071933684510752780) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 14832345229) (lf 3359091) (lf 14832345229) (lf 14832345229)) (node (lf 12953526453) (lf 9150539909450900865052) (lf 12953526453) (lf 12953526453)) (node (lf 139103322218709) (lf 806241100255068180) (lf 139103322218709) (lf 139103322218709)) (node (lf 2023543) (lf 8707854076080038838292) (lf 2023543) (lf 2023543))) (node (node (lf 29140078370853) (lf 1135014319085289502) (lf 29140078370853) (lf 29140078370853)) (node (lf 70922862469153) (lf 8855392010868080934952) (lf 70922862469153) (lf 70922862469153)) (node (lf 140752589652128) (lf 96765009756208) (lf 140752589652128) (lf 140752589652128)) (node (lf 140203773386943) (lf 891800691847757856) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 13825851550) (lf 3359007) (lf 8707863098672456384560) (lf 13825851550)) (node (lf 11879686309) (lf 954873085252239432) (lf 11879686309) (lf 11879686309)) (node (lf 5167947789) (lf 9298194943326812946490) (lf 5167947789) (lf 5167947789)) (node (lf 110016824881924623630630988) (lf 693631313797922828) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 828750302635278484) (lf 3244369) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1482931) (lf 6346391615862070296604) (lf 1482931) (lf 1482931)) (node (lf 8120885273) (lf 9372026971011221946454) (lf 8120885273) (lf 8120885273)) (node (lf 17248952559) (lf 7305604288900155785236) (lf 17248952559) (lf 17248952559))) (node (node (lf 10671579287) (lf 3416479) (lf 10671579287) (lf 10671579287)) (node (lf 12953542829) (lf 9372080982320913285148) (lf 12953542829) (lf 12953542829)) (node (lf 69825364451415) (lf 1112477079225761818) (lf 69825364451415) (lf 69825364451415)) (node (lf 8389615707) (lf 738675006653104154) (lf 8389615707) (lf 8389615707))) (node (node (lf 125905692598437) (lf 1080971124227833896) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953460897) (lf 7822203208151649861676) (lf 12953460897) (lf 12953460897)) (node (lf 13134604253569890156580) (lf 1153019922709741616) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 70927023611969) (lf 1071944679627030560) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 548883) (lf 141304358772929) (lf 891802890871013412) (lf 548883)) (node (lf 15503515811) (lf 1144021519279570988) (lf 15503515811) (lf 15503515811)) (node (lf 97926681115941660810297348) (lf 9371900847131911159852) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16711999717) (lf 1062958375723958342) (lf 16711999717) (lf 16711999717))) (node (node (lf 46732801155093) (lf 3440943) (lf 1062971565098647620) (lf 46732801155093)) (node (lf 16040452263) (lf 1035945575126450262) (lf 16040452263) (lf 16040452263)) (node (lf 6510223433) (lf 9372062987713613070400) (lf 6510223433) (lf 6510223433)) (node (lf 9298240007367613317292) (lf 8117306059743079727116) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 51129237069837) (lf 3318163) (lf 51129237069837) (lf 51129237069837)) (node (lf 319511) (lf 8264916049926136627228) (lf 319511) (lf 319511)) (node (lf 8255168603) (lf 1112473779751305228) (lf 8255168603) (lf 8255168603)) (node (lf 2056403) (lf 8707601874500905631764) (lf 2056403) (lf 2056403))) (node (node (lf 4362346521) (lf 1080971123154092056) (lf 4362346521) (lf 4362346521)) (node (lf 1135012671697354924) (lf 9371720700947792756776) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 6510338141) (lf 135800424005664) (lf 6510338141) (lf 6510338141)) (node (lf 14020102025498824900700) (lf 891797393983979546) (lf 14020102025498824900700) (lf 14020102025498824900700)))) (node (node (node (lf 1155205) (lf 9482761497348356702400) (lf 8781641061171104284708) (lf 1155205)) (node (lf 101716705222821) (lf 963877534721294388) (lf 101716705222821) (lf 101716705222821)) (node (lf 5436416071) (lf 9372080991117006307372) (lf 5436416071) (lf 5436416071)) (node (lf 16712081577) (lf 1062970470351863900) (lf 16712081577) (lf 16712081577))) (node (node (lf 117110136348821) (lf 3440955) (lf 1062971565098647632) (lf 117110136348821)) (node (lf 62125695672361) (lf 1144039662764933220) (lf 62125695672361) (lf 62125695672361)) (node (lf 7852433429) (lf 8412679184486756958292) (lf 7852433429) (lf 7852433429)) (node (lf 140203907735727) (lf 1062926485121695756) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10537361549) (lf 3260781) (lf 10537361549) (lf 10537361549)) (node (lf 9076653869361316282518) (lf 9371783744745506291740) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725718605853) (lf 1112510063635562508) (lf 68725718605853) (lf 68725718605853)) (node (lf 7852433461) (lf 1071938082557165588) (lf 7852433461) (lf 7852433461))) (node (node (lf 1008894837821505688) (lf 1080971123422527516) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12953575611) (lf 9371783751342576058408) (lf 12953575611) (lf 12953575611)) (node (lf 8657838161) (lf 891811143516471332) (lf 8657838161) (lf 8657838161)) (node (lf 16980484317) (lf 8191093047033168429088) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1155085) (lf 3277077) (lf 8707755012281399296048) (lf 1155085)) (node (lf 1417261) (lf 1135014320964337722) (lf 1417261) (lf 1417261)) (node (lf 1925327) (lf 9372080992216517935150) (lf 1925327) (lf 1925327)) (node (lf 16040960235) (lf 7305577262904345001996) (lf 16040960235) (lf 16040960235))) (node (node (lf 14429708439) (lf 3162439) (lf 14429708439) (lf 14429708439)) (node (lf 132503030833321) (lf 8412490000317058220056) (lf 132503030833321) (lf 132503030833321)) (node (lf 1108007568553951382) (lf 9372062998708729348180) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 70926084202545) (lf 8781641047976964751372) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 52229017165851) (lf 3539315) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953526441) (lf 8855446047466539712540) (lf 12953526441) (lf 12953526441)) (node (lf 139103053717661) (lf 81369229582356) (lf 139103053717661) (lf 139103053717661)) (node (lf 974935) (lf 8781713109969049321492) (lf 974935) (lf 974935))) (node (node (lf 55528357404677) (lf 810740296400142376) (lf 55528357404677) (lf 55528357404677)) (node (lf 11806492703664705503264) (lf 8265105207707556298792) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 15504007331) (lf 96762392371248) (lf 15504007331) (lf 15504007331)) (node (lf 9445881518900173848766) (lf 1062937480237973536) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 5436219405) (lf 3326241) (lf 9445795912016963928112) (lf 5436219405)) (node (lf 15906250925) (lf 1035937878545055816) (lf 15906250925) (lf 15906250925)) (node (lf 15906611405) (lf 8265042170506912530496) (lf 15906611405) (lf 15906611405)) (node (lf 110016824868412175078228012) (lf 8781343810401557757964) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 32437673615379) (lf 3178841) (lf 32437673615379) (lf 32437673615379)) (node (lf 1482805) (lf 6641584557038233780252) (lf 1482805) (lf 1482805)) (node (lf 8120868937) (lf 8855473106447699329120) (lf 8120868937) (lf 8120868937)) (node (lf 141303419347121) (lf 8707556838504631844884) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14966841503) (lf 3359103) (lf 14966841503) (lf 14966841503)) (node (lf 12550840477) (lf 9297942726354516951070) (lf 12550840477) (lf 12550840477)) (node (lf 105784551419033653416149022) (lf 98416626008090) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17114833147) (lf 8781388854094412939290) (lf 17114833147) (lf 17114833147))) (node (node (lf 125906229502117) (lf 1144021519011135528) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197695665) (lf 9297996777246626889772) (lf 141300197695665) (lf 141300197695665)) (node (lf 16443613413) (lf 5369266227) (lf 16443613413) (lf 16443613413)) (node (lf 70926889525345) (lf 8781641058972081029152) (lf 70926889525345) (lf 70926889525345))))) (node (node (node (node (lf 1597573) (lf 141304224686305) (lf 1062939679261229092) (lf 1597573)) (node (lf 10920724719606218145828) (lf 954870335063883822) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 56630687899719) (lf 9371909854331165917228) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175128777) (lf 120958292295760) (lf 16175128777) (lf 16175128777))) (node (node (lf 83418980840614172431630340) (lf 3424565) (lf 1153051255569743940) (lf 83418980840614172431630340)) (node (lf 26941189365801) (lf 1144031966183538774) (lf 26941189365801) (lf 26941189365801)) (node (lf 5839167571) (lf 9371900862525073948744) (lf 5839167571) (lf 5839167571)) (node (lf 69826572574823) (lf 792710504794947596) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 51129237020685) (lf 3391845) (lf 51129237020685) (lf 51129237020685)) (node (lf 1515687) (lf 9297933718055750565916) (lf 1515687) (lf 1515687)) (node (lf 14832853203) (lf 1112479277309526028) (lf 14832853203) (lf 14832853203)) (node (lf 1728691) (lf 7305703368091958116372) (lf 1728691) (lf 1728691))) (node (node (lf 87046201075363972919820312) (lf 878294296783290396) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 1135012671294636188) (lf 9371729708147047514152) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 6510338129) (lf 135800424103968) (lf 6510338129) (lf 6510338129)) (node (lf 139105067180253) (lf 1071941381092147226) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 11074117765) (lf 3547567) (lf 8781713118765142343716) (lf 11074117765)) (node (lf 12416524453) (lf 1080971125033140276) (lf 12416524453) (lf 12416524453)) (node (lf 745549) (lf 8265006131814288850990) (lf 745549) (lf 745549)) (node (lf 1117024664420122792) (lf 1112518865231642718) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 7822230218758660702340) (lf 3375425) (lf 1153051255569743952) (lf 7822230218758660702340)) (node (lf 4362477609) (lf 1144040762276560998) (lf 4362477609) (lf 4362477609)) (node (lf 134155184283858) (lf 8412724220483030745172) (lf 134155184283858) (lf 134155184283858)) (node (lf 140203773452463) (lf 8117459182130410602508) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10805813397) (lf 3244399) (lf 10805813397) (lf 10805813397)) (node (lf 3825639449) (lf 7822320292945868685340) (lf 3825639449) (lf 3825639449)) (node (lf 68725718556701) (lf 1112518859728715788) (lf 68725718556701) (lf 68725718556701)) (node (lf 16712114357) (lf 8707754996888236507156) (lf 16712114357) (lf 16712114357))) (node (node (lf 1335331) (lf 878294296917508126) (lf 1335331) (lf 1335331)) (node (lf 12819325103) (lf 8855301938875533361192) (lf 12819325103) (lf 12819325103)) (node (lf 141302345490653) (lf 135800692539428) (lf 141302345490653) (lf 141302345490653)) (node (lf 115457138711704186634747998) (lf 792721499911225376) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 112160656171140) (lf 3162395) (lf 999895880608383024) (lf 112160656171140)) (node (lf 3020201997) (lf 963877535526600768) (lf 3020201997) (lf 3020201997)) (node (lf 1053962173398220994) (lf 8855446060660679245876) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1941613) (lf 8707529812508821061644) (lf 1941613) (lf 1941613))) (node (node (lf 10330428900450345598996) (lf 3162443) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8855301943827497320616) (lf 9150539907251877609496) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6510272597) (lf 8855446079352376918102) (lf 6510272597) (lf 6510272597)) (node (lf 62129722499121) (lf 9445732841830971326476) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10551960982613844549654) (lf 3424633) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 16711622825) (lf 9298185919634883772444) (lf 16711622825) (lf 16711622825)) (node (lf 9298167940976811278492) (lf 990890334245060628) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2023639) (lf 720660607338283034) (lf 2023639) (lf 2023639))) (node (node (lf 88255274414894044026257412) (lf 878307491728326696) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575585) (lf 8855446054063609479208) (lf 12953575585) (lf 12953575585)) (node (lf 55531981545509) (lf 990890336124108848) (lf 55531981545509) (lf 55531981545509)) (node (lf 70927023841393) (lf 8117459193125526880288) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 1204243) (lf 3408169) (lf 1062958370958917700) (lf 1204243)) (node (lf 130303739076749) (lf 1144024264971190339) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465223) (lf 9298113881832055013440) (lf 5436465223) (lf 5436465223)) (node (lf 130307900350637) (lf 720652910756888588) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 102815008792731) (lf 3490139) (lf 102815008792731) (lf 102815008792731)) (node (lf 93091568007182266614972436) (lf 7822176177757792567324) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6510157849) (lf 9298276029010826690656) (lf 6510157849) (lf 6510157849)) (node (lf 958563) (lf 720657308803399700) (lf 958563) (lf 958563))) (node (node (lf 2214846493) (lf 3473791) (lf 2214846493) (lf 2214846493)) (node (lf 16980074653) (lf 8855446048566051340318) (lf 16980074653) (lf 16980074653)) (node (lf 123710025162911) (lf 990890334647713818) (lf 123710025162911) (lf 123710025162911)) (node (lf 17114816731) (lf 8117360110635189665818) (lf 17114816731) (lf 17114816731))) (node (node (lf 8412490009117514285188) (lf 878307491996762156) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1597507) (lf 9371810775139363586092) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 135804450734148) (lf 1892455) (lf 1892455)) (node (lf 70926621089857) (lf 9445732852826087604256) (lf 70926621089857) (lf 70926621089857))))) (node (node (node (node (lf 106663500726404) (lf 141303956250817) (lf 8781541981979301953572) (lf 106663500726404)) (node (lf 1333096279248805926) (lf 1080971124630487086) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 127008023060679) (lf 9298167914032467279916) (lf 127008023060679) (lf 127008023060679)) (node (lf 15503794345) (lf 129754385449040) (lf 15503794345) (lf 15503794345))) (node (node (lf 117108257235091) (lf 3359031) (lf 1071965570347958342) (lf 117108257235091)) (node (lf 35737416622121) (lf 1080987068958376032) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698602707) (lf 9371954905720602493000) (lf 14698602707) (lf 14698602707)) (node (lf 69826438291535) (lf 8191147079233580695564) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10478164982626875768844) (lf 3359079) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1466535) (lf 8855220867485170778140) (lf 1466535) (lf 1466535)) (node (lf 14967070875) (lf 98415686483980) (lf 14967070875) (lf 14967070875)) (node (lf 8121131109) (lf 8707655917696434176020) (lf 8121131109) (lf 8121131109))) (node (node (lf 106113677910169) (lf 878304192388087836) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362592287) (lf 9150395800859894513704) (lf 4362592287) (lf 4362592287)) (node (lf 53332689952801) (lf 1062947929088426016) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304224719069) (lf 8707863086577828479002) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 11342651525) (lf 3244301) (lf 990888681219326000) (lf 11342651525)) (node (lf 1450153) (lf 878307492936286266) (lf 1450153) (lf 1450153)) (node (lf 876635) (lf 8855392014166615818286) (lf 876635) (lf 876635)) (node (lf 1117024664285675688) (lf 1071986465699643500) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 2080579607) (lf 3522881) (lf 9445732885811436437596) (lf 2080579607)) (node (lf 91882494649641645491191848) (lf 1144046259834699888) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1098999269653364884) (lf 9371954912317672259668) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9372026984762365821102) (lf 9445624755439914237964) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14832378013) (lf 3342703) (lf 14832378013) (lf 14832378013)) (node (lf 8120705081) (lf 9371846795140289593372) (lf 8120705081) (lf 8120705081)) (node (lf 105181121517887267174711324) (lf 1153057303689166860) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 16443547861) (lf 1062930883168305172) (lf 16443547861) (lf 16443547861))) (node (node (lf 15235080355) (lf 954870333990141982) (lf 15235080355) (lf 15235080355)) (node (lf 17114325167) (lf 9371846801737359360040) (lf 17114325167) (lf 17114325167)) (node (lf 140752589668572) (lf 1071955128611618852) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304358985967) (lf 8191147090228696973344) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 13892968607) (lf 3293467) (lf 8191345257408394657840) (lf 13892968607)) (node (lf 59926672416805) (lf 1080971125838446656) (lf 59926672416805) (lf 59926672416805)) (node (lf 7315529805) (lf 7896161328929044070458) (lf 7315529805) (lf 7315529805)) (node (lf 68727060930605) (lf 6051225687487578062860) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10805780629) (lf 3293515) (lf 10805780629) (lf 10805780629)) (node (lf 1080969475564863656) (lf 9150548914451132366872) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8120967255) (lf 8855464093750886432854) (lf 8120967255) (lf 8120967255)) (node (lf 13577380161132188794928) (lf 5903651739295679725588) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 122606352326811) (lf 3187075) (lf 122606352326811) (lf 122606352326811)) (node (lf 12819325083) (lf 9298239962830412316700) (lf 12819325083) (lf 12819325083)) (node (lf 69825498701915) (lf 1071955127537877012) (lf 69825498701915) (lf 69825498701915)) (node (lf 17249018041) (lf 8707583863400931000346) (lf 17249018041) (lf 17249018041))) (node (node (lf 125905692565667) (lf 963877533915988008) (lf 125905692565667) (lf 125905692565667)) (node (lf 141300197744801) (lf 9298239969427482083368) (lf 141300197744801) (lf 141300197744801)) (node (lf 64328208785445) (lf 1062947930162167856) (lf 64328208785445) (lf 64328208785445)) (node (lf 70927023808609) (lf 9445624766435030515744) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 14161191059) (lf 3162411) (lf 122052099571780) (lf 14161191059)) (node (lf 7449485359) (lf 1026937276360065108) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 8855446067257749012544) (lf 7449731143) (lf 7449731143)) (node (lf 132507057627309) (lf 8191075021639542636556) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 981886983818403986) (lf 3277149) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 101716973625493) (lf 9150341751067296202780) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691792315561036808216) (lf 9372063014101892137072) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 2056437) (lf 8191075026037589147668) (lf 2056437) (lf 2056437))) (node (node (lf 35736342749209) (lf 878294296514854936) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953428125) (lf 6420241649148895789096) (lf 12953428125) (lf 12953428125)) (node (lf 140202699579551) (lf 1062947928685772826) (lf 140202699579551) (lf 140202699579551)) (node (lf 9372081034554964132026) (lf 9445525683944693301274) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1368103) (lf 1008900880973979692) (lf 1368103) (lf 1368103)) (node (lf 811075) (lf 9150485875051465343020) (lf 811075) (lf 811075)) (node (lf 13208400238163494748198) (lf 135805524607044) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 141304359002353) (lf 792723698934480932) (lf 141304359002353) (lf 141304359002353)))))) (node (node (node (node (node (lf 155655) (lf 141304358969537) (lf 8707655926492527198244) (lf 155655)) (node (lf 11745435815) (lf 1080971124496269356) (lf 11745435815) (lf 11745435815)) (node (lf 97926681115943860034904130) (lf 8855392013067104190508) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15503777959) (lf 135802974240838) (lf 15503777959) (lf 15503777959))) (node (node (lf 1220629) (lf 3326251) (lf 1062970465587003460) (lf 1220629)) (node (lf 12819243183) (lf 1144030866671910996) (lf 12819243183) (lf 12819243183)) (node (lf 16040845519) (lf 9298239982621621616704) (lf 16040845519) (lf 16040845519)) (node (lf 8855504637150434525356) (lf 738667309266403340) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 51129505521691) (lf 3244383) (lf 51129505521691) (lf 51129505521691)) (node (lf 516153) (lf 7084324429206577840156) (lf 516153) (lf 516153)) (node (lf 6376104027) (lf 806225706555179020) (lf 6376104027) (lf 6376104027)) (node (lf 2023651) (lf 738671708118220820) (lf 2023651) (lf 2023651))) (node (node (lf 35736342732825) (lf 954870333587488792) (lf 35736342732825) (lf 35736342732825)) (node (lf 16980025501) (lf 8264916056523206393896) (lf 16980025501) (lf 16980025501)) (node (lf 9371954918370892693662) (lf 87965494042656) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 14020102025499227619420) (lf 1062934181703090202) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 2483200005) (lf 9482770506747171569856) (lf 1153011673150914596) (lf 2483200005)) (node (lf 11879653543) (lf 878307492533633076) (lf 11879653543) (lf 11879653543)) (node (lf 1646665) (lf 9372026947921477763116) (lf 1646665) (lf 1646665)) (node (lf 16711983273) (lf 140754065293392) (lf 16711983273) (lf 16711983273))) (node (node (lf 99516071190661) (lf 3522871) (lf 1062970465587003472) (lf 99516071190661)) (node (lf 7583703087) (lf 1080989267981631588) (lf 7583703087) (lf 7583703087)) (node (lf 6241820741) (lf 9372062992111659581512) (lf 6241820741) (lf 6241820741)) (node (lf 132507192090799) (lf 76971183210508) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 86322065875085) (lf 3178861) (lf 86322065875085) (lf 86322065875085)) (node (lf 1368215) (lf 8855274910680699322396) (lf 1368215) (lf 1368215)) (node (lf 53332555817045) (lf 98415686582284) (lf 53332555817045) (lf 53332555817045)) (node (lf 8389566517) (lf 990873288056537108) (lf 8389566517) (lf 8389566517))) (node (node (lf 123708011454621) (lf 1008913529384468508) (lf 123708011454621) (lf 123708011454621)) (node (lf 4228243487) (lf 8264979106917989695528) (lf 4228243487) (lf 4228243487)) (node (lf 70925010313297) (lf 1112485875990003748) (lf 70925010313297) (lf 70925010313297)) (node (lf 139104664527069) (lf 7305649331493499338784) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13423149188) (lf 3490065) (lf 891809488611885104) (lf 13423149188)) (node (lf 1342130966965370924) (lf 1035935129162006586) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1925325) (lf 9298239972726016966702) (lf 1925325) (lf 1925325)) (node (lf 909419) (lf 6051198665889813790732) (lf 909419) (lf 909419))) (node (node (lf 14429659287) (lf 3260741) (lf 14429659287) (lf 14429659287)) (node (lf 132503030849705) (lf 7084306412609045069848) (lf 132503030849705) (lf 132503030849705)) (node (lf 52232641470535) (lf 9298239993616737894484) (lf 52232641470535) (lf 52232641470535)) (node (lf 62129856946257) (lf 1152998479011381260) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 8117288054694580748428) (lf 3391859) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12416622761) (lf 9298113862040845713436) (lf 12416622761) (lf 12416622761)) (node (lf 123709890928797) (lf 1112485874916261908) (lf 123709890928797) (lf 123709890928797)) (node (lf 991351) (lf 9445723839029763080212) (lf 991351) (lf 991351))) (node (node (lf 55528357437477) (lf 1144021518340046878) (lf 55528357437477) (lf 55528357437477)) (node (lf 11806208975238511067168) (lf 9150539916047970631720) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 6913040483) (lf 135801497747504) (lf 6913040483) (lf 6913040483)) (node (lf 9445881521099734106334) (lf 87966299488288) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13825851550) (lf 3490079) (lf 8781650074967428808752) (lf 13825851550)) (node (lf 97318390243469) (lf 963880284506996808) (lf 97318390243469) (lf 97318390243469)) (node (lf 7315628109) (lf 9298239979323086733370) (lf 7315628109) (lf 7315628109)) (node (lf 110016824881924623630630956) (lf 8117261023746805940236) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1269787) (lf 3260753) (lf 1269787) (lf 1269787)) (node (lf 1532083) (lf 8855148809891132719132) (lf 1532083) (lf 1532083)) (node (lf 6510256201) (lf 9372062999808240975958) (lf 6510256201) (lf 6510256201)) (node (lf 16175194289) (lf 693635711844433940) (lf 16175194289) (lf 16175194289))) (node (node (lf 12819095707) (lf 3441021) (lf 12819095707) (lf 12819095707)) (node (lf 12953542813) (lf 7895981169550786134046) (lf 12953542813) (lf 12953542813)) (node (lf 69825364451359) (lf 806234503587856410) (lf 69825364451359) (lf 69825364451359)) (node (lf 8389615675) (lf 8117306067439661121562) (lf 8389615675) (lf 8389615675))) (node (node (lf 99517145063557) (lf 1116985074618228776) (lf 99517145063557) (lf 99517145063557)) (node (lf 17248559281) (lf 8264925065921484406828) (lf 17248559281) (lf 17248559281)) (node (lf 13134604257418382180388) (lf 1153057306105086000) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 70926889590897) (lf 1153009474127659040) (lf 70926889590897) (lf 70926889590897))))) (node (node (node (node (lf 9518817198302440767492) (lf 141304224751857) (lf 90165322743844) (lf 9518817198302440767492)) (node (lf 15503581351) (lf 878300895061114926) (lf 15503581351) (lf 15503581351)) (node (lf 97926681115943859833552900) (lf 8265105209906579554348) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15504023753) (lf 1112518863621029958) (lf 15504023753) (lf 15504023753))) (node (node (lf 46732801187861) (lf 3178801) (lf 1071978764487606340) (lf 46732801187861)) (node (lf 16040583343) (lf 1080981571400237142) (lf 16040583343) (lf 16040583343)) (node (lf 7583965257) (lf 9372081002112122585152) (lf 7583965257) (lf 7583965257)) (node (lf 1957999) (lf 8191093036038052151308) (lf 1957999) (lf 1957999))) (node (node (lf 18143888187405) (lf 3342687) (lf 18143888187405) (lf 18143888187405)) (node (lf 93696104730989123072213014) (lf 8486276978811053899804) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6376087579) (lf 806232303625043980) (lf 6376087579) (lf 6376087579)) (node (lf 2056371) (lf 8781388850795878055956) (lf 2056371) (lf 2056371))) (node (node (lf 6509830169) (lf 1116999920173121560) (lf 6509830169) (lf 6509830169)) (node (lf 1135012671697354908) (lf 7822203205952626606120) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 53332690051153) (lf 891811143248035872) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224768237) (lf 990876586591518746) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1220741) (lf 3318163) (lf 8707863092075386617892) (lf 1220741)) (node (lf 11879653541) (lf 1008913530995081268) (lf 11879653541) (lf 11879653541)) (node (lf 5436416069) (lf 7822230230848925761582) (lf 5436416069) (lf 5436416069)) (node (lf 16174882985) (lf 1112518865097424988) (lf 16174882985) (lf 16174882985))) (node (node (lf 6641530511650192507012) (lf 3506491) (lf 1071978764487606352) (lf 6641530511650192507012)) (node (lf 4362477613) (lf 1080990367493259366) (lf 4362477613) (lf 4362477613)) (node (lf 51132995510293) (lf 8855401042256591503444) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507191861423) (lf 1071933684510654476) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 121506572230797) (lf 3309933) (lf 121506572230797) (lf 121506572230797)) (node (lf 1515577) (lf 7379562406379015110684) (lf 1515577) (lf 1515577)) (node (lf 68725987057749) (lf 999897532962947084) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980582645) (lf 1153002877057794068) (lf 16980582645) (lf 16980582645))) (node (node (lf 1008911880453079196) (lf 1116999920441557020) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12953575599) (lf 7379562412976084877352) (lf 12953575599) (lf 12953575599)) (node (lf 6510223393) (lf 90165322604580) (lf 6510223393) (lf 6510223393)) (node (lf 9445872513900345131228) (lf 8707601881097975398432) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 3020136461) (lf 3293461) (lf 8781541988576371720240) (lf 3020136461)) (node (lf 3288703013) (lf 1144021520219095098) (lf 3288703013) (lf 3288703013)) (node (lf 1794243) (lf 9371846808334429126708) (lf 1794243) (lf 1794243)) (node (lf 15906726115) (lf 666609716033650700) (lf 15906726115) (lf 15906726115))) (node (node (lf 963857191877664914) (lf 3211591) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 132504104607917) (lf 9371846792941266337816) (lf 132504104607917) (lf 132504104607917)) (node (lf 1108003719927611542) (lf 9372081013107238862932) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 62129856716849) (lf 9445723834631716569100) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 52228882915351) (lf 3252619) (lf 52228882915351) (lf 52228882915351)) (node (lf 12953526425) (lf 9150593952646429409308) (lf 12953526425) (lf 12953526425)) (node (lf 9298167940976811344076) (lf 98416223453204) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2040055) (lf 9445795896623801139220) (lf 2040055) (lf 2040055))) (node (node (lf 55528894275589) (lf 878300894658461736) (lf 55528894275589) (lf 55528894275589)) (node (lf 96718788228421268019740704) (lf 8412679160297501147176) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1876069) (lf 98418102501424) (lf 1876069) (lf 1876069)) (node (lf 9408965512754617893054) (lf 1071944679626932256) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 5436219425) (lf 3260709) (lf 108857020432452) (lf 5436219425)) (node (lf 130304007577741) (lf 1080973874818842696) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832738445) (lf 9371846814931498893376) (lf 14832738445) (lf 14832738445)) (node (lf 110016824881924623227781164) (lf 9445426597056309575692) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 50031738740763) (lf 3211609) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339638464533) (lf 6862945485923151052828) (lf 31339638464533) (lf 31339638464533)) (node (lf 5704851481) (lf 9150666047623862812768) (lf 5704851481) (lf 5704851481)) (node (lf 17248952497) (lf 9445426601454356086804) (lf 17248952497) (lf 17248952497))) (node (node (lf 8191210140627843104918) (lf 3383707) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16980074677) (lf 9371846796239801221150) (lf 16980074677) (lf 16980074677)) (node (lf 105785658228184424664121374) (lf 135800021352474) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16980599019) (lf 792718201376342042) (lf 16980599019) (lf 16980599019))) (node (node (lf 125906229436549) (lf 878297596391964716) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197695649) (lf 8855301941074556616748) (lf 141300197695649) (lf 141300197695649)) (node (lf 15906676901) (lf 12013142084) (lf 15906676901) (lf 15906676901)) (node (lf 70926889525313) (lf 9445723845626832846880) (lf 70926889525313) (lf 70926889525313))))) (node (node (node (node (lf 1335443) (lf 141304224686273) (lf 1071946878650187812) (lf 1335443)) (node (lf 10920724719606218145828) (lf 1008913530592428078) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 56629748359175) (lf 8412724198492798189612) (lf 56629748359175) (lf 56629748359175)) (node (lf 16175128745) (lf 135804450734160) (lf 16175128745) (lf 16175128745))) (node (node (lf 83418980840616371656237060) (lf 3473717) (lf 990900775847329862) (lf 83418980840616371656237060)) (node (lf 35737416622125) (lf 1026943873429831776) (lf 35737416622125) (lf 35737416622125)) (node (lf 6107603027) (lf 8265105225299742343240) (lf 6107603027) (lf 6107603027)) (node (lf 62129856897071) (lf 7305703363693911605260) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10477894764999764770828) (lf 3424613) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1515671) (lf 9371720694350722990108) (lf 1515671) (lf 1515671)) (node (lf 16846135515) (lf 806241099718197260) (lf 16846135515) (lf 16846135515)) (node (lf 9224480056518695862450) (lf 792714903646765076) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88521357631641) (lf 878296495806578716) (lf 88521357631641) (lf 88521357631641)) (node (lf 1564735) (lf 6862999535715749363752) (lf 1564735) (lf 1564735)) (node (lf 8657838175) (lf 990879885126164512) (lf 8657838175) (lf 8657838175)) (node (lf 16980599021) (lf 1153006175592775706) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 9445804912619148918820) (lf 11074183301)) (node (lf 1384613) (lf 1116999922052169780) (lf 1384613) (lf 1384613)) (node (lf 876621) (lf 9371846805035894243374) (lf 876621) (lf 876621)) (node (lf 1080990369708572840) (lf 1071978769118249054) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 7822230220957683957892) (lf 3408193) (lf 1153052355081388112) (lf 7822230220957683957892)) (node (lf 62126769446953) (lf 1117024662070427760) (lf 62126769446953) (lf 62126769446953)) (node (lf 120960574963860) (lf 8855446078252865290324) (lf 120960574963860) (lf 120960574963860)) (node (lf 9372026984762366017742) (lf 8191246158425383026700) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 121506840682645) (lf 3260783) (lf 121506840682645) (lf 121506840682645)) (node (lf 8120639541) (lf 8265042150715703230492) (lf 8120639541) (lf 8120639541)) (node (lf 105181121531399715726983244) (lf 1071955127001006092) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 16980549861) (lf 8781541973183208931348) (lf 16980549861) (lf 16980549861))) (node (node (lf 303139) (lf 878300893987373086) (lf 303139) (lf 303139)) (node (lf 12819325087) (lf 9150449844055423057960) (lf 12819325087) (lf 12819325087)) (node (lf 123710025212065) (lf 999897534573559844) (lf 123710025212065) (lf 123710025212065)) (node (lf 115457138711704186634747966) (lf 7305703374689027883040) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 112161729912964) (lf 3195163) (lf 1062946276331094064) (lf 112161729912964)) (node (lf 7315234853) (lf 1008913531800387648) (lf 7315234853) (lf 7315234853)) (node (lf 1679437) (lf 7822320309438543102010) (lf 1679437) (lf 1679437)) (node (lf 68726792478821) (lf 8781316788803793485836) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 88520954929301) (lf 3195211) (lf 88520954929301) (lf 88520954929301)) (node (lf 1080961229026328744) (lf 8265105198911463276568) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 5839167561) (lf 9150593984532266614870) (lf 5839167561) (lf 5839167561)) (node (lf 70926083956785) (lf 8781713105571002810380) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 88521357615255) (lf 3449251) (lf 88521357615255) (lf 88521357615255)) (node (lf 16711622809) (lf 9150620974244193681436) (lf 16711622809) (lf 16711622809)) (node (lf 9298154428528259072156) (lf 1112510064172433428) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 2039929) (lf 7305631313796454940698) (lf 2039929) (lf 2039929))) (node (node (lf 95119098552483) (lf 900827139132686376) (lf 95119098552483) (lf 95119098552483)) (node (lf 17248559295) (lf 9150593959243499175976) (lf 17248559295) (lf 17248559295)) (node (lf 64328745918533) (lf 1112510066051481648) (lf 64328745918533) (lf 64328745918533)) (node (lf 70927023841377) (lf 8191246169420499304480) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1812111379) (lf 3424553) (lf 1071965570347876420) (lf 1812111379)) (node (lf 15906218125) (lf 1144024269602144328) (lf 15906218125) (lf 15906218125)) (node (lf 6376005711) (lf 8265105220901695832128) (lf 6376005711) (lf 6376005711)) (node (lf 139104396091621) (lf 7305631306099873546252) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 120407194837147) (lf 3178845) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363716796102272647188) (lf 8264898035527627112476) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 8120967193) (lf 9372063005305799114848) (lf 8120967193) (lf 8120967193)) (node (lf 1007715) (lf 7305631310497920057364) (lf 1007715) (lf 1007715))) (node (node (lf 35736342749213) (lf 3539327) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953493677) (lf 9298194927933650157598) (lf 12953493677) (lf 12953493677)) (node (lf 140202833862815) (lf 1112510064575086618) (lf 140202833862815) (lf 140202833862815)) (node (lf 17114816699) (lf 8191147086930162090010) (lf 17114816699) (lf 17114816699))) (node (node (lf 8412526037914533249156) (lf 900827139401121836) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 565315) (lf 7822320301741961707564) (lf 565315) (lf 565315)) (node (lf 61029808365639) (lf 122057803939908) (lf 61029808365639) (lf 61029808365639)) (node (lf 70926620958785) (lf 8781713116566119088160) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 1089541) (lf 141303956119745) (lf 990882084149657636) (lf 1089541)) (node (lf 1333096279248805924) (lf 1116999921649516590) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 963883583378350274) (lf 9371954890327439704108) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 16712081637) (lf 135805524607056) (lf 16712081637) (lf 16712081637))) (node (node (lf 117110136283283) (lf 3408183) (lf 1153030364848586822) (lf 117110136283283)) (node (lf 3288719401) (lf 1117015865977405536) (lf 3288719401) (lf 3288719401)) (node (lf 14430134419) (lf 9371972920119112007752) (lf 14430134419) (lf 14430134419)) (node (lf 69826438291503) (lf 8707655913298387664908) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 88521223397525) (lf 3408231) (lf 88521223397525) (lf 88521223397525)) (node (lf 1466519) (lf 9150368772665060474908) (lf 1466519) (lf 1466519)) (node (lf 14698569883) (lf 76973800456204) (lf 14698569883) (lf 14698569883)) (node (lf 8121131093) (lf 8781442893991406600212) (lf 8121131093) (lf 8121131093))) (node (node (lf 123705863954585) (lf 878307490923020316) (lf 123705863954585) (lf 123705863954585)) (node (lf 8523358271) (lf 9297969753449839362088) (lf 8523358271) (lf 8523358271)) (node (lf 70925010329633) (lf 1112518861070893088) (lf 70925010329633) (lf 70925010329633)) (node (lf 17249050869) (lf 8781713113267584204826) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 13490135173) (lf 3260685) (lf 999895880608284720) (lf 13490135173)) (node (lf 1515689) (lf 900827140340645946) (lf 1515689) (lf 1515689)) (node (lf 12175328519692063703106) (lf 9150539919346505515054) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 1925227) (lf 1112519965682810988) (lf 1925227) (lf 1925227))) (node (node (lf 5838675991) (lf 3547567) (lf 8781713149551467921500) (lf 5838675991)) (node (lf 97318524526761) (lf 1135043458626453624) (lf 97318524526761) (lf 97318524526761)) (node (lf 134155184283796) (lf 9298185950421209350228) (lf 134155184283796) (lf 134155184283796)) (node (lf 9372026984762097385646) (lf 990868890010124300) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10537312397) (lf 3441009) (lf 10537312397) (lf 10537312397)) (node (lf 3825541145) (lf 8265096193911231774748) (lf 3825541145) (lf 3825541145)) (node (lf 105181121531399715324264476) (lf 1112477078823108628) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 16443547829) (lf 1071938082557263892) (lf 16443547829) (lf 16443547829))) (node (node (lf 1017911383462019235) (lf 1035935127282958366) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 17114325151) (lf 7896161319033439420456) (lf 17114325151) (lf 17114325151)) (node (lf 123709958095008) (lf 1112519960850972708) (lf 123709958095008) (lf 123709958095008)) (node (lf 141304358985951) (lf 8707655924293503942688) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 1425566) (lf 3326235) (lf 8707854091473201627184) (lf 1425566)) (node (lf 59926672416781) (lf 1116999922857476160) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436448781) (lf 8855392020763685584954) (lf 5436448781) (lf 5436448781)) (node (lf 68726792429645) (lf 6493947545257412608012) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 101715631349909) (lf 3342667) (lf 101715631349909) (lf 101715631349909)) (node (lf 1466419) (lf 8855446045267516456984) (lf 1466419) (lf 1466419)) (node (lf 6510272537) (lf 9150611998930776129622) (lf 6510272537) (lf 6510272537)) (node (lf 16175194349) (lf 6051225691885624573972) (lf 16175194349) (lf 16175194349))) (node (node (lf 10805829783) (lf 3219847) (lf 10805829783) (lf 10805829783)) (node (lf 16845856923) (lf 9372026939125384740892) (lf 16845856923) (lf 16845856923)) (node (lf 69825498701911) (lf 1112519959777230868) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153058410315284664) (lf 8781370839695903424538) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 125906229436579) (lf 1008913530189774888) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953526449) (lf 9298275998224501112872) (lf 12953526449) (lf 12953526449)) (node (lf 13134604257418382426180) (lf 1112518862144634928) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 70927023808577) (lf 990879885126402080) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 10403111059) (lf 3195179) (lf 129749620490308) (lf 10403111059)) (node (lf 7449600047) (lf 1035944475614822484) (lf 7449600047) (lf 7449600047)) (node (lf 7449862223) (lf 9150593972437638709312) (lf 7449862223) (lf 7449862223)) (node (lf 139104127590573) (lf 8707583855704349605900) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 981886983952621714) (lf 3293533) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12148056213) (lf 9297915703657241051164) (lf 12148056213) (lf 12148056213)) (node (lf 12691900401952093700120) (lf 9372081028500401651824) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 2007267) (lf 8707583860102396117012) (lf 2007267) (lf 2007267))) (node (node (lf 4362346527) (lf 878296495538143256) (lf 4362346527) (lf 4362346527)) (node (lf 16980123821) (lf 6641602578033813061672) (lf 16980123821) (lf 16980123821)) (node (lf 9371954918371161194702) (lf 806234503990509600) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 2072701) (lf 891797393312874522) (lf 2072701) (lf 2072701))) (node (node (lf 3154452519) (lf 1008913530458210348) (lf 3154452519) (lf 3154452519)) (node (lf 1630403) (lf 9371846803936382615596) (lf 1630403) (lf 1630403)) (node (lf 15504007367) (lf 130853897093188) (lf 15504007367) (lf 15504007367)) (node (lf 141304359002337) (lf 7305703376888051138596) (lf 141304359002337) (lf 141304359002337)))))))
set_option maxRecDepth 524288 in
private def p44065 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d5426852138916484a912c6a50ade24dc484c939121145be084807722de0142906c5172419486e06e91ed0472089c8d2921b0355212e4a7884b0125488e220844b0aa14886141821087b3056488c81af00fe0f641f5805f12770a0c196490d921a24ea90fc64304b2468290ec7b30d49486e8d282c500bd486632086a4a24f449c10b5217918a19a290ac46f027643c60168054913f08f402541fb861e1be4878889e83e708d4196401383f6004c0f95213851a018a908c345069e02ba907c1650659483628a8716a3a3474423d847d215d482e11f832ca41320bc42e48a7861e22fc453485792be215a903c63d0c761724304520589621c5a901c031046e07ea900c16900c120ee4af883aa3ff100422a51fd94ae298c3ee8a5e91fb23f449c88c6a3f705648e251db8eea1f2a43ed1db10f947e62548092a3ef0c4c14851f58b9e07da8f6c02f00851f0e3e1828f0d79133e3aa84ce9243255c490514fa29e47b28f9c27b048947c611991ef81c2010a8f6c6e50eba20924a3c9470df147ae13d8246a3d301a475f48679222219a8f3c5cf0cd147962d28538a34f03148d351e38a7223e447149299252257c47151e1840e0a428efc755019a133a8eec94f1095215642a91db92ba23028ecc0e523af0c5414851918a2646428eac02d008d21b6459886ca2d71d548b543dd87ba0cb43ae882ca3a701bc73b51d1a142427423f9098a14311e423b90a0a39f006422a51cd88061c5a8e5d10f124d472606e8044908722cc421486b927221aa47cc95f11f1471e490895712e5471603d9118a38701ec28e80f8a38311bc09d8054a37f1d543a88588a37b1d543a8857ea3771b9c35d51b985da07da42dc93910b51e4e3c9879f0e2d46de13282d287bb0f741f7832ca36b110c8d9c2eb05d2007286ed0dd0cd524be486892f0cd546c62d085af1fd146be2d08ec8a35b20b43568826a35746ac8d685950b4242f28d6d1ab2156163485851ab8b2e16b42d190a4a35308fc0708048a34f011c022835301c946960af81610659468e10090c4a34311ac010805121ba19a22c3c90d125d160e2c3844b0b05467e06584cca2771d441dc913a8f971d443e5519d8ec61d243ea86990f6d466e09e81350971466617d80e1015d465e3128044a32b39cc0868fbaa32718a434151918b6e155246fc8df087d463e46188e2a31b210c45988ea8ebf1d3c3af518b8c62010a8c4c4a30a9d453e1a7834d008525b68a7896ca30f257c49450f98e9e43e28c2d13d05e5460e1ab90f8a3030ecc40583f2a2ff0294072517d8d0609e21adc2e301d20d6a8bdc2e306b545e645a917792de25b28bac62b008d45ce19183f2a2e301dc07848c392be230a8b7c0f122db437c41c516b8932133a8b4c8431166232a8b3c90312ba238245ec8bd117e25aa44ac9571129459604682f2915325bc4545163821a3b8a8b0cef51c960414771515f8bd21c5a8aed14305e5456e1c48686a2b31d442b987cb0646134a8abc2552045455639b86770f5d226e1cd83c6906b20d444d42f385c20bca8a9c7510eda1f1a8a8ce771cea10a473c514f92de25428a6d145043921e64a18878a2970b9c3bb8360a293023c29880e91dd1451e45c895592ae25528a2c879128625628a1c89312a545060858e5aa27f1c2c3d74945906a22f2491c943124520de41b89450df144f645b889392ca224a89dc7770f95227641b889d061d44e61e3821d226f22e443bc95710ed24764b7891c9283250c4a04edd82263b7289ac70f065944ce39f8304a263033c1964853821a041477d48339066214a897c2e70ea21ddc38b430585ca0c12896d0410f0640f2895c25504ae3a7a894d00704b23a12893c91d12de21ca892c46b04b2190c33551238eda1f22890c1370365447e88e8092842306e4108511d918e213649c884ca237126425d51198a3203e288bc6fd0e1a12e288acc8319e61fd467b5113990a33ec3ec8cfc97a720341d987ca95c304cc1f6c03300a90f6e1f683db065923be13a8471006a015a462c92b111b253c462414188de00cc0a08054897f230c4af88ee85030a04187888d12ae2282210c3ff084112de25b8701097d2b7637e870d09692b56133805695a72b4c56a8add09aa2b825dfc0ab09752b5e56b8bd317ae13545e34ad795ae2f3426c8bc095af13742748bbe95a72b4456b84d915a52b4626e84e915a144460308063008e011406683bb06a60822887c95d10f944361fb88391182102425180510202155a885c83f221324e447e510787ee176c205510587ee118c2ed802b0815221639b8716905f20bc44251038c9a1152880c0dd015d43fe01583f70816075487ec8c910e32434438487f92be21fa87dc64704fa091287cc72f0ebd43de00990f5847a011a879c34f07e543c64b28946919b257446650ef8026011a876c6c90cd143ae3218668a1d30c3c448896f1139439e1178046a1cb21f44ae8838a1c708dc02350d9877e1db486c50e181b60cb286fc95d10a94376497890d1081436e29787250f0d43663a885770ffe1f2a050c09901420072104c75304120cb286bc48b00cd07ae0ed81eb003943561a781a301c9434e3a886b521a3083c30450cf8b8e1782866c33121970b840e582f0a193031c2664229847608a41964c3187320e6c61850c786620f22862c5c70bf5078e0eb81e30039) (ReplayFast.packedGroup 6 0x1f0441543d9824a0f62997c513265d4d064818874a67f196c205533d824e431221fc43f221214da94ec74f0c691dbe34686870ede4a7299dd2450a0e4bb299cc7a10b7615542298682a37346e404a510da21a238299bc8a311c14cd64708492a6671e842a741d3836e074a998c8d111c94cbe2448580a65b16d42aa532b8c0e0cb2240c4810841441e2319106a653128c27e51c382d2470a993c1b7081621f412251a3a3462292992d2950ad948f612e923ca6470934983523d8c8248f497553078c86237c42f8887260d43f687e81d2a643479447e840885030e84140529388fa4a4a98fc93b263b05ac0305307a60e03c298dc02b0bb6103a98cc643114548162599204a62f190c46a53158f821ada989c0610776018a988c489261f05b4030530d8c86094c122530b8c860912984c23703ed4bfe23092ff08114b6e24292daa60700b4981530780160912982c46f260704bc02a530188c212bc93992ff91fa497a97ec3370eb14bee43e840a909301dc01492b9223a212421a90df01e14be62318408a58b01dc96252f78eee4bd61dc87c8a5e70edc07e5273805249ca978c8dd0ad94bbe48a878484df09bc02b52eda21210fa93ec85724f9469e8d38044a3cb129c8f252eb8bb643b2972c93b04524b92974c16502ce08a4973c32d25cb03848f652e3819a1342876c64121d912fe20484bf09f94b86115920aa46f1424962859321be48da96fc50f25bb11fc45152d1a5a2431a96dc41f2222108296cc1050a1e05342b68905120e215c46880f1000e106a49dc0611276018a88ec4ab25724474204485190a2240296bc28d051e0cb296ac4b1253d4b4e0b5816d06594b46030806301c2036449dc3bb1275439e01890e6a59f127c267525f8b26497a966c12b00f603f2965c1df00394b2643f8248a58f45ec45886f8a58b053428780f0a587191c122520f82ce483a960d29f08a9449e1009127129d4afe44e887304394ae625592b8a57b036419652bb80ee024a95cc0d301254a3e23687a70966155a301d28f0e2d120e2418602a56f164429b52b584aa0142959c7a121f14a4639a9290a4af00c492b52b1815e1d0405852af82c64ab62448060a557122c954d213254f469403052a58a1e4a0a951c5bb0aa92efe2458bbea54345a4205529f8ca24a763278716a5370bb404a5299898a106a94bd20d0e2e194422a529591aa2412949c64711a94a461a5875ea51f01f425040b9802e07d2059c0b9002202ca946c15900cd4a2e28f8716a513247c48185e0a3ff11b434187a70f2a48348ff8716a50f056491852858c8e228a941c10922e11b8e32682690dc549ce2309272a503052493fc48b00c149f6482856ca4f7121403152798956102293bc19702c2057c1148042a4eb11b43d08682a4e712bc2045271905a20ac3b687cea4df0ee43bb87cea2bf17b48af526d88821134343526b89321332934c64d0dc71b8c3435267805a015a932c85b087d498e2e78686a4c3193436f8686a4bf141c29c50e181c64382922c5072489497620d8409119a230292dc6eb0bde1a1a92cc03504ce014a92bc237008549562ed81b70cda472c122525380ee042c0785251865a493e064801ca49b12ec2ab524b827611bc02c52498066014a923c1b7048949162c68538a487119c3c186d30cd5003e00788dea483233420d523f8882015291ec8a3124d48ee2839235a46a091291cc8a3246f23dc29c5235910e237a919c3f1036148c608f90c4a45f109c023522d847a0b6a915c4a7081148a60dc801ca44f16f40d651fb916225da8e8c115004201428d4c4af081d468e48686a2a21b437c284910d01e145be28388a2a21b003445150c7806208bc02150c580f603e2850c62105b92efe145806281bf143c4ae40d781ae037c1964ad18c86091a4b7c24d05b9180e301842092cb1214030496384620b724afc46522192576010916e8f87122c3e14957805e46a24a7c74b23452536127912a90a70424429494b8e822efa4a4c4f715a1251e3a590c48bfb1d2c2fe45fb8e9617ea204c3f7081110361fb840c881f0fdc207440787ee101a205c3f708151d663a387588f731d243dc47b58e921ed23ddc7490f751ede3a487b688330fe420c42f785c20bda178c2e105e10bd617082f488370fe420d49438732431a49cc11f23f5245e45f91d09223122490048bf88ea4282458c8bf116121ee45f887a9063255c41848b392ae245a007c8b3001d221e459888690bf22cc42f48519166214246ac95f11a91446488851090c7244443148479222211a48cc943123122264a18888926325944a3491592ca258a481c965122922ae4b288aa90c32594430486592de2192479c93911e523c64a788f091a3253c46848a392ba228a47ac95d126123764ae89028df3253437c48db92961be246cc9490df1144647a8510887f236c21f48d791b210fa46ac8d7087d229646e843e9147235421f430f914a0c3a450c8a3061d20c6450830e801f20c400751838e9e460a8cec3a92339467e24f919ea2471d448914bd38ea22f4a212c3ff08491f1e3a887c686c30b9c1b047cf8ea21f3a3e4c7510f91128620084a08f9b1d443e6408585d60212868c75321a118263a98608a19b1cac866442387fe108a20fc3ff083d06fe17481bea1931d5486444cb8eaa132a269c75509a513363aa84cc89a3)) (q (ReplayFast.packedGroup 6 0x42560a29374827741d409d90410d8601b40378ead1f9a00b495792152846423484380d101ba116c2c78f2b095210b426293cb212a13f2a11c0450c5e010aa10c1b721f5507e3d58716a83b15542a884550f561e6425891cca82b0be411a81f0a6eb00d49ba53e5806a09c402b53e388a21b029bac27100b5492e3239374992f12144b2841f029213042b641b1886206c22acc06f1f9908e60df801c836349ec4b283bb090a37ec6fe841f08424b6c066820f005a0cb475681b1047e012a0d8c13b208237ec6fe90e100d23f3209dc6c3047241fc09d8427085a439c83a901524f6475424286e704f63ab421090930bea11e432381b704aa1a8c49e8244827704ec47181b11d5a325c83f924b177e424c2ac9087276311bc9d845598ab210c483a45598c8e0fe494985590a124d1684689111f0d4d0622d85588bf3116c2d08492827741fc2fc86c302763f34918924b83623ab483f826b282904ee83f81b11d5a17e4361813b092609ac925413b83623ab46fd8dfd0b1604ec95ad3e3254b48fc0cb805ea46316bc24945f988f211d484985f920e9334e228801c836341fc0d8806b1f9917e6145927a836341fc22f82390d8637ec6fe81b10b164abc84684770926238c41d88570bf2017c16482870506438486380430356405400f8101256917e6957908d0292067c0ac91ed1f0e4a9479541b1a0fe4abc846859520fe4abc846847708be325c361849311c6215c2fc92af211a08e48f68f2b036205240ac92a51f0d06c60d882c900bd17e65df9093255e423411c82931bf637f406d80e31276121483a84d1098a1884315861519a2335c5e68cd30e3a0d042fc85f7043a4d042ef4c97a0fe08e46fd8dfd24624d147e6804b01c64abc9f280db211a24ec242907509a2325aa09d33709254d1603591d51d59425647888e4827741fc9a2908d0b36504c84a908707e204ec0d9534582c64d1424482c900c94f969578595211948c683f8239009637ec6fe8047005a3ab40358fcd033e4f9228fc07b2462147c88c941ba56212d405854178d4624f6443893c8473505c7e682c71bf637f411c524b88b6117c843924b1d595066068858b0361505e83f82cd058e01ac756802d00c6110402b541588ae117c9338eaca827163c83f42398472089c8d2805ea71304e49c4530388de4c0aa08c07f02ae03e2a07c13900a5503617f81f0a81704a48e15409844606e40f846a18c8e1a82a03c5f10bd61c5a912c06100c6052413d9224a80b11e423b908ea69f11e422c9273231e4d3aa01c2010bfb171c2fe51bb89160a2c8dd51cf8a420d7c8e742758bde11c413a9260a20f00ac88388c9105e161c2ed8463036e095c32190ff271e19b417683590efe0e4a02cc47104ee0162a00c509020e03c29ffc46527fb0094204467188da114c33885568873041c21c84330856129c8f288f711f6437c44680f1000610229fdc40911fa14da9fcc3af05214fde06684cca7eb17bc34253b9a77201429f9c16312c94fc63d18684a7df0f7c11682dca667144c2da933285030a0412453ed82d203fa350c7b30d414fae97982f483f7171c0fd53e9890a107a9f3c0c7099d4f9602f93e385060a1c87051cfa39e03f29f0c5450e721eba9efc577077e1f32240c46f028a016a1a1c4cf09021332054c747068602f4418409d8152027400e53dd899a25229edc46308b23b0a8b6c46508be37ba079c077004203cc8b68050a7ab0b9c17293d4a7874f0c74b53d9827a0e429e7c0ab279d19be061801c8ccf199c21b866ea7af04f43d28552a7ab04f41f487a5071d4f4e4208050a7a317a49064c97898a325a9e7c74106094f361cd829d03fe44da9e5c4770b2a124a9e4c02927214bf639092fca78f255449f53c591522582658c7530ea21ada569c037015d252656989491962137c26d8cb8996332c42758cd6929313c44a484e519554f0e2628e9ca783004406753bf8c8211e445153bd84be1b2433553bb821a142407853b9a21614e29dbc8e3118649ca9dac5090a751566283847711a9154e2a984450ab14ece062804484df00b413753b1828a09ac02c53af905e091a9d6c8dd1181437623590dd00a10b661f282d8a757049488c53a9a2124e92929c50924a54e9e23893a0a74b12a492253a3805a4e8609c8054a73f04e401693889203217c480539d907201429cdc40911fa14e29ccc493272f4c5c471539580be0a0c870539388e20fb29c8c45908114e3e3218248a71b011402380c504514e2e2879306a71309ac029523f805a48fc0315137867244da9c3c509087d09be238826ea70b122c03153838402086a9c0c61f03e91a363e687c706261bf43af46858d0a111c346537f8eda15cc5e9537d8a3a03ea9bdc01d2366082c1965137843a44dc1e7537987521eda9bbc28f02c201929bac27d048d4dce283845b11494dc62188482a6df1db43ff87aea6db1dac8bd536b8ec61eda9b4c725067645929b3cfc90f063f329b2c7fd077a1ab48915363873e0f2a9b0c6fd0e0215cc26683230f954d7e35487cca6bb0e741e5535b8df61c2425d535988ee124c8b3856aa6af193434453558eda1f2a243c513090e11529a9c58f09254d463d98cf2a69f169c9a6c6cb09254d2e250929ea693228c493866a95ab00d456a52f390f2225a862d2f321894d1e10b93410bc14d160b181b0a687) (q (ReplayFast.packedGroup 6 0x542c47046058c0a0842ab0c27d04a655828e5d1cb248d55c60a6850f0ad949962879265258955be3bf812d04e20e4292fc11124bd55b603d812915a555ae13894e8a4bf12bc92f55698a3203ea992c5070b264c92ab3c4832acb121421095638c0e52a2ab0d2c323964baaaafc5db04ba19a2aaec485084e1084303848329532594a54927aaab71a8caacc27b24f5555e09880fa825f3e340979096aaab00b4a16c061285a018a888c421083e4b6c88880311d15554e210841f25b644440188278a59b1464966516f922e45bc84c555189563c1a7adc4ab1e7d3b7601891b290a7214c76e810f022a3d6a76ec8531dba3ba2965c1ef2595553e009837b05b902e600880b89ac7043408989111ac5553680f93012041552e12a8db0aa9309548135547a03e4b0c854554587ca0e52aa1c44508a61a22aa0c96502be24eaa9fc7530eaa1092a9ec15901f554ae13486eb0bde08c494e801305ca54aa338c46d0d0a19c4345553b88f21b2c2d68492aa73191c43f88d501d60922a9bc4ab2a6b0144a99d169081154c6143952f82c2017a42ad27310aa494aa96c47908ee42ea9f9d27b050e0a0c9f98485047a10c4210841f00961d4c864871521c154ae936806305064a9c1f5823b05b954a625384ab1aa9549e06e91ecaa4b09b43d68684aa473ec43658fb2aa4349cca8fd16923a1547623c84751fb5546e2d08efaa9e311b43d694f12a293fd62c785a71fe954667f6858f1fe5545e0db90fca9cb08f493d82870506259424283ff005e536c8f691b301c24b94a728753084954561369438aa273eac7f692c3836e4b0a94bc46d252d5446089925ea9a71104a69550f84aa3c1aa86c4772a17143c45152dd8a0e191c96e55098dd64fd2a83c22d29d1541628485071f214c7e244931ea1eb00bc87a550385ca0b9c1c9550185d60b9c07e54ff8192031456950bd8b3a16cc85e54fd80c2059449d54fb84f620bc12151898b164622a7cc15900c108ce1198042a9ef1cf425d54f580f604a401b82ff016d53ce290928aa9e3114c2aa54ef910e23aaa76c015003607c2a75c5bd035d53a617c8012a9cf1104226868aa9cb1d54066832ca9c70e3407a8394a9c31e8c9aa529d8ea64a7295ed2bd0085537e23687ad027a464247ac8f511c1487623f921ca7a720bc9e954dd87be0b729e4c4ab2791536e06c91eca9b3031407254d785fe004a87ec02b21f9147e08f851ea22300b4888511d8052447292ac25724a94b6623d92d8a8ff454ca3f54758e4651d245ec7eb11791a8623f86a0a77b11ac9de40f3821203ca9dfc45d277d4ce62369338a6e711dc9b952b980524ae291bc107246d212608188488dc709a437154ab88c652aaa48c4612921450e19b9142a1971c8c86554698fce51a28ccc02f2331496e134925aa5d7118c97551a9805246a2a5ac4712969518619b9460a81300c4a04544d873e5132a1fc3a5287d4f6e23293daa7af16ec9eb531b88c64c6a9b6c3a526d94dde2459376a3a311a48e8521788c6485c205509588de4252a6ac81123054f3e1a493cea2d7031c8b5519f8eaa467aa69c44d0d1109263238248a87311b4a1c54d187ca0b72a65d18f08151b8e236823d0dd600c42f780130dc607d40dc81bb0d0a1e84a6594cf886218249488634a997532c02454cd8a3204942aa54cba30618f2a64c7ad2979531e283856ca98b095491a54c3894e10ac9ff540d806e5032a60c42721e9471609591c4a97f040487852eb84ba4baaa5ec5190262155aa5dd18f09254c060889300a97301dc46488c1118e20bc451884d049603ac04954b782ba147409180f8a96b09dc02b54b3827e43c2a58c599098a11ec2b654af919a002420d4859a50612ac42c888d27fd472601791c8a95b037486354ab89564c6aa54c3bb0521438e01890e2a94f17bc0fa54a586ae1d7aa51c16125c152864618932a93f238c2494481849a1202a4ec50923cb11848f2549b805a015491f8441293350b40305497895214e2a4ac0f92927112c03051a388fe468aa48c4a72489523e04d801ca91b20dc4b08786a39b10048e652c582064b12a45c83712c1470e09391c2a577040c95d548987f2141c23d88a28ca71aec35c83bf0ca6521e2bb87caa1fb43f420554858932132a35fc50725b91ae635f844d0d71450ea30914325f9520e238805aa53311ec94c5481818e0392a3fc7cd22760ecc1c8547d8ece1e1aa3dc7230ece19643c254798e560bcaa37c72328dd51de1018697128d51d63308784a8e71c74a38c3410eb151be33087670f0951b634787b6a8d722a444854698e361d62a33c1ff042d519639382f2917b0cf438d8767079622f43c2546392aa1d62a30c72105e1517e409835121f151762a485c4a8b722a48bd545984ae39faa2bc50912b951568bb936aa8a71a643f1876b26f151463b3917aa89f0ef43e6544d8fb21ee63b187b8a8970f1c89e82f0a22f445c9f05449916a511e8bb87b692c71bbc4b154458f0e24544a954438946103aa20c7a50aa950fe3b587b8a87b0d1c39f81e9060950ee37687a30d1150e63d68688a86f11ac02854358c86437246bc88d11ad50ce1ff840127cd50c60ac812100aa50be2208060a85b0eec02280472766469c0708207065950ae02393b325c150a61938290a84f0d4c196542582b249fa0d8c02d281d04ee0d8813b20fd) (ReplayFast.packedGroup 6 0x2b6466884f10b7e151c65655fb805a4c4c92092e1236a04b487855f9805a1224af991b31bca378498ac45126292b8e0168045008618a4115942324ae57c4af995dd2bea4b8457195f7a4fe57ba571d5dd08b20594afb91050bb6223457188e5031e124aafbd5dd200a3ffc7b0859d2b26131447088dd2ae157d601693130882122c8788057049a04b4ab955f389124c4498e92e0abe346cc6d285db154d45168a28758abdf0a4402f55edabce082c0fb55eb8056176c12e9216abd346d4a5955e781c200b4051809b2bcb43c4221937aabc70b94af0c2e903ed55ce22c83f72ae6441401585db111a485c47286412b26419aab9d00520123d84ac986412ae5577e2f985db14d5577623a84772095576e138959aabaf124cac9949f8b524172920d31302de01820c2c09d1b1e116409781851f7e3f6423a92411fe21654262949f01a2495c7d7802b2baa3fac28384a70812230444688cd11ba239420c856d0ad6124c0a4869524fe3fdaa4fc4c52bb23bfc0a08feb11db129c25f84fd000223b4976c8cd2531490623a8d9d005a11641fb848912224c4498e806100c63d749708149008603449208feb10aa16842848eff01c20cb41468ff70d9e4a4ca4f524188de05048788eff020200a49e484ab00ee447a0c2c12f1b1e027422c92ed00de413483284750b3a490411b900700561314aeb818501a63c740a0905f094e4bfaaebd5d92bae12fa920c02d0086034426295d91e3a050482f84a709fa12fc47680012481576601484ab097d575e78e84a70282417a8f8c02d23e20fb609391b507d94bb6016845907ee12244889311263a0184031814900de41346ee8f7908ea4b8402185af10923c740a080e120be0cb42538509020e0a3429c906b0c8e4bb2aeac46f028a43c2078c0f108de52faae9c48926224c740f9555b83b2078400e844300ad027604e955aab9f00bc06c8079016157360db894d21f50846190816e813b363c22c812f013a3a5c739847504223a14882888d11ca573475092318d8e48c2ae6d105119220bcad8d3852b1309ecadb42118c86084411b8d8f013a3a5c23a8e7308b204bc1fb925701a216bcad88ea10d8e124c47188e1230e230c9e48e492b9a0184ac484891d39573668b83bb2b3e0bfc8f3c1b90062479ca0455b19ce6345c245828d051e0184acf81491c9200a42558849097e397c0b493c2a3cf07dc12691e6ab131afca858e9b238a397a99fc00900024cfc1224211846e363c04e8e9708ea39cc68b8459025e0fdc92b806300be0314244848b1d3a4f0c750859d0d8e190424988e311c2230c466950b2792106472f8e490bea059c0708210813b1164097809d00de56c29a1c4b30e2d474e09480fc813b474c23a86d508b204bc03795cd26863a04ae784930b16495cac4953b0b42122498e8e831cf6018428983bb013957461269216813b0a4418a81b901ca050c3d285530aaa110c04e55cfa6863a0447188c310fe461c11b80310daa1164ae7534384f6343c23a86d508b2122c146828f2ba2124c2c5925700c20314196958906ae0d3c2d68e830dca4d0aae8c2370062238c8c3887f21d64c342e781b503ee495c03082f92b7d5736037823700621b5422c812f270a3a04ae688e3230e21fc46195cfa792391412990eb21f6173c0da95c8ab9b1164ac495cb8912018aae4c2ff03ed567ea9f91f12b3d571e9e48e56ab8b1314ab855c39ca6542c72155c180124a62adfc0c506590bf617e8ad2a3a7363c8e955bd81b201e4067421184220cb26c7c3ff1b1e00b48d9958aab774414adcc8c9105e56de3218257248d363e6c7955aab67483c8e24d8fab06121409795b31d0a44149b88431084217d46c755b3825e560c03795b2ab6b463c88255b388b256c673895afa20a00acad6c5db2aff55fc46455ab8c82485aad4c8e31186569e9e491051c8d5696aca93caab4709340968052ab433c6c9e5864311c623849a0950d1e324c0c770559fa9b605baaced18f2795566e09f8052ab3316748d8532b8946101a4abc43112ae4cac21055978d8e564cacac8e311864f22ac9c4770b3a124aac8c3b50521563e0da81f6aa7f00c40b5953ea3e300c48f8920eab1b00c4ac5c43125b5562603793cb1cf9560e218803107fe3b7496d553fa3e20cb2211c4852a7d04be09787530eaa109c21195832b0f10ac70355858bb6118cabf55838eaa1d4c2138423085236440378dcaaaff09742c386432afe43ae12990eaab0310ac84d5171820645c2abfc82f10e2074c1509246a5734ae4080937caaf71424abd555b9cfe01bc74f4d8f919224346c78ea10d8e11e4320955a9b1f23242c3806f1d024bac738412f825e363c693802d23660ffc2158e049b1f10a4abf8dc900de363aabfc3ff236600b468b806f1a1d55f613e86a4a69319043649348aaf7041c29c557580f600d42218445003a4cf40dc920eaabb031403f9118825f10bcaae8427085604baa4dd02520423d947d495751e0d472e12e8643239548f61fb923ca2df146413e864304a61b241fb813101f60d64925882f221e21fc45289271266142c28686690cd648742eb948c825f0fdc8238eb321364754a4d955508c608dc23984890916406484c909d25d61904493950b22de04baabcd3bf11c1557e138940c83e708940f951cba396557aabbc5190aad55d63209264aae7)))) (q (q (ReplayFast.packedGroup 6 0x16fca5984b71291078e016806300be110422481492366483ca5981e298ab1a9c36a809908b2122c9c2927f24264c4c13d814918aa034406291a7065a03840f1816923964bb67d38fad15b23bc28d3d1cb1afd3156aea927f0292122c9899213005a010c0228631047e31542df91a707da032492a81bf003a110ca5952558e221bfc25a813f2b9d0fb6016816f07da0cb28d3d5d524fe05240f184b702ca13444a44c55805a010caea89112be6078c17582e50e2a1c0c25a80b48d4f1b5404c845907ee495c353951d23ea315401683b704f61b5419180e5028247dc220844921e2015c050824d036a190c8d351f7a62649041488127063a55d48784323864650a262ac27b09124c4498e91d923c2579c1489409063a093462a95e0a3eb018c8d8c44127c9469e9869235105e21fc4748933092654648d8855d0d491a9e92b86d508b24e1493f827b018a08dc35391f101ca0d2412986b11def173c138801295b316548fb46a78daa08dc93f9257018a4e1413d921308b21a9c07291a70b9e094c35846a7922208dc93f8149270a122c016925701c20d241ab86a708ea3d5c77b909510aa3f52353c27b0daa1a9c02b81f108de06d4475930c8d4f09ec36a8459049a2b6423785130d4e31562e786b08ccf23242c386668d63190c8759217124e0014887930c8d4f07dc00d84550d621a9c31a4ad98daa190c475930d000a06d48fa921691d71164440882f111a23a49e4951b092521b62ed90fc83c7575432195eb1de23d4442a8faa813300b422c806f15b2034404c86d10d8e21b40f18c550282038406c959911d649548049067209e418401584c5094e12fa92ac48b24fe484c907924098ab21b404c86c715b20344037845924aa01bc56c80990da21b1c436848b270a49fc13d80c52bf656ec62a41e381a211640e081e3008231540a080d92b3247c4833904f20c2131447651f1891649fc90991f124813156068845918aa4956833904f1e3e16bc8fbc4c52bb13156245927f262603140b784d101ca4c0c197834906ae56642df84b715ae087c43d895b18aa12ac2538f1898ab32e497e8c5090db026436386d10d862b64037802d08b20fdc244891126224c74031827b18aa21b40a080e111d60cb414686432012413c7bd9061036e095c23a8ced8a1248d2475c7150e061c4c8d98da51baa12d42f985db094e29f2436c48900c2052498e891101ca0d5c1a7886d1ef6212478f486d8912018c13d80610292244422c95d510da1f04412877f11d63c0c656c64324a93156244806304f601840a4931d2622244422c83f718aa0504af38cad209e3dec830829108ea14240839323281132b611b91d509120184988802d2426567c8d391b31bca183c98a4c55891201840a4931d122211641fb80e523b20d5c1a785af25da11d443687c1104a12043bf88eb1dc23c6432184a7270d23ae2d78459279212ac42488c71eea4424088853e90db3df44248f2089031f042da882a81332b64037845907ee1204aee80992bea21b447595d711c623844619105200a400c8048507277d23ae016846f2606015c126957290db00b49c2927f018a05bc9d9812700f60384af24099abba568404c8323064e0314af74099abba568411b802d08b2026413d83b701ca0504aeb88e3230e21fc3a19313088211248788057195a02823a1d5e70522190c8f343b7862a47da04cc4d12bba56840f18237038203440168459247e018c02f810108821124225844d0292015c8d9824d0c864ecc0438141024e028c04c80a5014256642df95d702de12840ee81b90376238c47583b7077e18248c3886d0cd219ac0ca85d70efe1df438b87430c562f5462a8ced067208049f5821ca76711641fb80e506264ecc0b755a188b20fdc245927f24264c4c062816f23e24ece98195d711c6230c9e495a0890301bc56c802d09122444988931d00c2018c0a484812bd24ecc0a0827b0522190c10595fd049a014c02b8443014157f622c83f72bfa00ac2ed9216abfb3ffc7b0900308ea57e62848107260d57b62ed95aaabd300b490993b301c257a419653b388b216bc97684750926238c461910527923c0a240c48900c609ec98e931108b208dc9d9848123b2579c148831d2812578412685cf0c86479c90b8927000a443c9854cdf8a124efc49344818912018c13d806102924c749888911005a484c24081412a7e375438a87032366129c25a8a80890316bc22c92ed08ea124c47191871186337c9e485cf080e190c253866909023c629d9c23723aa00b431093b32bc65786244806300c24c74988802d23b257b4a9f51d98912018c98e931123b14ece11b91d50c421224031827b00c2052498e8911005a116490985af234e337c471849308ea4bb67b888491e29337e43f8cdea34f12240318061263a4c44016953f2bce578266fc0e50692004c0fb8cad849a2b8e0da930a83c747541a9802d15c6110422490f100ae078c04c80c301c92b8e8ea8223005a4c4c03093b302de47c48d34ad980de00b422c8043008a084c92b94230c3a2b8c36886c72bf22b6465684410916015c8339009209e093488285db21fa230400492ec995b577422c83f700c2018c0b2827b092256ec8028fff1ec213142879571262e241256cc02d008a010c318862924ae1344afd8441091643c48339009209e16bc26285db19be) (q (ReplayFast.packedGroup 6 0x5ac82a847f0d4e0c8c11b925723aa0edc2cc843101ca411c21c84c508960174476933d1ee51a9e23f864108c60fdc93d805f208e05242cc84c50e864c9478b814120a505ae064802d1b9e122498895d300c60a44021820b2abe4762064d38504f60324add9000819349fc231802d1f7205ac82a86a7018a0324021955b1dee42548294ef7a6023c5c09f8ad28d4f4154245931324fe3ee40b791f126063c5c980905282d7122c989921324fe373c488953f1ee6061478b409d813204bc04e86a702d63bdcaea914f04f647dc32086c92bd63ea48fb86c90c8257ac129901f08c60fdc7f9902108fe141c35f92351182001425392f89fe747dc3648253091224440308ff3029210c48d851f788c656bc81251b188c60fdc8d886412bd6407c80c8f6508fa57e28f7c509260d46c623191cb2049453e23183f7247e018c2398441091252cc09695af29353bde0b591f50646495c1db80e51dee46c48fb4ef78646495c11b83b701ca4c44148820b2abd10e6191931323ae47da1f6c6410d9257aa0b5d38504f605ac9b883ed08723f847e98ef90c86094c01484ab25f22324460890b905e2334ae0824487db122c989921324fe00b40a0890b2966110c8da8ef707da4b848f74ef7805a032492a8238921747c406c925688734dc40b5938504f649fc245802d121657547f985bf096e3bdc26884391e763cc479c8599098a129c6554439887256e4aa64ef7818a033402186311291242e0a4802d046e495c06280e506920d3c92093031dee232448584391e763cc479c850729613bde129864308c6161c4178245048e06d41ac81f70b9e55bc3364439805212ac97c416ba4fe052448884391b263d640b58ef910aa57547ef443988c610e477b816b2b5e36c20b5d27f02d6122c9899213005a0cb4af991ee9def122c989921324fe08dca9f82e92abd12060db886c88734dc4488938504f610e424095bb1e0d120623180290956061497c95ad1ec910e693f816b122205249c2827b005a118c1fb823724ae03941a48357069e48047988ee70c86094c77b86b10d861b4c7a087c1229e1204415877f1e72162c2538439270d480601484ab25f223243218253105e09140da827103e13fce01695550e061c4c8d995df1b611a9e04e8463013204bc3538d8fab5e3a2a353c6a70862559a66fc16912c91a9e04e80990d4e3b1473c8463025e3acc23e823719be3b042cc84c50e86393c36486410062349c23183f704a609f447686b11cca173c03d95c9036a06e491a85071d7e56cc09582fd81c20bf266fc099025e027473c86a71d8a1b2411b8cdf1c9e1224018846304a609f435885cf2b9657240dc930f0521337e2448463030a480473246a7a6e202646938e79013a118c09783f71d6608dc3538ec108f6166426287431c9e4e1413d828f051a567c321825311da39948e28ebf094e141ca4492351182001497c48ed8a1e4a54ab8474381a65762353c09d0132094c0978e79270a09ec35381690e86502c72747438c8600a425592f91192231c417884d048a091c005835925711a9e146828f013a02642458d271cf2118c0978e65030a393ca9f8060830b01dc081911c81e30e0c0fb40038006437ca00409d813204bc7618e1d005a562c7f1909b01e2408c015809d216611f40c290ad0b32131435390a708c2129c28392ff081212fc0b992f111811a9e0a093031e7a3e4c0f1c14d10910616244891100c23e4c0a488491e7a05048538461094e14240839320813b408c015802d1c3a3f8c93f9213013a575402190a7047e57cc253920f215a3e4c08392fe81e3426c7f1925701a20274859847d01e242b42cc84c5212a429c23088ec81e342cc7f183f7122247647c98141214e11842d284a70a12041c3239238813b3874245927f24264c4c0a480c5065a038479e88491f2605a498190ad2602429a04cc12f07ee11646c7809d030a02640788fb703c63e8c92b80d10d4e3f0436382370e863ef42ca93cb098a2394aec88f11de613f40a084a71f751d0e7e086c709122444988931d23b2018c7a981410e86337c7dd4c558a124efa353c1e31f46495c0688fb708ea360c22c848b24fe484c9899555018a0104196959f06ae0d3c77993c9111a239435386c30da23f0c62a8fed95b23ef262ad27f029224442408f5310aa3eea353c493279616842d68fbd1f763f0c372848083c700b4882802b0bb6232441795b11f821b1c3209217049a014c02b844108de04b409f80611f763d4c779814910a903c604c845907ee1b543538c552a3a078c97680f11fda3eb47d893152796190498188e326823eaa7f6c6d508b24414af5888d0c8223949e58ff281e309ec06886d508b20fdc244891100c20524078814123963ec47a88fab0b4214247afd579092503c636a93b3220a57ac460843d0c82437c7af8f0110aa01dc0788feca7673d447788029279212ac42a8077118e3eac426846f297e024a976c6d52a3a11641fb923f00c6017c0808489018a4bb40728141024e4c5488295eb118e19048848ff329223fb2976c0c501a21b5422c831301c205bc98192ed220a57ac463864122123fcc7f693a51e014bb622c92eca62b3eb47d893151ea14c8e32095eaa62b1904a8591a791c24f2a0f1c02d0086011411f86310456315435386d5013257540f1829106464c4c98884d10882) (ReplayFast.packedGroup 6 0x35d66ba8d7c9aef56d49e54d758daa484c9bb845907ee00b490a927f284a057c6bc84770d4e35dca1491ad1ae935de23b91ad1aed35ee9cb8cdc9af349fc0af802d255e484c9bb8d7908ea4dc47058e09285135e69bb9213255e00b490a938504f649fc0af94910292509436a845907ee35eca1491b51af2094c878850902024c1a6bdcd7b0a1216849cc54919c5638a4a144e35a5c2010a6bed21326ee122c22c83f7005a48549c2927f284a09ec0a4815f1afa524471a84770a0e526c36186d7295e495c02192e1196236ec31f824f1c5952be870819f033a1d3c3a8882b1c81526ea4884591c6a163c23b93770926238c47088c311ba4f24a6384c526e2383c79a92e12a4d38d6957921326ee38d4a145491a4264ddc7179429a1c20cb411f8042a81f09c4a0753bfa426122c1728345254d4ece3bf84a30aa54e1e13e93538c8e38b60db92349afb35f471691b510aa2b846ac43ef885e0fba99ec48508422594303816102be4cb697090e100954c8646a8932a537143c98b43ef87de02649578e9d08ee3a7c22c929b1d421b1c32093cb2642238c74288c325e24f2472453219d3e00ac2ed894d242d4a6e9578e9d1a2e34641fb848b255653e41198e5f1d0a190c8f3c50f2397235c88246a7894e168422c83f72796238c3539340a35b4f2c287939699bb11dc9a94c359002448a45fc15927550fbe22c809907ee4abc1f786d5239622fc8d6929b23ce549c8e480dd005e337411f822b2556469461a851f2796238c47088c3220a3a3472e8c551d25479e22c95a72b3a479a45fd1cb07de1b5404c92af006208cc92b80d101ba036c99084b7046e011c21884d1117e4aac76e8d2f2a52348c2628a78917f11641fb88bf23ce4f2c47188c32b8e4f2432093411ca1479e22c8ec91ca61684a5d9272a3970fbc36a8099255e472c09b952723920374017925719ba479c17582e5015d33763aa86fb0e0e108c6928d311a2a17cc26285db0c5e33728f3c099239603748e49527026e4abc11f822b0862469402f81ab075e4b84ade94852b9d472e1f786d501324abc22c91e7265a122c031827b2b4e223447293cb23963a3a996c6d508b230d4ad493caa5371b5421d84772bd63a3a8f3c09924ae034401892af08b208dc023843123ce34bc6838ad91a45479e0188099046e011c218813d255e495c068932101b608cc1f786d508b24aac45f929b00c2017c224844b265a43849bd81b9041e4cf42c585bb09261bc447191871186571c32091e7252218d42e790eaa67b488c99e873d093612ea996c45907ee0f541da81af2a7a162c24988e311c2230c9e495c70c82570a94dc099255e495c068932104664aac0188237008e0fbc36a816102b206748d2819f03724a6c996859517aa0ad463e533d83ea07dc18083850aa612ec200849b00394cb631586210de207dc9eb87a5060212ec413870d0f9d4a6e22c8e531cd23b4c01493c9095601dc32088c9118e161c426929b23cd4c8e5478a8109b22ada990c459084634946848ad91a614c561ff848524f625940b091a526f6083c8cf8424846700c40718232a35b11646898d2f1a5644142c78477297531b6a5788c0986b3a3c9918ed287df026495784591a6a34cc76893151d2200ac61a8ecb094e4e4444688e527961b5c36782b305760ae476c8ed7255608fc1f78279170530d698a8e91013200ac9578ed11a6634d422c813d186a238c46193c927223954251952701ba573c11f822b25c246941ea81aa986b16549e586d70d9e0a9c15d82b91db23b5c1f485bb0f4a30d46368bb30c6246b298ac099262a4abc768845925e24f2caca8e54a62b34cc69a86cf1dae4c469bb930fa426438492b52f181ba495a976c4630816231433652bb894612fa95cc4ab1e612b4e00b8ad2a52b190423e88a2a513190423e88d4a4ab12ac95d5239a5ba2302900c3b30f9947d636386410bb6095c90b48db9e36542c77045118a22236a8f8c82f2b1249ea8ecc4c50e8546c63219488a29f13043a14ff3806a576a77bc5132659368e464882f248d31d6320866a8d4f10f446188f9080e195c29b443985fe0e4a1dbc017016d077605b801703f104be2e392890bf503262ba85c2813b24c448f894e813304bc04c809d1a52387c6e980c91b6a05ae882802b2b0a2322064c3b7005a1c2437d83190656122c11b925701ca050470b84b5094e03243728cb1253a114422390f100ae077405040c99c2e36546e98e1f0e0a1bec19283191c4e0fcc3d783c50f0631d204ec09908461d443aa812f08b2027401680c91bbe36146e5847502d6378c36386410872369c882802b0bb6223490b88e5049a564c24980571bb6162c22084450afd10e61948325052247d20b5cddf005a4e1493f827b029205acadd8da682d742541388dd700a604fc0968d4710aa35aa064c0c90daa05ac0378da10c8257ac6c083b786520c9418c832b052248fc031805f091205bc92b812701c905ae36a84590e121c1437d831906564e1413d806f04a6472c3588d810b9e08dc92b929d01ca1b940a087af1b4636642e284b50b5a1e0c2538cba819301bc6cf409d813234440378d18813304bc1fb8099013a3a6482b846301924164320816b2002441446083b720aa11fca858f7326061afc82943b7a20a232441784892b12018a0b5c0c920b219042318fb907ee))) (q (ReplayFast.packedGroup 6 0x128c25383b71fbd54b69b88fd3085608dc245803108ca3be491e88c9105e495c0308063018a09ec072930b05f2563a322c3ef0c8954a613d930aaa370d6496643b785fe050c1db95c8aa331e942e154bfaa42414c08094bf021211042258f730aaa056407d8369035d52fe08494afa9f23dcaa4dc8bf1ee5525679d92df1dcd52460929568a86304dc2a9540f82c640840ac847b2a163d929d7c1250a3254f29cbc1150f0643729a4c47b2a154cfe8568f3d20463e4c12d80dea66b409499a8f64a66f01a4002530f880606ec00e528585ca02d293cd5b71e0d48e608781051e7605a477351e79b6236d497051cb85f20cb2322c00500d23f8a286c6450a1a228a8d1cddd25c1449639b85f2a2231dfc89250b988f242e27cec34506593da66ec8d6901be351229bcda71b4a4aaa241c06b1f7d0fbe0368004813305244ae400589060014213802d217600141f7809901c710ac823409987de001404c848301c614da705c42b1f1914de0168e0b090210ac29b4e0b884e387496d958081c7026424192130916001421383ef005a49fc02280e3032e43c402991b52aa6561c9534d8f8a1e468a29bd09d2ac2406217dc2fb0165120e00283ef01324f6c76184831d8a14dc73281590856259475945378c82349c21383f708563acc95791c9090a44447608e4f29564b7c4604483800a109c1f7842b09063aca002c3ef0132001429b8d8f07da3e4c7b98f950c821b24af584811ec9363e29b800507de02649ed8ec31d32399476286410d9257ac745815907ee094c13e8d8f1d7e49e412988c9118220bc96e924b1d820d64091937c9b1f24e409285191c9e54f491e8359275e232229bc00507de02646c783ed1f263dcc23184812b5e3d92240c035281d0fb67059430800b4c3c0168099261e0fbc8e092850902259499b927f07da142491c846307ee47dc32086c9094e57ac80c847d252a094c13e923511820012240d28501324c3c8e083ef0292058c99b84811f3a0fb42848855239604cc029824d23cd120699b809902c605249428463261e470407383ef091612046e78dd320a6400482a850910aa129c882858d1e2e231c09991090a6e1dfc7b4448182920fbc04c930f23824a1499b8161267e21540af921308c604e40d88055049a46d46a99527042612046da94289aa7354ca14533f88c656bc80f53378132503c987528581324c3c8e083ef07ee429c23084a70a124cdc4b2909b281e408c0158409118249fc859847d25094cde8e090a70a12129c2308e1f1c3a039c1fb814902c621548568f3d0b1a2b840998441281e408c01584091182231c88485370efe3da496e90b2a66b190496f530f87de3a6476193db0132363c76286410d9257ac745933512ca3acc98792af1d814c3e23e864107ee4c3a99ac3ef1d863a646c78ec50c821b24af58e8b27b602641fb81631d8211fc987d50b118249e691e92f11c9d48f601492789b1f0fbc74c8ec327b6363c245923d00c14a6e03e84b4a47b0fbc04c81611a52349c987523988c60fdc8009059208e441494a88c087db407c85483ed20a53e7623183f720aa400482c847f1f39479e284846307ee47dc32086c92bd6408423f86bf04fa4d244609307246a14d4002c0050811472e2318f3b1e0e3cfc23f923ca38f1dfc1c746b58d5a1ad431a43ef885e0fba85dc3ff23664b6a480c4071202494a85cc6410d4540a636395ec9dd711dc22c83f71dd6542c36391a69f3b143c32091ca9f3711e423a904e9f3320bc9864f69a6ee484c95380d705f60f84059838f15ba0d82775c3f71ef6479c8044e3d8b1e23f693988fd080d38de0a489649c1700440ac8121292935f6add90049aeb543446046b18c86485a325c6432a1917ee2e78634880f1424257810b0a710fbe04c83ef1aea17ec22c83f7255e00b490a94310c961ac46be84770b1e141c25384069afb3ddc83385a118aa1b1c6be46b1a0ba54b47ba90610b2a143c3638f5e8c9700b4a1886b10c9535f623c93348d634abc36a86a7094e168432195eb0d6211e448b8e372b151ac635392af08b2124c20388e30a12230c7b4927325e23baa325c02d2862485432592af2a5a1b5422c83f72796238c461910527924a6c7b392f11dd1192e90a92af2a5a1b54016943108b20fdc85d8f990c8257ac814925725e203447a1823704a609f401484ab279201dc35894b9118e173c0da884d237117ee6ba845907ee4abc90a85fb20d6419482f923920be129c9e493911e3a00ac97890068bf700b4a1892150bf519268c793908bf74abc22c83f71afa382c2c7847708b23e6c24986d70d9e38f42538649118217ecac590a28c934f249c88f4d00564bc481a45fb898a141c46688dd29124a6420c856b298e1924325803b075617ec8e387b69f3711641fb88e311c2230c96e93c91e9a129c9789391005640d2705cf9d2182142423c86cf0b42191ca094d7da17242fc7cd952d0d9e143c3239337279535d66ba8e0b1af946b613d95ba880f11641fb8643262e228c21f88e31182124c32c84069c174ddc909802d24fe057c70492151c161a9c361850708ee4e1413d848b08b20fdc321931726e6228c467882f118249cc99f9371235a2b84a938447236a32c497051ada5323c52705cdd71baa50a2704d2af1bb63764a144d7da4264ddc6ef8ddd005a49fc6bcc15f2851) (q (ReplayFast.packedGroup 6 0x25229bc9391ec1025600283ef00e6025432291c9086200141f78073012a1914a93821301ba4724957802f08ca00940268629284608fc318822b108a122c29b80610bb609e40af8acd184213442728c10908b4abcaee842f108a4024833904f220a21b42628c6c908b0374957802f085e1b1c32083b72be2176c6d39005234a147c7758f608c8b140c130806b1f45140e217802500d63e8c2ed9105119220bc1db95b11f810ede36395aa812b001412c92f100e60014035803707de360cac583ef1b0636140398fb724ae038406c8237012a2324446882f11ca0edc3638fc109164b5c03143b787de190c01b8073085e00142328025242e4f2c2e78fbd2b9212240da952900c502561f7803700e610bc0028465004a102c9ff94c30b9e128c1db8fba80e70fbc0028465004a01cc8008261012a3c5ca5588c9119620bc4218051021e04247dc8f7302b2562402f409587de01cc6e7802f1a9a0fbc002900104c2009423291051196210c0288101009a09e4883407387de001432282591e2e00c46e78d4d095607042328025247a548446388cb20a62134479884300a2043c0848fb900e63dcc92b94bf108a22fc068858b112a01d42819461012919161f780311b9e001412c86451a9b109c21592db208d191600283ef00624bc47dc8d4d08ca009432295349a9b374c6e7810502263dcc829807b259a53d4987835f240919161f78dcf0062562c1f784a325e23ee4002904724ae191482a8599098a4b64a7a8f728c8b036407083ef1ba6373c9788fb9006200142328025091201840b68169065a07cc7b981b9020a572402885cf254114b600490fa87df00141f786450a5a106c70f8e1d255e11946a690b309164aac030823f02920564a93933e9a9b001429683ef0c8a106c811825b255e11946a68f3d1aa610ac84d89650292056499f4d53800a14b41f786450836408c232804d247a232441795cc9a9b4abc856847f2046387c70e83f7005e549c06e823f0456469428f8f930a1e4e1a462d5bd09ff132c24c81352b9d106e95790ad1c3e387423280250382495c2eb931125e2034406d90b31e7a354423f84ab247a426c46088c7098a233442688f309fe106a2e8c10925be4e72296c00504be191495783ef0a5a23142458061029205642e88427085647249b884651e62382c06f90988ba3191400283ef0a5a2314245806304f601840ac804d0ba209e412f8465004a102c46488cb105e210c02881011a9a49e408491071ec93536296800508ca009420588c9105e19141f788c50916018c13d80610ba24ddca93815f2b6e479a462c5d104be11946a6842708564724ab29019213a3cc487688c5295535362e8825f08ca009420588c90b0e43b48fb45d184be4abc23280250062495c06880dd01b635442eb840b0ba2232c245921326ee210c030805102b2354c0848d711ae64c422ebc42721c517460e0825f08ca009420588c91182231c2c388cd109a23cc8768f5b1e7e42bc6a6909c8a5b191495783ef000a11941fb85db0a5a109c21590e320324cdc810848524f62594210902504f605642fa86410d92363c7b2452d8bb6001412f8645255e0fbc232852d1b6236d481085d109164aac030823f02920564a938f6501be3c1a2e8d2af0bb640846d98daf0ba2175c12f846507ee409432086c908fe45bcaa88f0727fe548446488c10b0e243499a88a30a1a4ef40ac850b00be09ec90e948ca2df409436492af204236d46d8825f08ca00941fb802f2a4e0374109823f0456469428f805f266a09ec41c888f057a01441e08101035514b6002825f0c8a0fbc23280250062495c06e80db1aa214b4245921326ee01840ac8d53247a232c4218051021235c46b994289aa7353c6a94d51846600c495783ff08463b7498a452d8c8a495c06e85cf000a097c1f7852d25723cc48dc909c8a5b1914957925701b6134406e80d10bb600141f78465004a4bac9ff88c1118e233442688f30a5a3cfc8578d4d898a4a6427fd5d909fe001c2cb9143012914b61f7800504be00942328645255e495c06d84d125d64ffc465884300a223242c388c1122e03741fb8641252a4ef429685cf04be35348dc8f389a9b173c12f846527fe23042e892af237219041fb8f3b1a9a3544a4a815922dd4bae322925701ba0fbc95784a30956129c7ad8f3b1e721b24262823727ae1bc47a08bd10b2e0ad466a81a918f119161f780050c8a54b403492eaa66f4dc480c52eb9fc63ea4a9f8fe5266e4bac017892b1df22234a55553f88ca00949b88fd3085655fc882552d8c8a0fbc0028069238d54662cc95c4a44711042258489244654642ab51c79fc619b62ed8fa88c8b0fbc00280310cda19148e38069266f097c0128d931fca19043649217084e10ac96d8fd2a38f471c1f78645266e08dc3368fe50b9e001412f80312a7e57240da90fb1102223491793fea38f0fbc99b8ef909560fbc3229337046e19b47f285cf000a097c018922f237308dc018802527fe23244639257105e213406890fb001606d48dc466d87de001423280250916191412f952d00d2364c6ca93711fa610ac20588c91196484c92b806100c6161c4178843018a09ec14780510c86091c19681010cda0d641a4834f238d54b6002864504be122c01883ef0b9e4cdc6c98d95046e54b4ae481b900c2018c147959eaa7f) (ReplayFast.packedGroup 6 0x9ec141823304b23584a9883f1004a236c709875d0e9e190c9f9891708ca0fdc36383b70b9e31d402e8d6701a23d9c6d68db715b235026b3c3f1246606ac2c581011fd931d69578061254e31d40ac8d670ba23502709d0ed24e216ec8164d619e22190c6b08da32209358681b86c7204d08ce141823d2a4e4fcca9892af048e119436186ef04b23c448719257006208cc31080d101b6578c1968e271c76384c56c8d609e2300942328643242e176c81390332b4a3c42436c02508ca040409e813500a240b44368840a36f4b7c47050ed804a11943638479076e173c31a85f5217224cc486918711d235f4249877f0b1620b279bc357240d38e68d281aa9c23143c42c4db98a1e48d2495c2652a0d091e49582470a4a357c8fb8bbf085e4814422cbbf085e08f4a938259108a40926afd3f3255e13ea63acdb71b724a9a495c247255e2efc9f9823d2a4e245c12c95210a563cfc8768f368a571e0c012846507ee19043628c7521ba249c49588a3111a14ac97c48d58f6632f2123cbbf048e0964358c427255e4fcc11e9527008e004427d86b1085e4b5a358c641085610bc012846507ee3cc484b85d1117e382a27dc42f08564262123cbbf09f608c412386c30c89091e12c80250d6213ec118802508ca173c95790e727e6495c97880312a62245c06880db2bc63d9c30a8247244250a46af8e111c7212ac26284bf0b5a388a123c4fb24ae08c412c846511aa46dc3338641046200c4af18f6701b654c413d82c305060b2490e94291266091c70b51b7846200c4af19531255e386c8708e298506199a46ac4fb046238a446a4f67aa624a748708283245a067402f4e298c8211948b488e9121a487413d866691ab13ec12c84650c8254c4957823107ca0994333827b050638a412388e32a75199e1f291b689f72efc12c802508ca4abc9f9823d2a4e245c46a8f670bb6441446488c1119622342c388cd1086239402891b909f61b4484e8f3f098a4a642cb95d90012022487f44fba20a223447288c711e6230446e85db004a1194333921722d210f484e8f5b098a165c27d87d30ad546e685786d10b5a46e27b3d02520623c3c368918f22d123569578917004a11941fb86411ef21b142ed92eb11aa45a480c91211e0e407c2cb84c511825764a0780d107ca04f40d548d58f6600947bc85db0d8a190423283f711c623a4470883b230e230c46a890d25be014463a92f90a0a1a94080877f094609ec031805f088205642ab8f66a5d7408478592dbaa76463e8c7923ca2d3166c2494e2b88ca47448b491a89c5338ac71490e090db20bc43885db10d947de23f91f6a40b481496bc42b21394ae62f986388a7b442429e52a184f64872902c231006235328fbc7830c8211941fb85910a0e1afc21f8927080a47da04bc0d1012d47de32086c50cc947ae321886d0d86485a8dcc6690876124a8d1c27b0bea42e28c6c36f01f945be17282e7071540b678795212059448697c91052aa1091e8c3887f0cd6091c3bf835927b1199e2ed8667220943b63688d8ea0cb16b436884929fdb01448c6849298eb1b1463a4f9b8e1a12ea7bcc6c52b553c761ac91ea9dd70994a6b464587ca1912704c74f0ea220aa6d9c1b3018a06ba6d7d31b094e52ac79c4845a152211479f951f2635369e1f886ef235a48b26c7c475085e11942d094bb298535f632086c70cd535d632086c70cd1354ea7980fe9a9b10c40234ae38b9e2b8c0fb4c6d81ba4482608c5c90e6e18f246dc5db220a2324438882f10db562416d821303a5211625390a88b9318f431d85c90be5191613282dc8a3f00942a7855509460404a9a4503894e3bea241c519026215521f7c2ff2ad901ce0959576800b001402683ef00e6140c803894d00e60fbc002846520ae120c78e842f2792232c421806b1f7e23244178503200e009402881091ef20564a7c805f091609ec961906a890701cc1f78503200e0014026894d090601cc1f78ddd1bbe147c245937724264a9c18b91a32a4d147e03983ef0906415c00292af20ca549c01780dd20d611e428190071bba377c23283f7045608fc8d2805f0a3e09ec7bc850f26a5140e24183ef00e6415c217800508ca4abc92b92f120ca034406d8f1d0b2a57646a884c52099120e1f7807320ae120c0024095a33e22fa039c3ef000a01cc04a864504b2140c2178465004a4abc422848b00c2018c0ac827b1afa21b49e488c9119620bc4218051021256dc7b0486d87ee3c0c77091050c8635d2422c503255e10bc2328025108a4f24a9088c911962234417884311ca0144080810910da41847bd81590a3254f402f835904f62b42436c47911b5211678190291e3d191600282590c8a02541f7800510da2114566c96502be3542436d21326ee122c2328031255e495c03080db029205647048f69262235ac06f8d46908b01cc1f78f9b000a0254322842f08ca0094957925701a221b4465888d1086239402888450202042446d904f15b2419a46dc6c72a764f2c24990691eee162c1f48159035d21b6321842f08ca0fdc9e493ff1e3e211425184a70d8e238c4708f19230e4c5c46d866b0a0a53e4092877f0882155a422cf1f1e361b1c9e54645800a0fbc039809504b219140358d832b1919162178465004a01ac7798fb72792495c46580d1108601440848f5312223fb204ac00504b2))))) (q (q (q (ReplayFast.packedGroup 6 0x42f623281312aba244488c80e50b860d24a71877f160e043c6568f06960f2c1c0c98b0c966310ac7e94681884e08f40238011009643d49de90e708ca00945df806324f6017ca0c8441089612249ce80c50d861bbc27d85c301ca0c4c1ef816f05a6093459881010262014441e883f111a442434084651b5e52fc80f925f1e0d3f763a787530df61c1c95c4fdb84b244827ebc25922ad3f562d490bc9f4f16ac8524b31849a059c07e87cd06e6120c59884291f4e3f5408781131e653f567ec8fdd1fae3f6c8fb8fd496632cc4a6791c728d5533e08781131e712d4e7ef8fe125ba3f92598c465004a0144a5f883f2212533c59885ab0b3e4292598cb3116a21f645a954cfa1623d0492f90aaa97f471c7f1921f1df144d638291348d0321042c384650d013e9e012846500a221042c38681885201ac7ec84290d02176c7d3468188523f646ba8fda8ceb031437580e5069e0d5c16e863d0cea1a0422a849d0af61332a4ad4d300c13d6e7ad92c32aa151ae77c8e2b1fbd506602f82db018a503e1a780e4a7b3481c8c194d2a77b08cc97593f3273b10bcac0538f896201f40585353a14e548479e533f9e1a54848155337870602d299ac4ab094e3d128c6c2551e19025e1178013218e0bb404b422d802602e48c64221845a0884196531ba4e6231c884884d095e215403b8407029250640494671881610242e784a30ce14c5613492f98dd608c42f7954f2a1149a637586850d0e49a416e82d70c9e517c8688634a5db460ca2f81b28c0711b494785570f2a180a95ec02f253a1a143d4837b28be0e0431a820f25da12d438a92bca5db00bcae780b705d60cb2975c23d0dd609b4a6852d786b2092295dc597250b1ecc66d52338d06485e2298556a40b09ec923411f80f6047c0574dbb84aa36ea8f5c255205546e6218841ea243095480d511184aa3ea287fd0ff0b4e09547d950ff84aa3eaa81bc2551f5d3fee03a93ba9c731e3c38b4d618f5a11b43454d5384aa407a572c709096923ae375926c8d631eb4338452b805e011a1dbd2910ebe1cc40fb428987661af2142c2850511074e175928483772efc12c8465004a0edc29581d304ca38ec0dd85cf0816232c4218051021e1ac479f8f791e811ac60e990e70376188411e82590d6106ee0e982651c7608f40188f1121ce431c29583b7177e09641198465009a541c0fa801301723bac07281b903760c0419580c5299e4c7c030805f0b86110422582c911d60e1c1b6851f1aa6051a475c0f91ac22c1c0bf8ae483a714ac1db825908ca0094475840b1196210c028810f020a38e40e98f069c7300942328259076e23ac20588cb10860144087810503a638e2475c5db1c7214ac1db825908ca00944754e398a560edc11e823308ca0094a7294db23da406406880e11b6236d449d931f2042166426292d9097e3d9425184a70252488c80f48eb9e0e043c028883d111a4482443c4a30cdb050c911452b80d60ede11e8bbf04b208cc232802507ee19b48738031218e09942188f111c76190c1db8fd31b2a3f947f3847d1c7214ac7bc8ef91fbe173c443950729b10ede119866d04ca190c71d8bbf04b2009447585cf076e3fec90b48eb8cda439c2188233177e54741328e3b218e00c411e8259004a541c0fa80131dd603940da81b903760314a67806100be1b0c220844b04f64c2c88788eb124e44444af466d977e09641198465004a43fc336840b119221c44178fa91fca3de481b91eaa1ff2efc12c8233004a43fc88285db11920edc438882f0c8647ac90b83e71ff71b447fd50ff977e09641198fb10d8e43fc7788465004a4f24465888d1086239402893cb02123eb44888f50a1ff2efc1198fb10d8e36046bf823d08ca0094a7294db23da3e9c06880e11b1e4c7c49d8fab1f5a050c2ca84c52576488a876c88d247940de1f38fe6a067043ca9b43a1821e01420e9c40b119220bc43895bb0c8606dc0e992ed21fe4e3c393833305e61d9c1d0946b22f540b6381875e9f3b1d4c3a7863a9ecf0f9c16e4f1185ca0ba40f84e3b87ce258a71cd0c7045e439c77582ff29b603843109409065a0a1c16b428985120cb20eec40b0812173c251803704ca0bfc0a181dc90db044c02846b184ca1ac413d802508ca21b2709d0f90ebe1ccc2ab4db7aa423eaa6d6c2e51f39359e0db938e9ac304140878ee69abf173c495488784ca02e403084891fc217447ac8131223121b6a068eeb036a173c97d930a908b09ec96146b184ca0b5a334c811252108ce436805f02b208cc21391c921ce2efc012846507ee227c12c86b11abe0674292922d108a1b0c32086bf124e20e4334805123a2176c0868ede90db0a2c13d8233084e11941fb92af21ea439c9f984fb122e096435885250a0e211432086bf11be20e444391d1085e49e2123c965213d08ce11e82330c8a199c123464587e21bbc91642478466091c1f2922c848f091c11e82330c8a549c95786c31e21191612683e505a508ce11e82330c8a21b246dc0310e9e1894af190e090db091c141823304b209ec11e952727e654c45df92af004a11941fb8d6107e2190c46d886d224240648108db11b6a2304870940f266a31d609181aa90db00941238283046609649578bbf047a549c13d8d6107e2236ca988e130e9e1d7463a8dbd10da438471c4c75848e4abc5df823d2a4e) (q (ReplayFast.packedGroup 6 0x30660358b0696a7541c31093ee960f2c1c28180c9037611945df8eff195a099471d4b0790da2c1a598d4db25cd2c1e2818b0704f603240dd8bbf1ff121b62818b07050e0a0c06481bb047a536c8f680e110da01ac70e8e1f065921b66ce8d9f0659140e436824d25f22cc4244931d10da09342818b07050e0a0c11e86eb05ba0f7c035954b04aa36d41964b3190da09342818b07050e03242328025166208f437591ed0dda0b7407085c316a64af42e7840b118e44240358fd91aa6129ca884b53828653c2598c86d0a062bcc0648465047a10c4376806b2a92543c7ec82550b2e1d0c262901890db4c542818b07050e09ec0648465004a2efc11e86eb10da09b460c82dd07be2cc495e85cf08162324465882f1086014403581132a8d2cc60358b5290db1bac11e8503160e0a1c13d80c908ca00945df826d0dda0b7403585c307be2cc45a992bd0b9e102c46488cb105e210c436954696a7119401294cf00a2210441e882f111a3d6c20445038a062d4c12692f88a0708f45a9824d160e0a1c14186eb05ba0f7c2818489263a09546bf8d810659140e5a9824d0dd60b741ef8bbf22222bcc218951d0dda2c1c14380c908ca00942e18d6321fe140c95e85cf081622344728f0104aa548a281c4b70a0632dc5e09523009e071459f837918a1358e232802507ee11b4a8a9525165e18fc2e7840b118209547d88fad25be3d425a9c23d262a2d4a648c26900623c4486382870506536c07085ef0dd64a741964b53960e2d4c60c826d091201840b4931d050e09ec0648465004a2efc37582dd07be324495e85cf08162324465882f1086544c0288d63021a35949724c91809a12dc42981470a062c2a60cc48900c205a4583828715e6144c3d6846d04da0324232802508621bac93482dd2a2a173c2f683df0ca2102c1b088cb1086014408083930aae0c1405591ec9633144c23684650b6a2c62376c26d0dd92d4e5838287050609ec57980c908ca00941fb8bbf08621bac48b8c91005e536c8f680e1226a1f3c13682dd07ce170c59892bd0b9e183c20588c9118222344178b5311ca544c7808ff513fe307c60c91b30d2a36841964c918dd62c1c13d80c908ca00945df826d05ba0f9c2e18b311922220444684090a0712ac2814c919b6e544ca908c909663119423687ad2a86147a583c0c903762c1c7b38fdd045e2cc27eecf67160e093402f8af3019206ec16b82d31fba471c863834f018a188477580e49fbb0ec481b8d9d1b3e431c062834f065a18549104f67847a3d9a7ecc25520413d9e583824d0dd60b5a583c23d160e017c0a48063091211cc93d80c90376119401283f7177e47b40688f671c6601ac859909b215a191c2cc84c5264a12fc44390a69ecf2c1c8f680d100c6122493d80c9037611940128e331fc63f647f88595098a12fc25184a70cda3faa583c23d160d36de6db8ef09e03124c7fa8fe922d23fba583cbbf01922c1c719c6eb1c1b09b416b4b0783762c1c2328025206606ec2328cad0dde36be1f382da8ddb1bb47b34c91a5863c02597c7ad09052c663d0851e95e7439c06481bb21ea08f40258daf255e54c49f98af305064bac06d84d11fba438438a87031ab2383471984bb095613146484af39b5e4abc9f9823d0096036c268953102e243d406481bb177e017c3228159033a067c0cb87cd05a648b412686eb15e63cf47a68f351e923d3c262859525092bce232802507ee2b4485e810915e62cdc59785ad279a2c6285ecf9f25b63e826d7c23d21ea439c06481bb177e36bc13d82831ff21bac7ce8675090a481c1368f3785ba517ca694675847a1bac7ce8047002a012c87a8bbf00c2031433a80e5083e3cda7fccff9217a471e0358fd6a17b42f40358f3ca17b119401290329ff311947d78eff1fee40dc43ed2c310fa48f26d7c23d009643d406481bb08ca00945df805f2832031437586ef01ca0d3c169824d160e40cc656cfe31fee4b6c7fc4c1180a201ac0878d4e96633f5c0359036960f3cf40358efe95a342cc8568f930d03191c2e845ff8aea13320a6c05121ca4b0a064d3bd084e2efc87a823d0096032413686eb1f3a506416e828307be0f9c07280c500c225949ec40c9884e08f402590f5277a439c2328025177e1a0413d8287029a12144b2841f018a03941ef8357069203242e4863d18220b7438086fd0b9e0934266816906c20e3c0808051108220f4417888d081e10bc7ad40c9884e08f402590f5277a05344b280c501ca0f7c24284210bfe107c340828704f6439c7ee804700221b0c37782c3085e259406480c501ca0d2418880d108ca00940268fd7166205bc2ad84c9195a48e40288b07108220f441791dd1b5e051c568879906b20e326d7cf9324aa3cf23ccc799283d32b677c8f59021252fa598cfd701920314072834908ca05a4a7184cd0efe1c0438687af02622cc485e8b07021e3cf2598cfe3195a3ea20a6c681050609ec21390e7047a3f740238011009643d49de8bbf273a36bc903835701ca0c7c062931f00c2245c2259157085e3f5c0a68b30a2af03fc07c836706e20b720a6c4fb08ca0fdc7058105029a4e2a890c1312ab936be9ce827b08ca009437782c3059210bc7eb8b312242533c028883d111a36bc2159018a2434e740688465004a3f5c59890bd1c1604140288841107a20bc8ee925524f1) (ReplayFast.packedGroup 6 0x93413780c9177e08f498a86eb11d60b5c2f490d10836092c74584591c75106e375823d084e3cdc31d424b8a06093411e86eb05ae01741418489090a09bc0648bbf0496106c7a7424b84de38446dd802b049a23ac2e7840b119220bc460823d0dd60b5c2f490d1262a06fc226844b089211cc79b863b04de384412682d704f60b741fb8647036e228c12583590e261344a1c84b70b7e503c4a44713a8721c4c01f866e8e273d6cacc83f7008600449e080ff09822b4447685091d91140e2818fdb00c60a1c13d826f1fba032411e86eb29b632447fc802b2066116485e92c31fe222042e7888d253a1c4c20492e5094e34aa85ec063050e2efc69c8d3725c940ce03182871a52349c9724ff980c60a1c68a8d1325c93fc601592fb25851c4e236823d23da0384a6d86eb00c60a1c01794e5177e4a74972871323664344228863525661a0a7edc5031c673f6c7194fdd884e43d27edc02f089246cc244844b08e6539413780c9177e0a0c143805d047a47b46488b310e0e3f6c0df807b014203e27edc3f71a4a34446948d391a62343432384590b5e35fa719c23d1c653f6601584be9eb739f42838e7a9aff13144764d65911a103a281c503084e3d6c064826f1fb23d3c281842721ce0fdc5df847308961214244915109f635946bf8e0d047a1bac6b18647036e011c13d805d246a4994008850722ae399a7ecc503084e106c7adc063050619d2706c42f1d8935fe74584291d11359672784291c99358e11e86eb2832012a281d315019209bc6b18f4f177e35fc031806104f6140c33381691c19140e0a48f4f00563d6c0b48fd7119220bc6b285029faf102491e8f67894e39427adcf4f1ece3d6c23c847f1d813d9e7408e571d9a4c047694f5b87ee21f47288e53036e191c91d4d7f819209bc6b18f4f091235fc7064f4f88b2118475f4e0d9ce2391c74693011d1d35fe064826f090a12247088d63177e03241378485091236ec2258473047a1bac6bf805f04f638345688f0184da455c16e801100fe0f7c07280429c1b0fdc0db8647246a14242878ec89aff08f4375805d1c19358e98a826f019235fc6b1843708b239e4745841b00c6018413d814902d2491c76088831212116421a84330b3252c47598e418862325a6b1cd7f04de03246b18e711c8e3a2c71d806102d238fe747859d00c60a0c13780c91ce219d421891d91d1138ee13780c91c8e39c424284891d12258c7474d638836358a6ddcdbb1d0138be91e8e449c3f1b2c9a84e119c2239e26d0ce811b423912708ce4f1d663b04707c59923b136ee72b8ed312c63aea1edcd311a5e0f6c96d8ed49b6f3a047228e791a22343c1ed8da1a5b63a0a6bfc26f0192106c03081491afe36067388e5d1092391a6bfc0610292018c13d826f0192358c21a843708b2399473c8e4f22e248249234d65a5862bcc7404d6380c609ec375802b2a2a549431f85cf264d32b623c84771da5306691e8e5295e7212472b4ad19cc6396c7218e6912c716bc8ec48f3892623ccac985b31da923ce74191691cf921b6143805f07620b6a333ce711cba061472341e39cca39e472781e31d81140e9618e6c88371134375951487b304349cd40c98a0631d4333824d07b2140c1f28c1915e603240dd823d08620b74169841b0d860a0c479886d2a62431c0188f1121c123ce7078d8f1c5d21b68f58d8f1fb5199e1ec8c19019206ec5df86671e9a548485f4667847a0324012846503760f6460c9335081222344728d6502024d4c28183e52a6254ec436933f218e00c4333826512c6036c141916f1c8250a2436c3f70192009423281bb07b2306499a840911822efc28192af15e610c448b864711461414464882f1aca04049a981b72586092413d835901d61914a9e8cac87b3140c1f2813d07b209348b78c192a624abc57980c903762efc11e843105ba0b4c48b86c30506106c43688f3218e38fc870441b88363f5a479c50307ca0f64126823d05a60a0c16e86ef0d862efc9578af30862245c09e916f183254c406481bb08ca21b48638d8121c121b62328dbb231a43840d9858b231e124a1ecc503027a0f9460c92af15e603240dd8465004a2efc21883d91ac63d3485190c1247a12ac2ca84c5119612fc42180d100a221b4628810919590f6628183e515e610c460c92af019206ec232802507ee2efc70e8f3d1c3e426c856923d09562b441ec84c5118e31442c588f301a213f26b1c50307ca08f409e8c192a622bcc06481bb08ca2efc6db8d7f218e00c433382651ac6036c141916f195a50a46d08d5a9b6f140c1f28c192a622bcc06481bb08ca056462888bf2242017c01f82eb1b3a0a0ca148d819ab64b6c7204d7f977e140c9578af30862245c09e83e5183203240dd8465004a0fdc6c080db1b3a32b46bf88e31b4254ec7a74da188ca009408495369b3b54c432293d727aa1bbc3d285bb05064d6c1ee4d818376119401283f7036621b40d5858b195a05246bf88e309261b2c7a78e11218535fe41d805102123c340db95389acb11940128051266a54ca6b1c22f218e54c49578bbf0c8a1bbc2dd828311b649c2656d0bd1dd931d611e952698a3056463a4c19a5d6140a583c05f033a0b6a436c3f10b7606ca281c86d160e140c57980c9037611942188c191e7a426c0c2923d021e3e4c460911d119a001c94c89112159))) (q (ReplayFast.packedGroup 6 0x25c3638503047a00b4021847903c615bc244931d00c6039413d8357069e1b1c23c845927924b6c464888d121a239490c84930f62162c2d78c911f6515be22c93c9111a239424993cb0b5e3eb204bc50303c6092c04b8f0c8a0708f48ea802d0086496456a844100c20314a6c90d5069215ba04bc23d23aa00b4021845903c6092c04b8489263a24440728349069e140c2b7c2672142004a281cfaf030a3daa04bc029047a475401680431a9a078c12593c90956231c426850324b22b5413381010882025c0308621018a435416e450388b23ebc80d8963205d14060f1824b01924f6c2808e8b006208bc7278e791a9a3844488856e8a032b4412593db0192199c60c85031c8a16bc13d86c708f2124c474890d217217d447288f111c2233447188c3230e03246848d0703c6391c86380d1045e439c3208d4d1c9a1404729931f06ae0d241a785fb0b9e18844b78d748bf7004c16186348a03131494c921d0a02000472c875708161bbc2fd450384964f6c5688c1904f6199c12580c9177e08f46a680430a06122498e80e506ae0d3c363847927922324446890d11ca486424987b10b1616bc6d08c918dde20aa281c4790a05306612593db15a21b1c0f180c900c6122460c8e451ca6564c47088dd1c8e08bc86380630912394c722859d24f6393402f814908f21314a0c85710dde1ecc72c4c1984964f6c031848924f611e406485028ccf078c06480311ce2391cacb8e8f1222199a568c24b27b6078c0648ec31d22395473f847921ce061473589110862140a43ec4591c79078e0f1939f03c600b4a608ad110fa078c1258bbf1fee42cc7a68459005a092c5df823d1a9a428c2d7818523b23e7c48890c090fb078c01694c110f92b4656881e3005a3062579c489263921f611e887d0c8246b42ed81e3005a010c01580632832110436195d100ad21f60f1802d10fa115c4a4487d83c608f40168d4d04960fdc648827b050e21f479e8fe32136061423e8647247a3e4c46089112606228c8568507214d21f60f1802d047a010c068824b08f221f4244931d122201840728149069e2bcc77f8eed0c8e16bc686824d00a60b7402b81010d8611bc249910d1e8934360db86471dda11e41fb92350a124ec47a24af3836e191c23c802b07ee4f2425592db119252e47d0882f0dde2bca43ec47903c600b411e804301a23534015824b07ee21f47a48f351dfe16bc262864711da12fc7769303266921f60f1802d047a010c43e844100c24f2406288c902de20bcad192c290fb015c126887c9923078c0168063183311044a4c26b00ad078e0f1894901922efc7628e0d177e03249578ed304963b5c23183f7220a23048d6805f02b2192c736494981922efc0f18ec5085e078c4a44ad1a35a018a4a4cbbf0192092c76b846307e33a0472b80d30b5e0614aec8e6d098224446dd84852371078e12593db1292078c06483f11b4e176c015825715a23de476343f183c608f412580c91d8639549e492db11923b64417864507e21bbc13d8af385ba093496141e3847a078a568c02b205111ce01591f483c72524239891103c511ce2398949849603242178e4f1d8652ac21588c923e23aca239c0c908e639e47608e4f1c2216644a44473849603242398e531caa1b1c6bb4503a792140c4468ed11cfa23949184473977e0324656824b279211cc446827b11ca2b442ca93cb0a061b1c2428431083e453c73f4ad1ab763b42281d3c9111a23942ca93cb0d8e39fc8ec8eb888e74f2496d888d11ca11cc9e584930b5e39f2239c6c30d8e0b6c1f38ed883c7092c0648bbf03c61224031827b08e656ec2814473ab7639aa0f1c1e3195a11cc7218e5b15a216bc4a4c4850862453c20f447388e61904281ce55030a39fa239c3f708e623048828e2f1832499472a44339a1a342c196424ba5d6092a20dc7b319c9092e11e84330836092c031826f0192536c6488ff8886708f4137841b1fba00ac12585030192536c3759033217a1bb422c8433253a34f42e794cb2a7510ce12682dd29b642f40178063050e0a0c9728dad1a7646cc36589e5038a28d220dc26f019210cc20d842721ce1c4e2178e8a8837092c030841b02d210cc0a4826f01924c546c0441b886609bc064841b0e2523ce68988eb80623c42389c433049609bc06493151c8e3a2c71f8e708adf0614732447387ee4b7c72981851cf910ce12580610292140c126826f01922efc11e86eb05ba11cc219843508b239e47278ec51a52349c37683df1d8e53f498f8e651d824b143d9859f10ae24142b74473847a140c12686eb05ba092c13780c907ee2efc2398e791c9e3b146948d270c8e0f7ca7e931f1cca3b0423f926488e700ac125806305061c4c23988f3049601840b4931d00c60a0c281824d01922efc475823d029209bc37582dd1b6e25247198af31cd938ce2d984791c661b2ca5d8fd69c6711e423692690b9e102c44688e50dda25242d9934c929339644248e6e8e27092c03182830e2623ce21886748e27092c03182830e2623ae21386748e2709bc0648bbf1b7600ac13780c9177e11cc3898cad1b423f5c7ea888d11ca23cc3658e591daa476475e4713847a140c126826f01922efc2368cad1b4249a42e7840b111a239447986cb1cb23b544b18ebc88e708f4376424b9c66092a20dc459262a3a2a125c4850a06) (q (ReplayFast.packedGroup 6 0x121493d8431083e10821edc7b30b5e034c363845d08f219041fc842d098a49948b493591cc2238c4728507230e23c47548d7d09fa04c49d94091812e3a9c73a85af1c96034c363845d08f2347c68d83db0912244498f806300c239841ef827b0292040c03b85c91102220c887887f23ba216c435892712660244049925322e206546ba8d7d24321cac25287650ba61f64a4643db847a21b404b8ea71cea16bc3638bbf1d560f6c2e483e70cea3ac21edc6c708ba20bc887887f11d2249c49995931aea109c2e783da83bb017404b83f103ba403c79280970c8209842358fc7021e0144420882f0cca122483e8839090a41bca44907b107e442486f890d0bb21b0c37790dd0efe120a332d20500c5120e8418fc720fa170c962921d1f0209ec24145d9812e17241ef83e721061b1498f8fc720fa166496293a51f0241ec09885c31699172611e884505b5077604b866500ba096404b83f100ba17640ee86ef0b9201ac04b86811f4917262e1806b084e025c3338fd11f96121493d84210f66166c20fc28705864d7c60f41dd884e195404b806b1f4a199c340823d009612144b2841f03ba031426683570e0217222ecc0970bb209840358fa48bb31b1c2358641012e01ac7d286811f9617649e586ef11c623a47e885c31076461c486939700a235f490e8fc902121dfc13d8f550907018c22084828d0311ac04b84891222018c7aa827b021206dc9e9930a8bb308f443680971b0e362c363847908d62efc7e585952796238c47488e11076461c48691d11aea35f42e785d90ba60f6c2188fc507f24a24286850b291a1f4433ac7b30f9a170c679466580d63bd21edc23d00961b1ca0c91a30c6d017604b83f1047a017495793f325d63cac83f8ead0276423483a845f01920fe41f28c5129a23e1c1268680819354c48708283160d017604b805d20fe3f340358eac80bb1bac11e84390192025c02e40c98192025c22f846920f61bac3538665084e358c14183db0ce91a9e11e86eb0871199604b8fc70dd64c7c0ee907d20de166426292d91f0253f41edc44d2a290326375823d0872025c064805d9d4e0fc402e40c9847a1bac21c809707e2199411e83db1a9a03221edc6a7012e0f6c75346a7812e0fc41ed86648cdb4b0c8064667885a3f12332c6eb047a025c7e3900f1e4a095408780d300a2210441f882f10d64b0c13d806300be0b6c2448149078241f42cc819487b71bac11e83db087309b4a6e43f187e2392c0138e8687e3008c0108f0487b7007c02e424b87f2174202ec1dd263e08f4375886d012e2efc02e845f1d5639d42ce86ed1d621f342e18e1e83bb259421894d9113d017698f84790dd608f404b80c91d5639d4752859d098a191c1fc88ed00ba3982064c06b0c8e4c7c375823d012e3f2c77a8fa51f8a09541fc85d11eaa0176a7e844b04da3c0402e82d6812f2efc0648097005e0fc40ee824b0cce3fcc69c424b9a6e46d456a41dd812e0fc47f983f1012e431c07080d903820f6ca56822f005e539412580c907ee4f6c3368667064a0ca43828d111a6a34a432384790d8e16bc24988e311c2461c0ee891108660d8462a8d2d1dd61b1c2e78d750cca09343bf8143087107766948d110b5e124c47188e1119a230c6928d310d4e4a64696800103b919b60e08d331a4e343c47995e30b5e11e4363824d0b9e124c4948d748ccf0fc404b822f1dd6025c1f890c701c2036411790e70c42183c436922106590fc604b802f07e21406135959a88e7131456b81c918a50fc604b8fdd01922efc1f88d371a72092c76b8e93012e00bc8d6805f08e62efc06483f11d26092c76b91ad00c612247698ec5220a223447284631d02564c36186d11db608f46d74473a4ee486a1f8c3f118ea025a1f8c24b27b6025c7ee94e5019208f48f694db01a203841f88e8b1a52349c75990331cf200ac98f8ec10b32131425f84a3094e19b475f43f1812e08f48f680e101a2536c12593db1fba539406483f708f20fc47488d151a263a247388ff90c821b1c98f85af1d1e124c26286a711ca23b474688f11cba13f409584a324450fc604b8fdd005611cc04b823d23da038406894db04964f6c7ee94e5019234cc69a8e7f1d724c7c49d85af1da2131425f84a3094e19b476540978a02431c04b925915aa110428181e3832e018204bc1e307b6025c0648bbf1d8a2efc0f183db012e092c0648ed708c634dc69c8501218e0fc42b7d5310cce4382280c1e307b6025c5df9025177e078c1ed809701923a4c0168dbd1b7e08f428080431f62036c9529531050650a2280cbbf0496078c1ed8097206a118c0648e93005a3c3c11e8d4d203a16bc0c291d91eda244481843db87b6109c11e91d487b7109c87380c90e25025e04b939f012e140486380db1aa2034411790e72a624abc12580c9177e245c9ed856f0cce236c4b183db1a12341c87049639a52349c87043dba47a223447286c725b6124cad28ed50b160f6c37792708ccf08bc714456fa7b63b0c72a8eb915b23b42280c09703c603247238e8b255e0324747824b1d22118c36395a4812f078c1258501012e140c8118fa91e0e118c2b781851ec915be48893032a99025e280847908b2078c1fb8503012e1b1c2b78ef10b5e124c47086671e16244476f8c5527623c22333c6c70c8211641fb86a725be3c249818ede8adf) (ReplayFast.packedGroup 6 0x19b60ee800710be117c436866d255e025c5df901720ee423c79689650292056412a871290db217c0038097177e01ac7e7485f800e211604b8bbf210111ce23992c48a03143c93e928283bb001c04b8bbf03ba3cb4017866d108a14047574845977e025c7e7806b210107765df8097000e405c0ee8eaf005a420442293891f9d21165df8097036e09bc849825707f211d422e8845211e1224488806300c23e2413d814902064c1c28493b12111211622e84750c860fe49328f8926064224283923504f604b491f41dd977e025c0039017210209540ee471381be3e220eecbbf012e01ac7e792af211e117c0ee90890c8b04548e893a9107d07765df8097255e423ca9881dd1f12037c0a4864500bd009e21e9246800f025c0038da9004e37a41ff927b29ca46cc13d801f005a347412a92c3105e21046a491d11be60bac8b68c1100a2362408488bf1ad9009e04b8da907f211f4013802f236646d4224806304f6191c0db87131a3a0504137805500ae37cc6fd8127049a119c6768d6c8e2709ec6d4802304aa4b0c4178841005e0b941758def22da0144035810122023622013c0971b5235240138d1d005a46d44a44027812e37bc8b680271bee4abc376c06b1b11009e1fc82e705d6025c0138d6d00d63624353c15900c2112c07f4027804e191c12a85d0819311f43d98597098a15c2003c007005e1404064468188ba116c84340c9800e19b406494e5012e3a94003866d0192001c33694e5012e3f14a72809700d641ba336c3df005e5394a989527243608a493b88c487bf122498e931f06264b92064c097019239d400383df0907025c7308ea71cea199c340842d00c6017c24481491d56143ca58823d121221b447386c30dd6120c09d43df812e3a1c003809712223aac03d8ea7005e199c21684c500c6017c224814902ce059400e8229036a19b41ef843508b652c47548905259a21fc96b43df8c8e11f41fc932507be3aa4a8d82488cdb093412b82d70dd63ab21efc59d08fa2204441882f11a2242447484190ae21a54ac940c9800e025c064843508be11a47e3900f20f606dc12a83df1f02117c04b866700c6122483e84c50b323f7496c43df92224714966907d02920d641248883121252c2064c00729ca199c031848900be4b8c23e83df0c8e1a041df83b1012e032404b866d047a1654262802f012e011c43686ef0c5601ac2e18cd71fa2336c3ef8c768d03199c031848900be05bc11e94da8cdb0fe47e38f810b3235fa1efc09707be001c3338063089200bc03d801d00be059c0b28229166206f410691ed01a24e3421381b529ca12249718149089611f41fc8097177e008c3238255019219b41229235110220bc28388f11082014408086810cea01ac36384911f9a3f2426293290c051a067e3907b0b32131444384fc8193032483e466d8cda19d436186990d2e0b6c34083e70f991a062628ce08ceb191c1fc806b2796238c43f93410492546c7e4466d8c8e11f41fc8fc70b321314992907b259a0d6412488811106234448484190d3e15c2333c283050e08f4598466584aa037a322c28307ca04f487081aa8bb311ac22e8ea68ba7052406f45c98c8e06dca6244a588321a449e5448388ba564a239d571083f217c48743f180860c54a6c43df9f4a01ac807424b8c8e505c961423984ae096474340c980d63f2a02ec9f103922802003c23d00ba00b402192b5047a01748ea8427005a010c6a6826f012e001c12680570882115c221844508de018403184b729b209ec141834f06920b74361813b0dde1714125847908e6124c474890d24321ec4064857f27ce1c4424f82388193092c320809107be109c9e588e311d20324486921d20f10f7e12b90128497095c8074007847a0174016804301a247542138d4d04de025c1258f2b202a04ec83a80272832191c0db827b048a22048ee88d1000e09ac9d88053210e04048fc4007800e01dc94c9344849708f402e91d5084e00b40218d4d012e09ac9d8805300ae0404096844108ae0184031814929b209ec1ef834905ba1b0c37786210b8a0fc423c824b08e6124c4fe841f11c2315480844738b5e16847e4441f97d22e1c0e48c168497092c7b143f1a0de41ec7c083f908fa47ba125c4791eaa16bc96194ef092503261fc80c90dde18843159341202246ac262847319a103262ca84c519a9024606384d080bb025c02e864101224abc9f980c91d4e3aac752845d0d8e0fe421693cb11c24b7c0ee8e608193017412c805d08d62efc04892af27e6245c320809707e2077412586c701923ca47918ee30b2a0fe421691b7092503265df92af27e6245c04b80c9083e42448398f850b5a10b40848fec883f107c13d805f0292037c7bf8f8b094a1654262953b0f66459c2b8441f8906107c252c42d1efd03269f992af047a025c32286ef04f6032444f8427083e404c7c292c302124f4a20fc483083e3d8a241c1090ba201441fc8841105e19b220fd2c329de4f2a125cf2520fa41bc1258f8083bb0f94a988159272a3142048c05d012e0774743825701210f6ea6c80428123017404b81dd1d4e1b1c22e84791cea3a1c72583f101a616bc04886ef1d620f6c244891100c60184730827b0292040c9618883221e21fc4358927126606546be87d924310f6e04b86ef1d623a9c73a85af1d56170c3d983db1d4a)))) (q (q (ReplayFast.packedGroup 6 0x1a9c6ec8d6917d2305c4b18de1063a0c6c148864700c6174422486ed1a89305e18e831b1dba0a44608c44900c52fa600381d300da217c35392af1bba2f3c22c82e5091601840a48be91252258a5f4c2e505d63da406e802f026a02ba219c4850841074e5f4885f0e061c5417282eb0866341c06e802f03a602bc09b84b488672fa42198d2b179e217c9578d2f000e345c22c93d51a761b5cad28be9000e2f3c18e84291a464dc4a544433979e00a442f8be9255e34bc21984770d4e342c22c858f021612bc203939b11ee109c21488dd192e348a5f4c85f15c62b645e7c85f1bf6001c6e1806d15c634725a9c02f220125be28e82e705d625ba219c31d06360c4418f82e70a0e143c69593af08652cbe13482310bde004a583c47115c12b8e09c8058890f1934236848685d30ba417285ef26112b66003800493fb0b9c172826b13f92b4609090f093fb0f941c5496f82ba03fa353c2e705d61a9a4b1c25104aa369249dc2511a6524ae17482eb007b00f400e492984e617bc901485f9252217c037806d1a1d24a642f8293005a01bc4228d88921f19fc2f9490b90b6494a42fc00710bd234601688d091b7050c46d48f3885e10b46f448eb845e23aa46dc7ad2a052366217818491a30ba417583ff003923161ff86ec913f1c0c38a84b4910f04c43a2485f9b06217c0358d1690db1c9ca3e485f805a370c422d4b500091dbe13b94828e8b1464a804713828a1eb413b95028ddb00bc8d946e388d2119483d46a388da1dbc3d386848ceb17b494b466780f60d7c8e945fba4d6155a2ecc73f0e2d16668558593216115c60888ea88adf4bcc178446388c61762281c5cf265512b62f693d0802f00dc132823105fe005a241c44b0aad005e05b8017281911ae2328f4e87bf116c9a088e319b90b561bd82d4865705a403342679aca20f2122c46d165d077628e816901f1025e03d91d280130d0410b4007977e025c0048e01000e002404b8bbf1bfe099a003c1dd0012001c04b8bbf1bfe3f3c035832b1d5d07764228009812e00242118deb048a07740048007012e54ac6fe4245848a1b1c22e847d07f2001c86381dd295a4abc004874521ce109c11781c1012e0a4c6828df91a9616549e588e311c2239498b88f108d5091600480971be1077600480971b1a09146fe826f03ba3482122c009012e191c2118deb08fa0fe46c6800721ce109c6f8845d0d8e01ac6908ad508de37d42d4849311c623849a08c551bf224446b74009800e08bc01890c7012e002406d8d5104ce3c441348de91bf6001c8638009255e036c6a88091045e00c4873809704ce578c76e8df7048a188426286c7151d099e003856f218d091604b8dee80130024003822f0062025c13382451cea0cae56a844125a2140a122c009048a0cac04b8007006208bc13392d10882113456a925b1d590cae0038503048a025c0038009262a3ab2122c097000e00c4117800904ce091419594e525a20f7c752432b812e001c018822f0012099c1228503000e439c04b84311d49099e78882671a39091600480070062091496886670882112402f8ad5090615c4974424587f2091422e86c70c8211e4004800721ce109c1178031218e070404b82930a06347c68d8e4b0b5e124c47188e911c22394944890d11e211ac7558489263e018c1a7834906ae09ec351832b0bea093485085fa88d723341fc841101a2109c2ad84c50a1a142c94c8091083213f401d85f7095a236448c88790bca08645e7862117a109160048245000e025c6f78ea725a20f7e2208ad4848b001c04b85031d4d0026004800721ce025c12284311f890cae8c3887f15c635d20b3d29f1ac100260b380970dda002404b82451f9a4c54003400982ce001c04b86c7001209147e58911263e0f7c7aa8ef50212357c90f424580d6059a004c1670d8e19041fc845f000e439c213809700d6096412293cb11c223349a492991eaa002433a424582ce01ac04b825908be19041fc8ef5004217447aa86c7000e439c21390c70b2a4f2c322824511c63f240289187020235d4aae85cf125603920b3c167000e439c04b843120dd059e0b3800721ce025c6f7907d263e09945a9416782ce11ac2348007012e41fc371907a848b191c4208839048a20bc46681492532017c00491f282cf001c04b8fc702ce096498a907e82cf025c2cc84c5000e439c21392d91f02191c6f7822f00620cac031805f089205240b3824507423c94598857180f648a21d0c0210741091632384c508fa210441c882f119a237494c84190ae2002434f82448657025c6f7800721ce109c13d86671e4a008408780511082242c41c4007812e2efc003832b1c010f6e1ac93ae8657001c04b83db06564e7c690432b800e025c1ed8df11b56117c0118097255e37e42118deb07f21d4438486fb06561d5411e95271a9612ec262864704aa17443228d6f1bea4ebca7c84411b3a52f470183730cdb1ecc60a43db800e025c6f884231bd611f41fc8dab0e0e1bec18c8d8d0cda3484137802d1bfa17cc320845d04ae06dc3898df90912244403180611ade09ec91a85091bea08f40a083da8e27025c6f88d8d0b3a156c2118deb0ea21d5411e929d0dde13142e192851c05053612a814c8cdb001c04b81dd80d637c2003c097177e001c6ff800703ba19b404b8bbf20ee3abc11e802d1a99) (q (ReplayFast.packedGroup 6 0x674a6c4f29875e1d4c1078dac9e470d240724f2182263bb2787c20d1dd53c2e29a853314f53c060278b669dff3bfc82186c720753bfe36a86c92101107620e84ce9ddb2c3458a852f16153bae053948e9dbf1d9c1d2936b12e2094c9774ed78ed645dc13e93789da311747af4ec38a0e163c7614d7598aa249c6ba4ec3822a117c0108429095e4e6a75cc48b24260114023931317ce509a102c205003939ae2e5801c9cbb1c743ac4e3f8ee61f1a358c1430d6138ee1fb846125b9379e3748de69c73122c8814e3386a2384a717c72125fa4bbc4a94de79bce4a7c3cd85ed0d09379e34386890bda17a471c4b7b8b9606fa5b6c57525c51c2e37e870a8e232de45b6869916f51bfe38886ff096937960628b078aee05ba4bace2f0eb11c2e38585f287b30f642d4c68f21a115068cf801c880f1a641ecc7b70db625044ba4127841a17340df4121827e4e4a019d05b208a0f64093906902423c848e180051efa1504831803320a238ec203403387b2150401990628a8338cc1eccea3024e41a482d806b255e3f0a093c12707b23a8c232904487b339ac093c54120c616a482883d91d4600ce5838fc302423c84019848500c238fc85d81490202049c213904500063df21ecc5a920a212142a0906320b6163c28381211e4200bc03590bb00c23f0c2138159208a3df4253802507b11506822800502423c842d490511cba3f0c6f28de708da00bc09b80dd271e0ffca93848524f6018410392a71aca0d340598c6d096615049604e5da0b63974719c1211c6539ae0908f210282418c23090448b5316a475181211e4204fc71fc1211e424e4c71f4b0782423c845838e3f800a41122d4d05b0822156c0908f211bca379c2d4802f2a4e08fc11584ff234a56f402f9429075e31e271ad527047e4aaa090c1212089359e262841fa4a6107ca6345a980d63f0a28ec0770052042488f93fe8243147471f802d1f86416c090906311b24c147be451da0b611640909063005237946f3851d1efa14640929411255e53e445f93af02b241a4242801100be41441da8429095613142ca84bf01a238d228ec12120c64854751810920b6116401483f71bea2304465884300a24abc002824d20d211dca858c750c7e1b0ca1c41218242416a203c8ef2015048609090690b1e10bc09090691d863a8c28384af08c200a41fb927327363b4446041219d72416c21785a124e6231c88488c9105e16a42038f7d02ba147409080f901f600441ac805500a611c4126906d0902359c80545a99f8639ac93988c72212416c2d4840712223df2768c507020243c4238905b20da11dc98c4ec3809a3ae671f92af20d2141c7518115095e11940148e6b0b1a4e6a735c42f20b539760358ea29c7f3f0c751806b20b538f614790d69c7738f47e185a9020e4114284845b085200ac71d4e3d8a12116c8228429000a00ac5718ea3021a4abc834858f1c77129c9cd4e3382823c82717d3c70db538a63b38785278a45ea3c4c7890de61e321e8c2e5068e0cb21e6c3d1060e0f3260fc72122ba4bf260ac3c9181f451c97e4b6ba25644a25b3cb67181e2da42b48c1e96cf30545b3855f16d530562b085631829343e64391131a1e3222480c461120135fe22c8d7e990f1ec4643426788ca099a670c46d19c1236622c88d88c8b11a43224c75885e31d26bec3f92691101e23084069aeb11746ba48fd88ba35f2302c46111f90896112860499bb116c66e4e1f8b523fd270ec26527dd2f3e2118bce917b0e6445e4e1187f24a4a706c24f284127f609c89fc9c0701ec86242fd8e5a0bf2174c03105d11a0622c86808dc7117c3714df5885e4f226dfc2692a1136f61a094689b7711848d44d77819a35da065c0cb259d364e42f8d929b6f074c70e4daf828650726d3c47f2449000e2d284a708c214248f2939b000623da6d2c07b218a0362333c47b0ccd368622d85a1292d36760ac8d8ba9264a1a6c4c8dd192d361e1fc92949b0723bc56c485790ae494a33ac5e90ce9360622686829aff10a49fe4d778aea49aa6b2c2e5068e469263cc0dd026a06aa5e8cc79056a2f426b1d291015d03c607881f49abf1ab41de87c89aa30ccc1f74d378e6e44fc2f94d3384b6097c8154d2fa6260a42686cd0d027534ae6918ea90952392a691c4ab1ecd347e16391e09a37343c8898c8b9a1e346a643cc8b2226343c6434c8b8fb61f8c3ea8c8a9a371fbc6804d0f8fea1f7c6874c878fb61f4c6434d0f8fd633fa266c31f0e2a13325f7cbef184a1f646134267804a099c0284d0d84c2097c7fe4d0b82763a5412e8e869a0b118492f4cf788c210ac2c688fc99db06940224667898a1634a6193ad298d1486290866699c31e849514cd7805a52d2668c46d26653246127938689ff13fc2684c8385e60464431889898a70d443988ae5903e1d7a44fc7eb22850fbe17892f304350bf619a808d05e902763a585c70139036625b807b05fa2b9444f8add00620fbc05580d9065a07cc0dc81f7003a1cf48e643ef87de12da572c6fb15c9306660c8c5318fe1f8c67b4c7588b25692629c7e10ff2323260cc7f50fe61f6c6414c17806e0bfc0fc4be7818a01825c8cbe7170e0a645c84be7853e0aac5f34be989523caa5e7c4852a81127e24f80cb0109258e399875e8ddb217c6f741d3979e074c012806d08b20fdc42f8007255e) (ReplayFast.packedGroup 6 0x390a14cc299007e3e841bb837906f606a41f28af503622c6a59ac10b1cbd2c6e5c890e320252bd61f282990452173457a8b1b09022d5258dc2531d352bd61f481a9045200fc2e6837703623aa49488d23166a2fda14cc2290b9a3e841bb837906f63c8c0d48299172206c4765429987aa0f941bb837906f606c469a8ecb1d5a395474f8dad095e0aac14c8af5040e2f6458d4bf9805a014a5aac25304ae400a5a8cb511e4e043c7e44b518226045477a4229845209860d48c1d007e17341a482e50b8a0f5c410902e84530ddc1148c1d007e09845fd8c0309da3082130c3770452307401f826117f22fdc2748bfc84c30de41bb837b04522e4460e85cd166a101413083e51f9201ac83d42618b9a098259acc0109e63022130cb55207908a660e803f1f420de41bd82e504c22d040278b35188210140278b35168208a43308b5109e62d82114c13b1bfa30e41e9822898832cfc2798b44987341045e9c06d20fd098601f85cd1f422f4c0e0826097a701342e68fa1000e438c5e99002983b00fc250c7350e9e0d243af83e907ae03946d6822b0a5500fe2e68fa106ee0de41bd834909421d3c39a875f07d20f9c1eb881f0c62039401f809b05fe014c60e8ff71722334a60ec0531ed2363a5eccbd9188614c46204bd98a6a14cc61c4b6b9be201b46904b67800a4102250cb6b094217341bb837906f62d9c5ec8b9096cf2dac5b384a10b9a3e841bb8349000e30740d48d98983b417c6eb90630692366482985ad0da2306c9df86f084c309848f54b6b96ce2daa5ecc1a90b892dae7d0837706f20d245ec80e5014e0bfc029800716d52d0665a8b4097b30ddc0d883e51f42010401f8b6b07aa0f941bb8f5b1b5a377c12c8d1897233bb45c88f0f18392e4629a853318012d9e79083d5033a0a4c1bb8041007e2d9c7ad95f696cf0ddc79081b101ba01041ea819d035212842e68fa106f20d8c1bd8349060a1bec380805f1e522d9c5e982ab15eb2e447a485330a5e2bd25c8cbc917b214c457f4b6781ba00fc0208293084e3f8c5c88eed010a03ec9be844b2192476c5b384251e9632ac7d58f0e9fc70a4c7f180051d513f8e149806d000a41ea7d5c7e90fae30aa790c29309420d246ccc3f31a670ec41d7805e97a734cc7f144a1884e17347d0837706f20dec1a483e907ce0f5c07280a701360bfc02084a117a61d446cc8ff917223c847f58fab220e3f227fcc0531fee3da47f1cecb04ba3a32790c053172201bc8f44d9986ee0de4029830305fe0d8c1bd82e516d606f47fa8d991ff23c847f14ff9a006417c883903c9b333eec7398f53021a3bb25e9c37706f2014c18182ff07ae0f9c1f4836306f60b9441186c317a636647b48ff71dda2e44089810d037a3d4c7fac0970a424a2a7b4cfe317223da41298e909fc739cc2d28b6b1dda300429a8c1c9ed32e44155825d1cfe16947a4cf6915ed2e467768b910a663c3e2988c0a97232e444ff937a9b33014c6c8ccd31b1f3a6c66cce7b00de3afa669ccd91f7601b47ef4bd388622f4c6cc8dd700d234b25e9cfd70c0236546c68d8f1b211806034806b1ba512861a483e901ca0f5c406882109410836181809b014e0d8c1bd82e50ea636b41068bd319a61df48e68f0e89430c0c04d80a706c60dec1728635253a36b4300820d17a6334c25094331e1d2f4e227801c8b9b0de41b1837b06920b947f181a91fb6111c805844f0a2a145c28990c917a640ac053809b06063d247fc882107ae40bc0208635253a00742e68ff4a05f18f410486329ff33f8c0d48ff9201540ae7f1901b83523c8a805c37b1fc606a47ed83790aae110c2418349203616d407280a70136402c8df806720530ebc9bd5023a8b239c280dc37b1fc606a47ed83790906111c1a480e50b86203441083d7103e405c3a9929d008218ca80bc3030136029c1b1837b05ca06f44ab80910941404e1298b6aa0170ec400383f29ff3144c2e14ff784a22daa0dec4031b5a06f400e4ff5a41a12827f1c37906f6154c9e7837700623f8c7f6c2231eb53f8e1bc837b0aa602ac1728fe307aa4d6c8704fe386f20dec7ed85529fbb0bfc0df8eea9fb70d2405580e49f870bfc0724fa186920dec1bb8fa11f863f6c1d883af29ce01927edc37b06ee539c342800707e6018c37082909faf344468c806f1a513f0ea738f9e9f430ddc1bd86850dd63e827d9c0e91c513ec67288f3900da3c627d7cfaf021a042c72c4faf9d9e04247a34cd980d233627d6c44308a21a2a66cc06b20a532ae7b48cd90a6a300465582ab009e4f0a7d0c37b06ee539c1a483210d0a1ba41f98f9f833a01825aac06d20f52d2e0d4882107e52d065aa8b410a5e2d2a1adc3a306b53e262b183ab0f713dfe4d4801c9343268400e4f7988924f8a7b6c69926f13dae38f872516c133ae2c9858f1f7125b64b6943e997f00d402944838882120a65accb50a6214cc65f4cb5996a14d46754cd9997633d426c8cd89ed32f0429a8bd89ecf49fc1484f5f833a0ec40b74b37966e1f9c3e98b5e95cb268ca1989a509b213544d78ae5134d3d2e76a8f4b2a4242427adc1b903e93d3e221844f0aa1111e2239216845308a431e4f4d845214aa7a4c75f28be207c2a94f3d8e9e1d444114b3796ba2d843ed8b64966b2cd459d852f166d3cde344954326953cd62ab85c4894312843be87169e5b))) (q (ReplayFast.packedGroup 6 0x53c0de853515ca20341eb83e70fa206a47ed84a106ee0d8c6d681fd04121974106829b09062e946308dbd06824532241c6990e363334241936d198222ac7948971233a30fa34cc7670f0a38a44b383a512aa33346de8bca8537041c086810b1ce63efc0908ef2841b0ab414d8bc717962e945c7871b1e523b7c34a8bc284132e146068c0917d636f41a087630e360e944a8895912a645dc43c89150f6e08743648784840b00fca1e809b014e0d241eb82e5041207540a781bd0a6a2b941f381a91fb60ddc1bc8bf9041a29fc60282050566013c68c8dac841b0de41bb804107ae0b940ea814f037a2b9440687d103523f6c250836325c22fe429a8755041a1a642418c5d18ae13846304699999a32cc2708c9489070e9434a936d23f64daa106c107021a34420dec3d703523f6c01f837b037a2a141068bc9287a029c04d82051b5a1c1c7ee420d86f606a47ed87d1029e06f41b18c63101a333c24188730942332c1bb8c0b15ca0f5c1568341043a07f41008dad0ea6330a0decae5101a1f44250837706c60dec0de8bed18d231ac106886f175508361bd8363037a1284634804109da31620dec80d07ae06a4250837b037a34041068dad0eaa1364674420d86920394194837b15860ddc6168349014e026c8148241189906f6572814f03aa203441083d707ce1f440d4803f074a1dac38889510d321edc4b888ab26da041c086810b041a21ac0de8dac90d71cfc3838d3f1a220bfc5a041bd83520d2419480e505fe026c053880d10420f5c0d48fdb007e1cfc1bb837b06920b940de8853168240a435c8e80841b20341eb81a90692083234cc4a106f61a6434a8ae710d6312c7948cf895cf00fc1bb837906f60d245738c4517b650f410380a71b5a308c159804f00a63462573c2e51e5208245c94711915245dc3884ae5829e075440688210fa206a47ed84a106c60dec5738ae512a222a48bb8ae90a6a33fc3888c6695d3332462f876b26da50fc1ad80e70ab63d7c5b84ae799f614d46624ae5829e075441083d703523f6c1bb836306f62b945738ae90a6a2f140208207192636b43aa84e1195d2ba64108cc717ba01042768ca295cf2b9c29a8c25188e09046334ae7980e30f41208c5e95cb0dec0d48fdb10422b943e8947095cb1c7c38d8cc6829f0de43e883e707ae20841bd836306ee12840d48fdb101a2c145728b5b16222d7c5ae8767029e254438d8b4328e22bec02084ed1671053e1d2874705c622a48bb824126da50fc3db8b1d01ce156c3478f5f05222b9c0fe8207029e2bec1a0889c95cb0dec1b1837906ee12840d48fdb0fa220844068b0515ca2c4c5858b15162e1c6c3b383a515d225448bb87b7233a1a545818f29161d2ba6589947115d201042768b0895cb2b941bd836306f20ddc25081a91fb61f44410880d160a2bac5b08b4716ca2be44a88b2315fe01042768b3a95f31dac1d2917704821edc59086951e522d62575c7670cba1e147b5871b16892b961bd836306f20ddc25081a91fb61f44410880d160a259c4b4895512822b945758b231b7a090458f8f2915f12c8e3e881a91fb612841bc837b16c221ac5a34af9855a36f432e8b5716c61a5436c4aeb962636f458a4ae592c245dc172834906f60d8c1bc8377094206a47ed87d107ae20844068b0515d62b9458b8ae9074a4dac1048695161d2bae57f8b6504120e943b587b70d2a2d62572c96122ee0dec1b1837906ee12840d48fdb0fa220844068b0515ca2c0457583a526d63ca434a8af895cb0d241bc81a91fb600fc39f81e9287a029c04d8ae5040a2dec01e4b05960a2c9c5958b2d164a2ca432e87631ed61e144b389551b7a2bbc02084ed16452bae1208aea841b0834072486f855a0d04435895910f225044378c331e5231945b9c201043921be156869903fe1b6412b80088e230dec1d2876b06b64db4a1f87b701ce156c7af871116f23ca434a8b7690d71c7ca3844838ed622a48bb835b26da50fc4358b7283ab07541f381a906ee0de41a480e505fe120c5fc8b5090d7039c2ad8f5e83ab06a41a480e506ee0de4053805303aa120e17f880d10420f5c0d48fdb007e1cfc1bb837906f6111c2da943909061c1c2f9448386f60de424184470136029c01f873f05ca06f4906901683ab07540d4886a90a750cc429486b99b201b40348fde83ab06a41a482ff0136029c1eb83e71fb6162c01f873f0b9e0de41b183c101a20bb41728e9b20063eec6eb81b7004606f40ea8ff510de3dd4435810515ca06548148b558292017a250c03f0c4a12825a8cb511d1a093c74d4b5184a209548014b41824217ca57ac3b30f95214e20184431e6e17ca300c3b3100e0fca2b8cb511cea15c472545cd90a62bd47338e51020639ea14cce611d52042c72542619d461e0c74f403f86ee00fc9e7822901561d042e6829904c236b21e9c6011b0a01b46ca4299807e02ac1a483d501c9098638484b8845300c47f6403f807e0a6405382ff04523e841bb837905ca014c5aa826116822b64753806f1d2a0f4c7a64b5597b20a64053837706f2014c17f82291f422d541304bd981ba0a625aace7f1cea176c7384b419a6a34542ed8d2084c30dec1bc8b5504c22d025aac299014e08a42e68fa106ee0de40298ad91d512c6e7658ea90bb63a3214cc3490532039257acaf52282391257ac111020e) (q (ReplayFast.packedGroup 6 0x1dfc40b87fd101e19ac4e98bbb176e249c9b692fd2a1a25b22bcc85f09eb0b9c17283e9071d139e3e882e705ca22b4458895512d64bf4273881d101e0e3a273cbb7102e1f445db8afd17be2084436853317ad0f0e17283e91731064642f817105ce0b941e08191172e0e3c1cc87d1102a1ff44078b9b17422e7419e83cb116a45dc2ca943e83230f0442f817103a611743e886c3066206441cc83cb117222d44aa88a922ee4bf41e1877f0ffa203c33589e717c2249c9b6950d287d0f0e17382e5071d06461e0885f02e20b9c172838f06621f443fe880f0af9060e43587d1032e1b0c17382e51c4221bc6db864109ea0f040c1819102e20f0c9ea838f1c2a1ff440784670cd6249c27383310af215f65d68ba9181e4d8a2bcc33107320f2c45c88b512aa45dc97e89e717c21afca1f44e785ce0b944e68b97173a2e8435f833d26c645e4a1f43c39b6e040409c81351a4e353c01090dc832313d46c983c3078221ac3e882e705ca06441c787a5102a203c70a85a517362f5c57b8111183d060e27a83c110d60b9c172877f071e060c27381918af205140c845799b261c0c1888715063e38540c8813f1a9e039425c80d309522b2a294c0691a4d139e381871527aa04e48cd81351c2a349c6a784a90c8a2f042dc8e18830713d44378db709ce060a0c8cd2700d2364a0c1c70f0636065c435858b07821dfc41387cf0f720f0417382e50efe0e3c2948d4f0b16209c08082eb15ae15e42be80ff1ae201dc0c193d502723854693852f004247445e3883d09ee212a0c1c311063e364c072819103062b12273c3c105ce0b943bf838f032e3884435862b1006184c3dc84e70a5304d40a18d930b4a3852273c3c105ce0b943bf838f0c82353c27393d50272385469384670a5214bc8e889d917862f2c41c869d1145139e188831f1b2603940c88ac909ce2b2a3dcc3c105ce0b943bf838f0e061c548cd81931b2513d64378db710d61c0c1888715063e0b9c17288ab0efe1ee4315881d10362ebc1c78bb309ce13d45d887cb158d1ee645581971c421f4436187030e2a0b9c17287b917322e8c4e98bb70ece0cdc97e8c1f12a2254c043891510da14942338971177620245d990db09722ec24b8d1771dae50fc15e92dd111d1ee63e882e507d2202c4108d930f722dfc5cd837d03162bb23dcc2e70f722e245eb837d03162bf23dcc727066e4bf460f895112a645dc48a87b917022eb45d3837d0ec62bbc4b7c5330f0d1ee6436811112de0df45c687b9170d25be57b8b010f73164c1d287b891571f4417382e5115625bc1f4880b102e364c5f18bab173e2e2c5ef876b074a0df419b92fd15fe307c4a8810328b525be45587d105ce0b945c18b9917462ee45db87a507121ff419b92fd1c2a2bc45dd8c1f12a2042c3b583a528b522ae40e880f177121be374886b832e1c3c18e831b0f921bc432a81d31c42373c712829104fa21ac5be82731b6121ae0cb86c3063a0c6c13e8e0d05222df45ca910f0cf6223c5c987d90579214e0e98dce8f97466c8bf44a1894201b4388cad91bdd1c1e0028dc2893f0b9c17585050a124fb46b841978dbe127c0168ad924fe1bb48da9423032e43c234cc42d0925172e1fc866b124e52244518dd90a1225bc6b4449f8dbe1b9c130c26109422b6424f44a195b2347224fc06d1b8509860028dee83bf15f41df80cd0f961c34269409b874e02f444e403f8b4e16ac7e3403d807a00fc1bc837b0692026c06e913303be154c39f84bb0802126c96541df8136037425b834906c60de404d819d07aa037401f913303be07bc250803d07ca0fa41bb81b1093e0dec34c85cb0066098474d8f190e221c1c2d690528e2304247ba937d01f6476c780905c84c300cc5c885a30e0e013c72484a9197617bc1304707967e2d2426c8b4e8d330d241b183790136067406e803f2266077c0f784a1007a127ca1e8ad6893f50cc00e919f26fa127a2e5c03f0692026c06e913306ee06c41f483e5007a0de41bd82e505720aac5c886991d9e34b475f92ab0b5a172a34cc37906ee00f41bd809b07d20ae41558b91069200fc06e913307ca0b940368e17255e4aac8d585cb8412306a04dc3491f86026a1e9c3d31fad14ae7de8ceb1f750a6e12982591d29026e14d803f0e7e0ddc1bd809b014f100c22885f30dd2081204dc03f069244cc04d80a7003a172c01e829b09421cfc1bb837b0a56208c3a890290be6534c031452b8c46188487744838802110c2aa84bc85370d24113c0071b3108363be91cc812f08f41f9403d807e1cfc1bb837906f60d2417281a91fb6025c14d81e9287a0104053809b0c4600f41068f35044e110c00e90f707e5089e192885316f60072106c321044e0fca01ec20d007e0a6ca1e809b03d21cfc22785f30b9600f2106c37b06f20ddc0d48fdb007e025c14d862304190a6e14d803f20361884295429b83520d24072809703523f6c01f873f06ee0de41bd82ff041a17cc20185cb1dd50836aa18f3508da1712104c5ef0de1081622186890be507562239438837b001c0194151875e0b241f9414f90ce054204bc1a91fb612841bb83630fa20f9c410880d03aa053c57281bd0a6a08141048753012e2e146068c0917d630146de83a50d2a51544a840978a6a0ddc1b1837b0cba08346c28ddf05360444aa18d6b012e351a104c20503aa) (ReplayFast.packedGroup 6 0x35cc6b88af9021e05ac0808b011f2e3e040028aff99c21ba457f4b018212043c0b592af004e04247c0810915f2009c57e8b011ee61194002846d04a22c0c36186cd1f2a4dc49ab864d1c1609cc3418f650572173ca8b4b038212009c57e8f731f2200142328d731ae2043c0b58b03247a2324460890d11ba2c1436f937125563e3418b83e1047e13142688bd0960b165c7ca847f0f6614447c684c5019215ac0a4843d2542017a581c4272ace382a580c7ad000a3e0257ec027021e04240b58f8104664bac7c94027800e009c084806d15b23dba013caf9021e04240b581010caa074c036804f1ad64abc7bb8f6f1bea31d446488c10d8620bc46e8afd00c2018c0a4827b004e3dec3658f7d19c22bfe2569338804f4abc7bb8d6b26e24c447b88f61004e149a57ec44b091633847bd86cb00652bee0af94a295f304540848f8f00da001c7ba493392664872578c42b24792bbe564868295db1e8c374868495d7023c1794ae9834a517207ac313062e066c07a816e95cf2b9c5f987d317e12b9e3ef87d918512b966168bf50fd630aa56bc7ad03a92b2e99b80b0959314542258674958f09dc4ec4ac592761a224fec93b04ee3eb24f3c015008d2766221801500ad274e49d82731f5927361398c1692e30cdc60f479b8e7212d23c7c78f0f3647324b6c451089e1df453191cd0fa61cd452f493b8f2e1ea48e649318a0e1e0c95b457b8af64fda433c2030d3e251a0a9c3a322f6054c43388ae91e707fc14e821691d712bc1fb853911ee23ec451888d0c7e498c6dd48e788b6163c283941291bf0b0c03148d3900e1f22468c76706b521ae4359022916300147e6407d80fa00dc0a182ff096202da3b4c453251e4b522a0c02d0a8115b622d91e3092505ae2b6816b1ea223bc56c8f548adb234472d416b9eb2001c7a988b102d6335c7ae452788ea13142ca856c8a2310c4ab244978852116423c86cf00560fdc13e8e0d0c8e092c6488ff1110220bc43f85f70bba223447489332722124c35284970a4e15743b4851082d705ac4688e5b1eb200b421390bb085a3d5a0b5cf55000e05ac7a948d1800e3d4c0368f588cdf19bc07248b180da396a455c5a108be217c21784a727fe2304463910910de22ac0368fbd1b0a3d4c9228101022a3bcc03d91991c763f042459213241e0182455c45f0b4210bc253886f00da24447a9486f804a0434284939a90d7096481b485390a60ae415a8b3290a72bec15d8af090970b841ce90e90e0d1f2e19e87b982ee4d7238ac577242649ba389c351103e258a1ddc3bb24a11c3e1dd95be8e0f1c9c17846bf8e66529234dc73506960c12349c919112d129639581c927d6086a21dce3f22a61a2202cc14500b110de262843d086e10ec2168595094a24242b586930d364f2c9988418894b10b426284370876234c47384a48d4f0114023822b21c11a760e98dee8b97151425a457d8c8e11f446f4579800e060a24fc49f0a0e386227ac65504f10fee6438d1b191d09be0d0806081e703cc1fd825109ea09bc32a885289eb0fec13780f309ea09646ee44f587f60134079825f12750fee1fd8db704de03cc12682531a2e06c442f8dce87f713d432a81d307f6349a27ac26f01e615f432a81d3049e373a137c0f309ea15e432a81d31b6209541378d268af313d40798db70b9615e44fe885e8b9713d46db80f30afa0964689457d81e6095c6db457984ae36c227ac0f3049a23aa273c2591a3903ce00380f287fb074c70243fb91de36c2130c20107dd065e21590ec81e7065c1308e2101e6185c31784331c0a11f41fc831d063608dc6d883fb1a4e00b41488c1123650fee6e7806922da364c95786a71c3235c41e1c50f19210b7e33d87d314c10986079862f05be074c1e1865504c10f0e04381d30caa217c3818715242a234401684bd000a37cc8d988f30952299216fc1d30caa217c00291c91a9103ce0cb86c301e6074c32a84e705be11e40e9865508ba217c00292af1bee1a9c6b693cb0b2a143c4708d8711ba39046f442df90be109c95788f3099a4fa2079c2df010e060c07981970e060c7418d87150e220ba46f78db107f6385425e84af0522065c71082e504fa0f0a1fdc19701e6060c18d8e2105be0c74148827d0e22065c71082e91bde36c40db90fb110222342558def010e1c0c38a82e507f6072425d8c2e87f700a420784650e26349a1e1cbe5185e19e40e48c3a85bf060c16f8d4f07863854017831b06221c44a9386e91b260fcc8d98e25078a16ac2e28a568787050469380692a4e364a16fc19703a61954378818305be35741e183fb00da341a1fdc1d310be0b9c17283e909ea0e2c3bf827111fa3504493910f1c190f0e42f806d0272341a16fc85f026a217c0c8c2e505d62d4a0c1cdcf03a6195438340f3832e1b0c18e831b05ce0b9443587d1030637846e7847910be074c22e864127aa0fa46ea80f3071e1dfc14885cb24f63722079c1d30c82217c0b8845d1a060b7c0808139024604d468b8d691a8a14248e891a1004203cc41c90dd18aa1c8c3b383fd07f6274c49888b70799060e435818307860642273c0051bfd0f0e0e9865510be04e4250419183a6190c3e882e705ca06441e18ba3172e2bbc405881d102e20845d68ba917562e9c3b1872125fa14cca2243c38322074c42f83c309ce15e422e87d10d86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13c0ec83cd078e1fd43f5839707360e741cc8ca5195230dc5b78c5b058e067c68c8acf06de313c0448e4929fe07ca0ecc1c1193e29dc45c88b5117622dc44a88a9111221848668263189e195432d8661068e07640f38ca5195220543c693e10e0a1d843b88c5b04820d6c61b8b6f040e0eea3c6cc9f0cc232a432d8ca5192a1e3425384ab02391e3674a82c706de1d965a28c36822f07346538691193e1c7415f8bff0d5e31bc0b88765189e045c3a0873b192a32a43f58661079a22dc48a84f10f1a2b3c29a8b60822f1d946278347039a329c15f8bff0d5e31bc0b88305010e04d459e804f022e316c1b78ca90fd60f3445b88611242047429a8c94822f0afc5ff8765189e0d1c1828135167a013c04381cd194e31bc19e86af02e20e641e388b710c2248408b8a7519291d963488c9f18de0734653833d057e2ffc3578171219a072c44988b7079a0f1c3fa839b073a329461b8b6f058e066c0cf8b3d159e013c0448e8524923c0a348cc6f039a329c19e86af0eca22e444a87cb189e1c8417980870d2206945679165192a1cf425cc54709711a4663787cb189e07346538721067a1abc15f8bff0eca22e444a82f3167a023c64a8087116e21840b883950d2212da3e5c1cd194e31bc15f8bff0d5e1d9445c88950f9622dc4308171287a021c09a8b3d009e047408b8921192a14d4654836f18b629d60748b6f033e13c45674921a79e2d3c56748b388f23b423e5c1c103d2518462746918a4a15242a28b3d192a013c38f811d15d61a423b2c171079a1fd43118ca48d23313c043943c839b0afc3578c6f16762c9c5ff8b4719520d540b88a750e4619843e58c9512c61f4440d861b079a329465088b9117622dc2e388b3128224542f085df0db21b743c49475039a118423c869127221d9446b47cb97fe2d1c654866102e218b465287ef079a22e445b8895122a2484a378789189e316c29a87ca968f0d5440890f896770afc5ff862d0c4e327c652865b193a124463787f90d5e05c41e688bb12821b72593c627193d1f2e1b68b3c857f1abc63787cb194a2cec65382bf193a1fe42488b27195220a4019862704da327c32c90b4964f1f2c6528c6f0d5e2cec65382bf193a12443fc83550e9e15e40b88385189e0cc459388bb12820e240d981af160a30dc30d86db0d2e328215fc355057e1f443f78b41a1f232a215fc171168232a41e682bf11712486393833126d22d8a15fc627193e186c650892128ee30dc10382bf079a196445d88b71282245436c868f2b2251ec62d4b41870a53544088c4f159e00cc3138335057e186c64f8b27186e328445c892128ed2cee3e58ca50d5e31bc0b8833d0fea2cec1c28b27189e22e43909462967731bc65287f5067a1d5c0b88ca9104a1c6c01982bf186e2d04a3188b88f971abc6378171059a1f2c64e862d194e0cf43fb8033104e2c9c45c895516ad2c9e5a38b268f9731bc5a98c6f1676313c0f08385195218b465387eb16ba32542788acf034a067c59e8b6f0f9622d41b588a911a2316a5b2cb3d06e2316a5aed3cf159e0e0c5a7c1ab1aee139464c4b3b96761c845a74b3b859a1abc6378171167632a45ae87d1103616ec1e68ca711722254179808716ca12dc64a4b6589e22d8e5758acf16c3069459e4b5d80661fac5a74b3b902a19ec1c48373167a316c1cc8b3a96b313c464a4b098e560bc2357cc6f0576329415a8bbd055e2ffc5a986af161232743e882930c5a188c30b8ca719421fac654837318b62d641c28c4e96b3327c33d85c716b232542a28add27c12d6638e817109e22b3c0d2819f167a2dbc0748aeb011e320c44b8899094e246443185e5022e070402682788d5f1abc45c895518de0ad45de82bb194a2d5e3168623194e2d2672e8c9e8d5f31bc15a8bbd057632940b88b4916a62d1c3578c5a96a70cf45a7c62d194d1abe15a8bbd06a60a8c61b8207055e2ffc15d8ca505260ed41b583710522313c59e86af06621ee45f38b6f226a05641b04b4998de0a8c61b82b5177a081c1578bff057632941498171159e0cec5a38c5b076a0a44355843306e231440d5836102c6057c38684d3226a32641aa84e5194d2d1e1cc83ca96830a8c1cd83ce96770f1c45c889505e62bac0438c950a8a445a25cc4e50972126464c496787c61f4440f881d102632746528ca90e4e259c5ff865d16822cf41b38c5b0ece2cec3c249678e4e0df41b28b3d18b614cca3e896712c22254454946511a2021c0448b6f1e5a2b3a5a2c24118b52d0639385330f122cee4b3889521960bc464f81c50c4e2ef259cc39b07912cce44b8879043d2cb643a889328c12cae0fe81ff0e1e30da594c33d079e451c72e4b2786e6316a592d14d1b790a5614a94668233514408c8863115d2c8e77480271ccd046e08c80270235054e0748152964307241304b1f866a519258ec08f0116260258bc995133607244d44b0fa2c2009c5878e74962b1cac589c1c907dd2c3e0818e6096171d4c107832c96131fdc15a8ca70c5a2ef2573c39b03fe0ce495f46f58c9a1b7c35b45e7818a3d7a2f1c5e30dea179a4a6d0131fee25347484ae595ce2b92564cac91c71111e2ab8447089e2bba582c2070e1d1da6139868483ab1eb40ea416784e6059a0ead4390ed20752581c5170aad2c066778cf10fd631f257ec5bb2881009e013810915fa) (q (ReplayFast.packedGroup 6 0xcc4866913d16710bde73a8e831cf24b6c74042f394421fac50f42efa28a087a15fc0c7018a162214ac3350e56072417a84a511320c340f3c83301a905f68c283cc82f30cfc10d92f305f9028e1d782c507e5025e1a880a3012e1d7a061c727038a0bc497982948147207c64e881d194a204c65487d101462b3c1a883d70186313c1bc837706c62cf45ff8c5b0a6619743c48961115223441208b6f186e0b9427584df192a326424c80cd16160d0a061c0a3159e0cd44b340a386a2025c05183e90ebd028e04b817d193a028c6278379167a00f40628b6f02f2031c64c85610b06030ca2f8ca909aa14cc64a8fe9279e02ac88c90951dfa009c73e40a381462ef4199896703cd028e0f380a312cd079e04b81cd86a21d7a051c0a314ee0f5c0e68b6f018a1d3c49592e0839b204c65487270fa20c1c3168ca50c4e186c64f8ca10cb20734867869305ed0736393865903962ffc1be8365167a3ecc62d40a3812e05f464e8351010e028c35f94811e5a207464c8b6f0b0632942b081cd177a08dc4b3849105de40820e6c0a30d7e0ccc4b340a3a8be32540478b3d012e05f465480a306662ef46548c9d06a20df41b38bff18b6189c64f8661048230dc1d782c507e62074652868509220acc82b40a3992a023c59e80a3193e07341be8627177a07145ff41cd812e187c652817d193a1fb464a852f0e5a0bc441a896b10da0d9c62d417d903e5292051cc95011e2cf439680a3177a18b430d8ca51942196408e81cb06fa2ffa08ec2f10d26433a051c72d03922c4c1008ca10c260bc46528897106a196448c896b0bc2178c37b84af0f15025e39a8731189e327c04b8bbd0146184c650820106662c52051cca5012e2ef438c8735189e1cc464f80a318de1cbc15c81c906661ccc08e8b3305e9047664f8ca9194a196464a808f167a0df487186850956405204bc0a318de04741f480970e5e1ccc0518c6f02fa04740d48553193a32a464a8b3d0a6a18b465287ed092242aa08ec733192a1cd46278097167a023c0be80a318de0d5c3988c9f0e32047417b81cb17fe0b2c0e6862d07e6186c65283af0762328435c8c3716de1a5c0ba82a71f8107360518c6f0e5e32a43998c95012e2cf429a881d103e329464e8553031612447ef40978e6a313c0be80a318de0d5c3988c9f0e66325438c81a303ce2ffc0e582bf023a0bdc04380e5018e326404b881f09aa327204bc357012d04764488897106a247448c896b039a047215fc3af075a1d920f3c0a306fa31ba0e6c0a318de1cc464f8733192a1cbc65487d1103a207c6528c9d0cb214bc3c4411d814631bc0be83570e62327c316861b039a329465082cb28ee0fcc1d78c3681471cc464f8735189e1cbc654833101461c1c0e4811d1779028e0518b6f0e5e32a439a8c4f06621cc464f8897112620d448c88b712d607340f38bbd0c5a32943f7947b0f722d920f3c893116e224448e80a316de0e740be872f19521cd462783310e62327c38081c903b232943098ca10e96500c100841110964f9c0608c9883b31fbc15b83c8823b1d6c3978ca90c5a08f465287ef057600ca051c17d0e5e32a439a8c4f06620f041ab8731193e1c64381874f0146536404382f3112622dc0ec8bbd0c5a08ac65287ef0239076659584a48147067c051417d83b231bc56782bf16de05f40f342bf8e66325438084db193207bc2758c9c83df03342ff41e78e6a313c3998c950e5e32a49b4889910660cd404680bd01a9076639a8c4f159e0cd43998c95011a1cc464f872f19521c6458f8897106a246443c896b039a0df41b28b3d18b614d43b3878b0cb232943168613177a32840e49382839b1cc464f8735189e1ccc64a872f19521c645ff8661039617842f186f7094e1e2a08ec0c506a60cb45828397186e0a8c1e4411783120f32051cc9d18de1abc0b880a3189e045c65387f7181e0f3208bc3570e9e028c627811d17fe32746378117177a0ce4357857902e207341e688b9112a21dc0ec8389035e2cac10e41d986ae31bc19c8ca90e0e072464f87310ebe187c41441cd8fa21fc45a040a3823a2ffc64e8c6f022e2ef419c86af02e207341e688b9116e255443b891503de329c0ec8c95057e028c59e8531070a0dac0f38ca8857f1a6c0e08c6f022e2ef419c86af043d07660ec93ce83df13a4a398c95193e07b49e741e798b61c94a3e411d993a31bc08e81cd8fa21fc43fb8ca92306329a08ecc6f022e2ef419c86af02e20f3445c889510ee047462781c5219a518464f8ca70c1a085c1008ca0823b1abc6378171079a22dc4308c9d039a021c05180ab167a325402785310239073608b8c6f177a0ce464e86af02e20f3445c8955039a329c43b869b03b3070410f41cd977a13a4a398c95193e4f3c0f78046822f1abc6378171057e2ffc0e68ca7067a045c64e87f703ce313c0ec81b3079a22e44aa84e9192a4f3c0f48b4883cf1fdc19e8721079a22e444a90cd05e613a464f8087192a137439e911b193107660e68ca718de0afc5ff817103b20e1c0518ca9287a327c330836d117a316a0ecc1cd194e045c64e84f7159d045e0e68ca7057e2ffc3578c6f02e21a4464f8117034a066c5678b6f073a0cf41e388b9112a433462781d909e232543a084b883b302b45ac4117822e1a4463781cd194e0cf415f8bff0d5e15e40b88b3d197e) (ReplayFast.packedGroup 6 0xa9405181bd12d22e145c68b0b0dbe18bc599892114be0b7c530944f0fd2295c2b98b5989c22952490c1bd014625a45c68921170a2d645c98b7195821f6455f4b5996560a944b481bd01462e3458586df16e125a615280a3037a27544f58b4916ca1fbc3f889e513be1b7c3158d5f289e275c37e8573294a2774271897c854b028c0de844912d2275415289eb16ca1fbc3f889e513be1b7c9ef8066854b06f459580a312d227545cb874f13961cbc5cc89e50fc60a944f68dc316b12e660de80a312d22e5c3a780f312752e5e4ea8449169227a43fb87df13be27b45cad0d900cd0b7e52f892b14c60b7c52e4b938fd61f7c561867b157925a605181bd12d2284c5c98b8d169d2e4e0de8b9314461d44228844912760c6c0799123143a1aec3fa861b143d2e4e3f187df143a18b450f496981462cac0de8451089225a45ca8b930e9e18b449d86bd1b8609f46ff4b9392562e4c52e8a6301e61b7c30b893b14b61a7c7004b958caa1d445c34b9392562e543ef8ab701e619ec49d8b9314112e5655e80f30cf624ec5068b93852e371a4b4c0a3037a11244b48b8d00ce2e3c5c88abf0fee1f7c55093df15852e460de8b790fd61f649ef8ac0971f06f45308a5f0fa61fa453193df14ad2e3622884430c5a189c3414b8986aa43e25b5ca13057628724b4c4510886112436f86bb0c221a0a051c96916d60d3459581bd08922e241f980a317170ec40334b8988a2110c22483d517121b7c34186270c222b4435d81a1040e3d9a5c4c3d523c230425c2c45108861a243118fac96d725a459581bd002a0e041bf876f170a03cc49d8b6b1b8d2e165be865508a2110c34385ef170a2e1e34e893a970b1d446e38dab049e29d25bec451088618b4313868692d3006c00a896916fa03cc33d8677139227840fa837b139e072c5c1cdab12752df65be89ed12d206f45c0c9e50fb62dfea2f89e896fb25a459580150ea224ec1bf8dc31e2236a412789c892d32cac0de89eb16fa1b7c4b489e90fa61fa44f689df07661f243e693df0ec21ddc2ad8573136a27444ee80c116fe0d3c272897c96ff46040b881a702a626524b4c1bd16fa27ac32a84510886184c30f89e30d1627842e387230bbe24644b4835106fa0d944ca89d10ece1e2c29a896313b52df64f584510886279434187e70fda27a462989de96df2df45b789ea96fb27941a68a5c96f713645294b798fd61fc454f4b77931e1fac4c14b71877a47825b7c7e713d126a600a8019016e29f451889a90972023c7254b6593d61f644f64b638ae6132a5b0c1a900852d763a88b598eda4732383c3310e0d1b062288449061a0d340a886c096af02347824b5394e229cc3e98a76969f0bcc5094b49967627aa5a3c62703e12d161208a1e96832ac43ed8ab4967b287450f87e714412cd659a8ab2967727543f589e8966b2ac43f58a5a9667294453887eb14e52cae14981bd08a2110c92d86eb165615e43e54b2b88a2110c13686890e9e1d446d58a75165624ac55e8ab70fbe2972595c26d088600541c0805b04aa3482593c76d125500fe01f907b0b663f22585c92115722adc3f58a5c85831124160806295a32b4454f8aa10fce2a72582c9b1135a2be63f389ae95a32b4455c87f3157d2b463f687e9156d2b3e5348a730fda29ba563c76d158b24ac55e87df156d29d65068a070fb628224b7c5ab14ad24ae49587e30fea2b024b3c7db144525264a487e30fde2b0a4a4cabd0fb22ae2495ca630fb6297a490c92114c21f9c52f49218fea1fbc55f48df8fea2a7a444d3df00c121861a680a28f1b110c20184010f3252f22ffc44f0bfd06f6430878d111206f245ec73b03ed22ee22488de9113001c019806f00da3a0a0dec8610f1a3b1c7f3806903792186221801500ae09ac563800510c121b62a380a5096d218684188610066110c00a894890c31e34149806f1fa22b1c00248598886005402b837d00a9212e4bf8997011227c23e5c451088609b456247b986820bba3cac74109751e363c681bc8bc7113c37e85e28f1b110c00a87cb0f2a1f2c22180150f72212c23a878d1d624704570805515a2422c79781011f1612dc28485a1095215b453d82bb034e294a3c6c443002a1e3442c91c115c23d1c2d092af094e16f425b8a7a90b31e343e5884b08a2100c00a840108920ffc69e8d3b1cb203748e48043284618a49578ed5099616542628a8f15121b542de91ff1db11e363e5878d10b24abc76a48598f961e3469d8d3d002a112403093131af2484c76d86cf18e9212e22183ff27463af23e5c3ff00da420c84f842b00da38947139083089253e403092af2626057c7cb814921624b84287952710b23d023dcc3ff085e10b483c4795a7423b1a3c6c44327451e2653d8a830ecb10041ff84f709ba261c9f38a788a3f119428f4701802a100400c80dd28351bde2af89b285ef0bdc72246b9a7b6118c09d46af862e45ca349cebf1cf601bc0038e9a8d2314240858da08bff006407c837101fd0576091815d26f9178e236870d0f2a49322c1c0b3253602ba175c2eb0106501a2a9c47722d114be7a3859b1e85137e1288f1689732be48b18f26883b11849fd440789563ce21ebc4031cd5031e063841c87533a242168e8a872f0d4c582436d95f22cd474d434387520a9c203433f8e361d8c4b7430d869a0b448c04307852e))) (q (ReplayFast.packedGroup 6 0x6450489ff132e1f743f48a0d14161d449aa876d06f61e64a5b87af01461ce405b40d7859e00fc0de86f104de00641be844f06ca03f41bf837707aa0b3c0798443002a0ca42aa85e30ea21ab442c80a304f202bc11280d68bc726c44d787e9134d177e1f2837d0702069c14d8a0914161fa44ff44b98aee44ea150cd0d1a150a6675682552029087e5e98eac839b2a9c3308ab8814712e414c403f814600fc0e686df05422cac10f8c11075e475c0a8421f837a087c13783298652177c55187d31541177e3ee87e915850ca655f8ac10fae2a7a137c44904dd028e0e680f30542028c109867b0cee274c1bd805d170500fe0e680f30e9e24ec0e682a10c3e1d3c07981bd08a2113c221801500321a2c19491cd0e661cd42ef837d06ca09dc07e8e33016e171401f85cd134d177e00c82a1039a187c22884430d160d94227837d01fa09dc079874f0652473439a87331c6626a41a880a30892018495792a7034246ac0fe8aa1162628ba194c1cd0542187c22884430d160d4436f8b2b089e0d943be9181043f4abc90041cd8542114422185df0d0617b40e684510886177c34185ed0542087c0518b2b037a100456886790d56178c194915e8d570a8405182131656005418d8b6107e50ca62288449064a0ca46588e01052209f459e45e388a2110c344836506fa0ddc0de8ad1089e005420080190efa0ecc1f981a9015e178c25e82b9156e26342788a808cf311442218689054206f400a844900320c64188834f068a47341be827707c2473c0578b0f1609177e05182130bbe274c150837b043e028c15c8a07146a07146d48b828bbf0dfc150436b946a28dc3ed8a3a85bf2a0c54087db150d0a8610f89690146084c0de8af906d60b7c3a885df14ba2c2c15086cd127619fc50986b51bfd177e051896906d6297c1a08747037a2be416f86550cf619e436f8a6114b22e3c3f4871b1372295c48983091abe513c52d87770ae608042e38a3d14aa177c17186aa92271124033436b95f225a40518655037a0ffc3a78b8701e619ec33c862b0c26298452c8a5114b608042e38b130e46177c513891306d60e0c4b6891d115228f44cf940311a210544dc81df14a92c4e199872716252e1e3a78655170e028c10984510886005434185ed172f1894a52804895f3087c4b480a313fb0aac4fa49d380360054a5346ab8746246406088a08613100c1ff86ab21a1087e4b480a3165611442218af9172e3eb434186df208640ec10f8ba114b20724513824d1b8e370c227801913fa274c1b583831d2a3ed4184899e9743087c595845115f2110c5cb868320761b7c8218fad049a371c6e180a30426113c00c89fd13a60ddc1be83651d2a3ed458b830981fa04147b7421f96562be45cb8fad04e63ff210cc21f0612086202ec05d038a071c5184b979656370c6e3893a95f32cac6e38dc312762e5c57c4b9f94c206f420083ff1616297430687ed0faa296c52b8a63082a2d8c52a4b9796562e7a57ccb2b0bde3ff42f68969014606f45628b9715f219e44fb81c514520d14182825502423a5257cc1bd12d22cac5628b971b86371c200915f08a2110c3448a6f159e314c57c4b979656370c6e3840122be17b40de8451089e110c201801500321894310868915a22be455b8ab90fa62af48978377149209dc1be8e95135a03f40138f6f1e26041407480af1f6a06744e04af98146084c59581bd08a2110c2248b9706fa3ed413b91cf1d2a3dbc0828af913612e5e00a8b60958b29445cc8625161525a659581bd078225a45628b97173e2e645cd8b0b0fde18945394b9fa0760ffc5cec42d20712e6e5cc8b0b0c4a29ba5ccc6210c3e2cca5cbcac516562e5c4b48fad049a114422186830dbe410c81d89d387fe40e423e8dc71b8627f44e98e951ffa191c22f81b707ea11240308063255e056413d903f1b723dba5cbcb2b158a371c6e18fb5172e27f474a806b20752e5e0de8b2b158a0ffc81c896907822e5c310861f207610b45994b978bda25a41e080a3042606f400a8b0b0c4a01240de8969078252945854b9397262b0c3f28aa097271fc43ec8aa297130ee48a54b858fe21fdc55f4b5996f22afc3fb8aa0958b0ad4051496981462cac32a8b87056a371a490c4d915110a964ef87f90fca27949b289ec81472484051874f21f20c4449d40a392d224841528655037a1144221840308020ffc56280a326ca434c1de86870c6a18cc9aa838516b21fdc3fa8a9d0ae62a3c26c8b7d8b962a025acc40115522adc5588a370ff2171c198872b153e177c48d883528f2021c5ac8a830e72151425e4b59811a01044c740a3837a19544b48ac5014624ac5ac89210cf6100c15283ff0dbe43445be89e90c5e29c455880f312760ffc3aa8deb082a2a425bec4010fbe27b45568a0d156a18bc38e85c714ee177c48d8835219a13e451d899309da252c5434b5988a2110c3438b93156d2b164b48921014606f433b8ac51242195420087510eda1a748af496992420a940518b2b037a1144221840113aa25a45be89f516b21d449b2876d0d0e17bc8af8da9049e370a5acca5f08020ffc4958a5d0c5e294427c898327ce2d624b4c0a313aa24840de867b14ba25a45c4892a92d3028c49089d50cf6297415281bd077a4d544b48b8914bd25a620087f314ae15cc52a84d914a6172e39c85ca9243) (q (ReplayFast.packedGroup 6 0x2c2c5058b8517560bcc1178b83048229340968b8897570ef43568d1e970b282c0e081bd157e1f7c5618751067a1d1c06b8b0b01e62e1455084030036005420089eb03ea07c4154873f239a44bc3058761149a2cd417183990402085c43988771152227445c917b04820f1c5a7814b0d5a4f7c4e2492f925e282a5d4c73f0be52e9612b8ffc935306f455f87df15862e1455080d712d313bc58542c3858625a2277c44900c2018c35693de856300540214239871608e415883830a7628e419889a906aa1d7c3998a85172e264431884ef14e52e5e3998a8508020ffc9f386311526135c53949a9947200fc4bd8aab0e5606f420083ff13d6072480a901113521afc54293e71526135c2548a7305ea18ac30c889115722acc5abc91d0d8a253a4d4c40113522c5e39984b49353264400a8019150a2b2c5ab497b880625ea29dc0150a76189c3988b968a77006c00a8aab252228e40fb835512c618c45428a730a7613bc4c8453b8c6229cc3958331038206f420083ff0c5a08c430d93e715722acc549811d082a1b4c81c42b1847200fc00d8015141614ec4d48aab03ea18b41188ab90562196c82049a980360054313929103e125ee39885f2925b1a6c09f82988a7708e4505803f12f108e61c5803f037a006c00a84010e5e1ebc3b88387071214ec33181f904721f8c4968aa714622a5c500862d29aa0a644f0898b027e071425e8f05011a29f2496c3870712006c00a872f0cc607e4221892d125e27c2496c7e3070e0e2400d80150e5e198c0fc83310e561fec4bc8a0713e618b44e4805d20220bc42338643112219ac454892d26da44249da497988860054497c05705311fee09d90150396281a11cc38b007e0e1c1c4801b002a1cbc33181f90f5e1db45068a3b04722ab432d89a88cc7100c2f9862729d908e6397803f0f5e1db41c5838714760e24506801b0eae06f420180150ff62af44bc813b0c5a23e49c089ed047217cc0e2812d155a3d8c8088663276914ee397803f0f5e006c1c4876d037a110c00a87f90fca283455e813b0c5a4e0402b82388717035c01f81bd133e2e945d489af07161fc43f289b113661cbc3b687ae87172ea44d7838b2522266a1c5c9a7175226bc5d280d7133e00fc0de845108860054200844900320bb458b897b015e2eac4d8872f097a1ebc9b789a3239e1dc44d9808d07161f8c7958f271dc6093423385090a7623fc321892e97570bb45d489af174a035c4cf803f037a100c200877f0fde1f644d689b3071e04ec89787830e663c9c04689a2962f2ea44d78ba501ae267c01f81bd00360054a6a94a513621cc43f789ad027618b43c181f7162e40425d4c0d7133e06f422487eb0fee1f7c3fa89b1134e26cc4d68b95a6ca2e525d2c0d7133e06f42018401170e2e944d787df0fea26cc4d68751174d2e9606b899f170e06f420184010e9e2e944d387f9135a2e9e0798798974b035c4cf8b8729aa25ec2a289a3089e110c20083ff1c260c5c26784db13492e1e0de844f0886005420080191362155c3f589af0d7e4a443998b2b815e12ea4e9cab7157a1f4c55c42c18fba2ada06bc2c101ae06f4227801913a62cac1bb837d06ca0dfc07e867910b22e1a5d1c44f0e66120a5c3c26f089e110c2aa80a313622cf63f689a696570b04224819916560b0400a801922022cac16089d913a60f9401f81bd089e110c201840100322e1c1b480fd1706265c051826f0aa22cf435f874f10962e866a48798970f0b044ec89d307ca00fc0de8b8314161fb413789fe96570b044ec83e501ae00fc1bd8b2b17070a6c82082511d592cae0de92910bd9274e16080d7007e113c00c8b2b13b2281c5c38b8306f60d8c07e829905fe274a5c3c449033306640304b83970e005400c80af17052e1e2248f9e970726b450389d907ca113c201840100322e0c1b480fd0536028c6fd8dfd0f312e0e4ec844f0032274c5b0c15901f12cae16080d7089e00641bb837d06ca0dfc07e867910b2274e4d6844f0886028c13785548cf306f400a8019015e02dc0d486bf15a10b0606b803f0cf2274c1608a07165608c45c14b2b940e2d845954b8390b20a625b0ca07089e006c00c836306f203f435589ad0532503458748bd8036005439b88bc967b27fc3f98a0893a706f401f89d3177e19e2595c85916260a6611c8298962708c4a764af988a21124144c3af0511274e4e986d10d8a42024e9d07f0d96424a4d4c1cb202925b632c8a008d57110c00a80548cf3035c0de844f002a006433c837d06ee0d941bf80fd0d560fcc1a8834f160a02bc42c8b0e8d5711243554679889219e41f986ab875e2e2a33cc0d7007e06f400d801506320c441a8834f068a505435588590cf11aae22180150702016c4a686aa8cf325342f6ca0b14121f9c50340d790b2035a2efc9ff13be285c51780c31541035e2ef80d7007e06f42278015003217b46088151069e0d1433c837d06ca0dfc07e80af161e26c44d787d312d226ca33cc0d7182205441a2834f063200fc2ef85ed01e606f433c8a090d56282c3e98a0d12d31ab437846ab88060054200801907021e644cb80af0ae117b622482c900c5177e00a862b0c5a011a06bc0d70e9e18ac07983d5002a1a9a06bc03f027603cc0de80d713b2177c1f2867904de17b233cc29b027517b61ea89d9007e06f420180150802) (ReplayFast.packedGroup 6 0xe2c00785490cae1d442018401174d195e32b8aa30fbe2a7a32bc7f70fca2b0231cc9df0fee27a20e7c2db039d17fe4ef87e513d9139e55e87e515390b6e3a7800f080610043cc831121f108e620184010f31073e0e780ef01ae06f411c8a3906621cac27385ff13d6072416d861317622aca16dc3ff13d607242e7840312922ae431b82b721a60b6c7fe45ff89ce29cc077800f071606f42ff8547150a18b44a482f309ae2a4a2ffc1bd15421fe43168ab889cf139c31889ea89cf03bc198803f037a072480a862b0c322ae455982b70d8a449a11cc1cf01de003c1c581bd0472139c109801522e9139e3f78a3503921c1c09e88971f4a21e41e28218847303bc0de87f10fde003c1c5823912922a744f2841785e6151c3188a8f1502135c537423981de06f43f8800f071618b44ef8b650a8e18ac17989db13ae135c4ee41cf81de003c1c580d7007e06f411c81cf082e25ec55589e10fde18b4553441796162d243118aab0fd62aa211cc4030a9208e48928413952e1fdc5544239880610043a7897b152e1fe45d38aa6839f03bc0de81cf15561fbc3f58aa7155218ac5358213045f005491741cf8426035c01f81bd002a25ec58581c38c42011a077c0d7007e06f420181cf01de17cc4bd87370e7a2b141178a5e81df003c1c580d7037a100c2008a5901de03cc0e18a610a92295c11c89d50c5a297c3ee8a630ea21e6211cc0d714b2070c530803f01de04ec07981cf001e0e2c20184010712105c3cc805d1b55070e01f80ef0276073c007838b01ae19844fa82390386275211cc1cf001e0e2c01f82cd028a09e20e1c13b0cc227d409e814516c63e9474388bb00d23ff2077c1cf001e0e2c06b803f037a0ffc52e823914c22c2c32c9075202a070c06b80ef037908e620184010a92295c3f08a630ea21e640a283891bf6139c4fa41cf8716006c00a81cf082608e41c3838903f1104e1c581cf01ae296401f813b082e289c395841311e6297a20bc3870706298433089f4882729640e0801b002a289c0fb94610c2e225c52d8919052f171c2f2423981ae073c52c8a61007e06f41ff8a5d16161fb43ea865914ae298c83a82f314aa4a4411c41cf8382003c292838b01ae06f40e7838907060dc413281e514c2289c51e89d50e4e1d9c19982f1106a25ac3c5841314c20a5c562441381ae06f41ff8a5d0da62b145cf9038839f0e2c00780d7007e06f41ff89f5039e2984562829714ba2e7c32e9074852f23cc52f87e914ae151c117c4ed14a5073e0a2838716262e0a007c38b01ae00fc0de801b002a08bc0078a61070e0e240e781f103f21cdc31186270f5e2c9c52e41cf81ae003c530803f071225e44fa400f837a00fc14b892d0ff6035c007897b14b203bc0e1c9d50392071c56340ef8c5a186c3188a5d14b629443f687d5082a295c53180ed85e62952007c1bd007e0a5c49687fb0efe035c1fa83ff14be2c2c3e9813b14c61e0c31c86170c5e188c52d8a5114b2105420984170cc2195c32f8a5513ea077c1c183710bfe26e45138a3d1f06073c0e180ed01de003a31cc0d7037a297c3f48a570fa6298c01f877f161604ec59d8b6314b22b14305863914b52d8e33081c9158f27d41c18a268c73109c06b803f08020ffc2fa84150c7229543859158852f06f401f87fb0efe035c00d801508020a5c52f8b0b0fa61fa45318a57046e03c4562860b14b6105452a8573219213e44c14297852e23ce00d80150c3e18b40784297837a00fc3fd877f01ae29743f687d514ae298c1798a552522035c11cc1bd0036005411c8ac514a218c40fb4239803600545cf841503ee186c52d422f871600fc0de844904721fbc3f8822f070623cc14b8265225a0f149b38ac7153a066c0304ac7871606f401f8239045e0e0c479829704ca44b41e29367026a09c43f7801b002a04ec3c18ea91e4e487c2e7862d03ed23ce0de877f01ae2c2c3f58b7109de2de214bc1bd007e24b43fd87f10fde1dfc4bd829712922a745538a3505e62a3c0e488f313c924b680a8783202123ce318861b14de105455747fb87fe41d43c1907085e710041ff8b62852f00fc4bd81bd0fb21fc43bf840107fe04ec3c19071202218b414b86130c560bcc0e48b6513be278c4eb841516c62772179c40107fe28bc51d8a33145210545b18a2c852f0ffc8388401152e2ab4309862b154a29ac20a8b63151508be0de87ef007e08bc14b82f30c5a25ec5038aa7125a19843fd8a3485e700fc4bd82f313ca281c5538661038e4052179c03f12f606f409d878320220bcc496866100ba2782179d011007e25ec4e4929100b90a5e0de87eb0efe035c01f8b0b141204ec3c18257202108be0de87ef0efe035c00d8015045e03c49178b9a845f06f401f87ef045e189c3168231140e2a9c8968b830cc20f1409c8fcc845f06f43f5877f01ae00fc5858a0916e22eac1798297045e44b211cc38b01ae00fc0de801b002a08e45d98387071223cc5ca81f90e6e188c56387ae972b00fc1c481bd08922edc14c8a090fee1f7c3fa89ff141a2e545034bb787122762479cbb3071600fc1c4801b070e08e40de801503e234dc479801b002a07c44bc48f3941227c44e4833d0fbe1fd4390805d141a281c1789365112e27bc43c88f2976708e44d44bb18b8e179448d8baf906a0bc25d6c1bd157e1f7c561803f01ae)))) (q (q (ReplayFast.packedGroup 6 0x3c080803f08a2110c00a84490f5e473c0a244178586005c0078101002a006413540ef8586005c0078101002a0064077826b816e1afc05740ef81ae105c1358a2714c2005c007810108061004273838f225e1ccc529853501dd105e00b800f020200fc22784430e5e1db45ae87af0622384a135c017001e040401f81bd089e110c00a80190586105c35f8557016e13bc3f7826b0276421c29a8a8089df003c08080150586006400b84170d7e02dc221844f0aae28e4542808f1e4e14c45508299052d105e20b800f0202005c1618015003202bc273803f037a1fbc135813b1e5628d4044898c89cf113c22184010aae0aa639984ba84d706f43c1800f0586040406b803f05520e542b88fc904d60f148964417801e04041618015003202bc06b8443132228e40c380891dea0e3c89d94b723220a5a1c8c39115721fe455043918fde1fc454e42c3a522005a084c65723f9005e007810101ae06f400b810914be29843e987e914c6295c14c8b89001e040406b8109037a005c5308a5f0fd2295c3e98a63053200fc585813b0f061e0416189b9171e1ab460842c3947a04042278443080203a41ad8f83115e0e3c2ab8863023605cc4a589828213003c0808443002a01540078101037a005c5ac823905322e240848017001e040406b838e8213003c08081bd002e2d6411c829901ae2c2c01f810906060e4417f841727be0b0c48944178dce09e2181c40308020c0c8974299889e006407e84b901f108e65b887eb0fbe2b0a084c101089e110c20080a301e31e542ab4017801e04040de844f0032005c07882e50e760dbc07e8b5d04720a643ef8657082e028c0848545132613c4543441782021aaa14cc00f0202110c00a8299070a016a14cc0d7037a0b9439d8b5d14c61f7452b8019001e0404227836f01fa10041ff80a3161e04242a285b71306294c26584db14a908e601f800f0202035c0de8443002a0e1417f823900b60a643ef89f484730b9439d8b5d088600541c282ff00b60a6450640f1801e040406b81bd002a00641ff80f1016e02bc39c916b0472151418087f70fea195c54e838b8ea21db407991cc8603295426e8a568473003c0808015003202dc0f6c739080212d2078c0d703da289c07884b714a613c426c898328662952078c1bd007e035c00783010472298c3ee8a570a8a294c04780f0860303cc6fd8a5d04b31b4c2bc42398ea208e20f6c1bd08021f7c3fa81ed0e7212ea0f6c00f0202110c00a81ed04b2052c15480550ae10aa60078101089e006414b80fd053752dc89d4259801e04042218015028a00fc795800f0202113c2218015003203f41ae837300b615c472594b704b24d5450642978202110c00a814483db07b40074261936e023c4de41ed889e110c08085510806100400c87ab01e2052c3a890d9225e1e6407c80f31ada27040748a4882972a1c0478a3a81e3100c20081ec802f003c08080d7037a100c00a84010032297c07880170a8a2a0c0a58a37016e023c0f6cd4b1741052e0de800f01ae297c07885451506040401f844f0806100400c82e506de03f40a58109131e022c6a5879882131cec17281010886100c2008349060a1e649ba8d6f1a960424690414b8202110c00a814a802f10043cd801682970e1417f805b09dd005e01f81bd001e035c52f80f10202113c22180150032005c55b892b26de436439d80f9016e052c051837300b5005e01f800f020211442218015089204ec0f68771239e052c1c2805b1412028c14d80170531052e0808015003202dc0a541ed950600fc00781010036005400c87af22aa1cec5548a37016e023c0a5837303f228240e58f04829704042278443002a006407e814580aa028a078c101089e110c00a80190cae2a7c3a8876d0d8a03cc8e687390e76154405b8a83146e14c4077c08f1e4d003e06b81bd080610041c5800f01de051413080f10296152432b875103da2a7c5d386c483db06f406b838b001e03bc0a2826101e2052c2a486570ea2100c20087f70fea2e9c54e414b8382006c00a8b0b16b2151c0a58b4903ee0ce45cc860b166a08040f68a3715062afc39283ee82972c2c311862f0c2e2ccc59a814b123620d40f68a370e0e2afa0f6c7eb09da2a120a5c14b0fd62a1455585c70e3e17920a5caa9157e1c8c14b40f18296051418080f0829700fc0de826101ae0e2c0778387161604ec0a281e903c22eb43f58aa90cc22822078c03f037a098406b838b01de0e1c585813b028a0704201840116920ce407881ed0c162e1459a87eb0f021d2c1008b71141244bc1548a4b042e0b8c1cc887310ee22a444e88b9048245ec1e38b4f02961ab45c889c281e3006c00a80f085b7139c3fc87e31545098607781bd05b6098420b862d1291098607781bd07160b6c0a292910a761fbc0e0801b002a03c4398860d294a23cc4c68a3513ca2abc19d872704c1105e0a2838b11e603bc0de838b05b6051429d87f10fde003c20b8a9c839f006c00a8b4703f10516007838b039e05140a1869a828b073c077838b007e06f42218015028a1fac1c38383125d05160e7800f071600fc0a2838309df0a6450441cf81de035c0de81cf0cbe2c2c5ac88bb09de2dc245dc1cf0cbe06f407787eb1351197e0e780ef001e0e2c0de85490cbe1fee36288df15391b163fc87f7156d197e0de80ef039e) (q (ReplayFast.packedGroup 6 0xb841718a2906c628fa0c3c7b1013a003c0de8a610a761f540bb8a5d14a603be30f862b14b21014528409d801e06f41e0809d0f621f6429d8239129218ac0bb861f14e62a142028aaa813b027456181bd01de2d641e08abf067a061c555829d16660bcc5498b0b0802139426c8991150a1854317894b166a2d240568a38853b2afc0078405150a07ee1ff84f9046626420c3c3c101de02740c38abf037a2ccc1ff81fb09da2a14119d16b09c22a4a0fdcabf037a2ccc27c8990830f03bc0de83c10c422c2a077c09d158606f4201840101de189c398860d0c3e27ac8978ab307222ae419c82b7040229343a582f3294a0b8c1cc8a93132202fc95f40ef813a003c0de8aab01de0e4455c8177150a1ca42028a730c6218644f5929115660ce415b82011472171c0e48217268e2d5c4394177802a100400c86bf0e66258c0bb834b165503be04e861315662aac007862d0c5627ac5398405150a1afc4c8833b015a4a4451c40ad84022c52055c733015902760de840307fe1fc405580ef013a061c4d38b930722434c6af861f15321bf454b862d13be0ce4100862b14d20b0c58a8a2f015b0d2c05688f30609061e04e80ab01de003c0c38233053a18ac184839b05e6357c37e87610eee529431681fb0606261c2718a78860710144c584db151507ee4eb8a6514d626145338a3f14da0ce41008725017e1d3424a82e3073207ea14ec233037a1fbc007840307fe25245408aa701e20bcc869872514de2a3c55786310e9a12542e389e5252228d417081c90e0e224444b883712321e042f04233837a1fbc39894a50c3e2524540898d05e6136c547409d815603bc0de87ef001e244c1878187046602744a4862b0c3e0e6a04ec1bd0fde003c228844905e612e49ef83530dfa1d84a52829d013a183430f86ba853b112431586190ca50276347829d14de275c5328a6b14ce28fc3548725092a0b8c04e8a6c853b03c43548303080a28644f08aa513162a2c14e8a44860728544ed8a7f130e29e4520829d853a1d2c05f8302846718c4316823314dd0e6e53b8aad080a2a1a187c1bd0fe20ffc5c98391142e077c544862d037a0e444ef833903fe0a74309861f0c562a6454b8a69082a17f4492887b04390c0e1718ae6830f10043998177170e12d20bbc4010a8e2c5a0aac44900c1035e06b86a90d5a2cd41018b4e81af07f40de8b0b08060ffc3048b35040608045a78b49077a347a055c1bd0fd60f0400a80190202035c043839b16162d6411c80ab015e263c95880b10606061c525839902aa270c1df857726be0c3a0aac40101d2046429284b4815704040de839b16b208e414c80870fd60ffc20b89c302ee15241ce80ab22d628dc2738a910662519452580c1112244ec432855b02a915260bb80870202005400c80b715060c0c29a8a4b073203a408c439b8202005400c839b0d7e4a4405b439b8202005400c8d62861f2cd41cd874b020206f45ac823905320f0458580870fd6100c2008525096644bc52582e30732139c055898f0676061c08c80e913862e446bb86ad15222d3c05f820303ce0c3a273c0870202005400c8a37015e0cc4a328891115223444e18417877e067c6f2439b8e9606f411c8b5907822c2c3f58401096a2b743a093611abe28dc5488b4f05c20cc4a32839b0406224444e80c113860d4e1df948681af035c077c1bd16b208e41e0896881af035c08081bd0fde006c00a84e7096e4a4407783530c4a18ac3188aa703ee2a0451a89e5039214d478443538202139c25b844306a6299429a90f11ca10d4e0de87ef002a08cc02342c3801e06f41c88a7b0c3e0a5e2028a968467003c313862d01e32a9c2028a8081df035c948810109ce12dc0de87ef07fe03bc7858535021a2a0454386130c560a641798a7f14ca3b9420a8a7881df040427383c1072a03bc07881891df503c600783ff1e6606f42288443002a03c45c6842b173645d434140f1809a3d14119827881df003c13982650009035e06b9291037a1fac00780ef01e212ac54140f188021d0425e40ef8202113c221840101e1035e08081bd0fd60f04007844f088610041ff80d70a4a15542ab84e7161608e451b829905c20cc4393808916ee45ac54884bb0e9a1bf439e8d5f15522d3c1cd80ef1692185c1a98b3504060a5c44e88a71122258449287070bb61e2c4a387670d1e4bd4525429781760304072819f138503be1cd874d06620b840e481ff053a1c1c4488893113a22dc05d80c1078e270c0b883bf160d035e0de87ef01ae12dc0778016828b28bc0478a7a81df00fc00794a50e321cc43168613095629f451589db14fe0cc459040d78fd628dc04784b7150500fe58e8a2b0112261a00bca81011e28d2007c1bd007e003c080801701de0b0c20b814509ce035c4a4813b052e2b0c3c18f27096e052a14bc017037a051406b800f0202105c27382c3089e00643ec8a390a9226440c380891dea2d8414b4549802e06f4077814501ae252430f8aab058628e420b800f003600541ab86bf294a2a145cb83b7011e2d940e48f0481af003c0808017028a105c27382c301de035c01f81bd14c6298451387d514ba04ec3c18f270112023c4c186bf14a514ee5c98a6314c21f5c52b44ef85b6298c3f08a5c828b051400b874f001e040422784430806100470983110f31051600b872f082e) (ReplayFast.packedGroup 6 0x3eb405f9291072502fe4ec801906c6073c4a68a0d053602fa05dc3e50136035c4ec81bd01da1144221868901762532076c9ff0fda281a06bc3e5013606f4227844306ca0df41bb85550cf22e8c07f80d70032113c07e8a9d146a292407689ac81ff1d3c00a819d231650aa076ca812292270206bc7ed134e05147858f390dae3c6205ecabd0fda2a8a05dd291039d026e0de809b0fd2016c04e80bb14c6295c05e83b90eee44ec2b98a5509ca260c0d2829906c102f60de809b0fd2027405d8a5700b6298c1ff80bd03be067c52a80d589ca260a05ec09d017606f404d87e914ae05c405481a5130606f43f4809d14ae016c53184e501d902a600c844f01fe02744dc8a3d0ece267c1ad80e9115a22bc44a88630236149429a8a530152260c0fd8a27096e0cdc043946481530e8c171805b013a298c0de8b0b01ae02a205dc1bd01361fa422480bb017a06644d340bd837a069c06a8b04817706f404d87e9089e006408080bb04de0ca405e80f9017d02ee0de809b0fd21f9c05d8a43149203560d48232817705c402d81bd01aa0ca40d081a9138e02ec4c940d5837a026c3f4844904de018405ec3ff033a077c4c484e5151102ee1d180e911a202f40a788ae8137016c04e84510886297c560809b01760ddc50489d906c60de452589af009e035455b86890cba0acc74f40d58482287c35692af289d02ee04e83e514bd026e04e8a5f07ca027452f8a3701361c9c05d80d5131e0cd458f916505e2021c0448a83038226bc2288443080221641be813d141212f44a6873d0d15035654f809d14be016c5608171089e110c00a8019033a068c4e180f9135e155402a8533017e292c1d180e91646021c08c40bf8766452a05dc09d14be016c56083b3089e006444888a90176263c0ce81a3138603e44d788d12296292a05dc05b15820ffc05d80bd017e270c0ef8a90817722644198a37066a05c406a8087011a022454189af027a12da02dc09d037a1ec405d832902f2274c0c387d314be054c51b805b013705c40d081a9034e270c4c789af017a0cd4044946503ce226202dc1bd0fa628dc10a876300b6026a10ac72705260b3c16482d11412287c4f481ff066607140b9c2f1112e21e410a405b875a28dc39384430036005400c83f306ca0d9c1a6834f1412016c4d789e903e2263c05782b7038a022441a8f031de2391c4b5811304be1e2a04dc1bd0fa628dc3b18749089e112400c8a4b074a08e417a837d135e03f404d89e9069a05445c583f281371abc39382e107fe0ccc1828a1f03fe026c1f983b113860d6c07488ad02d62254418817315d603044c78a8322d62a4204dc2e106260d3c4c7808928ca224404d830311390c1619982e1075e0c240a88ab1069e08044c7808928ca2244454889d06b60c0e05f89c3152215d40b742f5837a1f4c52582390d5e28dc1d2872705c21d8c3a4840107fe282417a8a1f075e0c240a88ab1062a0cbc1a6834f056e0a444f4898f11221a3c10091770f7622742ad80bf09a62a4217ac1bd0fa60b0e50482bf8482292a15bc32f069a0bc40e289e884730b3c1648b451411054e05d809d037a061c3e98a5f0f6205e44e98329068a054c0a88363037a1f4c5258a1f06ee09045044153837a1f4c0b881a10352069c4e1898f135e02f40a983631495054e3b1840107fe054c2ad856909962a420c3c1bd01761ec4194809d14c22afc0c38239150a0adc2788990856f113c22481a9007a0afc2e14239837a1ec405d818703f605e44e98233802a508a0fdc4011295061e05d8abf037a1ec40bc89d3030e2a14119862f03f508ce4f58187150a02ec55f8a390e420cdc04e8a61037a1ec40bc89d304662aac0e482390c2a2acc2e3938310e621d448e890310ce253c2f08a210d1e195416486f084732afc0fdc1fb16a508ce0c38a8501762afc0de87b102f2274c1948015080200641ff86210e7a2d4c25d84b50a8e08cc0574187817606f43d8817913a6003c00a81870c2e070c55584050c2a29ca0c3c1bd01761ec40bc89d3001e061c11c8aab080a18bc539423981762afc0de87b102f2274c31084ed16a5061e0de80bb0f6205e44e9800f030e18845a980bb09da2afa0c3cab313d6080455f8a39066e2aac25584a482f31f6c3ea8abe8177003c0de8187017608e40bb82b725220b0c51c872d18a62aac202817914e50b0e0de80bb047205dc15b87250faa061c0078c5301e229bc0bcc6310c3205e215bca850faa2a020bcc00f037a05e45558ab9147227ac559833303921a544a7891f0956224c17a41798e921f543b18a35154e279455782e1066607242e3820102f250cc5478495106e22441784179946a05e44c6423984721f543eb8a9c84732ae43f08aa0817718ac30f80bb1556061c1a8800f14e610144b18a848177187c0de87d701762a5c0bb862b14fa29ac11c943309ae2a2a11cc62b053902ee31581bd0fae061c1a880bb04720adc4b18a7a856f061c1a887b1003600541ff8177252228ac14e81a902a218b4a1983b70c263de450a89db14f229fc34f81c9082a407214ec0150c5a012211cca6902ee299205dc1bd0fae061c3a4800f08020ffc2028a690c2618b453689d704024a4451482e10666072411c8a67099e50cc5b680bb130a26ec17e83ab21d108e60e48333001e10143918763092a2ebc2e387490df2))) (q (ReplayFast.packedGroup 6 0x73e250857881ab1f8c06a41a388f65462061c42f0185026e069809a83331f5c7c44187869e3cb20bcc3510c0105d6146822482a712742bd414f876630d2044c77f011104be085931a823b00842e8411b804a257a08cc461273503fe010939681df08dc8f340e99f3a481a06ac6c31915000e08380028187116496d40a988fe143204dc02924a9025e31289e6811306f404d80a9012e02241948ad101aa0d3c8c086e7015206f404b80890652026c56880d5069e054406192f701d21fa4076ca43023227fa074c1bd012e02240548ad101360ca406a834f230208e452540d58152026c0de809701122b44194830d0561030e05481bd012e02241948ad10136113c221801500320b3c1be83772302178c2aa8859069e0d9405780fd0b990226054809b01120d3c11340898466022205dc1c9155902260de80890fce016c04b80bb01aa26341798a8f013602a426c8a8110da0a6420b89c1160a05d40b580e90186292206ac089037a016c04b80bb05e61f9c2728a8e818b13944c640899822025c0de805b017611240448bbf1111022604b80a9037a016c05d83b301360fcc1a28a370e4e0ffc20190d3156202741a68b6f04020d3c4c7832f156e0fbc0e285ed06fa26bc0448b1f112e21e415c821c81870ecc3bb836106ce0a6205dcac10fce2af204bc0a90136016c0078015012e05dc05d861f0c5603bc1cd40bb81520d4404d805b08a202ec31886190c4a4a443af87190dfa02f41d986012376234a02ec05d13c2273c0e589c8817b2af44f68ab5155a28ec32c83330392047205dc09702ee02a402d800f0176314c1cd40bb813602a41a88601047a279a04bc0a906a2026c02d81bd012e02f4300823d0152031439986bf0176026c1a881bd00b6025c05e86010e9e0a4c2bc87cb08060ffc08d80d501fe2e8c1be80ed0cc618dc869812f0fda26344f28a1d066a030a07fc1bd012e026c054805b017a0d44300874f052615e43e580bb018a1afc399811b01aa100c224844308a2113c00a801907fe36bc057813f06fa03b40e7866310d618dc07f90d3025f262419a85de823710042018733225e110c22783ff06f20ddc2aa84830d5603b417f886b12f618dc86980ff148604661208a1681ff1fb42d585b3154e354c58d40c5837a025c05d8acf013602a41a8805b017a18043a782930af21f2c22784430036153c062897b04ca189ca0681cf0e62113c2018401003244bc1bc80fd0d56173459e89ac818b003c0de80f10fda0a5c53d40bb813602a41a881bd00b6025c05e8601052615e41d9874f08a2113c200844907fe02ec9f3875f0c321bf457a87c90b021aec0628284817702a41a88963037a025c00d8015003202ec06a837906ee18c431280b103ea1a6a06aca2f0fda28d205dc2ed013602a41a881bd00b6025c05e86010e9e0a4c2bc87cb089e110c00a80190a9e02d405d8a7b13122a7404680d51e161e0c4d3837d01da073c4bd8f0d03962a5a06acf450cb2189454b40bb8fda2a04275898c812f02a404d805b01760354315809681ab00541869174817702a404d8015084e02ec06a80ef861a011a06ac61f01e61d3c054805b001e1144227839b14761ccc1b1820c8177109c05483510136054430f805b001e02ec2518405073628648c0830d059e278406a8a008177109c05483510136054430f805b001e02ec35f839b142a460418682cf13b627e406ac333018502ee213829c815b07fc1008a1a815302740de80bb144e02a406a8a570fda297430f8613028a296452d8983066a18b405689d481ab02a404e80bb144e1c9c0de80c114ba035452886310c4a18644ea8a5914b60ccc0e482010cb2171c9a386cd025d035604e805b14c60bcc52a817709ae294a060c17714a603bc00740a9837a027404d8a5f0fd2295c2e1809d037a297c3f48a570176289c19b82e100b6298c2b9857714aa26e40608a3d01520352060c0c1013a297c3a381bd1616016c531840308021ddc89792f71abe1a3c3548b4f166a0e9c10188a11246251c26c8a590e7a294a054c09d00b6298c0de8a5f0fd2295c2b98a550aee02a44368b7a81530d6404e89b914be02a44cf40bf83f62dea05dc09d00b6298c9488a5f037a1fa44b48a56815305d405440ab85e6136452a409b813a06f4227844302e2026c05d80bf14ae1fb452e81450156155494881188157027405d809b037a02fc52b87ed14ba187c52c800f01fe02ac08d40ff813a026c05d81bd017e295c3f68a5d028a05c451380ff0231051630f8a59001e1afc08dca53080a18ac5284119944e06f43f68a5d130604642758a528233187c52c84010e6612f43168087052a275207fc09d0176026c0de80bf14ae1fb452e861f14b21c8c3098a5b089e110c2a786bf130618b419a8b2113a902fe05d809d013605dc02d8a6305e6295422480bf033e018205fca5309b6260a05dc26f07aa026c1a8902d0136035c00a8019017602fc1be837704d621641be809b174600641b2844f01fa187c06b83e5001e006c00a80ff02323dfc4d184050c56268208cc3ff0a662c8c3158fb1004e00fc75f8eb5033a10a413080e9147d03fe5d1861f001e2a5c53d84050c5629a206bc44f088604f42aa40bf81360f944ec861f1f5a02fc0d18379026a073c4a689ff12fe035c27589f881af100439984bc817f016c04d83e50c3e) (q (ReplayFast.packedGroup 6 0x85432a817f0112304402d8007002a112420b808d0c4e07343188495008a0e3c062839700c1031606280050dd902360f082150caa05fc0448c1100b6100c1ff8825105a434c1de808d05ce0c7c381838f0be618cc02082f3018a1bb442f80ef0bb60fba062c139039d02360bf808900b620b40f082150caa001c00a808d018a12540e683950c5233b2062c3ff080205fc044805b105a02342dc84cb182220941de841703c2081c00c838f034a066c067920a811b023418b8c1100b605fc0448825077a105c970408d9822016c0bf8089104a0ef410a8655082e07841038007065a031424a808d072903160f0838f011b05fc044805b105a105c0f0821518220054224806129322f9c187862904ee151c06286590119078610a865502fe0224608820700b6001c228844f08060054200844907fe0b941a381e903c212541bb8417040a1c5c3be87bf0f7a0ef4265832d00c200146b2949917ce3bfc31880c4840b016c0bf821503d20e0c32a81e1040a110c0448377082e113c6088207068e0b94201844907fe1d6c3a088250aae434c31992a704ed0d5600d801500323dfc32c89ac840b100c5d441e988a2100c0e681e90e7e081213bc17f0112304402d8825105a0ef41db85be842b304402d817f0112120c228844306aa1a0c3138825077a100c4168689082e081c00384011ece47842bb87bd04ee10541c7912f06c21cf410a81590b7d1056201840105ca176213bc2770802066c8af81831b26074c2944355890608dc0bf80891822081c02d8007082a0c5c1898355068e20944168f670aee12942508394894b001c24a8279071e04b409c816e8943016c0bf8089090610541aa8825105a0d1c224838d00c215dc07a44159822081c0038414892b110c00a837100aa09e2241cc11040e001c1a684151822001c0bf808900b6114422180150d061a243088629008a0ebc103844f089200641b2837d1ece478407e86f50f82179a20bc74f0ea2209220ac0051bfa36dc2248061000a4694820855920fd0ec6103845108923d9c8f08cb1072d0c160e081cd03c20ec432c8304811b296415d808c818b2adc0628a8e87df2aa44c584e515150ec652e8ab7113e28d219dc6b7052105fe02d8ab918220ec41f7817f0576298419d863108a2110c20a88592326073a20acabf0082264422484511962105c40684f715410cee02d8ab902fe0aec530844908a20fbc6588a73091e0054224804510b20cec693806100d2120a1d8c05b1572112422883ef1962001c22186b70c3a18445398683091e00146f7833b802a3ae20bfc3ef00b62ae40038451088611240bf86b70c3a184453986831556123c19d90e3200105fe003805b15720ffc0bf8a73091e0ec4823417f87fe100c60890d31566001c0c1805b089211441f78cb10d1e2ae422186290c621a0c5558abf0e3a105c3e8817f14c22034550849120ae0cec4ba81cd20020cdc20a417f867a39744a8891d128e0c2c594818d02fe26441cb89c4882f0ef40de8ad105e6081c00c809d10c20d340d481a122610fbe02d8ab9000e114422183ef082e1a0c24a849d800a3bfc82044959572001c36786c9091b001483f44178892304420183ff21a22acc02d8ab907de1a5456183bd00c21d4400a84170d9a0acc15d81bd141629841be880d13622a84314818b28560114241c19d1b25105e22480071822100c1ff90d11566016c55c83ef0d2a2b0c1de80610ea2105c3148a72882f060c00a842728550fbe02d8ab9000e0fbc20b862914e6123c82c441787de016c55c8c11040e001c22780150892006415982bb14162984ac8834d00c218a41be8a73008a03f424785e71c46388496943ef80b62ae46088207000e0fbc15d93f914c110560f08a3887df016c555845108861a0c003904320d6176c11b900887730ee454e848d14dd0ee6247849114d10ede3a8801907564b8402085770ae6033a1d8c42b20750eae02d863110590a9e5b582a3054e29721d3c789074e13c42758a9e874f2624112898e819b113c200844907fe132c26780cd0b090e8e10393f8872310041ff80cd09a50d6e393871b146d0d4e2249135040e018a0c7c353031a063c52b43539306064c4c4405b80b60d4c044405b86b618bc3168a73157e016c41084f31541016e317835b069a03cc00380150112016c561875123020ecc353435b813a0d4e3728351800e1124031931323c10d2e55f8e5d15550cee81d85db20ad0cd619e83cf117225543ac871b0e3a2aaa194c3ff2072176c826430f88020ffc8ef430d9a5e018a182caab14b22aa444f8a30813b02740448a608607022402d8ac2811b02243e8898b14fa29645188725031a0cec046817c85eb25141e441cd839a282c4b68a06839b073432e865b15550b8e19e8c14856f1a3c9b5429d95822a5426c8a868537070432a85f2852f0a5ca38428d86720a5445c828d05362c94525428d86720a3214dc3390616076214bc20122990a564aa88771b7a08741008ab0851b0e640ec428591720762135ca5d157a0e7c4f38619155e080489b818906e226b2132c399079109864f2808908a2112440386250c3227b44f089e30d6e1a5432c90b28473189402342338856383a113c58b09dd08962748764842b221c3c6420d827a2bf2101c467126107fe3968aea83f709b4a1d41e787f215f20efc34f1695) (ReplayFast.packedGroup 6 0x11c04b8619017a27ac55c8a9314c22aac5428ab3067213541008aa1043a20144398ac3123a1a544a740bd80b6025c0e68009002a011c30c82e5011a027420b840308021cd438b87610fa2021c228844f017a27945478a8109aa2a74402826b0ef902f63e8865913c229645458a7d154a0ce426a8201152e08744028873155a45dc1cf86950f6d029e05380bd01d2196454984d9157d03a655b84d9151d02f654286591501029e2008aa915160fbc26c894b14f90236228800906ee0d8c2278859010e001c04680a70efa110c228868916ce0f4c20a81cc811b016c04640a7876600241b1845106ee110c3448019089e0de407e8859068a001c1f9880d0aaa029c4d88a0b0b9a0bfc4a640a780120de42278443068a0ecc00383f30fa205e402d885906ee0d8c00c80fd08a2029c3a88689010e005405e89c914121c6c11c40bd8cba415c458806b1d3d029e22184510d12113c00d8ab9135a281c044894d07d22034a0685550b99023600a804301b600f2043c00900b6033c04389e505660ddc4e440878012016c06782ab05720ddc503400980b600240d2808d017a0d6c067800710b2021c4e782b91469021e04487d112e2450c0e0808706ca0d9c02e80a702fe1cf40478017056627e2043c0890fa2450c0e083e908a2110c043837d0d1225344e482b9140d021e043817e817b27a415c8ab6810f006422780fd01121f4422192fd12e2254c04389150b9a14942aa878728fa20343b18a4e801302f4046805b001227ac4e789e906b603a402d89eb011227942e780070306100442c83e901ea3ed46c28e7303021d843b3915f13a23efc1b2865d139106063f38971066e1d644a989150f0e38bc32e8e2a81eb016c4f289eb0fce25c40438089066e1d644a9891501ea20344f687630f0e38bc088865d132a0df44e440f580b600544ef81810086061c4da40e980b6023400489e913ca27ac3f389cf066e0d6c3ac895b128a02240038183082e209441689d5182a0f3459c8943073a06240c689cb13a226d44ca897d0e2a15dc07a870e8013002405e808d03c203a455b8abf146e29c40e283330c1e28240ec8a5f01121f4414a828d11720dc4102c3cd031226ba0ecc08d01d202f40f08a710c1e2ac455f80890fa228dc1998ab700b6001c228801508920ffc0ec8ac10d6e1d8c34a904f052a25cc02187b52866131454841d9811a03a40048a37038a282405e81e114e2183c1998abf01122adc0e0880d153e124400380890fa20a5449f86dd10b213d2074c007011a02f4102822f06b651c44ad894512b221e41a0805b002a0874185820101d2011c3078a5b03b22aba074c341000e023405e81e1040a08bc1ad947112b221e410e81fd04c225448bb81bd00b61144224880d01d2183c35b80ad818a02b2074c30b03fa0ffc53b82b701d10986003808d040a08bc1ad81bd00b6005441688230ea20ecc11cc04328e2256443c8341000e060c224834f043a07f45f3832c845f001c04680bd03c208141a08a3914e64bf4307821592b22acc43c8b72840b1f445858ad101120c0c1d982f3152605cc272899082e706a48794009817a023402d817313d628e455f81e114e6183c5598201165a00220b9c08d00b602241ad87d102e6273c3dc8a3682e702243e8808d00b605cc8a189e882e702243e8808d06b602f40f087b9066629c43078ab1040205ca0f4c0051d29078602d822e817b0784003805b017a023431a840308920ffc1be809d104a434c03141e1800e016c05e8443002a01540f040bd803600540fb845108861a0c05e41e1803600540fb8451088645f20d2c05b13d60ae455c417f932a0ae44d640bd839a0174803408d811a02f2067c0cf13ca0ad452e40cf85720aec4ea40bd80b611442218015008e189406786190d0605fc05e808905720aec4ea881f04c212444ef40bd80b600540238625019e186405e817f93ca2a9c51a8aaf03921c8c1008d50817b016c00a804707fe189406780890eb61d3c2018401000e060c38b87610fa2114422186830c32010ca1980bd139e278c4ee89e105c21c9c3a585c70cb241343c284c3291502f602d8015008e18940678089000e114422186830c3211240d2849102fe28cc5188a2f0e46196440280bd0d6e1a54835417f82fe1c9c1998089154a2a5c1008805103e087405e8a5910ee0e7c14241a5800e114422186830337001481d417f8392196480340cf80b627ac55c8a3915560ae4199872b039215bc10c408d80b6006c00a823903ed016e00384510892016c608820702fe022410a81e1011a070406783af033607940d2861b100e0cea0d2c0890fa2069432c8aa9228628c20cdc08d0382078410a817f01121f4402d819a819f02340e081e1042a05fc04487d100b6033c0cdc1cd0c4e066c32e81a5946a450c55b419b81121f44077c9f122862822067c08d042a05fc608820700b6001c228844903ca0c1430d80c50d6e016c608817f042a02341828089100a105c32a8207000e00540628005019e0ee46f78eb8819f05fc1d58088818b1124697408d842a19540468859039e02346088007075e016c00a80c50c520ec402240c582fe022404683e910b2078410a865500b6001c22780150032073424a837d01fa0d540628041015e001458740c59822001c046817f01120fa442c83d3002a1124a4c408d83c2))))) (q (q (q (ReplayFast.packedGroup 6 0x10041ff87530c1e434438b83b9142e1d841a1414f8d861144224868f0d6e1b6c30783b881eb1b0c201840107fe4a7431a87170ec21dc47b68a43142e0e94a3690d081af021c046871f00120ae42bc80bf017a031c1a087370e762a5c51781c905dd031e3ed87f3154502f63618213094610044008b5d037a003c39b87f3152e10145348635074e13640638a88811b02fc04382b90d8615e41098009153e1244046814f16ba1cdc39d88bd155228dc0e490010d6a0dfc16b408d817e2a7c248808705721b0c2bc82130012100c2008ac10fc206f40468753017a025c442863c817b021c15c8579017e2a7c56087e1037a00241098491011a1d4c20184010c1e2aa404b87170f3a1cec45e8a370392407c253900e812f100c1ff87610ee20d0c5258a1f074a0f62046cac10af21b0c00484510886100c22486b715621a5482c8e2321021e3c31d86352166109c39b81bb0be62b547624087810e1f4404680bd012e08f457c834d001e0024228844308920fcc1bf8c11040e3d9c957815f06a62bd400286b70c221a1a04bc7d10012053c04b80f50746035c224827b00c503d63ab8009029e0b2c1628a7506d2035c1208a490fb6293a06bc9671439025e00484a30886005406b82cb058a015c04b836901ea1d3c15f8a1e81eb0b2c16282930af203d204bc00f141218c4313809681eb113c2018015080200641bd83e507021e6405b80fd0b9a26644ce8241132d035e1d1800906fe0da405f80cd8586287a05fd45f001102f6004808d0c5a0b4430b80f3010e1f442518401017e2d7405e86c11ef20f541038f67255e09bc0af819d27b902f604682d10892188c05e832523c2018a05ec087011a1f44004837b017902fe00487d10df61cdc39d80bd85a203cc00780090036005442c837f127607e44a6862f012f280420289f6811b021c00484030802025c4f687510eda02f44ef80bf01e61c5c397808c817f277c00489e50fe62dfa05ec009012e27b41d980870fa21d4420180150802010c0d481730b8a0a4c04ec5790f31025e04380091702021c3e8809d13be025c4f480ad035213c44be40ad90b203cc00780090892018c16483d31276001204bc097001d02763e8800f0fba1f844f489e5012f187c4f0862b080a275a043c009037a206404389df1026023627489e8810f00240de84030802021c3a987a310b202260e78792810f00240de88010892114440b86b706a1016e15a81931f75002602d8015008e0024315800900b600540238621010e016c00a804328662a444f4808d012e0224004801b08022aa405681c103ee252c04e8a83043213544398a9f123a45dc41088092806297c56084c5289902b6046805b010e27a404b8201002a010ca198a91001202243748007080202b405e81c90652071c51b84c51412252c1bb8a8314be135419c8a9f043a20244398ac122ee513205ecad91ff902b602d808713d2023404b87230402027451b81c91aa1027615582b514120ddc52f408d810e002402d8015008e18543158ab0810f002402d8015008e022430a80432866025c3e8871b013a021c04680ad06820a5a056ca9909ba2a32046c09d00b6005402194330119021e04e805b002a010ca198087011b277426e89de810f0ad41a0809d012e1c6c04487d100b600540238009015a1854310947112b221e4155808713fe2a6454b938303920ddc517408781121f4404b871b28e2254c48a895910f2016c00a80470012188430a86e9013a02b41a08007053e02f4100821b0382216404382791401021e044800910161d5c04b87d10392021c4f8808d147502f604b8089017a286a056c09d00b6005402194330601029e26e8a54813b025c38d805b002a010ca1980890fa2011c004858b1042202431086e90dca185404e80a7068251c44ac8879056a295452c8a5b2706072405f8a26814f025c38d80890fa2016c00a8047084e002436183f513c627744ea89ed067a1d8c1cf875912a245dca2687b70aca2b6409d88b301e9027604b871b01121f4402d809d13aa27b44f0833d0ec60e7c3ac833512a6256c0c48915128a2654a3a826513920dc44e8409d812e1c6c04487d1000e0d04a38895910f208740fe80ac812f02243e8805b002a011c00489eb012e206c4108abf14c218841a082b50c2a08541a5409780b6005402184011542025c06e94331526137426a8abf05522a1204bcaa100b6022400a80430012025c4018abf28661374549409795420274530819300b627ac15a8007089e11245618097019a15fc7de409d81120024405881d014e2afa044c05b002a010c0238009000e022404e830307660d3c0ef862b23022a8455f80dd01ae12dc11240f58e960ffc8378ded0bee131c41b40bd8fa200241848a5b1406202c40e8ab515621c6ca38895122ee06644df80bd287e0d9452340bd8ab6157c1c88a8c814f2a8426e80cd1525025e2ad85630abe27141c88a92811b0df419f899a810f0ddc4ff8a09141a51cc4a9891506f20cfc4cb4009810e002402d8007002a1004021894b014e2d9c02d8015008650cc0048349011a027420b82e508a2113c221840308021a0c344915f0bde025c8998383104a20b430180dd0f7e16fa053c05b002a029ca198042814f023404e8417010e002400380bd104a029c20a87bd2646195424e40bd811a0274043805b002a) (q (ReplayFast.packedGroup 6 0xe1c517417985460ad415289ca828b18b400b8015028a010a066c017001203345ae814b844e0b6c52b40cd8306217c6c98e15078a25ba05fc0bf0116005c0048403080206f43d180cd1c120222066c0090d8603cc407814b019905ce15782bb140d03f6347869521a2296a05fc0b10116005c0048757017e06f407e8d9316ba20ac36180cd82021dfc20184010f461e4c6c28d8d1a22367c1288025286902fe3ab8017001204240668b5d0fe61fdc05f40fd8012022c00b818f010e1d5c05140b180121cbc05880fd0297005c52f8193153d03f605880090e721cbc00b80a3031d02c6004872f0e7202b405880ed874e028e3c49433014502c600b81bd0212002452f8a9f0d8a4d9450f82a30b463eea056c79f0011028e27489208117022c00b80a3031e06cc6c9800907a6029620184010f25022e00b80a3031e06cc6c98009089e100c2008019037a02bc0458a57134e02940668b5d0e2e0b6c3b8862d01fa277c0b582b52329029600487390e5e1cec052408b837a005c05181b3031e002400a8019011602b4058814b0e5e1cec076810882971f9400b80af1b2600245ae817913662a1c0a5817282f311442218403080211241728b5d0e2e473c2e689b28117005c05181b3031e00240f68983133e005400c80b114a614c40458efa82e714c477d40a3802e002405187390f3e1cbc39d81bd02120294076815194a613a452f40ed802a006405b86c50fee4d9454189af146e287c298808f05463c62052c0170212002452b89a714f62a7c5178189067a1fd40ff8a9d11264d9445b8a170546226a051c0170012028c52b89a7031202940de9183019b005c52b800902122a7c5ae87f501e62a72052c01714ae002420184010fa21e8c0e7879316ba1d543a78e0915462a2454f839f067a0f2c45c89551cba2a5c31084e114d1028e00484030802029405180b5802e00240de80b50212297c5ae87f3017f03cc52e40b5a3060022052c009014a06f48c1801700121b141c58108815f1d3c3a88108814b0024201840101471e8c0e7879316ba113c22491bd002e0f4c0d781590eaa1c0456c80a31bf21bdc4d240a395b2028a01fc0051d4d005e00b84492625005e0528443002a05cc02a8009089e100c200801906d20dfc07e8017007e0fcc18c8311017e02d43cc85cd132d00fe00b80a5088600540b980550012100c20087a307a61e4c42f8710802f11247cf83e9001e00241bf837b014a110c00a817300aa005c2018401003202bc01f8739097a1eb492b894d0be6212c50081510bb6356c6ac8798807f006400a80af134627e401f804f1a12392468382531276395205fc0150032484205ac37f06f60c641a6893b29da2532052c3e7052600242bc80b50e722d7405f82cf05920da40528a0d1446090452740a5814a00240de87dd28be002405f82cf05920da406640a5801202fc16782c906d2029407640bf814a06f40bc80bf02fe1f843ed8a9e82ff0b0454e4179814a0a4c2bc8009016a1ce45ae81bd15462af43f9945f158102d605282930af206f400b800914f602d454087e10fe62a1c54180db8e5e2d72052c2930af2110c00a817300aa005c00484030802006406d80a5029e2a1c4d1875105320dec05b83e502f1053e00480f58802172a06dc0090802172c05ac009059e0b241b48017148227e41208a14814b1ec41498579037a110c00a817300aa005c004844f0806100400c80a506f60da41bf83e501fa03d43cc80db0e2653544d180b50b99036e20080da81eb1f6c3d88443002a015422884490ea61d3c6588b41135e29d434a804f1a71036e3cd82de815b07b400440a5802e0024046c40116f9021e05280478e7210042a684bc802f00241bd8047002e002440b80ac808f023407a8017002a021c109840107fe011c02180db0c56133c4908a9e811b002400b8817002a128c0b980f51e9e021c109844f080211241ff8043033a036c26785812355005e00a84a3003205cc05b80f51e9e110c02a808d001226b400b8a9d031614c40a78f391f623bec6aa8d570a5e0fac98f4173870200220a7c81710262a742748ab681eb00241c0800906f600542518019016e110c02a8009103202340438213089e100c00d840106d20dfc07e81f1018e03d40d4814f0b9a054400b802701e634543cc4151880610046a08d430f31053e043808d01ea0d3c4d6899d132e0544120899881eb084c15840c78426006c00a81f10806017439b85f30cee28d40e28a06811b0024a2f808c817705cc17e408d810e002404682b90af202ec06380f5029e28da0bcc7990b99053e19982b9029e05ce44b88790431053e39682f081eb0dec00440c78012023440c81bd0fb6021c15c86c304261144221840307fe031c39b88bd0c6a03d41268687029e434c05e414f802a110c126805705ae253207ac0bd26fe13641bf89fa818f20640de87db0af2031a05dc819037a1b0c20181c106f6035c05d87370be62d7433f836b038a29d206bc1c1080628dc0e481c51552282439b890e81770dec40c81bd0d861f6c05d937f01ae072426c8a8a81af136451640bb81760daa063cb5d017b13c44c984d928662a52046c08d09d2021c046871f00120ae42bc80bf017a031ca388959128221e44a891770682084c2018aa301ae03d40a781731532080434a821705361b620b9c6c30806) (ReplayFast.packedGroup 6 0x1dac1718a3500ba0cf417a8976810f015c02a801900121ffc40888150fa22adc56082bb0d2a0e7c0438a370112292c3b594491285022602a80190012204404387ff1582015c40a8ab70d2a0aec22484510bea1adc1b9877105ce28dc198839f0fa211442218403080228241e488b9116a22548bb90cd0f6e2aa4379873705e21c5c0e08de303f617ca043c01900121ffc4088ac100ae205455b869500aa0aec3e8808706de292a043c39f0ed61edc4bb8945070e081202bc055003200243ff8811102a1f4420183ff00ae2adc5608ab105760e7c04487610ee2025c525848f14e218744f48339010e0f22044c0190012204402b8ab10ea6100c2008089146e0b9439d871681130064004881100ae2ac43a98055102a2adc15d87ff15821f4420184010112292c173879281130e7c20183ff12861dac043c8b522ee514c3db85a9143d015e02a801900121ffc40a87d108060ffc02b8aaf157a0e7c0438a3525fa25448bb808905ce0c7452486090ed651b2044c0090ea60292043c009003220543ff8055157a0e7c3a9833d0fa2005c201840107fe0b9439d87170ec21e44043895112b645dc4a287b707921a3c86882a6810f1d6438f8add1501015e02b80870ea6002420184010af21e4a043c2bb00a9016e1c2817280af015419e801900121ffc3e88ab505760e7c1718a3300ae0f3c45c89550eb21c7c07a8a7e80af06241c389aa80ab002400c88150ffe005c3e88a5d14c6204452f8055014a0b941738a27147a0cdc390805728c625ca02bc76b074a100c1ff8f6d0f6e03f45094055802e006400487ff14c6205452e845108921d4c6588a5b0d2a380402a8e31002e002425381ed14a5015600b801900121d5452a881114be15145bd4019802e002402a805b037a0064407808714bd0066004801900b606f43c8879d00ae005c02a8a570806100452e8e0909221c4438b4087802e015402d81bd001200643c8879d14ae100c20080f30e2e1d54053405b802e00640048403080202bc5d3805700aa005c52e805b04b236da02bc0190f5a002202ac057002e02bc00c80090806100402a83c50139015602a8057002e02bc00c8009080610043cc8019027a364a02ac0570fa2005c0048055010e03cc6c992ed0169021e0048019089e110c2a88739002e015c3e8801516ba016c084862d0d7e010a02bc01900121e940de40558312064c4d340198012110c00a801900aa0e2402b4047811228d200dc2070189006602380090116021c00c808f0e321ce4397873b0036084c1498017001204249b282d306e6028c0c983390fee30c451b80d72895028e0768a5e811f0064109808b01e6011c00b8009002a2d7437781bd22ea042200cc08b01e6011c00b800900322d7404789d50bfe006a047c0f300122d7400b862d0212006e37781bc8033021c00b80090e721cbc0a880090e761cbc39c8087003228ac2748a368033021c0c980090e761cbc39b87390e32022c02382930036005400c80a3016e02c416681f9015a06f43fb841314122a0c4d781cb009e023c72340b18662276c4ca8639011e05f2051c00906ea00243978737010e022c02380a313a2291452582cd058e1fdc4f983071421028e04380090e5e1ce405189e909d2276a051c3310732021c0c9804705260f1c45c889500121cbc39b86fb011603cc2018401059a1e4c0de87f70826433450440878116005c0048a570146063c0c489a7010e002405f880f2305028e04580470012028c51780b10e721cbc05fc0ed153d02c600b8a57066203cc149800916ba2a8c1cf83c71172225437781bd021218b430f89df152e072458440a3811603cc004873b16ba005c023801b002a0ffc37781bd02120e1c1c2861f0c5a269c4ff8a9713be07d4315804f038e0ea4534408b808e0a4c00b8009080610042bc805b037a38243c940899476017620183ff1eda1edc507868f0d2a4344519405b802e00240a580db0169011e00b80b1037a011c7048009080610043d18088808f02c40de805b01160024201840101e6203c3fe80bf019a01740a280a3141204d43d18793008e2e0c6eb8d47095e2a0a051c0a303da0e9a051c087014505160b8800906ea03bc15782a3141228344f989ef0ed6081c19e83cb018a22d4347944681df0e7c1cc8a4e80bb00240458387019a0024201801b002a07c4077805d0e6e0512077c0b1019a06f4004880f003600540f881bd0f46253407741798806051633b85f2819b00241c4808a817f00240458389002a02fc31181c2817f005c4fa80b1037a022c004801b002a0e1c3d181f9129902c604580170012006c00a87d1016204243b68387016a03cc1c4915516ba07e406680bf13e903360048017021202d40798b5d019a1fdc05f8a08819b00244ff80bf8f52253205ac7fb14ae297c3f98a5c81631f44045801700121144221872f016218b4313814b0eda456c3d740b18012022c0588179071202d2058c0090e5e005c0c18b5d0296187c05840b5802e27f44ea40b180121cbc00b80af0fa2016c04580150162295c05a804281631f4400782db11e6060c09a8389070e24ec023805d129a400c78184af13f1016e0458017001202c405f87d1019a03cc5ae810900b6460c0c7405b80121f44066801701e62d7408488f30c5a05142ff861f02fe168c02d417f80122a5c0bc8fa30392))) (q (ReplayFast.packedGroup 6 0x1502077c0091c7103b6004848681d3002433a40e580123b7206dc009252d035e00491b2819f00249bd40cd801207aa063c00908a9028600480a0803b002400e40b58f8216fa044c089016a001c32a8046816b022404580b48177117483240b58caa0112044c007011102be70f8fee8113022402380090112022c42f83d3017602d423687ad015e193471c86df15dd02be0458089017602d403683d30f5a02bc7d18273125217bc92b82f905fe539c5f380e4815f3f043d6842908be11d406786cb0066031c7798af11192230441788cd015e093458c8fbd0c8e491c2628697083102be361846d015e534c31f806304f6095492340c78d9600cc3d6846d004a10a422f847507f2217c0a180c71dee09347de84c5086e06dc06688cf08321a5c9619235221e141408d40cd88be230c0668e10819f10a40678ef3018631d40198fbd04aa2c62067c7ad08da10a422f847507f2050c32380d700663bdc7de93cb0b2a033a066c5050199035e214845f08ea0fe42d6953b019f504c4718505118603362ab84a31afd031e0a187ad0ce2075444686e911ca54ec01940bf84e64fd2044c08b1cfe001c0459151011239c405f8d1110be0316909848b00c24c4c11b892924ae2cc417c94d881830204a0340bf9cea116413989290bde0bfc57682f6811339cc73a8d1110be02fc32686df018211b43d680890bd21a0a060c24f036e122c030814900c609ec909802b1a2211d442f8e7b01820ae436b8e830f46031408084a7272223244608871105e23740e8924704860bb421e83590a4e0e3c73e83e325a5031601584a701464e4421e8da2818302f473d40bf9cea39cc74080bf08da1eb4367802b08b211d41fc8e0d192222044178505111a23a49c89189092502d603680b51f7502fe015842908ea39cc73d8e810d9e02f625386490bf102ee73a806d1f6902d64558e72816323a466e40af8d861b2c34487a1006502b62148604815712bc29c408b800e022a04ec8f70d21022eaea809d270a09ec93f8149005a217ca5a800501163f347e28fb51b1a3f2436a82530c860fe423a8eb9084e239c7e5891102d6142498388a32826249c299866a814b002493f84711c7203dc878409d813a1954002951d1f8a3ed477f8fcf2baa3f24129864107f202ac0b580a512223e947e590e3084e239a055c00904fa094c016864108ba35d428485cf192248d47d281b524ae08dc7f9956b0cdd029e13d8b54813b335c04e40a59c1a20bc32383f902d6244405384290149029e7e493731f950296706882f11d21b3c13e824b0e96116424b84931b2e163c6cd40a3894e168408c409d95b23f3204bc6e924e9023e1348b2f1b7e1bac118828b05a902360db82570c860a04adb408b88b611747f5408980121934245846d159247fa043c14902d2494c0b54073800a40fa02ec05d207a12ac78c405d894e12a4789405b885e124a02bc5470a8a0e5202ac46d0f5a01ca023c04700aa01b40028fc680ab011c0028fb4808f01ac034819a808b2b6473a401b8042009c0284019898a15aa00bc3e9105900560158e46801f04b43b74009808e006400780090c560054a6a8044801f016c02b80470036003c00480171506015439b90e302f1005e02d8017003606f43ef8089017a2a1a02bc019008e006c004801528462ba4a1986150c5e005c0de8089053a1f7c56089e9156226bc1cf8339056a08040c4913880ab29c42028aa8802f005c023801b0032030452f8009002a508ca198a5509b203d45294047808e006c0078019002e002402e8087144e296402a817729aa294c4c1840514a218c4067805713a9015600b808700aa006c0de80191256297c02d80ab14a50226004844900324364030408780aa002400c804700ba021c86c8154810f0aec00d81bd0fc6003c00c8017001224ac5568a3b02ee5354543839b132618c402b89ec80bb015400d81bd0032005c00480150e6e01742bc8b5d125653548cb405d80121cdc00b8403019e0aec15989f503ca243a02ac01714ba006400d81bd00aa2adc3ef8abd00b62a0417980e880b7053c00c4055808e28d400d800f0032005c004817729aa2a044c68055154e03c45378631019e279402bc1c901750156004801929aa263400d817715021cbc3a78047146a005c20184010c4e033c4f2857901761c5c0e080c70cfe1c2a023c01b037a006400b800905ca1cec5ae804714ba2af43ef8669156d011e004873b05ca2d7400d81bd0032005c334892a8037006c02a8087067a1f44023839f079222d48bb88b912aa01541cf8087067a015c0048019102a1f443ac86f30e3e1edc34a808c8037006c02a80090032205402d404780360154043833d003200243ff88150fa22af415d804700ba256c4a283cf03120e1c4d9405d810e006400487ff00aa0cf43e887590e3e03d454340478012006c02a80190ffe0dbc077401b810e015400c80090ffe20543e8801b157a28ec15d92fd12b625144a18a4f06ea045c4d9401b8012006440a8047002e033c149844908a21ffc02b85f50d6e006c153404780aa0e7c02e8047010e01541cf833d0fa23052023c055010e0cf400c80090ffe20543e88a250112011c379875912b625141e7818906ea266a044c33d12e625dc4aa89450eb20f3c38f8189031a28ac4cd886d1301017602a839f010e006400488150fa2) (q (ReplayFast.packedGroup 6 0x1914798421b8bde1b7c13980bf252243e411a8012840f122c326828919624c441034219837a4d5200ec01d280d081e10383f2842f03dc7e941db80623ae200ec03103b600740f941d780c200c45f3800903ae010a0f1c48b0c9a4c440f1867d196100f601883270446502401e8042842b427c75e806d006508162ca903e8403165c2d69054815f02bc10082051f4e3f82103c34d00f102be05785991fcd08162cf85911fbd08062d98e1f0b363fa20fed07b0b2241f20fcc0d5006607e457b8b4d055a2c320fccfaf1cde009c77741f78b1e3b520e5c52b0b3a527a05ac82d016a20920dfcb01037e33d43fa8c80837f1fbc3f687e718fd064e0129534831311ac7cb90ab10de3b1a0a3c45f0395035660c911519de1f7c63e40b7990e0fec68780d50fce323201bc07b006e369405b40af9faa02ba097c0031cbd022666b93710112007c702808b0112007c80c8007208e3acc12d8023212e04bc0348fd2825f11a47038e0509165094957806125563e34a828149021a25740288f31107204d486f8ffb2331022666b9371003e0224097806d1d1104be00393711ffd022666b9371011103be03780071d29022600f800701de051c04440ef825e19540e98007003e03bc0c48459032601b4245806102924abc003904b1ee2372c06f8e351e29064e00f812f03124abc32a81d31a4a3adc731808b1c6a3ad4726842f10f906260038ea500da40e2097d371025e007c0a3c06f000e01ac74b412fa84a4dc407b4117824e03d601781f481df09541278e96814710bc05140c5822a16442838081895e00a408c401d81020072052d485099614542ab407984e653a2020c4690a1204349dc401f803e08dc36f85ef253a0ba4062801f046e0ba436f85ef253a4c4200fc007003e0104007c02d001d010600f86df0822193424594251222484c65880612626059402080ed00f20224037806b1d2a3a6c7248e9d08524c0203cc01f24261b7c326848b19624c4c030816501da0104488942500f23ee4800903b1d32414c78b905504aa47448858d0480f3007c90986df0c9a122c658931300c205940769425014a01e2076c02f022d029600f804108d62444a1280ed1cf23b0411980a481db244403482511fc23f7c3228ef8808311b428c80ee803f335c00f841107a603b424580610292010407a808900de01ac72f8e951d363924214885481eb122c030814907a603d48008f7320763a648298f1708d60954a2b40f5825e01e67e380691d4d0106245931300c2018c90986df0c9a00bc06b942d1662010430e823f0c524b8435b92d301ea01e4a7081bf0d0a1bfc565412f831217340a3812e831305ac0348e64825f11ac245806102924c4c90986df025e2bcc0c481931a4e4b4c9708853069e012a0c9c06904a23f7ca2b8ef88313109c0c4806900061a4a0c4cfdf10aa3be2097c46b025e1a4c73c81f71d82164c480412f80d209447f080df1df103b600f848b01160c7c18d806101da05ba04cc06f01ed007e36f864d01322b8c0c9801f09164abc0308205029204bc036845f1ffa3dbc7898665207d04be23a8ea903863984725858f1acd007e04c819315c619540e986df0822193422c842909164abc9bb921300c2081465892a70292057c1f084d12852007c0c4805d2722232c42181f9025e3a7472f8cf71c9104be9c888cb108611640978f611dc2095400d412f88b204bc43785951e3507e65a88f191d360db40284189885201b40fe81f924e621544608e6911ba06220fcc06d096e10a423a8e53098a34ac0fc80bc83fb01b425b8fb11d9234ac2628c7503f30aec63840998dbe19341028cd703fa07e4753903b1e4a403c83d8f8109164abc03086e304b6541404c41f999ae07f436f864d08d6122c9578cb10402399475f81f91c9d0806100825104aa4002100c48b00c2057c0a4921326ee4abc10090e125c2012c21382072a42199c79d42079e723e3c06f90a48403385424f8d7112ba353a0fec6df0c9a537ca1c8201049a122c030814903f90816017848b00c232c406b8afb2a4d0806693808a822f035c08b41ff849a50e20fec08b22da035c70c8d7101be00bc6a741fb8bde403a0fcccf71d8107de66b8e4e814b02947274085864e0c5404280ce83eb01ec00e41f1a66a2fa20f6ce95049e3a1a0f5c27324c1078e988870503c5079609a89cd05fe037456941e3a622122c07792af0e1253e429141e18f5a1da20efc46d2991076625992d480fb01f4a7a8521268507463d6814304e60bfc0e6c393072a0eb41b041c184e607020e5c45908b63aa20c3c651030d07260618e52838f191cabe41c58b761ba404b818b089a078a0e1d2af1d55070637093f0837b0efc71e41bb84da0b620d4c4372a190696957908c831b05640c6419da90a132c28a854e83334c4c35341938caa074c045418f8f8a1af20c6c27b00bd062e3d08f3d15fd06262838526830f146c063418189120caa0bfc27329ad05f6002908682f309cc5764177800a424a045c48b08da193436f80ef196212b404541739cbe471472441558a164b1a0a8c06100c64c4c191816e829f144c24480c68297001c488903e828b001c7fe4117a5c22cc2084c00720810386ae7832d01c20bea07ec025017903de003808881171eb434140898116022473b806d1f6d0026004924e81eb00241dd40f18012) (ReplayFast.packedGroup 6 0x64366804f08fe1ecc0f58ea711de07920f5c04f1f02020400c850f0d9a11fc3d981e504e6094450280cc83cb403c0e0c27d031d02d605a8019009e020457180af1d7e3a9c28383f7019902d60408019009e1b8c05a83f70382056409186cd08fe1ecc3e8801f04fa0944066818f0a0a141c80f80fb04e64bdc61341c187ee076c06641a1841e5642066c6cd08fe191c13e81a0816b1b8c027907b03fa013c04080190a0e01c6038906f014b1b34323827d1c2224ca038c4850d9a1ecc0664019809e07ac0f281eb009e020405280b520760704232904708da1ecc3e8801f0f5a04f400c85050a1e155c7b99485275e4bdc0384019a08e11fc3d98e11120a080400c41c1890a11b400f87ad027a07047b98519275e4a34a0895910bf6083c21241c18c8e1eb4242802508ca0fdc23f850f25be070445288c12002243413986a10ce217d4213842083d7007c0de80b483cb2b8c74c41dbaa0a143c7c741a1a6424872066c6471b4d02960278081019a02d423687b30fa2007c57181bd0f5a04f474c80bf200208040ed9047014a13140ba8cdb19d21fbc3f38c7b19ce0684629808900c1076e23f84850382143ca5741c188ca0fdcaac85c8816b013c57180b5000e3a6205ac0b5019a013c040800720a6411c71d88c1298505fe71b8900816b15e400f80b50a2103362bc804f0102007c81d81bd2a56403c23f907b0a0e02d483783f915c606ec057817f1d4d02d65e7823b0871013e05a8459009e020436587b3085e154c474890d08fe071a05ac7d1003e05d405a804f0526020436587b3003e01b490a846d0f5a04f42888ea5014a01c62628ce4809f0204038804f016a00ac365846d08b21eb409e842f0aa6238c461840b03824e42027c07101021f4400f80b5000e48540ba8e950d96166c3d9845f157611fc09e8b5f009e191c0db80cd0aa6504c471850f10fe3dbc1ed8248819b109c2169565207101c60668081003e2b8c03880071d0901c636586550f6605c43e8827300e21f348a994d3262501c6613826300e2211c44541bf8876309a0bac7cd289e54ba066c45f01021b2c2cd847f003e03341fb8175037e06f4323842f0186504c781850f0a6d06fe0ba80cd01021b2c23f800701fa400a0bac0810d961ecc3e8801f04e605d4236813d087606fa0bac27301021b2c3d987d1003e001c0ba813528fe06fe613804f16bd05d6365859b0fa216f402e84b7196d03360a280810d9619540e987b30fa2007c13980b508da06f409e81e1287210ec6e38ad70bd617c43288b5f03aa1c5c789849b03c902d604086cb0b361ecc3e8801f0b7a076c67983c122a61a340df4081819a020400f8175204a07e405a81ea83f3007c5718ec504b6420423287ad036e07e4a9391c90426109c87e85cf045608620fcc01f21022b8c76287ad04b6119479f81f9040e006a0fcc01f15c63b142328293107a223491e842b084e559484e41eb819a007c5718ec5010205d4812825b2102388c71087d12152141c05581f91e7d02ae08a91d1221602aa0bac1eb02e9079645f802682eb033400f8ae31d8a420485480310bae031479f82ff026a079406e85f10b05033604086d7003e2b8c066806d1d5e05d43d68c750436395a0bac4770dae01b401580bd1d99033657180810dae007c066817500da3a4c69c827303aa31d472b4175803e02042cd86d7019a2b8c32a81d30fa201b47498ecd1a7209cc2de8c1b094e31d415582af196e395c5ea8c7d15ba05d40f240cd95c601b47574081803e02040039058818306ec143828304da0f9416e8e1d04424a9c93694d3019a1e5c0604081803e2b8c04081bd0f5a410c75081eb2012095421782150437549c8e4822b0c5208660448162842b2b8c75090430f5a3c7c2558193004e081ea7c88bf03be022404194f683d71eb405f408195c611dc2cd85790fa2007c0f580071bc63a84830850703f23c7c08a8ec3010202ac82784271b1223da0fcd527026a037457d922683d7001c82141e395c63b020c7c647031e38320edccf3240231f20e0c4a30b9e48ca0dec7d10f5a545409e826d07ca551471f9291016d063e49e86a482ff09ec2e4417587aa007206acc1901aa05d43fb87e519f905d606a8c1919121f746424147824603ea05ad0a90b2242ba057c6e308d6051c753408f84462d6a044c4411b01007e32686df011602bc9b88655003e0ff42458cb1011205d4579808e815f122c147818e811f17bc19681f300f1022e04485ef03821b7c045808926e2195400f83fd011e17bc103408b811217bc0e080b526e2195400f83fd0dbe19342458cb1011602240478239015e170410c82370dbe09d42f781eb04e605fc10d8929088a0e1c11681f8816b0224245864d26e2195400f83fd0dbe32c4045817527ea06f43e181e3016a1d740eb832c837b022436f93f50c9a122c658817526e2195400f83fd0bde076c01882370086075c0de8063065a0d5c35a41db81121b7c9b8801f011e09d40ed80b70429076e36f848b0dea022432693710caa007c1fe8cb10c32076a055c461015501f6443807c82c7001c18640fd885e03f202dc45900b5021e0b18086817b10bc05e41d591b607520c9c465032507ae2f781ea84730394988423588c223aa118cf3d07b907560a181d4845f195480942278d8e22ca112c46910dd088e3ab8b36843b)))) (q (q (ReplayFast.packedGroup 6 0x504789930308e63dba0a8c0f1002e007401e804f0a4a16fc233800520763ed481c820508ee0fe42628151093a49fc0a48643264903c601e801d002e066c90a813903621204878824d088203c40d7c1af000a40f20d7c16108ba11dc283858f000a40e47fe83f90c8606dc1139235208605ee13d938482c310bc5ce4017803a005c0f4415199aa02449718adf02f62dd200bc047007a007401981e907d215e40a887a50b7604f49eb8017082e20a43998c6d1b6606bc25d875d077e1c3419692130f9d05460a88005207a3c4c5c1864482a30fa42bc8c79000a549c0af81611b8e4b820a6c135036500d6220844b0419007601a8005003a087c83f92150ab101160368eac803b00d40f5814d008a11bc90a806f260603dc242801d02a101160a681eb000a00d4037806d008a3ac469085bb047204f49eb87a507d2005c63681af10521ccc0b08f9b0f9d073e2118dea829b00d4aea81eb000a00d4037806d039e011475885bb027a01f43d283e926ee484c6d9823080fb04f42dd87a507d2005c63688290d36053203dc07b261e01f20f5c0352baa001401e8035210607ac0238ea683d748542318ea704be049e90a8ea70b7604f41f48c6d035e3c940a4815901be3e02041c59501050206117827902924eaca4881272276309c2b48080824f05249d585bb18361584040d19f182500d601e8035000a421c83f858f08ee141c6fe8db700de01b47e68ead07da3e1c0279075085a13140408f2b03e2107c08581490ada49fc36781768103549c5708afb285d00d601e8081024e001401a81eb00de3f220f5c68108ee0fb47c1850f0162078e24090108163094c32180b107f2013c83840b1836e48d4648827b270a422201ac1270daa020401e858f016200d40f1806f01ee42ec2df8427153605ba0f1c081090202c609380810162075e03781bd809e03da058c127000a1b54340803d010200b402780d7037637ac806825d0c8604e4878923f088209ec0cc9247084e20bc05841bb8a0e1b5423b83f90379049e040803d000a41ec0938481005a09c49f28ff300a61104792812d00c2018c9208f81029209ec0049253036a3e6442e4127a01e049c0dd804f20dd06ee83d8fc708ce141c1fc847b098a190c648932525024202093c04f201e097483d906f08f60fe42338507027248fc05bc27b016d03c621891b90842049c078408183761b540408463007a00140368ea91d4a06fe1fc850708ee06f62168d7a837700140408463007a3a9c83d908320de097c28380470376403c01191b110724744a1b8f25021a3e041f4815918f106ee837825f1be208e48408d87107247449788f24810300f4040800500da01bc02284771d52163c218848529f239844b281490a0e325c8e4890510ae392a040c03d2b06020400281cf08c63a9c6f88047090a2594a7c93130292057c7c080df12ae3c920b7c64307bd0536937838e828f04345a640fd9d66087484b40178b761e9400b40eb898a2b6c67184f1195d03061e9942c816f190c71640b587d23142047c6451e81020612e825f1d1500f60398081007a02d40369215011d02d605a8005211902d601e845d0daa02d4040800507da42147c28509009e41cc21685a107f211d49cc40b5807a01b4047c0051d5502060408072810710bc64d4081800a00f40378fca809f00b421890ba807b001483e401d891649fc93393132606075c0b7401999ae3a82005c0190016007483e800703c6119400f90af20aa1b341fb846d0fa21eb412881750a22245c01e90211c1a3244887850509f6046a01ec27317de534c01e8162803b002c0418019003e002c027865503a62b8c0de8eab1a623b4c74e84590d9609f400e85111d6e10a4061953b1ca6238c0ea887f04e64b0c747401d95c634c43d6824d049e0abc155943929a61a14747865102c64c4c00e803d1769013e036800b003e06f400c87d1207e419c0ba8201027a1b2c23c864707ee376c7bb87ad08be013c0ea95272392093413984270c62016c8029413011e238c0db80eb2591013e0618f1a80170064005804f07da3b04852801f215e05643e880b520aa0944a7c844b250e051c79d835923a24394925404f80160fb400c801f0102013c7648ed3016e4d3c6ce8e52816f05641f6842912ca3ada05ac12302b20f94a75408187da3aac03680808017006405a907d214a3e44a8290a508c20fdc5718ec1004a007c8578ae31d82043405b905504a2191c0288841107220bc86f88a321f6245c0058e37277502de5718ec1003e42bc70d8e190376030413d814d204102d600c801f15c602bc0278ec91cd232b47558ed30b4e142436580b4815b02b44808e371d6d02d61fb8647085e504a027c06d009d0206003903e809f013c23c80810032001c82e80fd207d013e00c801f009d020600c801f0d96013e003906680331f4404087b308fe013c00c86cd016a02dc0f5846d15c61eb40df827d031e02fc74541bf803e11940f2827304a206fa05bc0b501071f4400f88bf12724ebc04192f7024a1d143d681df26b612ec39e87330d460d9405b41eb83d60fdc0408019009e07e45718e650a1e03320fcc1eb07ee02d42368019009e0204366847f0f661f4400f827d04a203340c781bf0a1e09cc7b241eb816a020400c86cd009e11fc3d98df103d622fc9d7835f03ca0bac0f041eb8102) (q (ReplayFast.packedGroup 6 0xcbc046404580ae00fc002804480af00fc56c8057010200c411b8d4d1a42000436b87d11d4a070c9579257047213140488eaf02ea106a040c05715b2347404081571d49020602b8ad9007e117400086d707f211d421680bb03864abc47081bf11ba3aa40518eaf0c8203246be80811cc1028e22e94250c96398202bc06d007f00fc0cd4053822a1e0c8e880ff107e10f429e403f807e2b6483f403f807e485400087d10da62b6483d87830b46014c25b8f250116331c65b813903620dcc2de8b4302ba028a029c03f242a2b6483d80010b461e0c369802d0fa20374099805300ae33c495785bc812b022c2034057870a02cc39c8582807f123456c8def02ae00fc02b8ad900021b4c792825f255e41f4322907b027a37c43e8906f098a025413c8239210205d413e87b319ca312419184d0812b2c446098095004d015e01f825f00021b4c23187d101ba04d40c88ad91be24abc8f68d9d20fa3e042cb850f01be01c484082390916484c955937704f201846b280e107c2015c60d40dfa0f616f40a340b58b4212a4284810b0ad9028e0858f80811f07cc05c408b8952129c7924001a55e0002041c0dd0299000600b8ae3000101f679d8f251e0e11fc1fb84611921016e2ca808e807b008c12d80508003005c045803d000200cc0c18e991d423464656805b03d63a6a02dce9d0b2a3a54217818302ae4f0c02d8e96800300f400b808b0caa028c0e9800108da01f47588eaf1d5616ec3d086cf0b2a055c75284c5033a335203ec65503a601f476a8d3103d501f622c83f70caa074c03e80b50d9e10bc63a93cb1a1239644708aff0b7604940418e430862543421b8e4c816b19540e9813d016901f622c83f70caa074c09b80b50d9e10bc9e588e311c2230c03e815712723af40d48e6e816b34e457f8eda800300f400b808b014632b432a81d300023abc7558ea90b2a055c752808f898a10b402dc437011d000601e80170116028c65680011da63b2436780bd005200ac72992f11d1d00061fb80af007a005c04580a30caa074c0008157085e34ac02d86cf18ea3944726843707bd016e2ca8edb1cae3b3475d80290c0a0fa42628e6d097e03446284001995a19540e980dd02ae47248f69257085e13fc31486310b2a02d4367805b11c2233406f800100564a6474440df8b2a016c47188c3017a4e4475a84a301d502d669c8ecd1d262bec28384a70056018420e877f0111028e01e80171a4e3b1c69481eb1d4e0fdc0458ec51d82349c0578ebf0a0e16340ab8eb3085613140518e4f19ee57640fc8e6481473b0423f80dd24ae3244745407d8f4216ec09b94310a064ce201ec0170116195403e81d308be055c48b80e502c200cc01e82051b8e40fc8219039086e0fe4262808f207a11b42dd87a115fe533409b8f6f1e26140406f811c811f0fe428383df2682233c48284190d2a15aa01ec65503a6047c32a81d302ae058422f808f20ba412c2d084a7298608944638f7722120564a7c8d8b1e360454a90803d0a7d023e012865503a6055c0b08595011e412428384a7044a028c7b8811502b2362c78a408f8b2a009432a81d302ae058422f84c5011e01740789391097e10dc46080d102b635f405a8f74811f165432a81d302ae058422f80dd239247b4314822b011e10dc0ad8dd701f9056e1fb850711ae530a047d0611bc6129c04782251ef5055e21884232679047e2dd813d0315023e06e802f011d0396036807c811f362c08f815b02ae0f4203ec017011601f401981831ba640ec82c9055011e07c206fc24d02925252047c4a70b1a06cc21380e32392121478b94f902fe3dca03ec017011e037c8588e19035601f206fc017011e195406f869d210637c40f540df802e069c04580e5216e3d040e28f97004e0944255846501be064c0a4842b048d071623293af29f20d64226848503fe427c57888c9105e492a072c07d01ca06ae2f781c524ad01f6045807c834f00bc06e91c923da04dc9c780d7086218a426593391c4e2bec0d595bd1a664b82047c017015e023c8588e191c3641f485281a71e7612dc0ed8431090a259487194f9029240847c8950504b625720edc4a709f6548415982af07d231ca0d3c0dd239247b431480fd95f60832047c0af002e022c047907b2102141c2c6847f01fa3e0408681191e4a12dc32284a905660abc5a18cb7034e31ca08cc0dd2392495c218900f20de0fe464840fd82b2362ca7c8f250c8a093412d81fb24d9023e00b808b023242dc8d590ab08fe129c0478189084e472487180fc811f141c0ac8d8b29f23d040478441022a093411a4119840e076c10780fd21c6495c21380d102323ce47c784ab0a3903f60ed8215084e10ac07e8423090a259421993e92626057c30384cd2659085608c8f39203e009c255825b0325046601284a70b1a089408c80271dcd083e01780dd239247b406b84310c5208340a48afb1c2e199c703420d80c21e8c0444207811605646c594f900be09ec10385ef04e649b2103c15912ca02bc07e82071e72407c57888c9105e096caa34207898a10ac01284a70b1a12fc0fcc0d1016903f607e825b203107c682981eb827a2bfa0d9d3ff1c7623020a8c50f0ad503c68308f1f1d86419a01ec77f049a534a00bc017003a2d9a00bc0f1002e007401e8151009e066c23b80f70b2a001481c903d098a) (ReplayFast.packedGroup 6 0x3ec07c835d00fe023a00dc2ff006d00463e886e5002d002e215922a8003000407986c300164abc00d801f002240ec81f9043280a2b8c74a845f040a055c374903902c200cc1fc84370076504c474850f121a02147b7401180362b8c00080f302ae004422c801b003e4abc00580010d8657740b0807d0dd200cc2d6849311c623a447088c3121a237491e8f1b1e2a3c7c21b80808023002c00080f31d32055c00592af20aa006c00f905908fe1194000904700fa1ba478b80330f66038c2628af104020314aec88c120a6034446e94230ad60044287949a80374abc0058ad9208201cc81d803900363a5490a8481174a06ba00dcad9001600e481c83f92076410422e92af00e6000436181612796238c470883b11f201f4789803f0036410c378864125be00d4a7c8f6e8037371ca128239174a006a01fcf13207a017408a9244802b08dc05c400b80021b0c0059215002a014c9578acd007e3a9c6908ea5038608e42168eaf0c8e438c92b82370c420244262859500be1bc475882730f5a1ecc04594e7086a369a02fc5bb07d231dc15a8bcc807f01b400a8acd255e495c0488053001600046f8907d20de08e412884c52102017c378803f210609cc336405fa55e41f490a86e90d72049a029c00b000a007c00a85ef04e61eb411494e702c5005600a8039800203cc0ab40158016485400086c3002a00e40f68ea71d0e3a941fc84750386014c757827d031e1ecc75886e90b761ae413c8c910a1e159c2ae8e6102b22da2029cea707f21b0c00f86b9027610b405191a6807301b40008015255e1b0c837907d08f600e400f86e92102420c3d981e4807300040059215002a01f479292af20fa094435c80710de2122ca1280610ba63e0200ac00b242a00043618015255e001403e801f0dd2245c01c8459085e014c02f864704fa072490e88f50aa5017e0418e5680733a2c7608ec500ae3b1a00ac00b00da001400f92af00021ba448b807d08ca1b0c12880152032409c81290211e0e1ecc57894a1038d0056957891708ca00e484c8015213900e60db92af122e119401c805f002a383479d81971101017e2328f3f00362bc49d7815911920d64a7d805e8073210441e882f111a43ec01c401584fa3834440818f111a1ecc00a408b83861ecc2ca953b26b223a4287890d1cc202160c6921c810731d476940718016485456c800105421ae4957812720f9014e76a8c751cb100e65788f3e802b3d04578909e80170054029803903c6005401694b500164abc0298039210a11dc00a83ed1f06143c34080b102f900e600a802d296a014c00a83ed255e00b4005800101e61b0c09d80390de2501403e942300e24a9409c81b107d243c41268441262601840b18199033e0214213862b0e1a1f3c413877f010623f42c388e90bf1020e027845b255e41dc0dd908e80730fb4957802d000203cc3619377242649fc0af8039285201c66fc81cf1a9635bc23b842d0169014e00a8045805a211200ac00b002a01140368ea8808b00040798157002a02bc005800100da070c7528507008a007c3748eaf014a3ac2022c3f90386141c2c7800100fa392c09d80451d5e10b4113404583865094051809d1cc10056002801f00160054000807d0dd201b47288ecd01863b3a00ac005003e4abc00580010d8601c46568045159a1214a7c8053002a394c8d780ad1cd1005663a80150179014e242931324f64784a934045a55e001400f800b00e20004361807d0dd205d40298083008a16f425b8c75094e235472c40459daa394c0228eb681073aec7698e5708524edc66e407180da002a029c5a703ed002e005802d07da00e424093a7027206c456c907f21e248fc126907b1f023c9480781b7088209ec985806111060524485403980fa0002005c0af001600e483d8ea7255e07f483e850700a6007c038908080a7000403e8f250d8641fc12f808b00a500e6000800b015e0fdc00292af003e00e475f8ec11d8a141c066403980fa1f44957801f02ea03cc0ab86c30b7a46ac25b8095197a00e487182370c562f0465c82ab0fa6300433d8cba8073245c1288039214a13eca908f3a80fb00bc06e9422807300e4854901f00af1ecc0e0403984a2164428380ab00fa3cfa005c0af000203cc005908320f63a9c37486e520fe420412f92af02ae41f448b85070c8a0464792400b815e00040798005255e055c37485bd216246ac84f90ab1d8e1314333842b004a129c25f81490312034409181ac800300e400092af00150116214934e807f1d4411c8174807711d434c403980762d9c01c8481000200ec01c921515b244b401f86d10d023ff409c81b1049a190c3358927221e56dc13d923e8077000401f803b0072485456c90870b4e37f46db86d70d021f440d283ed255e141c7c385bd153604e48788b4d0882042c0668f2b02ee4aa41f08082807700fc0008039009e2b6436b92150fa24abc8d585bd027206c48788441262601849718cd5007633c43c19071098a421201dc7d125da0dfc9aa80d4807301145b38045030600fc00087d10da200e456c8dc7255e495c11c815700e6024482181752072131420d4039807e0004368845d008a060c56c8ffd255e01cc0ab903902c2154c47188e911c221fc48688cd11ba4a6401c803b00ae1904040c0c9014e487202bcdc71b8a37040c190432556))) (q (ReplayFast.packedGroup 6 0x4a02dc0690145009e02780df004e02c2027c04f01ba040c059404f804e041404e400b8912144c063932f0b1216d4359800b0f91011610b84c5018500ae03683c501b5008e012802b00e5006e207840d08ca10ac047400f8002077c2518887048a003c021806d0192008c12a801b110220bc446884101aa11941d0840f015a173c48881d9012e170a00dc00f00da09540db86470086077c25182450a32039c124807106b24b34aab80ad1aee0354087825501960fdc232826703260e842ea85dd084e20e442193e9011a033405381b704aa4b0c12481e7015209fc0aa4019803e000a005c51b0ee6031a002c46d028607443d68b028007001c00080031b22011402f40038002000c00280d50002000c002800b0172169400d804f025a24442df84b7003202dc0888b3e809f000400180050053003405c401b8006001400580b90b4a02f400c80b70142119c03b957b246e23dc05d90df0912494c0a480608017002c0018005017a02ac233864104a609f400d80a1281603d405d81b508fe141c91a806907f200dc027805a803702ac05a802f00d200dc09f8ff3296648fc042844106463834030931311060524148885b28020c5403a80ce801b01a401b400b81de000e0058003015a335c036802108d2029406981110952034406a80f70132003448880a68007002c06880a5024201b4089846901aa0fdc253802f00060264a0580a708fe0252001c4a702261694112842b00060232005c0870036002c00c8cd701ca335c059803701ee03740888911016602bc01b80c501a600a400640f78222026c428949c810f01a400dc01b19ae037a00dc00b016209448e886451072030c86f80872559002e00d8121015e01a407280370016030617f89288083052495680c48017129c2d280731c1a00ac4408883111a442400584092af6023c21380dd022e10ca00dc0e30242037c2348d9301b2094405c83f7004a129c060804102d6502c061847f0a0e006c648807c8183129c0178d930242037c128858d01861224a05816b021a064c21380c081df001405c4019803203ba001c9652176052406a842700060094253809925fe337c053403d807a21044178e0c802b17bc00a40f3803e02f200bc6c30da6005a02ac519018e076402a40f19ac2076435840ef895202da04ac6472675004600f801080171184005401d85260072049d1530f8e1dd42a7400da74a23dc47d92dd23ba0034049401980320252076c01909bd03ae00c8d2681cb006476240e380323f9206fc0191cf1037600c8e6481b7006476340d98032365206ac0192075034600c9058819b00646e840cb80323732064c0191ba5031600c8ec0818700647f040bd803241fa05dc01920f902e600c8fc6816f006479240b5803237c2059c0191c9d02c600c8ef8815b006478b40ab80324202053c01920a9029600c8fb8814700647f340a180323e0204ec0191dcd026600c8f72811f0064759408d8032411a045c0191c0d021600c900e81030064800407d80323ea2039c0191d1501be00c8db480db006474c406b803234a202fc01920f5017600c908280b700648374043803200047dc40379d4e0066021805b00de001c01b801880b700dc03940598bde05e201bc037008701ac03e403780da01f40378043000e000402f807d00b200dc32a81d31d363a7421793011c9200bc02d843100b9016e00380431d36017c74e847900b63a5a02fc07d0086016403780071d3610bc00392ad122205240974059806e335c0404043806e016403e806f000e000403e85af00be116401b865503a610bc0218431090a46e426087431c9200bc060404380be001c21780851d3a346403e85af08b20fdc23c80370caa074c74b93c3086e08cc4768e491cbe05cc0178519025607d4701816525c203b402181b901a2015474284a31fb1021602f807d00de00dc244846d0a26031c3278459000e19540e98d19085e16bc04291b9098213243a180db1c92050c9474085800e346401b848908da144c063864f0caa074c00f891115e6018c9898e5f25c20a4446c83150416392401791ed03b2020e06780a10196180a02fc05f010303bc03ec007000203dc2188037003e5592039c007000200dc00f8cd71d01006601b801f003101b666b803680bf016401bcad9006e017c14980010ab1017e01b810880bb12140604037806e00fe0038001008d00de01f958300da00fcac1805d000e01cc040803f046e00dc02f800523aa40e403e842707f205ba01fc0070002017c0eb808100ba001c000805f007e072c039808315b2117481e804f0a0e40e41fc808520864e145d280b6810b013c81c83f90a0e089c027816081072b640a24081abaa017e56c807f1cea001c02f407f800e0002036c2930002026202ec00700da001402e407d800201f407b405d8002017403781bd1ce9017603f84890002168442f855b08ba3ed474a8dc70296013c989806100c63dbc81c816115e6052413d81070a120fe423a92e1044e410c9098b310c864c1c02e94130cba10fa03fc0011f9201f6037903c80e3060409881691e3a55a2036d5d5255e001c0028e7500bf01bc0f44053a55a12240b6806323c20fc4148403f88ee01ca01dc327042100e63d3854e806f1b0c3688016806b1de43bd80c680370bfc13994f50252006c06c86ff29e60d743d483928067) (q (ReplayFast.packedGroup 6 0x46a008cad90021007618a831300390036244800c802f0004013401180fe0012003c0010161000e004802e80030004003807f0005001e462807f12ca001456c801908da007c24280010022005c01480070076054c0a785750992076401c929e803301fc002801915b1002e00480de8007002410b400180fe0024002842b0002128c56c801f01c611f401180d91b26000c236814103b2037c0a7825108ca00949ff80c311921314417852d24b9001e003800a805f001c021402d800e4782015c0072ac900a600394a88047001c052401d800e0a4200dc007062a0c841f9401788da015200ac03506c1004e004807f014500363e4816d0019003e2448186801b0ef4032400baac61092004c00d0016001c0b88003002e00240028ad9048a01a4068800f010209cc02c801503ba170a004c00b00d2002c0b8800508ca00240038099015a06142138012802f05c40028017084e000c00085430a8e152c2a68131000e002c00484a327fe147c46380ed00d2213404d8098802f000c098800b001205c40028069002711940038099015a005c0c2400b801a000caea800d000600240b880b301ca001456c80130036023c215800b1102241c00e80dd03460104424401d81d6001c036806b0a3204c47068073046e17bc0188273009201e4a6c80328037004c0b8800515b2001c006800300120004242842127d2446c24c87410036146412281ef00ce0684aab401b95b20394003806d0166037404d884f105e38344948072802710c40b8800515b2004c0398031084e003400187ad01ca001c03680090166023c0058059017e24d406d86c30c8e09f490e802b0189004e2138171000a0034072800700da002405980030862023c00588811c19002e56c846d01a6000425191dd11e2026c06e8519048a162c27e84c1098a03140b481812aae0ed4005400d82e20032004c1710012003401780d70002128c0038003028212cc258800500d601b40728ad908da4a7c0a780c50026008c0398e0d005a220406d888d012e173c07484850035004e3d684b10966050c06b827305fe059c0ea8013072a2084104400d803e0032004c171001200bc0038001000a2b64060824d003a032412d806e803b007c001846d096212cc06b929f029e004c6f385c2802711b425980d701e21eb40a182450aaa145c90683d7013e0732004c00702e20024003806902e201341e9802f0002128c00180d1000a011c0098193020a026403d800f0101004e0038427085642ec04640118846022a006cad9000b00340018005010a004484a8036802302e4003806901a9003600280850002007c003800d0022011c01b4011a12a12da006c005010a00347f98036801b001c004c01f008d001605c800701aa003400280b7000e035400480f3049e4e1413d95b71106443c42d892700210026aea8002800b001c00084a3017200140a08121017a035402f800911fe004c05d820300ba00743728002802702f423391c301421694abd4009824202f406a81b7105e3834986817b0155001600380b9001a0352000c007000a007c56c80d50012000401440058012001c00180130086035403680d107ee2b6423280250c8e00fc053847f03be026408292df24ca20e40568051000a0954040403f8006144c003801301aa2b64236800900da119402181df0f5a02642ab8143015a06142138017885655940464013800e000400b8013007e005c003800100b6005c0348003000e000405c8ad908da013c01f80530186495cac185c30122011404992ba80a7000c003800101722b64236804f006212240c3891103a2014a027c03f002e000c0038001009e02e4071807d00ae028c56c8101005a11b406185130f5a155a01fc017000e0004023800303be005c0018007000200fc668807100d202e4071807d02d6030c1fb846508fe0f0a038c017000e00fc12880030002013c05c80e302d6030c1fb84650c8e047400280b080af02e4071807d08ca00f2027c069002d00ae003800100a5005e004801700e600dc56c800300561e8437480be8057002400b807301ca00dc56c800303be002406e80070002037c06d85b10d9a00ac13e8647006e015c059804f0136034c42791dd121a21a490e80410329015e0048037000a2b6200bc003001200dc56c846d01ca09f403580070002037c075824f1c1a220488791dd111e005c06284890a263344063802b01b6193c36682bd04262444579806326260374148809b062a082c059802f12ae020c8f64017801200dc706888310b62b64236806b000e000406f80eb08fe005c06d87a10dd2111c02b80dd258a050c0594057801200dc0ef8ad8805b11fc00bc6cd00ad004e03480e2801357540018009003e2b6404280bd270a09ecadb910f124e220c42d800701aa093c05a848b2626484c01680d7002602dc008c0112baa017a008c01f15b202f4321800701aa49fc0a4924300ba494c05089110021004e09f80e0801300b406b80071b0623bc05a80bd01aa005c038848b24fe4e14989814904f642541388ff304a6017c5fc8013016e04b400480a1036a494c904930a802f173c00b8071a12a000a00bc0071b06035447780bd016a00b406b927f270a484c0a4827b04a642549f282711fe6017c22b8bf9016e04b4050925310ba161c41790eb2616005c0da941525a5004e0f982292396) (ReplayFast.packedGroup 3 0xc801100fe007c00380010dd20024000801f01c6191c001827d042e335c00282510f5a11b4009800b0912053c0078911001a4c4c0b180150ce6006c1c6929115c9002e000801f01c611f436180c30b86131490e87b30b2e091449b816b12120542003c4310055001603f800a800301fc3d6801f19ae00042e7800901be001c0718021000a005c05f807c802f11940018cd71c1a00f44408017111a510c0ef400180121eb4342824d08da1a0c229863f0112078400f80030002335c06f80e300fa09f4923910f2626018c030801d005a53640258005084e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44065 : (runProg 6 (evenMask 217) (s44065,get4 s44065 0) p44065).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4279 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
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
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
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
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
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
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [24, 58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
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
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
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
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h8 h21 h30 h44 h68 h71 h85 h94 h98 h104 h108 h116
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u4 := (R u68 Z141 68)
  have u7 := (R u71 Z300 71)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s44065 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3294,(R Z7504 u104 104),(R u1 Z3 1)⟩,⟨(R u27 Z945 27),Z4348,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5474,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2624 116),(R Z6564 u98 98),(R u116 Z2624 116),(R u116 Z2624 116)⟩⟩,⟨⟨(R u65 Z447 65),Z3521,(R (R Z7746 u98 98) u104 104),(R u65 Z447 65)⟩,⟨(R Z1173 u7 7),Z4608,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u101 Z1995 101),Z5736,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2798,Z6944,Z2798,Z2798⟩⟩,⟨⟨Z671,Z3749,Z671,Z671⟩,⟨(R u94 Z1351 94),Z5087,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u44 Z2248 44),Z5872,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u121 Z2933 121),Z7200,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u8 Z786 8),Z4072,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u94 Z1542 94),Z5315,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2430,Z6296,Z2430,Z2430⟩,⟨Z3160,(R (R Z7354 u98 98) u104 104),Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3310,(R Z7541 u104 104),(R u1 Z40 1)⟩,⟨Z1016,Z4416,Z1016,Z1016⟩,⟨(R Z1814 u67 67),Z5496,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u116 Z2685 116),(R Z6622 u104 104),(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨Z496,Z3575,Z7789,Z496⟩,⟨Z1208,Z4668,Z1208,Z1208⟩,⟨Z2112,Z5782,Z2112,Z2112⟩,⟨Z2827,Z6980,Z2827,Z2827⟩⟩,⟨⟨Z699,Z3787,Z699,Z699⟩,⟨(R u91 Z1387 91),Z5113,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2322 101),(R Z6064 u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2950 57),Z7237,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z813,Z4152,Z813,Z813⟩,⟨(R u27 Z1564 27),Z5351,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u44 Z2446 44),Z6344,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3198,Z7396,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3378,(R Z7649 u98 98),(R u68 Z187 68)⟩,⟨(R u21 Z1044 21),Z4480,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1889 101),Z5557,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u37 Z2703 37),Z6708,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u27 Z531 27),Z3632,Z7846,(R u27 Z531 27)⟩,⟨Z1229,Z4728,Z1229,Z1229⟩,⟨Z2170,Z5808,Z2170,Z2170⟩,⟨Z2858,(R Z7011 u104 104),Z2858,Z2858⟩⟩,⟨⟨Z715,Z3829,Z715,Z715⟩,⟨(R u27 Z1403 27),Z5159,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2356,Z6178,Z2356,Z2356⟩,⟨(R u121 Z2982 121),(R Z7271 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z883,Z4240,Z883,Z883⟩,⟨Z1606,Z5383,Z1606,Z1606⟩,⟨(R Z2485 u104 104),(R Z6453 u98 98),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3245,Z7432,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R (R u71 (R (R Z348 u67 67) u69 69) 71) u72 72),Z3452,Z7676,(R (R u71 (R (R Z348 u67 67) u69 69) 71) u72 72)⟩,⟨Z1114,Z4548,Z1114,Z1114⟩,⟨(R u37 Z1910 37),Z5677,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2771,(R Z6922 u98 98),Z2771,Z2771⟩⟩,⟨⟨(R u68 Z605 68),Z3689,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5039,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2231 44),Z5831,(R u44 Z2231 44),(R u44 Z2231 44)⟩,⟨Z2887,Z7176,Z2887,Z2887⟩⟩,⟨⟨(R u71 Z758 71),Z3873,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨(R Z1499 u85 85),Z5190,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2389,Z6232,Z2389,Z2389⟩,⟨Z3105,Z7308,Z3105,Z3105⟩⟩,⟨⟨Z920,Z4292,Z920,Z920⟩,⟨(R u94 Z1644 94),Z5416,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R Z2563 u52 52),Z6486,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3272,(R Z7463 u104 104),Z3272,Z3272⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3298,Z7510,(R u1 Z10 1)⟩,⟨(R u91 Z971 91),Z4360,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1734,Z5478,Z1734,Z1734⟩,⟨Z2646,Z6582,Z2646,Z2646⟩⟩,⟨⟨Z471,Z3531,(R Z7757 u98 98),Z471⟩,⟨Z1183,Z4624,Z1183,Z1183⟩,⟨(R u101 (R u71 Z1999 71) 101),Z5749,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨Z2803,Z6950,Z2803,Z2803⟩⟩,⟨⟨Z676,Z3754,Z676,Z676⟩,⟨(R u27 Z1364 27),Z5092,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u37 Z2285 37),Z6036,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2937 121),Z7209,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u8 Z791 8),Z4096,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u94 Z1546 94),Z5324,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2434,(R Z6310 u98 98),Z2434,Z2434⟩,⟨(R Z3182 u30 30),(R Z7360 u98 98),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3314,Z7552,(R u1 Z44 1)⟩,⟨(R u116 Z1022 116),Z4432,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1819,Z5506,Z1819,Z1819⟩,⟨(R u116 Z2689 116),Z6654,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z500,Z3589,(R Z7806 u104 104),Z500⟩,⟨Z1212,Z4684,Z1212,Z1212⟩,⟨(R u44 Z2130 44),Z5788,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨Z2837,(R Z6995 u98 98),Z2837,Z2837⟩⟩,⟨⟨(R u94 Z703 94),Z3811,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u91 Z1391 91),Z5135,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2332,(R Z6072 u104 104),Z2332,Z2332⟩,⟨(R u57 Z2954 57),(R Z7252 u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z822,Z4168,Z822,Z822⟩,⟨(R u27 Z1571 27),Z5360,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2450,(R Z6362 u98 98),Z2450,Z2450⟩,⟨(R u94 Z3202 94),(R Z7403 u104 104),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u67 67) 68),Z3412,Z7654,(R u68 (R Z191 u67 67) 68)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4500,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1894 101),Z5583,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6905,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R u91 Z550 91),Z3639,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1236,Z4942,Z1236,Z1236⟩,⟨Z2207,Z5813,Z2207,Z2207⟩,⟨Z2863,Z7022,Z2863,Z2863⟩⟩,⟨⟨Z724,Z3839,Z724,Z724⟩,⟨(R u91 Z1423 91),Z5165,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2371,(R Z6194 u98 98),Z2371,Z2371⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7284,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z898,Z4256,Z898,Z898⟩,⟨(R Z1628 u30 30),Z5388,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u121 Z2516 121),Z6458,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3259,(R Z7447 u98 98),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u8 Z367 8),Z3471,Z7681,(R u8 Z367 8)⟩,⟨Z1134,Z4564,Z1134,Z1134⟩,⟨(R u37 Z1914 37),Z5705,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2776,Z6927,Z2776,Z2776⟩⟩,⟨⟨Z621,Z3694,Z621,Z621⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5073,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2235 44),Z5837,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u116 Z2896 116),Z7182,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u71 Z765 71),Z3877,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u94 Z1530 94),Z5215,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2401,Z6246,Z2401,Z2401⟩,⟨(R u57 Z3117 57),Z7315,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z924,Z4304,Z924,Z924⟩,⟨(R u94 Z1648 94),Z5436,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R u116 Z2568 116),(R Z6534 u98 98),(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3276,Z7474,Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3302,(R Z7525 u98 98),(R u65 Z21 65)⟩,⟨(R Z985 u67 67),Z4376,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨Z1765,Z5482,Z1765,Z1765⟩,⟨(R u116 Z2677 116),Z6596,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z480,Z3563,(R Z7762 u98 98),Z480⟩,⟨(R Z1196 u85 85),Z4640,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u8 Z2031 8),Z5753,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2807,Z6956,Z2807,Z2807⟩⟩,⟨⟨Z684,Z3763,Z684,Z684⟩,⟨(R u91 Z1378 91),Z5098,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2299,Z6044,Z2299,Z2299⟩,⟨(R u121 Z2942 121),Z7214,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z796,Z4116,Z796,Z796⟩,⟨(R u94 Z1550 94),Z5333,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2438,Z6316,Z2438,Z2438⟩,⟨Z3187,(R Z7372 u104 104),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3327,Z7559,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u116 Z1028 116),Z4448,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u116 (R u68 Z1854 68) 116),Z5529,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u116 Z2693 116),Z6668,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z507,Z3596,(R Z7811 u104 104),Z507⟩,⟨Z1216,Z4700,Z1216,Z1216⟩,⟨Z2150,Z5793,Z2150,Z2150⟩,⟨Z2845,(R Z7000 u98 98),Z2845,Z2845⟩⟩,⟨⟨(R u94 Z707 94),Z3818,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u27 Z1395 27),Z5141,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2342,Z6084,Z2342,Z2342⟩,⟨(R u121 Z2974 121),(R Z7257 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z828 u72 72),Z4184,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1585 91),Z5364,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u44 Z2454 44),(R Z6370 u104 104),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3211,Z7409,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3420,Z7659,(R Z272 u5 5)⟩,⟨(R u21 Z1098 21),Z4516,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z1899 101),Z5618,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2734 101),Z6911,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z565,Z3645,Z565,Z565⟩,⟨Z1245,Z5021,Z1245,Z1245⟩,⟨(R Z2221 u108 108),Z5817,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2873,Z7028,Z2873,Z2873⟩⟩,⟨⟨(R Z745 u7 7),Z3858,(R Z745 u7 7),(R Z745 u7 7)⟩,⟨(R u91 Z1427 91),Z5176,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2377,(R Z6203 u104 104),Z2377,Z2377⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7293,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z904,Z4268,Z904,Z904⟩,⟨(R Z1632 u30 30),Z5393,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨Z2547,(R Z6463 u104 104),Z2547,Z2547⟩,⟨Z3264,(R Z7452 u98 98),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u8 (R (R Z374 u4 4) u7 7) 8),Z3495,(R Z7735 u98 98),(R u8 (R (R Z374 u4 4) u7 7) 8)⟩,⟨(R u94 Z1138 94),Z4580,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u101 Z1941 101),Z5717,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2781,Z6932,Z2781,Z2781⟩⟩,⟨⟨(R Z640 u5 5),Z3727,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1329 u30 30),Z5077,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u44 Z2239 44),Z5848,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R Z2909 u104 104),Z7188,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z777,Z3882,Z777,Z777⟩,⟨(R u94 Z1534 94),Z5281,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2407,(R Z6262 u104 104),Z2407,Z2407⟩,⟨(R u121 Z3138 121),Z7334,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z930,Z4320,Z930,Z930⟩,⟨Z1652,Z5461,Z1652,Z1652⟩,⟨Z2585,(R (R Z6540 u98 98) u104 104),Z2585,Z2585⟩,⟨Z3280,Z7480,Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3306,(R Z7531 u104 104),(R u65 Z32 65)⟩,⟨(R (R Z1012 u4 4) u52 52),Z4400,(R (R Z1012 u4 4) u52 52),(R (R Z1012 u4 4) u52 52)⟩,⟨Z1786,Z5489,Z1786,Z1786⟩,⟨(R u116 Z2681 116),(R Z6610 u104 104),(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨Z486,Z3569,(R Z7771 u104 104),Z486⟩,⟨(R u8 Z1204 8),Z4656,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u121 Z2093 121),Z5767,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2815,(R Z6974 u104 104),Z2815,Z2815⟩⟩,⟨⟨(R Z694 u30 30),Z3780,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u91 Z1382 91),Z5105,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2311 101),Z6056,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z2946,Z7232,Z2946,Z2946⟩⟩,⟨⟨Z806,Z4136,Z806,Z806⟩,⟨(R u27 Z1554 27),Z5341,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u44 Z2442 44),Z6328,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R u94 Z3194 94),Z7383,(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3372,(R Z7643 u98 98),(R u1 Z103 1)⟩,⟨(R u68 Z1032 68),Z4464,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u37 Z1879 37),Z5552,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u116 Z2697 116),Z6684,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z511,Z3616,Z7834,Z511⟩,⟨(R u8 Z1220 8),Z4716,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z2166 u108 108),Z5799,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2854,Z7006,Z2854,Z2854⟩⟩,⟨⟨(R u94 Z711 94),Z3823,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u27 Z1399 27),Z5153,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2351,Z6096,Z2351,Z2351⟩,⟨(R u121 Z2978 121),(R Z7266 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4212,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1592 91),Z5371,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2471,Z6384,Z2471,Z2471⟩,⟨Z3234,(R Z7426 u104 104),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z3445,(R Z7665 u104 104),(R (R Z297 u69 69) u72 72)⟩,⟨(R u21 Z1105 21),Z4532,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1906 37),Z5670,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2764,Z6916,Z2764,Z2764⟩⟩,⟨⟨(R u68 Z593 68),Z3665,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R Z1251 u72 72),Z5030,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u44 Z2226 44),Z5821,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R Z2881 u52 52),Z7035,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R u71 Z752 71),Z3862,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1447,Z5185,Z1447,Z1447⟩,⟨Z2381,Z6222,Z2381,Z2381⟩,⟨(R Z3074 u52 52),(R Z7299 u104 104),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z911,Z4279,Z911,Z911⟩,⟨Z1640,Z5401,Z1640,Z1640⟩,⟨Z2559,Z6474,Z2559,Z2559⟩,⟨Z3268,Z7458,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z434 65),Z3512,(R Z7740 u98 98),(R u65 Z434 65)⟩,⟨(R Z1144 u85 85),Z4592,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1961 37),Z5728,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2792,(R Z6938 u104 104),Z2792,Z2792⟩⟩,⟨⟨(R Z666 u69 69),Z3743,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u94 Z1344 94),Z5083,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u44 Z2243 44),Z5866,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u57 Z2929 57),(R Z7194 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z781,Z3888,Z781,Z781⟩,⟨(R u94 Z1538 94),Z5308,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2420,Z6274,Z2420,Z2420⟩,⟨(R u121 Z3149 121),Z7340,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z934,Z4336,Z934,Z934⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5466,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2613,(R Z6552 u98 98),Z2613,Z2613⟩,⟨Z3284,Z7487,Z3284,Z3284⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3295,Z7506,(R u1 Z5 1)⟩,⟨(R u27 Z954 27),Z4352,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5475,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2626 116),(R Z6568 u98 98),(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3522,(R (R Z7747 u98 98) u104 104),(R u65 Z450 65)⟩,⟨(R u71 Z1180 71),Z4612,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u101 Z1996 101),Z5737,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2800,Z6945,Z2800,Z2800⟩⟩,⟨⟨Z672,Z3750,Z672,Z672⟩,⟨(R u94 Z1352 94),Z5088,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u44 Z2249 44),Z5907,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u121 Z2934 121),Z7203,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z787,Z4080,Z787,Z787⟩,⟨(R u94 Z1543 94),Z5316,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2431,Z6302,Z2431,Z2431⟩,⟨Z3172,(R Z7356 u98 98),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3311,(R Z7543 u104 104),(R u1 Z41 1)⟩,⟨(R u68 Z1018 68),Z4420,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R Z1815 u67 67),Z5501,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u116 Z2686 116),(R Z6624 u104 104),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z497,Z3577,Z7794,Z497⟩,⟨(R u8 Z1209 8),Z4672,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2117,Z5784,Z2117,Z2117⟩,⟨Z2829,Z6981,Z2829,Z2829⟩⟩,⟨⟨(R u94 Z700 94),Z3789,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u91 Z1388 91),Z5128,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2325,Z6066,Z2325,Z2325⟩,⟨(R u57 Z2951 57),(R Z7248 u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z815,Z4156,Z815,Z815⟩,⟨(R u27 Z1565 27),Z5352,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u44 Z2447 44),Z6348,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨(R u94 Z3199 94),Z7399,(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u67 67) 68) u72 72),Z3380,(R Z7650 u98 98),(R (R u68 (R Z188 u67 67) 68) u72 72)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4488,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1890 101),Z5570,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6901,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u91 Z541 91),Z3633,Z7847,(R u91 Z541 91)⟩,⟨Z1231,Z4732,Z1231,Z1231⟩,⟨(R u44 Z2172 44),Z5809,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2859,(R Z7013 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u94 Z716 94),Z3830,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u27 Z1404 27),Z5161,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2362,Z6180,Z2362,Z2362⟩,⟨Z2998,Z7278,Z2998,Z2998⟩⟩,⟨⟨Z892,Z4244,Z892,Z892⟩,⟨Z1623,Z5385,Z1623,Z1623⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z6454 u98 98),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3246,Z7433,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R (R u71 (R (R Z349 u67 67) u69 69) 71) u72 72),Z3456,Z7677,(R (R u71 (R (R Z349 u67 67) u69 69) 71) u72 72)⟩,⟨(R Z1121 u30 30),Z4552,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R u37 Z1911 37),Z5678,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2772,Z6923,Z2772,Z2772⟩⟩,⟨⟨(R u68 Z608 68),Z3690,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5043,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2232 44),Z5832,(R u44 Z2232 44),(R u44 Z2232 44)⟩,⟨Z2889,(R Z7178 u98 98),Z2889,Z2889⟩⟩,⟨⟨(R u71 Z759 71),Z3874,(R u71 Z759 71),(R u71 Z759 71)⟩,⟨(R u94 Z1527 94),Z5191,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2392,Z6234,Z2392,Z2392⟩,⟨(R u57 Z3106 57),(R Z7310 u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z921,Z4296,Z921,Z921⟩,⟨(R u94 Z1645 94),Z5417,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R Z2564 u52 52),Z6488,(R Z2564 u52 52),(R Z2564 u52 52)⟩,⟨Z3273,(R Z7465 u104 104),Z3273,Z3273⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3299,Z7511,(R u1 Z15 1)⟩,⟨(R u91 Z973 91),Z4364,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1735,Z5479,Z1735,Z1735⟩,⟨(R u116 Z2674 116),Z6584,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z472,Z3533,(R Z7758 u98 98),Z472⟩,⟨(R u71 Z1184 71),Z4628,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u101 (R u71 Z2000 71) 101),Z5750,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨Z2804,(R Z6951 u104 104),Z2804,Z2804⟩⟩,⟨⟨Z678,Z3755,Z678,Z678⟩,⟨(R u27 Z1371 27),Z5093,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u37 Z2287 37),Z6038,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2939 121),Z7210,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u8 Z792 8),Z4100,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u94 Z1547 94),Z5325,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2435,(R Z6311 u98 98),Z2435,Z2435⟩,⟨(R Z3183 u30 30),(R Z7361 u98 98),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3315,Z7554,(R u1 Z45 1)⟩,⟨(R u116 (R u68 Z1025 68) 116),Z4436,(R u116 (R u68 Z1025 68) 116),(R u116 (R u68 Z1025 68) 116)⟩,⟨(R u44 Z1820 44),Z5507,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u116 Z2690 116),Z6656,(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨Z501,Z3591,(R Z7807 u104 104),Z501⟩,⟨(R u8 Z1213 8),Z4688,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u44 Z2132 44),Z5789,(R u44 Z2132 44),(R u44 Z2132 44)⟩,⟨Z2839,(R Z6996 u98 98),Z2839,Z2839⟩⟩,⟨⟨Z704,Z3813,Z704,Z704⟩,⟨(R u91 Z1392 91),Z5136,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2336,Z6078,Z2336,Z2336⟩,⟨(R u57 Z2955 57),(R Z7254 u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z824 u72 72),Z4172,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u27 Z1572 27),Z5361,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2451,(R Z6364 u98 98),Z2451,Z2451⟩,⟨(R u94 Z3203 94),Z7405,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z192 u67 67) 68) u72 72),Z3415,Z7655,(R (R u68 (R Z192 u67 67) 68) u72 72)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4504,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1895 101),Z5584,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z6907 u98 98),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u91 Z554 91),Z3641,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1238,Z4943,Z1238,Z1238⟩,⟨(R Z2217 u108 108),Z5814,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2867,Z7024,Z2867,Z2867⟩⟩,⟨⟨Z725,Z3840,Z725,Z725⟩,⟨(R u91 Z1424 91),Z5172,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2373,(R Z6196 u98 98),Z2373,Z2373⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7286,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z901,Z4260,Z901,Z901⟩,⟨(R Z1629 u30 30),Z5389,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u121 Z2523 121),Z6460,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3260,(R Z7448 u98 98),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u8 Z368 8),Z3472,Z7685,(R u8 Z368 8)⟩,⟨(R u94 Z1135 94),Z4568,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u37 Z1915 37),Z5707,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2777,Z6929,Z2777,Z2777⟩⟩,⟨⟨Z628,Z3696,Z628,Z628⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5074,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2236 44),Z5841,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u116 Z2898 116),Z7183,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u71 Z768 71),Z3879,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u94 Z1531 94),Z5221,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2403,Z6248,Z2403,Z2403⟩,⟨(R u57 Z3118 57),Z7317,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z925,Z4308,Z925,Z925⟩,⟨Z1649,Z5445,Z1649,Z1649⟩,⟨Z2574,(R Z6536 u98 98),Z2574,Z2574⟩,⟨Z3277,Z7476,Z3277,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3303,(R Z7526 u98 98),(R u65 Z22 65)⟩,⟨Z989,Z4380,Z989,Z989⟩,⟨Z1771,Z5484,Z1771,Z1771⟩,⟨(R u116 Z2678 116),Z6600,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨Z481,Z3564,(R Z7766 u98 98),Z481⟩,⟨Z1201,Z4644,Z1201,Z1201⟩,⟨Z2032,Z5757,Z2032,Z2032⟩,⟨Z2808,Z6957,Z2808,Z2808⟩⟩,⟨⟨Z686,Z3775,Z686,Z686⟩,⟨(R u91 Z1379 91),Z5099,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2304 101),Z6046,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2943 121),(R Z7228 u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u8 Z797 8),Z4120,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u94 Z1551 94),Z5338,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2439,(R Z6318 u104 104),Z2439,Z2439⟩,⟨(R u94 Z3188 94),(R Z7374 u104 104),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3337,Z7560,(R u65 Z66 65)⟩,⟨(R u68 Z1029 68),Z4452,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u37 Z1873 37),Z5530,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u116 Z2694 116),Z6678,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z508,Z3613,(R Z7815 u104 104),Z508⟩,⟨(R u8 Z1217 8),Z4704,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2162,Z5795,Z2162,Z2162⟩,⟨Z2847,(R Z7001 u104 104),Z2847,Z2847⟩⟩,⟨⟨Z708,Z3820,Z708,Z708⟩,⟨(R u27 Z1396 27),Z5144,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2345,Z6090,Z2345,Z2345⟩,⟨(R u121 Z2975 121),Z7259,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z829 u72 72),Z4188,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1586 91),Z5366,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2455,(R Z6371 u104 104),Z2455,Z2455⟩,⟨Z3219,Z7410,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3437,(R Z7661 u104 104),(R (R Z294 u69 69) u72 72)⟩,⟨(R u21 Z1099 21),Z4520,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1901 101),Z5625,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2740 101),Z6912,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u44 Z578 44),Z3647,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R Z1248 u72 72),Z5022,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2222,Z5818,Z2222,Z2222⟩,⟨Z2874,Z7029,Z2874,Z2874⟩⟩,⟨⟨Z747,Z3859,Z747,Z747⟩,⟨(R u91 Z1428 91),Z5177,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2378,(R Z6204 u104 104),Z2378,Z2378⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7295,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z906,Z4271,Z906,Z906⟩,⟨(R u94 Z1634 94),Z5394,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2548,(R Z6464 u104 104),Z2548,Z2548⟩,⟨Z3265,(R Z7453 u104 104),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u8 (R (R Z378 u4 4) u7 7) 8),Z3508,(R Z7736 u98 98),(R u8 (R (R Z378 u4 4) u7 7) 8)⟩,⟨(R u94 Z1139 94),Z4584,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z1958,Z5721,Z1958,Z1958⟩,⟨Z2783,Z6934,Z2783,Z2783⟩⟩,⟨⟨(R Z643 u5 5),Z3729,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1330 u30 30),Z5078,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u44 Z2240 44),Z5849,(R u44 Z2240 44),(R u44 Z2240 44)⟩,⟨(R u57 Z2915 57),Z7190,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z778,Z3883,Z778,Z778⟩,⟨(R u94 Z1535 94),Z5283,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2414,(R Z6264 u104 104),Z2414,Z2414⟩,⟨(R u121 Z3142 121),(R Z7335 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z931,Z4324,Z931,Z931⟩,⟨Z1657,Z5462,Z1657,Z1657⟩,⟨(R Z2592 u98 98),(R Z6546 u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3281,Z7481,Z3281,Z3281⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3307,Z7536,(R u65 Z33 65)⟩,⟨(R (R Z1013 u4 4) u52 52),Z4404,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨Z1787,Z5490,Z1787,Z1787⟩,⟨(R u116 Z2682 116),(R Z6612 u104 104),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z488,Z3570,(R Z7773 u104 104),Z488⟩,⟨Z1205,Z4659,Z1205,Z1205⟩,⟨(R u121 Z2100 121),Z5770,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2817,Z6976,Z2817,Z2817⟩⟩,⟨⟨(R Z695 u30 30),Z3783,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u91 Z1383 91),Z5106,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2316 101),(R Z6061 u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2947 57),Z7233,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z807,Z4140,Z807,Z807⟩,⟨(R u27 Z1558 27),Z5345,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2443,Z6329,Z2443,Z2443⟩,⟨Z3195,Z7385,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3373,(R (R Z7644 u98 98) u104 104),(R u1 Z104 1)⟩,⟨(R u116 Z1033 116),Z4468,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u37 Z1880 37),Z5553,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u116 Z2698 116),Z6688,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z512,Z3617,Z7835,Z512⟩,⟨(R u8 Z1221 8),Z4719,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R (R Z2167 u98 98) u108 108),Z5800,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2855,Z7007,Z2855,Z2855⟩⟩,⟨⟨Z712,Z3824,Z712,Z712⟩,⟨(R u27 Z1400 27),Z5155,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2353,Z6098,Z2353,Z2353⟩,⟨(R u121 Z2979 121),(R Z7267 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4216,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1596 91),Z5372,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2477,Z6392,Z2477,Z2477⟩,⟨Z3237,Z7428,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3446,(R Z7666 u104 104),(R Z298 u69 69)⟩,⟨Z1107,Z4536,Z1107,Z1107⟩,⟨(R u37 Z1907 37),Z5671,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2766,Z6917,Z2766,Z2766⟩⟩,⟨⟨(R u68 Z596 68),Z3666,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R Z1252 u72 72),Z5032,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u44 Z2227 44),Z5822,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R Z2884 u52 52),Z7036,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨Z753,Z3864,Z753,Z753⟩,⟨(R Z1470 u30 30),Z5187,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2382,Z6224,Z2382,Z2382⟩,⟨(R u116 Z3089 116),Z7301,(R u116 Z3089 116),(R u116 Z3089 116)⟩⟩,⟨⟨Z913,Z4280,Z913,Z913⟩,⟨Z1641,Z5410,Z1641,Z1641⟩,⟨Z2560,Z6476,Z2560,Z2560⟩,⟨Z3269,Z7459,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z437 65),Z3515,(R (R Z7742 u98 98) u104 104),(R u65 Z437 65)⟩,⟨Z1148,Z4596,Z1148,Z1148⟩,⟨(R u37 Z1969 37),Z5731,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2794,Z6940,Z2794,Z2794⟩⟩,⟨⟨(R Z668 u69 69),Z3745,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u94 Z1345 94),Z5084,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u44 Z2244 44),Z5869,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u121 Z2930 121),Z7196,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u8 Z782 8),Z4052,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u94 Z1539 94),Z5312,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2421,Z6276,Z2421,Z2421⟩,⟨(R u121 Z3150 121),Z7341,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z935,Z4340,Z935,Z935⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5467,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2616 u52 52),(R Z6558 u98 98),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3285,Z7488,Z3285,Z3285⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3296,Z7507,(R u1 Z6 1)⟩,⟨(R u91 Z964 91),Z4355,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1726,Z5476,Z1726,Z1726⟩,⟨(R u116 Z2627 116),(R Z6570 u104 104),(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨Z455,Z3524,(R Z7754 u98 98),Z455⟩,⟨Z1181,Z4616,Z1181,Z1181⟩,⟨(R u101 (R u71 Z1997 71) 101),Z5747,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨Z2801,Z6947,Z2801,Z2801⟩⟩,⟨⟨Z673,Z3752,Z673,Z673⟩,⟨Z1357,Z5090,Z1357,Z1357⟩,⟨Z2276,(R Z5914 u98 98),Z2276,Z2276⟩,⟨(R u121 Z2935 121),(R Z7205 u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u8 Z788 8),Z4084,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u94 Z1544 94),Z5318,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2432,Z6304,Z2432,Z2432⟩,⟨(R Z3180 u30 30),(R Z7357 u98 98),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3312,(R Z7544 u104 104),(R u1 Z42 1)⟩,⟨(R u116 Z1019 116),Z4424,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1817 u67 67),Z5504,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u116 Z2687 116),(R Z6626 u104 104),(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨Z498,Z3578,(R Z7803 u104 104),Z498⟩,⟨Z1210,Z4676,Z1210,Z1210⟩,⟨(R u44 Z2121 44),Z5785,(R u44 Z2121 44),(R u44 Z2121 44)⟩,⟨Z2830,(R Z6992 u98 98),Z2830,Z2830⟩⟩,⟨⟨Z701,Z3792,Z701,Z701⟩,⟨(R u91 Z1389 91),Z5129,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2329,Z6068,Z2329,Z2329⟩,⟨(R u57 Z2952 57),(R (R Z7249 u98 98) u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z816,Z4160,Z816,Z816⟩,⟨(R u27 Z1566 27),Z5354,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u44 Z2448 44),Z6354,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨(R u94 Z3200 94),(R Z7401 u98 98),(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u72 72),Z3394,(R Z7651 u98 98),(R (R u68 (R Z189 u67 67) 68) u72 72)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4492,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1891 101),Z5579,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 Z2714 37),Z6902,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u91 Z544 91),Z3635,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1232,Z4921,Z1232,Z1232⟩,⟨(R u44 Z2175 44),Z5811,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2861,(R Z7014 u104 104),Z2861,Z2861⟩⟩,⟨⟨(R u94 Z717 94),Z3833,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u91 Z1421 91),Z5162,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2367,Z6186,Z2367,Z2367⟩,⟨Z2999,Z7280,Z2999,Z2999⟩⟩,⟨⟨Z894,Z4248,Z894,Z894⟩,⟨Z1626,Z5386,Z1626,Z1626⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z6455 u98 98),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3257,(R Z7444 u98 98),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R (R u71 (R Z350 u69 69) 71) u72 72),Z3460,Z7679,(R (R u71 (R Z350 u69 69) 71) u72 72)⟩,⟨(R u94 Z1132 94),Z4556,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u37 Z1912 37),Z5700,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2774,(R Z6924 u104 104),Z2774,Z2774⟩⟩,⟨⟨(R Z614 u108 108),Z3691,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5058,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2233 44),Z5834,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u116 Z2890 116),Z7179,(R u116 Z2890 116),(R u116 Z2890 116)⟩⟩,⟨⟨(R u71 Z761 71),Z3875,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u94 Z1528 94),Z5192,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2394,Z6236,Z2394,Z2394⟩,⟨(R u57 Z3111 57),(R Z7312 u104 104),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z922,Z4300,Z922,Z922⟩,⟨(R u94 Z1646 94),Z5422,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R Z2565 u52 52),Z6490,(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3274,(R Z7466 u104 104),Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3300,(R Z7522 u98 98),(R u1 Z16 1)⟩,⟨(R u91 Z977 91),Z4368,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1736,Z5480,Z1736,Z1736⟩,⟨(R u116 Z2675 116),Z6590,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨Z475,Z3539,(R Z7760 u98 98),Z475⟩,⟨(R u71 Z1193 71),Z4632,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u8 Z2029 8),Z5751,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2805,Z6953,Z2805,Z2805⟩⟩,⟨⟨Z680,Z3756,Z680,Z680⟩,⟨(R u27 Z1374 27),Z5095,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u37 Z2290 37),Z6040,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2940 121),Z7212,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u8 Z794 8),Z4108,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u94 Z1548 94),Z5326,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R u44 Z2436 44),(R Z6312 u98 98),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R Z3184 u30 30),(R Z7362 u104 104),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3316,Z7555,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1026,Z4440,Z1026,Z1026⟩,⟨(R u44 Z1823 44),Z5508,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u116 Z2691 116),Z6662,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨Z504,Z3593,(R Z7809 u104 104),Z504⟩,⟨Z1214,Z4692,Z1214,Z1214⟩,⟨(R u44 Z2133 44),Z5790,(R u44 Z2133 44),(R u44 Z2133 44)⟩,⟨Z2841,(R Z6998 u98 98),Z2841,Z2841⟩⟩,⟨⟨(R u94 Z705 94),Z3814,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u91 Z1393 91),Z5137,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2339,Z6080,Z2339,Z2339⟩,⟨(R u57 Z2956 57),(R Z7255 u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z825 u72 72),Z4176,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1580 91),Z5362,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u44 Z2452 44),Z6366,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨(R u94 Z3204 94),Z7406,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩⟩,⟨⟨⟨Z247,Z3417,Z7657,Z247⟩,⟨Z1095,Z4508,Z1095,Z1095⟩,⟨(R u101 Z1896 101),Z5586,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2729 101),Z6908,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z557 91),Z3642,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1240,Z4960,Z1240,Z1240⟩,⟨(R Z2219 u108 108),Z5815,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2868,Z7025,Z2868,Z2868⟩⟩,⟨⟨Z728,Z3841,Z728,Z728⟩,⟨(R u91 Z1425 91),Z5174,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2374,(R Z6201 u104 104),Z2374,Z2374⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7290,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z902,Z4263,Z902,Z902⟩,⟨(R Z1630 u30 30),Z5390,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u121 Z2529 121),(R Z6461 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3262,(R Z7450 u98 98),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u8 Z369 8),Z3475,Z7686,(R u8 Z369 8)⟩,⟨(R u94 Z1136 94),Z4572,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u101 Z1939 101),Z5710,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2778,Z6930,Z2778,Z2778⟩⟩,⟨⟨Z630,Z3725,Z630,Z630⟩,⟨Z1307,Z5075,Z1307,Z1307⟩,⟨(R u44 Z2237 44),Z5843,(R u44 Z2237 44),(R u44 Z2237 44)⟩,⟨Z2900,Z7185,Z2900,Z2900⟩⟩,⟨⟨(R u71 Z770 71),Z3880,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u94 Z1532 94),Z5233,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2404,(R Z6254 u98 98),Z2404,Z2404⟩,⟨(R u121 Z3132 121),Z7318,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z927,Z4312,Z927,Z927⟩,⟨Z1650,Z5452,Z1650,Z1650⟩,⟨(R u116 Z2578 116),(R (R Z6537 u98 98) u104 104),(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3278,Z7477,Z3278,Z3278⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3304,(R Z7528 u98 98),(R u65 Z23 65)⟩,⟨(R Z1010 u4 4),Z4388,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1773,Z5487,Z1773,Z1773⟩,⟨(R u116 Z2679 116),(R Z6606 u104 104),(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨Z483,Z3566,(R Z7767 u98 98),Z483⟩,⟨Z1202,Z4648,Z1202,Z1202⟩,⟨(R u57 Z2067 57),Z5760,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2811,(R Z6972 u98 98),Z2811,Z2811⟩⟩,⟨⟨Z689,Z3776,Z689,Z689⟩,⟨(R u91 Z1380 91),Z5100,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2307 101),Z6048,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2944 121),Z7229,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z800,Z4128,Z800,Z800⟩,⟨(R u94 Z1552 94),Z5339,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u44 Z2440 44),(R Z6320 u104 104),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3192,(R Z7375 u104 104),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3339,Z7564,(R u65 Z67 65)⟩,⟨(R u116 Z1030 116),Z4456,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u37 Z1875 37),Z5535,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u116 Z2695 116),Z6680,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z509,Z3614,(R Z7816 u104 104),Z509⟩,⟨(R u8 Z1218 8),Z4708,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R (R Z2164 u98 98) u108 108),Z5796,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2850,Z7003,Z2850,Z2850⟩⟩,⟨⟨(R u94 Z709 94),Z3821,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u27 Z1397 27),Z5148,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2348,Z6092,Z2348,Z2348⟩,⟨(R u121 Z2976 121),Z7262,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z830,Z4192,Z830,Z830⟩,⟨(R u91 Z1590 91),Z5369,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2464,(R Z6372 u104 104),Z2464,Z2464⟩,⟨Z3232,(R Z7424 u98 98),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z3441,(R Z7662 u104 104),(R (R Z295 u69 69) u72 72)⟩,⟨(R u21 Z1101 21),Z4524,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5634,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2753,Z6914,Z2753,Z2753⟩⟩,⟨⟨(R Z586 u4 4),Z3661,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1249,Z5026,Z1249,Z1249⟩,⟨(R u44 Z2224 44),Z5819,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2875,Z7030,Z2875,Z2875⟩⟩,⟨⟨(R Z749 u7 7),Z3860,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R u91 Z1429 91),Z5181,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2379,Z6210,Z2379,Z2379⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7297 u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z908,Z4272,Z908,Z908⟩,⟨(R u94 Z1635 94),Z5399,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2551,Z6470,Z2551,Z2551⟩,⟨Z3266,Z7455,Z3266,Z3266⟩⟩⟩,⟨⟨⟨Z406,Z3509,(R Z7738 u98 98),Z406⟩,⟨Z1140,Z4587,Z1140,Z1140⟩,⟨(R u37 Z1959 37),Z5723,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2786,(R Z6936 u98 98),Z2786,Z2786⟩⟩,⟨⟨Z647,Z3739,Z647,Z647⟩,⟨Z1331,Z5079,Z1331,Z1331⟩,⟨(R u44 Z2241 44),Z5850,(R u44 Z2241 44),(R u44 Z2241 44)⟩,⟨(R u57 Z2916 57),(R Z7192 u98 98),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u8 Z779 8),Z3884,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u94 Z1536 94),Z5294,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2415,Z6270,Z2415,Z2415⟩,⟨(R u121 Z3143 121),Z7337,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z932,Z4328,Z932,Z932⟩,⟨Z1659,Z5463,Z1659,Z1659⟩,⟨Z2594,(R Z6548 u98 98),Z2594,Z2594⟩,⟨Z3282,Z7482,Z3282,Z3282⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3308,Z7537,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1014 u4 4) u52 52),Z4408,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨Z1799,Z5492,Z1799,Z1799⟩,⟨(R u116 Z2683 116),(R Z6618 u104 104),(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z489,Z3572,(R Z7774 u104 104),Z489⟩,⟨Z1206,Z4660,Z1206,Z1206⟩,⟨(R u121 Z2102 121),Z5773,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2823,Z6977,Z2823,Z2823⟩⟩,⟨⟨(R Z697 u30 30),Z3784,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u91 Z1384 91),Z5111,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2317 101),(R Z6062 u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2948 57),Z7235,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z809,Z4144,Z809,Z809⟩,⟨(R u27 Z1559 27),Z5349,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2444,Z6338,Z2444,Z2444⟩,⟨Z3196,Z7389,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3375,(R Z7646 u98 98),(R u68 Z181 68)⟩,⟨(R u116 (R u68 Z1034 68) 116),Z4472,(R u116 (R u68 Z1034 68) 116),(R u116 (R u68 Z1034 68) 116)⟩,⟨(R u37 Z1885 37),Z5555,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u116 Z2699 116),Z6702,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u27 Z518 27),Z3619,Z7836,(R u27 Z518 27)⟩,⟨Z1223,Z4720,Z1223,Z1223⟩,⟨(R Z2168 u98 98),Z5801,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2856,Z7008,Z2856,Z2856⟩⟩,⟨⟨(R u94 Z713 94),Z3825,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u27 Z1401 27),Z5156,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2354,Z6100,Z2354,Z2354⟩,⟨(R u121 Z2980 121),(R Z7269 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u65 Z872 65),Z4220,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1597 91),Z5381,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6394,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3239,Z7429,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u71 Z346 71),Z3447,Z7673,(R u71 Z346 71)⟩,⟨Z1108,Z4540,Z1108,Z1108⟩,⟨(R u37 Z1908 37),Z5672,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2768,Z6918,Z2768,Z2768⟩⟩,⟨⟨(R u68 Z602 68),Z3668,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R Z1253 u72 72),Z5033,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u44 Z2229 44),Z5824,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R Z2885 u52 52),Z7173,(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨Z754,Z3866,Z754,Z754⟩,⟨(R u94 Z1476 94),Z5188,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2385,Z6226,Z2385,Z2385⟩,⟨(R u116 Z3096 116),Z7304,(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩,⟨⟨Z916,Z4284,Z916,Z916⟩,⟨Z1642,Z5413,Z1642,Z1642⟩,⟨Z2561,Z6482,Z2561,Z2561⟩,⟨Z3270,Z7460,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z441 65),Z3517,(R (R Z7743 u98 98) u104 104),(R u65 Z441 65)⟩,⟨(R u21 Z1152 21),Z4600,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1970 37),Z5734,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2795,Z6941,Z2795,Z2795⟩⟩,⟨⟨(R Z669 u69 69),Z3746,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1347,Z5085,Z1347,Z1347⟩,⟨(R u44 Z2245 44),Z5870,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u121 Z2931 121),Z7197,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z783,Z4060,Z783,Z783⟩,⟨(R u94 Z1540 94),Z5313,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2427,Z6282,Z2427,Z2427⟩,⟨Z3155,Z7342,Z3155,Z3155⟩⟩,⟨⟨Z936,Z4343,Z936,Z936⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5470,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2618 u52 52),(R Z6560 u98 98),(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3292,(R Z7502 u98 98),Z3292,Z3292⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3297,Z7509,(R u1 Z9 1)⟩,⟨(R u91 Z967 91),Z4356,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1733,Z5477,Z1733,Z1733⟩,⟨(R u116 Z2630 116),(R Z6572 u104 104),(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z459,Z3525,(R Z7756 u98 98),Z459⟩,⟨(R u71 Z1182 71),Z4620,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u101 Z1998 101),Z5748,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2802,(R Z6949 u98 98),Z2802,Z2802⟩⟩,⟨⟨Z675,Z3753,Z675,Z675⟩,⟨(R u27 Z1363 27),Z5091,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2278 37),Z6034,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2936 121),(R Z7207 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z789,Z4088,Z789,Z789⟩,⟨(R u94 Z1545 94),Z5320,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2433,(R Z6309 u98 98),Z2433,Z2433⟩,⟨(R Z3181 u30 30),(R Z7359 u98 98),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3313,(R Z7545 u104 104),(R u1 Z43 1)⟩,⟨(R u68 Z1021 68),Z4428,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1818,Z5505,Z1818,Z1818⟩,⟨(R u116 Z2688 116),(R Z6628 u104 104),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z499,Z3579,(R Z7805 u104 104),Z499⟩,⟨(R u8 Z1211 8),Z4680,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u44 Z2128 44),Z5787,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2836,(R (R Z6993 u98 98) u104 104),Z2836,Z2836⟩⟩,⟨⟨Z702,Z3810,Z702,Z702⟩,⟨(R u91 Z1390 91),Z5134,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2330,(R Z6070 u104 104),Z2330,Z2330⟩,⟨(R u57 Z2953 57),(R Z7251 u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z819,Z4164,Z819,Z819⟩,⟨(R u27 Z1570 27),Z5356,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2449,Z6356,Z2449,Z2449⟩,⟨Z3201,Z7402,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u72 72),Z3397,(R Z7652 u104 104),(R (R u68 (R Z190 u67 67) 68) u72 72)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4496,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1892 101),Z5582,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6903,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u91 Z548 91),Z3637,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1234,Z4941,Z1234,Z1234⟩,⟨Z2181,Z5812,Z2181,Z2181⟩,⟨Z2862,(R Z7015 u104 104),Z2862,Z2862⟩⟩,⟨⟨Z719,Z3835,Z719,Z719⟩,⟨(R u91 Z1422 91),Z5163,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2368,Z6188,Z2368,Z2368⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7282,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z896,Z4252,Z896,Z896⟩,⟨(R Z1627 u30 30),Z5387,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u57 Z2490 57),(R Z6456 u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3258,(R (R Z7445 u98 98) u104 104),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u71 (R (R Z352 u67 67) u69 69) 71),Z3465,Z7680,(R u71 (R (R Z352 u67 67) u69 69) 71)⟩,⟨Z1133,Z4560,Z1133,Z1133⟩,⟨(R u37 Z1913 37),Z5703,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2775,Z6926,Z2775,Z2775⟩⟩,⟨⟨Z618,Z3692,Z618,Z618⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5069,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2234 44),Z5836,(R u44 Z2234 44),(R u44 Z2234 44)⟩,⟨(R u116 Z2892 116),(R Z7180 u104 104),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u71 Z764 71),Z3876,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u94 Z1529 94),Z5214,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2398,Z6238,Z2398,Z2398⟩,⟨(R u57 Z3112 57),Z7314,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z923,Z4303,Z923,Z923⟩,⟨(R u94 Z1647 94),Z5424,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R Z2567 u52 52),Z6492,(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3275,(R Z7467 u104 104),Z3275,Z3275⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3301,(R (R Z7523 u98 98) u104 104),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z980 91),Z4372,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1737,Z5481,Z1737,Z1737⟩,⟨(R u116 Z2676 116),Z6592,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨Z478,Z3545,(R Z7761 u98 98),Z478⟩,⟨(R u71 Z1194 71),Z4636,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u8 Z2030 8),Z5752,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2806,Z6954,Z2806,Z2806⟩⟩,⟨⟨Z682,Z3757,Z682,Z682⟩,⟨(R u27 Z1377 27),Z5097,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2291 37),Z6042,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2941 121),Z7213,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u8 Z795 8),Z4112,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u94 Z1549 94),Z5331,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2437,Z6314,Z2437,Z2437⟩,⟨Z3186,(R Z7371 u104 104),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3326,Z7558,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1027 68),Z4444,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u44 Z1829 44),Z5512,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u116 Z2692 116),Z6664,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨Z506,Z3595,(R Z7810 u104 104),Z506⟩,⟨(R u8 Z1215 8),Z4696,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2135,Z5792,Z2135,Z2135⟩,⟨Z2842,(R Z6999 u98 98),Z2842,Z2842⟩⟩,⟨⟨Z706,Z3816,Z706,Z706⟩,⟨Z1394,Z5138,Z1394,Z1394⟩,⟨Z2341,Z6082,Z2341,Z2341⟩,⟨(R u121 Z2973 121),(R Z7256 u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z827 u72 72),Z4180,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1584 91),Z5363,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u44 Z2453 44),(R Z6369 u104 104),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3205,Z7408,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3418,Z7658,(R u8 Z261 8)⟩,⟨(R u21 Z1096 21),Z4512,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u101 Z1898 101),Z5616,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2732 101),(R Z6909 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z560 u67 67),Z3644,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1242,Z5020,Z1242,Z1242⟩,⟨(R Z2220 u108 108),Z5816,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2869,Z7026,Z2869,Z2869⟩⟩,⟨⟨Z737,Z3854,Z737,Z737⟩,⟨(R u91 Z1426 91),Z5175,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2376,(R Z6202 u104 104),Z2376,Z2376⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7291,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z903,Z4264,Z903,Z903⟩,⟨Z1631,Z5391,Z1631,Z1631⟩,⟨Z2541,(R Z6462 u104 104),Z2541,Z2541⟩,⟨Z3263,(R Z7451 u98 98),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u8 Z373 8),Z3493,(R (R Z7733 u98 98) u104 104),(R u8 Z373 8)⟩,⟨Z1137,Z4576,Z1137,Z1137⟩,⟨(R u101 Z1940 101),Z5716,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2779,Z6931,Z2779,Z2779⟩⟩,⟨⟨Z634,Z3726,Z634,Z634⟩,⟨Z1321,Z5076,Z1321,Z1321⟩,⟨(R u44 Z2238 44),Z5847,(R u44 Z2238 44),(R u44 Z2238 44)⟩,⟨(R u116 Z2903 116),Z7187,(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨Z773,Z3881,Z773,Z773⟩,⟨(R u94 Z1533 94),Z5276,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2406,(R Z6256 u98 98),Z2406,Z2406⟩,⟨(R u121 Z3136 121),(R Z7333 u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z929,Z4316,Z929,Z929⟩,⟨Z1651,Z5460,Z1651,Z1651⟩,⟨(R u116 Z2580 116),(R (R Z6538 u98 98) u104 104),(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3279,Z7478,Z3279,Z3279⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3305,(R Z7529 u98 98),(R u65 Z31 65)⟩,⟨(R Z1011 u52 52),Z4396,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1775,Z5488,Z1775,Z1775⟩,⟨(R u116 Z2680 116),(R Z6608 u104 104),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z485,Z3568,(R Z7770 u104 104),Z485⟩,⟨Z1203,Z4652,Z1203,Z1203⟩,⟨(R u57 Z2070 57),Z5761,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2813,Z6973,Z2813,Z2813⟩⟩,⟨⟨(R Z692 u30 30),Z3778,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u91 Z1381 91),Z5101,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2310 101),Z6054,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2945 121),(R Z7230 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z804,Z4132,Z804,Z804⟩,⟨Z1553,Z5340,Z1553,Z1553⟩,⟨(R u44 Z2441 44),Z6325,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R u94 Z3193 94),(R Z7376 u104 104),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3341,Z7566,(R u65 Z69 65)⟩,⟨(R u116 (R u68 Z1031 68) 116),Z4460,(R u116 (R u68 Z1031 68) 116),(R u116 (R u68 Z1031 68) 116)⟩,⟨(R u37 Z1876 37),Z5550,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u116 Z2696 116),Z6682,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z510,Z3615,(R Z7817 u104 104),Z510⟩,⟨Z1219,Z4712,Z1219,Z1219⟩,⟨(R (R Z2165 u98 98) u108 108),Z5798,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2853,Z7004,Z2853,Z2853⟩⟩,⟨⟨Z710,Z3822,Z710,Z710⟩,⟨(R u27 Z1398 27),Z5150,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2350,Z6094,Z2350,Z2350⟩,⟨(R u121 Z2977 121),Z7263,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4204,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1591 91),Z5370,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2465,Z6382,Z2465,Z2465⟩,⟨Z3233,Z7425,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z3443,(R Z7664 u104 104),(R (R Z296 u69 69) u72 72)⟩,⟨(R u21 Z1102 21),Z4528,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1905,Z5663,Z1905,Z1905⟩,⟨Z2758,Z6915,Z2758,Z2758⟩⟩,⟨⟨Z592,Z3663,Z592,Z592⟩,⟨(R Z1250 u72 72),Z5029,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u44 Z2225 44),Z5820,(R u44 Z2225 44),(R u44 Z2225 44)⟩,⟨Z2879,Z7034,Z2879,Z2879⟩⟩,⟨⟨Z751,Z3861,Z751,Z751⟩,⟨(R u91 Z1430 91),Z5184,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2380,Z6212,Z2380,Z2380⟩,⟨Z3052,Z7298,Z3052,Z3052⟩⟩,⟨⟨Z910,Z4276,Z910,Z910⟩,⟨(R u94 Z1636 94),Z5400,(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨Z2558,Z6472,Z2558,Z2558⟩,⟨Z3267,Z7456,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z411 1),Z3510,(R Z7739 u98 98),(R u1 Z411 1)⟩,⟨(R u94 Z1141 94),Z4588,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u37 Z1960 37),Z5725,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2790,Z6937,Z2790,Z2790⟩⟩,⟨⟨Z648,Z3742,Z648,Z648⟩,⟨(R Z1332 u30 30),Z5081,(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u44 Z2242 44),Z5851,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2923 57),Z7193,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z780,Z3886,Z780,Z780⟩,⟨(R u94 Z1537 94),Z5305,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2418,Z6272,Z2418,Z2418⟩,⟨(R u121 Z3144 121),Z7338,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z933,Z4332,Z933,Z933⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5464,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2606,(R Z6550 u98 98),Z2606,Z2606⟩,⟨Z3283,Z7486,Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3309,(R Z7540 u104 104),Z35⟩,⟨(R (R Z1015 u4 4) u52 52),Z4412,(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,⟨(R Z1813 u67 67),Z5493,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u116 Z2684 116),(R Z6620 u104 104),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨Z495,Z3574,(R Z7775 u104 104),Z495⟩,⟨(R u8 Z1207 8),Z4664,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u121 Z2106 121),Z5778,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2824,Z6979,Z2824,Z2824⟩⟩,⟨⟨Z698,Z3786,Z698,Z698⟩,⟨(R u91 Z1385 91),Z5112,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2320 101),(R Z6063 u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2949 57),Z7236,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z810,Z4148,Z810,Z810⟩,⟨(R u27 Z1560 27),Z5350,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2445,Z6340,Z2445,Z2445⟩,⟨(R u94 Z3197 94),Z7395,(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3376,(R Z7647 u98 98),(R u68 Z182 68)⟩,⟨(R u116 (R u68 Z1035 68) 116),Z4476,(R u116 (R u68 Z1035 68) 116),(R u116 (R u68 Z1035 68) 116)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z5556,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2700,Z6704,Z2700,Z2700⟩⟩,⟨⟨(R u27 Z522 27),Z3620,Z7840,(R u27 Z522 27)⟩,⟨Z1228,Z4724,Z1228,Z1228⟩,⟨(R (R Z2169 u98 98) u108 108),Z5805,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2857,(R Z7010 u104 104),Z2857,Z2857⟩⟩,⟨⟨(R u94 Z714 94),Z3828,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u27 Z1402 27),Z5158,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2355,Z6176,Z2355,Z2355⟩,⟨(R u121 Z2981 121),(R Z7270 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z878 u85 85),Z4236,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1598 91),Z5382,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2483 u104 104) u108 108),Z6396,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3240,Z7431,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R (R u71 (R (R Z347 u67 67) u69 69) 71) u72 72),Z3449,Z7675,(R (R u71 (R (R Z347 u67 67) u69 69) 71) u72 72)⟩,⟨Z1111,Z4544,Z1111,Z1111⟩,⟨(R u37 Z1909 37),Z5676,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2770,Z6920,Z2770,Z2770⟩⟩,⟨⟨Z603,Z3670,Z603,Z603⟩,⟨Z1254,Z5038,Z1254,Z1254⟩,⟨(R u44 Z2230 44),Z5825,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u116 Z2886 116),Z7174,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u71 Z755 71),Z3868,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨(R u94 Z1483 94),Z5189,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2388,Z6228,Z2388,Z2388⟩,⟨(R Z3101 u108 108),Z7305,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z918,Z4288,Z918,Z918⟩,⟨(R u94 Z1643 94),Z5415,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R Z2562 u52 52),Z6484,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3271,(R Z7462 u104 104),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z443 65),Z3519,(R (R Z7745 u98 98) u104 104),(R u65 Z443 65)⟩,⟨(R u21 Z1163 21),Z4604,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u37 Z1972 37),Z5735,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2797,Z6943,Z2797,Z2797⟩⟩,⟨⟨(R Z670 u69 69),Z3747,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u94 Z1350 94),Z5086,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u44 Z2247 44),Z5871,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u121 Z2932 121),Z7199,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u8 Z785 8),Z4064,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u94 Z1541 94),Z5314,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2429,Z6294,Z2429,Z2429⟩,⟨Z3158,(R Z7353 u98 98),Z3158,Z3158⟩⟩,⟨⟨(R u27 Z941 27),Z4344,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5472,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2623 116),(R Z6562 u98 98),(R u116 Z2623 116),(R u116 Z2623 116)⟩,⟨Z3293,Z7503,Z3293,Z3293⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44065 ok44065)
