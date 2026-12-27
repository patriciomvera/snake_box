import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s25930 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3162439) (lf 155655) (lf 155655)) (node (lf 61026049810471) (lf 9150368772665060474908) (lf 61026049810471) (lf 61026049810471)) (node (lf 6241755205) (lf 140754065686656) (lf 6241755205) (lf 6241755205)) (lf 13503584176538449985582)) (node (node (lf 117108525670547) (lf 3359103) (lf 117108525670547) (lf 117108525670547)) (node (lf 2023575) (lf 7084324435803647606824) (lf 2023575) (lf 2023575)) (node (lf 14430150857) (lf 1071971070456479764) (lf 14430150857) (lf 14430150857)) (lf 16980549861)) (node (node (lf 121506840682651) (lf 954870334929666092) (lf 121506840682651) (lf 121506840682651)) (node (lf 139100906021045) (lf 9371909854331165917228) (lf 139100906021045) (lf 139100906021045)) (node (lf 105785658223678075989245982) (lf 140751448309888) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 2089087)) (node (node (lf 95119098552453) (lf 1144031966183538774) (lf 95119098552453) (lf 95119098552453)) (node (lf 9445602264933327044768) (lf 1112479277846396948) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407277777095) (lf 1071964475265761348) (lf 131407277777095) (lf 131407277777095)) (lf 3408153))) (node (node (node (lf 873787397950718084) (lf 3539285) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11879686313) (lf 9371783744745506291740) (lf 11879686313) (lf 11879686313)) (node (lf 16040714439) (lf 122059750096947) (lf 16040714439) (lf 16040714439)) (lf 17248936113)) (node (node (lf 10671562903) (lf 1035935126880305176) (lf 10671562903) (lf 10671562903)) (node (lf 12953526441) (lf 7822320299542938452008) (lf 12953526441) (lf 12953526441)) (node (lf 15101141145) (lf 114361021710362) (lf 15101141145) (lf 15101141145)) (lf 13872528070710259515496)) (node (node (lf 10551960982613777399830) (lf 878307492533633076) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9298023808194401632412) (lf 9150611976940543574062) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15101321437) (lf 1153018272636993572) (lf 15101321437) (lf 15101321437)) (lf 70927023841401)) (node (node (lf 11342766243) (lf 1144052856904466556) (lf 11342766243) (lf 11342766243)) (node (lf 125908377215173) (lf 1071941381091909658) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500738633) (lf 1153042462698111068) (lf 66527500738633) (lf 66527500738633)) (lf 3227941))) (node (node (node (lf 598057) (lf 3514795) (lf 598057) (lf 598057)) (node (lf 93091568025198314593337380) (lf 9371900838335818137628) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 46734814781461) (lf 7231817312605183361044) (lf 46734814781461) (lf 46734814781461)) (lf 1007699)) (node (node (lf 1269787) (lf 1035935127148740636) (lf 1269787) (lf 1269787)) (node (lf 855787295844221082) (lf 9298194933431208296488) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14967070931) (lf 8191345245313766752282) (lf 14967070931) (lf 14967070931)) (lf 16980599019)) (node (node (lf 123705863954589) (lf 1116999922454822970) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953575583) (lf 8486403099391829803072) (lf 12953575583) (lf 12953575583)) (node (lf 6913040483) (lf 120958090969130) (lf 6913040483) (lf 6913040483)) (lf 17249067201)) (node (node (lf 128104984289447) (lf 8412426952121298173980) (lf 128104984289447) (lf 128104984289447)) (node (lf 8486466157489704943750) (lf 130852622024755) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638241481) (lf 936857587298123844) (lf 15638241481) (lf 15638241481)) (lf 3457327))) (node (node (node (lf 5570256915) (lf 3539315) (lf 5570256915) (lf 5570256915)) (node (lf 516153) (lf 9371981903129110954012) (lf 516153) (lf 516153)) (node (lf 16443416725) (lf 990888684977618964) (lf 16443416725) (lf 16443416725)) (lf 9224480056518695862450)) (node (node (lf 981886983818403986) (lf 878297596123529256) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 35738221977645) (lf 9371810775139363586092) (lf 35738221977645) (lf 35738221977645)) (node (lf 139103322218653) (lf 122057603154014) (lf 139103322218653) (lf 139103322218653)) (lf 17249050875)) (node (node (lf 11208532131) (lf 1035937878545055816) (lf 11208532131) (lf 11208532131)) (node (lf 106115691421857) (lf 9371981927318366765128) (lf 106115691421857) (lf 106115691421857)) (node (lf 15369789637) (lf 140751448047658) (lf 15369789637) (lf 15369789637)) (lf 3326211)) (node (node (lf 10994736874783114616866) (lf 6641602571436743295004) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 745539) (lf 107764153450564) (lf 745539) (lf 745539)) (node (lf 2072811) (lf 1044957173300133982) (lf 2072811) (lf 2072811)) (lf 3473723)))) (node (node (node (node (lf 548899) (lf 3293511) (lf 548899) (lf 548899)) (node (lf 11879702695) (lf 7084360458003596869660) (lf 11879702695) (lf 11879702695)) (node (lf 14832771277) (lf 1112510066856788028) (lf 14832771277) (lf 14832771277)) (lf 16040911023)) (node (node (lf 117110136316053) (lf 3473791) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825639465) (lf 8264916056523206393896) (lf 3825639465) (lf 3825639465)) (node (lf 16711950551) (lf 8781695095570539806740) (lf 16711950551) (lf 16711950551)) (lf 16443547829)) (node (node (lf 103914654638229) (lf 1035935128222482476) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115557138605) (lf 9298167914032467279916) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202699579551) (lf 1153049058694135912) (lf 140202699579551) (lf 140202699579551)) (lf 115457138711704186634616894)) (node (node (lf 125906229502117) (lf 1135030264486920288) (lf 125906229502117) (lf 125906229502117)) (node (lf 680003) (lf 990873288056397844) (lf 680003) (lf 680003)) (node (lf 9076870068535266394310) (lf 999907980739330118) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3195163))) (node (node (node (lf 107763146588293) (lf 3490135) (lf 107763146588293) (lf 107763146588293)) (node (lf 1466419) (lf 7896107269240841109532) (lf 1466419) (lf 1466419)) (node (lf 14027448521) (lf 127557308932200) (lf 14027448521) (lf 14027448521)) (lf 1908913)) (node (node (lf 14429708439) (lf 878294296783290396) (lf 14429708439) (lf 14429708439)) (node (lf 16711622825) (lf 9150485872852442087464) (lf 16711622825) (lf 16711622825)) (node (lf 1008923978503880856) (lf 1071953478673088538) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 13872528070710259417144)) (node (node (lf 122606352326811) (lf 1008913530995081268) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362592315) (lf 9298023803242437673012) (lf 4362592315) (lf 4362592315)) (node (lf 15101321377) (lf 8560136017098110894116) (lf 15101321377) (lf 15101321377)) (lf 70927023808577)) (node (node (lf 11745419427) (lf 7084360455804573614104) (lf 11745419427) (lf 11745419427)) (node (lf 8412670172895966150788) (lf 11812470835) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13282196222757368004680) (lf 1153049059767877736) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3522857))) (node (node (node (lf 630829) (lf 3457383) (lf 630829) (lf 630829)) (node (lf 103916265447573) (lf 9371909845535072895004) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308438262509879316) (lf 96767761874964) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2023669)) (node (node (lf 10404224882845128286226) (lf 1144021518205829148) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1126004372998078618) (lf 7084360466799689891884) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16846119067) (lf 96768030408740) (lf 16846119067) (lf 16846119067)) (lf 17114816731)) (node (node (lf 106113677893785) (lf 954870336271843392) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114325179) (lf 9371954901322555981888) (lf 17114325179) (lf 17114325179)) (node (lf 15504007331) (lf 140749300564010) (lf 15504007331) (lf 15504007331)) (lf 17249050817)) (node (node (lf 128105521225897) (lf 6346436651858344083484) (lf 128105521225897) (lf 128105521225897)) (node (lf 7047028807) (lf 114360215560228) (lf 7047028807) (lf 7047028807)) (node (lf 16712016041) (lf 1071971073677705284) (lf 16712016041) (lf 16712016041)) (lf 3473717))) (node (node (node (lf 14161240211) (lf 3424633) (lf 14161240211) (lf 14161240211)) (node (lf 1564857) (lf 6346436652957855711262) (lf 1564857) (lf 1564857)) (node (lf 9003002017000365523092) (lf 1153018271563251732) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8121131093)) (node (node (lf 33537051025429) (lf 954870334661230632) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723839311917) (lf 9150485875051465343020) (lf 68723839311917) (lf 68723839311917)) (node (lf 9298167940976811344028) (lf 114361827065916) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 16980598973)) (node (node (lf 29140078370853) (lf 1144024269602144328) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197744801) (lf 9371981940512506298464) (lf 141300197744801) (lf 141300197744801)) (node (lf 15638241445) (lf 891816092124102716) (lf 15638241445) (lf 15638241445)) (lf 3178761)) (node (node (lf 1417261) (lf 7822194192156302082076) (lf 1417261) (lf 1417261)) (node (lf 1695949) (lf 13960085555) (lf 1695949) (lf 1695949)) (node (lf 1876173) (lf 1153049061915361384) (lf 1876173) (lf 1876173)) (lf 3375425)))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 1335429) (lf 1335429)) (node (lf 16040583343) (lf 7084387479601361141788) (lf 16040583343) (lf 16040583343)) (node (lf 1810637) (lf 1112516664463523908) (lf 1810637) (lf 1810637)) (lf 9372022478413690945710)) (node (node (lf 7822230220957885309074) (lf 878294296514854936) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362543129) (lf 9297933724652820332584) (lf 4362543129) (lf 4362543129)) (node (lf 16711868569) (lf 990879889287249946) (lf 16711868569) (lf 16711868569)) (lf 1040503)) (node (node (lf 846764701413228692) (lf 878307492130979886) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 139101174472877) (lf 9371972904725949218860) (lf 139101174472877) (lf 139101174472877)) (node (lf 9371954918371161129118) (lf 990882084149346340) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 140204578824383)) (node (node (lf 8412490009117514285188) (lf 1117018065000661092) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1728707) (lf 135801498451994) (lf 1728707) (lf 1728707)) (node (lf 9076870067985174806694) (lf 120960239140956) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326235))) (node (node (node (lf 1368199) (lf 3277149) (lf 1368199) (lf 1368199)) (node (lf 417811) (lf 9150485866255372320796) (lf 417811) (lf 417811)) (node (lf 5839167571) (lf 135805659644014) (lf 5839167571) (lf 5839167571)) (lf 17248886993)) (node (node (lf 1677910037) (lf 878300893853155356) (lf 1677910037) (lf 1677910037)) (node (lf 33539064422427) (lf 9298113868637915480104) (lf 33539064422427) (lf 33539064422427)) (node (lf 1794139) (lf 8560136011600552755226) (lf 1794139) (lf 1794139)) (lf 17249018089)) (node (node (lf 122608365609119) (lf 1135014320561684532) (lf 122608365609119) (lf 122608365609119)) (node (lf 4228341807) (lf 8486403096093294919738) (lf 4228341807) (lf 4228341807)) (node (lf 17248821469) (lf 999913477492162596) (lf 17248821469) (lf 17248821469)) (lf 70926889394241)) (node (node (lf 15503515783) (lf 9371954879332323426328) (lf 15503515783) (lf 15503515783)) (node (lf 98531217785703672605851654) (lf 13959954483) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835916005) (lf 8781532987974186729532) (lf 136904835916005) (lf 136904835916005)) (lf 3260715))) (node (node (node (lf 11678236806) (lf 3260783) (lf 11678236806) (lf 11678236806)) (node (lf 134702859460773) (lf 9298167905236374257692) (lf 134702859460773) (lf 134702859460773)) (node (lf 14295916741) (lf 1044923084413141012) (lf 14295916741) (lf 14295916741)) (lf 2007219)) (node (node (lf 87421711769747) (lf 878307491057238046) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738222026781) (lf 7379535393577343860780) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555767837) (lf 122056528871466) (lf 53332555767837) (lf 53332555767837)) (lf 9372081034554964132026)) (node (node (lf 864779649745649816) (lf 1035935129564659776) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 9371810785588751483038) (lf 9371909869724328706120) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 57731139264549) (lf 891820483057057834) (lf 57731139264549) (lf 57731139264549)) (lf 17248821441)) (node (node (lf 1044936279962468516) (lf 7822176177757792567324) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15638012103) (lf 13959061546) (lf 15638012103) (lf 15638012103)) (node (lf 7449960547) (lf 1044949476047650886) (lf 7449960547) (lf 7449960547)) (lf 3408183))) (node (node (node (lf 29139004497941) (lf 3539321) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564851) (lf 7895981169550786134046) (lf 1564851) (lf 1564851)) (node (lf 12618104419007622332438) (lf 7305793440084505690132) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 8389566517)) (node (node (lf 51131384569883) (lf 1116999921246863400) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570810909) (lf 8265096202707324796972) (lf 68723570810909) (lf 68723570810909)) (node (lf 1826911) (lf 114362363936836) (lf 1826911) (lf 1826911)) (lf 141304224719037)) (node (node (lf 10773132750418941878306) (lf 1035944475614822484) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 106115288670369) (lf 9150621013826612281444) (lf 106115288670369) (lf 106115288670369)) (node (lf 134705543946405) (lf 1044938479454978108) (lf 134705543946405) (lf 134705543946405)) (lf 3195149)) (node (node (lf 4094009381) (lf 9150359765465805717532) (lf 4094009381) (lf 4094009381)) (node (lf 1695939) (lf 120958090969139) (lf 1695939) (lf 1695939)) (node (lf 1679533) (lf 9445804944504986124382) (lf 1679533) (lf 1679533)) (lf 3522881)))) (node (node (node (node (lf 1597575) (lf 3375445) (lf 1597575) (lf 1597575)) (node (lf 106114751783081) (lf 8412553052910864777244) (lf 106114751783081) (lf 106114751783081)) (node (lf 14027448519) (lf 114362497818694) (lf 14027448519) (lf 14027448519)) (lf 1958065)) (node (node (lf 1237015) (lf 900827138058944536) (lf 1237015) (lf 1237015)) (node (lf 12953526453) (lf 8264979106917989695528) (lf 12953526453) (lf 12953526453)) (node (lf 16711852233) (lf 96767358353434) (lf 16711852233) (lf 16711852233)) (lf 2089207)) (node (node (lf 990895282853224596) (lf 1116999921649516590) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 139100905971869) (lf 9372062976718496792620) (lf 139100905971869) (lf 139100905971869)) (node (lf 70925010329693) (lf 114361021792292) (lf 70925010329693) (lf 70925010329693)) (lf 9445881521099733975230)) (node (node (lf 1368103) (lf 1135033563021803622) (lf 1368103) (lf 1368103)) (node (lf 97926681115943860034904130) (lf 135803645935642) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 57731273498665) (lf 140751448440960) (lf 57731273498665) (lf 57731273498665)) (lf 3440927))) (node (node (node (lf 335879) (lf 3318163) (lf 335879) (lf 335879)) (node (lf 1466515) (lf 8412670146501176623132) (lf 1466515) (lf 1466515)) (node (lf 14430134419) (lf 1153057309057876060) (lf 14430134419) (lf 14430134419)) (lf 1153052362061512880)) (node (node (lf 101715631349909) (lf 954870333855924252) (lf 101715631349909) (lf 101715631349909)) (node (lf 94905178124558541550665770) (lf 9150611973642008690728) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14967087323) (lf 999913476821073946) (lf 14967087323) (lf 14967087323)) (lf 8389615723)) (node (node (lf 14966841503) (lf 954870335869190202) (lf 14966841503) (lf 14966841503)) (node (lf 8523341871) (lf 8486529196882861523002) (lf 8523341871) (lf 8523341871)) (node (lf 17248821457) (lf 103365904662570) (lf 17248821457) (lf 17248821457)) (lf 141304359002305)) (node (node (lf 7046766629) (lf 7379409283991684235292) (lf 7046766629) (lf 7046766629)) (node (lf 127008023044231) (lf 135804451291228) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638257865) (lf 1044949475376562236) (lf 15638257865) (lf 15638257865)) (lf 3457325))) (node (node (node (lf 113261375897734) (lf 3359091) (lf 113261375897734) (lf 113261375897734)) (node (lf 9002857885867424759972) (lf 9298185919634883772444) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443482325) (lf 846773496901500948) (lf 16443482325) (lf 16443482325)) (lf 2056403)) (node (node (lf 120409073901723) (lf 1116999920575774750) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723570860085) (lf 9297996777246626889772) (lf 68723570860085) (lf 68723570860085)) (node (lf 105180088500219139439820828) (lf 107763951992900) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 14020102025499227619420)) (node (node (lf 1008911880453079192) (lf 954873085252239432) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1441222253865320508) (lf 9150611991234194735176) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 13134604255219359170596) (lf 120960238452778) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3227907)) (node (node (lf 32438747504683) (lf 9150341751067296202780) (lf 32438747504683) (lf 32438747504683)) (node (lf 1044949476249747652) (lf 135804584968234) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1925347) (lf 999920077514719324) (lf 1925347) (lf 1925347)) (lf 3522871))) (node (node (node (lf 10182836931263069331474) (lf 3391869) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1564823) (lf 9371720695450234617886) (lf 1564823) (lf 1564823)) (node (lf 14967038151) (lf 8560181044298291658772) (lf 14967038151) (lf 14967038151)) (lf 16980582645)) (node (node (lf 6241624093) (lf 878304193461829676) (lf 6241624093) (lf 6241624093)) (node (lf 106115557187741) (lf 9371900847131911159852) (lf 106115557187741) (lf 106115557187741)) (node (lf 69825364418591) (lf 120960239009884) (lf 69825364418591) (lf 69825364418591)) (lf 16980549821)) (node (node (lf 95119098552483) (lf 1008923977362178134) (lf 95119098552483) (lf 95119098552483)) (node (lf 7121298999747529801888) (lf 9372063007504822370404) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 61029942616135) (lf 114362364067908) (lf 61029942616135) (lf 61029942616135)) (lf 3326221)) (node (node (lf 12685025453) (lf 7822203199355556839452) (lf 12685025453) (lf 12685025453)) (node (lf 1925315) (lf 127555362750568) (lf 1925315) (lf 1925315)) (lf 1957999) (lf 3227973))))) (node (node (node (node (node (lf 286727) (lf 3211591) (lf 286727) (lf 286727)) (node (lf 1360121175480811558) (lf 9297942725255005323292) (lf 1360121175480811558) (lf 1360121175480811558)) (node (lf 630853) (lf 114361827221564) (lf 630853) (lf 630853)) (lf 13503584176538181550126)) (node (node (lf 99516339658901) (lf 3383707) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653869361316282518) (lf 7379472340983537303592) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711868629) (lf 1153035863749296148) (lf 16711868629) (lf 16711868629)) (lf 16980549845)) (node (node (lf 103914386186389) (lf 963877534184423468) (lf 103914386186389) (lf 103914386186389)) (node (lf 103916399599773) (lf 8412724198492798189612) (lf 103916399599773) (lf 103916399599773)) (node (lf 140202833862871) (lf 1044956070567280732) (lf 140202833862871) (lf 140202833862871)) (lf 70927023726687)) (node (node (lf 99517145063557) (lf 1026943873429831776) (lf 99517145063557) (lf 99517145063557)) (node (lf 9445602263833815416992) (lf 81367283351572) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 131407143526599) (lf 1153029268558577732) (lf 131407143526599) (lf 131407143526599)) (lf 3490073))) (node (node (node (lf 11074183301) (lf 3359063) (lf 11074183301) (lf 11074183301)) (node (lf 12953460909) (lf 7822284264148849655836) (lf 12953460909) (lf 12953460909)) (node (lf 1695943) (lf 122059750793310) (lf 1695943) (lf 1695943)) (lf 16040730801)) (node (node (lf 14429659287) (lf 1116999920173121560) (lf 14429659287) (lf 14429659287)) (node (lf 12953526425) (lf 8265042157312772997160) (lf 12953526425) (lf 12953526425)) (node (lf 16711950489) (lf 990888685380272154) (lf 16711950489) (lf 16711950489)) (lf 113643749955258445950943288)) (node (node (lf 1288081174635470870) (lf 900827139937992756) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 9298010295745849426076) (lf 7084387492795500675124) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 123710025212113) (lf 7231970443788607258660) (lf 123710025212113) (lf 123710025212113)) (lf 70927023841377)) (node (node (lf 11745435815) (lf 6198808653873847435288) (lf 11745435815) (lf 11745435815)) (node (lf 8412670172896167502018) (lf 135800693194788) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66527500738601) (lf 1044957171152650334) (lf 66527500738601) (lf 66527500738601)) (lf 3309861))) (node (node (node (lf 4899282969) (lf 3457381) (lf 4899282969) (lf 4899282969)) (node (lf 93091568025198314593337364) (lf 8265105201110486532124) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51132995510293) (lf 936833394820726804) (lf 51132995510293) (lf 51132995510293)) (lf 1007667)) (node (node (lf 32437673631771) (lf 1116999920441557020) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126004373065261234) (lf 9371981909726180720680) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16846151899) (lf 9445723842328297963546) (lf 16846151899) (lf 16846151899)) (lf 16980599003)) (node (node (lf 106113677910169) (lf 1135014320964337722) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114341567) (lf 9371846814931498893376) (lf 17114341567) (lf 17114341567)) (node (lf 7181475939) (lf 122057602613290) (lf 7181475939) (lf 7181475939)) (lf 17249050873)) (node (node (lf 101716705222821) (lf 9150296715071022415900) (lf 101716705222821) (lf 101716705222821)) (node (lf 1646665) (lf 90163376373796) (lf 1646665) (lf 1646665)) (node (lf 15638241449) (lf 990906280384888900) (lf 15638241449) (lf 15638241449)) (lf 3375413))) (node (node (node (lf 10134659219) (lf 3252619) (lf 10134659219) (lf 10134659219)) (node (lf 466967) (lf 9298275991627431346204) (lf 466967) (lf 466967)) (node (lf 134705007206597) (lf 999895884232376340) (lf 134705007206597) (lf 134705007206597)) (lf 2007157)) (node (node (lf 981886983952621714) (lf 878300894658461736) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35738221977629) (lf 7896107278036934131756) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103053717661) (lf 127555161292904) (lf 139103053717661) (lf 139103053717661)) (lf 141304224768221)) (node (node (lf 15235063971) (lf 1117002671837872200) (lf 15235063971) (lf 15235063971)) (node (lf 141300197744829) (lf 9298276015816687157320) (lf 141300197744829) (lf 141300197744829)) (node (lf 15369789605) (lf 1044957166320730154) (lf 15369789605) (lf 15369789605)) (lf 3514795)) (node (node (lf 10994736881380318609451) (lf 6862963500321660567580) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 876611) (lf 108863462883379) (lf 876611) (lf 876611)) (node (lf 1925293) (lf 1071978771064406110) (lf 1925293) (lf 1925293)) (lf 3506491)))) (node (node (node (node (lf 1161964990027153414) (lf 3342663) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 12819243183) (lf 8264952078723155656732) (lf 12819243183) (lf 12819243183)) (node (lf 1712333) (lf 1112497972765573188) (lf 1712333) (lf 1712333)) (lf 17114718415)) (node (node (lf 117110136348821) (lf 3506559) (lf 117110136348821) (lf 117110136348821)) (node (lf 3825639449) (lf 8412490009113151242280) (lf 3825639449) (lf 3825639449)) (node (lf 15101255833) (lf 96767761924122) (lf 15101255833) (lf 15101255833)) (lf 16443416757)) (node (node (lf 121506840682645) (lf 1116999921515298860) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115557138589) (lf 9371954890327439704108) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371954918371161194702) (lf 96768029442084) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 115457138711701987074490430)) (node (node (lf 125906229436549) (lf 1144037459110920259) (lf 125906229436549) (lf 125906229436549)) (node (lf 811075) (lf 738675004706947098) (lf 811075) (lf 811075)) (node (lf 9076870068535266394278) (lf 1044943977013116998) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244315))) (node (node (node (lf 1105927) (lf 3539287) (lf 1105927) (lf 1105927)) (node (lf 434227) (lf 8265042150715703230492) (lf 434227) (lf 434227)) (node (lf 14027432137) (lf 135805256990824) (lf 14027432137) (lf 14027432137)) (lf 2105553)) (node (node (lf 14429642887) (lf 774704902311346204) (lf 14429642887) (lf 14429642887)) (node (lf 16711622809) (lf 9298059825442386935848) (lf 16711622809) (lf 16711622809)) (node (lf 1117015867253227672) (lf 1153018271965904922) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 17249018101)) (node (node (lf 10805829783) (lf 1026927929504596020) (lf 10805829783) (lf 10805829783)) (node (lf 4362592303) (lf 9371846808334429126708) (lf 4362592303) (lf 4362592303)) (node (lf 123710025113761) (lf 8117450188125295378468) (lf 123710025113761) (lf 123710025113761)) (lf 70927023611969)) (node (node (lf 15503515811) (lf 7822284261949826400280) (lf 15503515811) (lf 15503515811)) (node (lf 1630279) (lf 16577331360) (lf 1630279) (lf 1630279)) (node (lf 13282128667113555558440) (lf 1153052358302761070) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3162411))) (node (node (node (lf 147339658756124) (lf 3539303) (lf 147339658756124) (lf 147339658756124)) (node (lf 101716973625493) (lf 8412724189696705167388) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308434414017740820) (lf 846764700808478740) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2056437)) (node (node (lf 10404368998033204142098) (lf 878294296917508126) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1548349) (lf 8486313016404165951532) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029675162) (lf 114360216453156) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17114816699)) (node (node (lf 123705863938201) (lf 963877535526600768) (lf 123705863938201) (lf 123705863938201)) (node (lf 12819226783) (lf 9150539933640156676168) (lf 12819226783) (lf 12819226783)) (node (lf 8634112179769926238370) (lf 882808885621522474) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304224555201)) (node (node (lf 828759099802173604) (lf 6420223628153316507676) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 7047028805) (lf 114361223118884) (lf 7047028805) (lf 7047028805)) (node (lf 15638012073) (lf 1153035866970521668) (lf 15638012073) (lf 15638012073)) (lf 3506485))) (node (node (node (lf 7748434236364146507923) (lf 3449251) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515687) (lf 7379454321087469649950) (lf 1515687) (lf 1515687)) (node (lf 1761367) (lf 936852086518677524) (lf 1761367) (lf 1761367)) (lf 8121131061)) (node (node (lf 51129237069845) (lf 1008913530189774888) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723839311901) (lf 9298059827641410191404) (lf 68723839311901) (lf 68723839311901)) (node (lf 9298167940976811278492) (lf 990895282852692028) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 139105067049149)) (node (node (lf 55528357437477) (lf 963886881576763476) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557171361) (lf 9298276029010826690656) (lf 106115557171361) (lf 106115557171361)) (node (lf 16443547845) (lf 114361827196988) (lf 16443547845) (lf 16443547845)) (lf 3227913)) (node (node (lf 33538124898341) (lf 8264916049926136627228) (lf 33538124898341) (lf 33538124898341)) (node (lf 1679555) (lf 13960110256) (lf 1679555) (lf 1679555)) (node (lf 1876141) (lf 1153052360450244718) (lf 1876141) (lf 1876141)) (lf 3408193)))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 1597573) (lf 1597573)) (node (lf 1071961176731410598) (lf 7379535384781250838556) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6375989319) (lf 1112519962998456388) (lf 6375989319) (lf 6375989319)) (lf 1958121)) (node (node (lf 7822230218758660702340) (lf 878296495538143256) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8120705081) (lf 9371720700947792756776) (lf 8120705081) (lf 8120705081)) (node (lf 15101239497) (lf 999887088542007322) (lf 15101239497) (lf 15101239497)) (lf 974951)) (node (node (lf 990879889489084564) (lf 900827139535339566) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 139101174472861) (lf 9150620983040286703660) (lf 139101174472861) (lf 139101174472861)) (node (lf 9371954918370892693662) (lf 1044925280483098660) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 140204578693311)) (node (node (lf 8412526037914533249156) (lf 1135032463510175844) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1859779) (lf 1112492472388780058) (lf 1859779) (lf 1859779)) (node (lf 1908841) (lf 122059750768734) (lf 1908841) (lf 1908841)) (lf 3490077))) (node (node (node (lf 1630343) (lf 3162463) (lf 1630343) (lf 1630343)) (node (lf 1482931) (lf 9298059818845317169180) (lf 1482931) (lf 1482931)) (node (lf 14698586323) (lf 140751448047667) (lf 14698586323) (lf 14698586323)) (lf 17248886961)) (node (node (lf 1261038683667218452) (lf 878304192388087836) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 67624059232283) (lf 9298167911833444024360) (lf 67624059232283) (lf 67624059232283)) (node (lf 6376104027) (lf 936856484967907354) (lf 6376104027) (lf 6376104027)) (lf 9445854497302812360888)) (node (node (lf 12819095707) (lf 1144021519816441908) (lf 12819095707) (lf 12819095707)) (node (lf 4228341791) (lf 9150485882748046737466) (lf 4228341791) (lf 4228341791)) (node (lf 15101304993) (lf 1044949473765949476) (lf 15101304993) (lf 15101304993)) (lf 70926620958785)) (node (node (lf 8486285992611741450374) (lf 6198817663272125448220) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 113812943986823) (lf 13960110240) (lf 113812943986823) (lf 113812943986823)) (node (lf 128108608659657) (lf 936857586761252924) (lf 128108608659657) (lf 128108608659657)) (lf 3309867))) (node (node (node (lf 13825720454) (lf 3285391) (lf 13825720454) (lf 13825720454)) (node (lf 134702859460757) (lf 9371954881531346681884) (lf 134702859460757) (lf 134702859460757)) (node (lf 121510330785989) (lf 792723704303091732) (lf 121510330785989) (lf 121510330785989)) (lf 2056439)) (node (node (lf 102815008792731) (lf 954870333990141982) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723839311931) (lf 7822257251347178405932) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057693) (lf 127554087092266) (lf 68725987057693) (lf 68725987057693)) (lf 2072701)) (node (node (lf 1008894837821505688) (lf 1116999922857476160) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1581121) (lf 9150593976835685220424) (lf 1581121) (lf 1581121)) (node (lf 55531981545509) (lf 114362363183146) (lf 55531981545509) (lf 55531981545509)) (lf 9482770506747171569856)) (node (node (lf 1044936280432255142) (lf 8264898035527627112476) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 14027399365) (lf 13960110122) (lf 14027399365) (lf 14027399365)) (node (lf 8255299691) (lf 1071971073811923014) (lf 8255299691) (lf 8255299691)) (lf 3424567))) (node (node (node (lf 46731190542357) (lf 3187075) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466535) (lf 8264916051025648255006) (lf 1466535) (lf 1466535)) (node (lf 12618104422856248573974) (lf 8117450179329202356244) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 7852564565)) (node (node (lf 4093878293) (lf 1135014319756378152) (lf 4093878293) (lf 4093878293)) (node (lf 68723570745373) (lf 8486457131592242069548) (lf 68723570745373) (lf 68723570745373)) (node (lf 69825498701911) (lf 1153029267484835908) (lf 69825498701911) (lf 69825498701911)) (lf 17249050845)) (node (node (lf 10773348923201055662114) (lf 1117009268907638868) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 141300197695665) (lf 9298194966416557129828) (lf 141300197695665) (lf 141300197695665)) (node (lf 9003056068993060733092) (lf 1071960077219250236) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3244301)) (node (node (lf 1351112876580225060) (lf 9297933718055750565916) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 1794255) (lf 135804451422300) (lf 1794255) (lf 1794255)) (node (lf 16980418765) (lf 9445804950002544263272) (lf 16980418765) (lf 16980418765)) (lf 3547567)))) (node (node (node (node (lf 1335443) (lf 3391829) (lf 1335443) (lf 1335443)) (node (lf 11879702697) (lf 8486340029205837201436) (lf 11879702697) (lf 11879702697)) (node (lf 14966989007) (lf 135803646296134) (lf 14966989007) (lf 14966989007)) (lf 17248936169)) (node (node (lf 2080579607) (lf 954870333587488792) (lf 2080579607) (lf 2080579607)) (node (lf 12416622761) (lf 8412553059507934543912) (lf 12416622761) (lf 12416622761)) (node (lf 14295834777) (lf 114359544397850) (lf 14295834777) (lf 14295834777)) (lf 2023655)) (node (node (lf 1302559) (lf 1135014320159031342) (lf 1302559) (lf 1302559)) (node (lf 139100905906333) (lf 9372080991117006307372) (lf 139100905906333) (lf 139100905906333)) (node (lf 1585337444088922204) (lf 990888686051360804) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 9445881518900173848766)) (node (node (lf 3154452519) (lf 1144040762276560998) (lf 3154452519) (lf 3154452519)) (node (lf 11953868503918762827842) (lf 1112510064575086618) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 66527500755017) (lf 999920075367235676) (lf 66527500755017) (lf 66527500755017)) (lf 3490079))) (node (node (node (lf 2751668231) (lf 3375457) (lf 2751668231) (lf 2751668231)) (node (lf 1482805) (lf 8486457122796149047324) (lf 1482805) (lf 1482805)) (node (lf 14698569875) (lf 720660612706942996) (lf 14698569875) (lf 14698569875)) (lf 1007733)) (node (node (lf 10805780629) (lf 963877533110681628) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124558541550665754) (lf 9298185926231953539112) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832853203) (lf 1044949473094860826) (lf 14832853203) (lf 14832853203)) (lf 8389615675)) (node (node (lf 8191210140627843104918) (lf 1008913531397734458) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341855) (lf 9150611983537613340730) (lf 8523341855) (lf 8523341855)) (node (lf 15101206689) (lf 107763951239210) (lf 15101206689) (lf 15101206689)) (lf 17249067257)) (node (node (lf 10920940896786378440740) (lf 7822131141761518780444) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 8486466157489772093634) (lf 135804585508958) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15638257833) (lf 1071971073140834364) (lf 15638257833) (lf 15638257833)) (lf 3359023))) (node (node (node (lf 1204243) (lf 3391859) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759956) (lf 9371972895929856196636) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832803989) (lf 882802293920530452) (lf 14832803989) (lf 14832803989)) (lf 2056371)) (node (node (lf 837756402579759250) (lf 1135014319085289502) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 33539064438813) (lf 9371783753541599313964) (lf 33539064438813) (lf 33539064438813)) (node (lf 105181121531399715726917660) (lf 108863463620678) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 14020102025499227619388)) (node (node (lf 1008911880453062808) (lf 963880284506996808) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1441222253865320504) (lf 9371972920119112007752) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 107598678058756990325784612) (lf 122059750096938) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3260675)) (node (node (lf 32438613270563) (lf 9297915703657241051164) (lf 32438613270563) (lf 32438613270563)) (node (lf 647245) (lf 103365904662579) (lf 647245) (lf 647245)) (node (lf 2056427) (lf 1044956073788506204) (lf 2056427) (lf 2056427)) (lf 3359035))) (node (node (node (lf 10182981046451145187346) (lf 3416479) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 2023615) (lf 9371846796239801221150) (lf 2023615) (lf 2023615)) (node (lf 14430036119) (lf 990906277163663380) (lf 14430036119) (lf 14430036119)) (lf 16712114405)) (node (node (lf 10478164998020038606868) (lf 864785690951942188) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 139101174472891) (lf 8265105209906579554348) (lf 139101174472891) (lf 139101174472891)) (node (lf 105785658228184424664186958) (lf 122059750637662) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 139104664395965)) (node (node (lf 99517413499043) (lf 1026938375871692886) (lf 99517413499043) (lf 99517413499043)) (node (lf 9445602264933595545776) (lf 16577331251) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 108203214782563847118798886) (lf 990899681972944964) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227925)) (node (node (lf 12684992677) (lf 7895990175650529263644) (lf 12684992677) (lf 12684992677)) (node (lf 1925339) (lf 135805256728680) (lf 1925339) (lf 1925339)) (lf 69826438291503) (lf 3260741))))) (node (node (node (node (node (lf 286739) (lf 3227975) (lf 286739) (lf 286739)) (node (lf 11142328850567594852390) (lf 9371729701549977747484) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 761933) (lf 135803646214204) (lf 761933) (lf 761933)) (lf 17114718443)) (node (node (lf 117108525703317) (lf 3408255) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515577) (lf 7822194198753371848744) (lf 1515577) (lf 1515577)) (node (lf 14430150809) (lf 8560280123490093989908) (lf 14430150809) (lf 14430150809)) (lf 16980549813)) (node (node (lf 121506572230805) (lf 1008913530458210348) (lf 121506572230805) (lf 121506572230805)) (node (lf 139100906021037) (lf 8486511174787770613804) (lf 139100906021037) (lf 139100906021037)) (node (lf 123710025162911) (lf 1071977668331552860) (lf 123710025162911) (lf 123710025162911)) (lf 70927023726655)) (node (node (lf 125906229469349) (lf 1035951072684589152) (lf 125906229469349) (lf 125906229469349)) (node (lf 565315) (lf 96766955773972) (lf 565315) (lf 565315)) (node (lf 131407143526567) (lf 114362498285638) (lf 131407143526567) (lf 131407143526567)) (lf 3522841))) (node (node (node (lf 13221666949) (lf 3408215) (lf 13221666949) (lf 13221666949)) (node (lf 12953460905) (lf 8265006121918684200988) (lf 12953460905) (lf 12953460905)) (node (lf 1827023) (lf 135804585902174) (lf 1827023) (lf 1827023)) (lf 2105577)) (node (node (lf 10671546515) (lf 1135014318682636312) (lf 10671546515) (lf 10671546515)) (node (lf 16711688377) (lf 8412616109902717845544) (lf 16711688377) (lf 16711688377)) (node (lf 16711753881) (lf 999895884635029530) (lf 16711753881) (lf 16711753881)) (lf 13872528070710259515448)) (node (node (lf 10805829787) (lf 954870335466537012) (lf 10805829787) (lf 10805829787)) (node (lf 9298023808193998979228) (lf 9297996781644673400884) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 123710025212065) (lf 936852087592419364) (lf 123710025212065) (lf 123710025212065)) (lf 70927023841345)) (node (node (lf 11342766215) (lf 7084252369413516525592) (lf 11342766215) (lf 11342766215)) (node (lf 7822338331541218279556) (lf 10737836074) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731139051561) (lf 1071978768916922462) (lf 57731139051561) (lf 57731139051561)) (lf 3375401))) (node (node (node (lf 1188989886728962054) (lf 3359079) (lf 1188989886728962054) (lf 1188989886728962054)) (node (lf 93091568007182266614972436) (lf 9150548916650155622428) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 64327135043605) (lf 8117261028144852451348) (lf 64327135043605) (lf 64327135043605)) (lf 811091)) (node (node (lf 32437673615379) (lf 1135014318951071772) (lf 32437673615379) (lf 32437673615379)) (node (lf 9224227824150620029082) (lf 9150368781461153497132) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14967070875) (lf 9445732849527552720922) (lf 14967070875) (lf 14967070875)) (lf 16980598971)) (node (node (lf 123705863954585) (lf 1144021520219095098) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819325103) (lf 9150593972437638709312) (lf 12819325103) (lf 12819325103)) (node (lf 15504023779) (lf 127555160834090) (lf 15504023779) (lf 15504023779)) (lf 141304224751809)) (node (node (lf 128104984289445) (lf 9297870667660967264284) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729259987013) (lf 96768029515812) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835899561) (lf 999913479639646276) (lf 136904835899561) (lf 136904835899561)) (lf 3391797))) (node (node (node (lf 10403094675) (lf 3375481) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123072213014) (lf 9372062967922403770396) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 121510330671253) (lf 1044931880506163220) (lf 121510330671253) (lf 121510330671253)) (lf 8389599349)) (node (node (lf 1286173) (lf 878307491728326696) (lf 1286173) (lf 1286173)) (node (lf 68723839311925) (lf 8265042159511796252716) (lf 68723839311925) (lf 68723839311925)) (node (lf 9298167940976811344076) (lf 130853696176238) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304224768189)) (node (node (lf 1351717) (lf 1135017070347386952) (lf 1351717) (lf 1351717)) (node (lf 106115691323553) (lf 9372062992111659581512) (lf 106115691323553) (lf 106115691323553)) (node (lf 16443580645) (lf 1153043558988234794) (lf 16443580645) (lf 16443580645)) (lf 3547567)) (node (node (lf 10994736881380184383522) (lf 7084324429206577840156) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 876635) (lf 108863665078342) (lf 876635) (lf 876635)) (node (lf 16980467941) (lf 1153043564357222494) (lf 16980467941) (lf 16980467941)) (lf 3522875)))) (node (node (node (node (lf 1106053) (lf 3162443) (lf 1106053) (lf 1106053)) (node (lf 16040468655) (lf 9150395794262824747036) (lf 16040468655) (lf 16040468655)) (node (lf 14832738501) (lf 114362364092484) (lf 14832738501) (lf 14832738501)) (lf 17114718383)) (node (node (lf 6641530511650192507012) (lf 3539327) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8120639541) (lf 8486276985408123666472) (lf 8120639541) (lf 8120639541)) (node (lf 16711868617) (lf 846764701211131930) (lf 16711868617) (lf 16711868617)) (lf 9298276040562678857908)) (node (node (lf 121508719763613) (lf 1135014320024813612) (lf 121508719763613) (lf 121508719763613)) (node (lf 139101174472885) (lf 8486529189186280128556) (lf 139101174472885) (lf 139101174472885)) (node (lf 8265145767599913156766) (lf 882795691481841700) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 115457101795695841518534718)) (node (node (lf 6641602578041397330052) (lf 1144037463741677664) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1614019) (lf 84665818234906) (lf 1614019) (lf 1614019)) (node (lf 9076843046387410583718) (lf 1071965574777389126) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3277083))) (node (node (node (lf 581639) (lf 3178845) (lf 581639) (lf 581639)) (node (lf 483379) (lf 8412616103305648078876) (lf 483379) (lf 483379)) (node (lf 15101206729) (lf 130855843250227) (lf 15101206729) (lf 15101206729)) (lf 2105521)) (node (node (lf 7895918115861830975622) (lf 878296495806578716) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9150449853405299277976) (lf 9371846801737359360040) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1117010369560772760) (lf 936852086921330714) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 16712114409)) (node (node (lf 12819112095) (lf 1035935128759353396) (lf 12819112095) (lf 12819112095)) (node (lf 4362592287) (lf 9298023806540972556346) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490593) (lf 936857585150640164) (lf 141302345490593) (lf 141302345490593)) (lf 70926889590881)) (node (node (lf 11745419399) (lf 8265042148516679974936) (lf 11745419399) (lf 11745419399)) (node (lf 56630687899719) (lf 103364830920755) (lf 56630687899719) (lf 56630687899719)) (node (lf 13282196222757367775272) (lf 7305793462074738245692) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3195179))) (node (node (node (lf 11745353863) (lf 3309929) (lf 11745353863) (lf 11745353863)) (node (lf 134702591025317) (lf 8486511165991677591580) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308438262509764628) (lf 114359947919380) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 2007267)) (node (node (lf 10404369013426501156891) (lf 878296495940796446) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 35738222026805) (lf 9297969755648862617644) (lf 35738222026805) (lf 35738222026805)) (node (lf 1810525) (lf 11812470826) (lf 1810525) (lf 1810525)) (lf 16846250171)) (node (node (lf 123708011454621) (lf 1008913531800387648) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114325167) (lf 9298113886230101524552) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 114361826246698) (lf 1876069) (lf 1876069)) (lf 17249018049)) (node (node (lf 8560118009301034123428) (lf 6862945485923151052828) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13490512069) (lf 11811577898) (lf 13490512069) (lf 13490512069)) (node (lf 9150634525732254580904) (lf 990906280519106630) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3522869))) (node (node (node (lf 1220629) (lf 3473785) (lf 1220629) (lf 1220629)) (node (lf 1515671) (lf 7379472335485979164702) (lf 1515671) (lf 1515671)) (node (lf 52232641470535) (lf 8117414150532183326740) (lf 52232641470535) (lf 52232641470535)) (lf 8389566565)) (node (node (lf 4093878299) (lf 1026927928699289640) (lf 4093878299) (lf 4093878299)) (node (lf 33538661785629) (lf 9371846803936382615596) (lf 33538661785629) (lf 33538661785629)) (node (lf 9298154428528259072156) (lf 1044938478381236284) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 17249050869)) (node (node (lf 55528894308389) (lf 1008922877850550356) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557105825) (lf 9372063005305799114848) (lf 106115557105825) (lf 106115557105825)) (node (lf 16443547813) (lf 990895283926433852) (lf 16443547813) (lf 16443547813)) (lf 3326217)) (node (node (lf 3020251173) (lf 8412490002516081475612) (lf 3020251173) (lf 3020251173)) (node (lf 1794253) (lf 13960085623) (lf 1794253) (lf 1794253)) (node (lf 2072781) (lf 9445732885811436437596) (lf 2072781) (lf 2072781)) (lf 3440961)))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 1204359) (lf 1204359)) (node (lf 106114751783085) (lf 7822257242551085383708) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449731143) (lf 114362497417267) (lf 7449731143) (lf 7449731143)) (lf 2105583)) (node (node (lf 7822230220957683957892) (lf 878300893584719896) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8120639529) (lf 7379481348182792060968) (lf 8120639529) (lf 8120639529)) (node (lf 16711950549) (lf 1044923084815794202) (lf 16711950549) (lf 16711950549)) (lf 974935)) (node (node (lf 990895282853224602) (lf 1008913530592428078) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 103915996946589) (lf 9298194935630231552044) (lf 103915996946589) (lf 103915996946589)) (node (lf 9371950412022486253726) (lf 846773497975242788) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9445881521099734106334)) (node (node (lf 8412526040113556504708) (lf 1144039662764933220) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 114359544471578) (lf 1613893) (lf 1613893)) (node (lf 66527500755045) (lf 127557308907624) (lf 66527500755045) (lf 66527500755045)) (lf 3359007))) (node (node (node (lf 13355901063) (lf 3211615) (lf 13355901063) (lf 13355901063)) (node (lf 1532083) (lf 9371846795140289593372) (lf 1532083) (lf 1532083)) (node (lf 14295916691) (lf 140751448465536) (lf 14295916691) (lf 14295916691)) (lf 15638077617)) (node (node (lf 88520954929301) (lf 878307490923020316) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638576050203) (lf 9371954888128416448552) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241869851) (lf 936857584479551514) (lf 6241869851) (lf 6241869851)) (lf 2056315)) (node (node (lf 14966579355) (lf 878307492936286266) (lf 14966579355) (lf 14966579355)) (node (lf 8523341883) (lf 9298059835337991585850) (lf 8523341883) (lf 8523341883)) (node (lf 123709890896033) (lf 1071971071530221604) (lf 123709890896033) (lf 123709890896033)) (lf 17249067261)) (node (node (lf 1384489) (lf 6420178592157042720796) (lf 1384489) (lf 1384489)) (node (lf 127008023060679) (lf 16577593504) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608659625) (lf 990906279848017980) (lf 128108608659625) (lf 128108608659625)) (lf 3326251))) (node (node (node (lf 13825851526) (lf 3309935) (lf 13825851526) (lf 13825851526)) (node (lf 134702322458773) (lf 8486529180390187106332) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510330785941) (lf 96766955700244) (lf 121510330785941) (lf 121510330785941)) (lf 2023603)) (node (node (lf 120407194837147) (lf 1008913529518686238) (lf 120407194837147) (lf 120407194837147)) (node (lf 33539064504365) (lf 8412553061706957799468) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725718556749) (lf 130852622024746) (lf 68725718556749) (lf 68725718556749)) (lf 70926889558109)) (node (node (lf 8265006124671624773784) (lf 1135014321366990912) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1441187619047702584) (lf 9371954905720602493000) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 64328477483045) (lf 1071964470836232234) (lf 64328477483045) (lf 64328477483045)) (lf 3162371)) (node (node (lf 1044936280432255140) (lf 8412471988117571960860) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 15638012101) (lf 13959618602) (lf 15638012101) (lf 15638012101)) (node (lf 7449960491) (lf 1153035867104739398) (lf 7449960491) (lf 7449960491)) (lf 3473719))) (node (node (node (lf 46732801155093) (lf 3219847) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466519) (lf 9150359766565317345310) (lf 1466519) (lf 1466519)) (node (lf 14967038163) (lf 936857584076898324) (lf 14967038163) (lf 14967038163)) (lf 7852564533)) (node (node (lf 6241361941) (lf 1144021519011135528) (lf 6241361941) (lf 6241361941)) (node (lf 106115557187765) (lf 9150539918246993887276) (lf 106115557187765) (lf 106115557187765)) (node (lf 53332690001951) (lf 114362498154566) (lf 53332690001951) (lf 53332690001951)) (lf 17249050813)) (node (node (lf 10773348927599370608674) (lf 1135023667417153620) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 141300197695649) (lf 9371981942711529554020) (lf 141300197695649) (lf 141300197695649)) (node (lf 1892455) (lf 1153024870512066620) (lf 1892455) (lf 1892455)) (lf 3260685)) (node (node (lf 103915728511141) (lf 6862972507520915324956) (lf 103915728511141) (lf 103915728511141)) (node (lf 1925327) (lf 135804585640030) (lf 1925327) (lf 1925327)) (lf 16980418733) (lf 3178821)))) (node (node (node (node (lf 1597587) (lf 3424597) (lf 1597587) (lf 1597587)) (node (lf 12953460911) (lf 9150422815860589019164) (lf 12953460911) (lf 12953460911)) (node (lf 1712335) (lf 120960238452787) (lf 1712335) (lf 1712335)) (lf 16040927409)) (node (node (lf 5838675991) (lf 1008913529116033048) (lf 5838675991) (lf 5838675991)) (node (lf 12416622745) (lf 9150422822457658785832) (lf 12416622745) (lf 12416622745)) (node (lf 16711852185) (lf 846773497304154138) (lf 16711852185) (lf 16711852185)) (lf 2023639)) (node (node (lf 52228882915351) (lf 1144021519413788718) (lf 52228882915351) (lf 52228882915351)) (node (lf 7084401006900703232156) (lf 9150485876150976970798) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 193522637217886) (lf 999895885306118180) (lf 193522637217886) (lf 193522637217886)) (lf 9408965512754617893054)) (node (node (lf 6912548903) (lf 1135043458626453624) (lf 6912548903) (lf 6912548903)) (node (lf 11953940561512800755778) (lf 1112511164086730778) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 66527500754985) (lf 1044956071641022556) (lf 66527500754985) (lf 66527500754985)) (lf 3178789))) (node (node (node (lf 335897) (lf 3440993) (lf 335897) (lf 335897)) (node (lf 33538930286613) (lf 9150539909450900865052) (lf 33538930286613) (lf 33538930286613)) (node (lf 8043744303020015894674) (lf 792718206744870932) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 958547)) (node (node (lf 12416458905) (lf 1008913529384468508) (lf 12416458905) (lf 12416458905)) (node (lf 105016045559963) (lf 9371972902526925963304) (lf 105016045559963) (lf 105016045559963)) (node (lf 16846135515) (lf 1071971070859132954) (lf 16846135515) (lf 16846135515)) (lf 8523833403)) (node (node (lf 88521357631641) (lf 1026927929907249210) (lf 88521357631641) (lf 88521357631641)) (node (lf 12953575611) (lf 9298194943326812946490) (lf 12953575611) (lf 12953575611)) (node (lf 17248821409) (lf 108863462883370) (lf 17248821409) (lf 17248821409)) (lf 141304358969537)) (node (node (lf 97318121824421) (lf 7895918118056491204636) (lf 97318121824421) (lf 97318121824421)) (node (lf 7896134315035445444742) (lf 127554087092275) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835915977) (lf 1153035866433650748) (lf 136904835915977) (lf 136904835915977)) (lf 3408175))) (node (node (node (lf 1812111379) (lf 3473779) (lf 1812111379) (lf 1812111379)) (node (lf 9002839869819446395028) (lf 9150620974244193681436) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443416773) (lf 891809493175287828) (lf 16443416773) (lf 16443416773)) (lf 1859795)) (node (node (lf 981871590655615122) (lf 1144021518340046878) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 68723570860077) (lf 9150449846254446313516) (lf 68723570860077) (lf 68723570860077)) (node (lf 105181121517887267174711324) (lf 13960085664) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 114852675792889672658288700)) (node (node (lf 2885984291) (lf 1008916280780783688) (lf 2885984291) (lf 2885984291)) (node (lf 1441222253865304120) (lf 9150620998433449492552) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 15638241507) (lf 127557308317738) (lf 15638241507) (lf 15638241507)) (lf 3293443)) (node (node (lf 58827831877675) (lf 9371702679952213475356) (lf 58827831877675) (lf 58827831877675)) (node (lf 745549) (lf 103366106939452) (lf 745549) (lf 745549)) (node (lf 16846282987) (lf 1071977671552778332) (lf 16846282987) (lf 16846282987)) (lf 3391803))) (node (node (node (lf 10182981059645553156114) (lf 3441021) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1368215) (lf 6420241649148895789096) (lf 1368215) (lf 1368215)) (node (lf 9076798001593970114710) (lf 999913476418420756) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16712114389)) (node (node (lf 88521223397525) (lf 878307491996762156) (lf 88521223397525) (lf 88521223397525)) (node (lf 103916399665325) (lf 9150548925446248644652) (lf 103916399665325) (lf 103916399665325)) (node (lf 105784551419033653416149022) (lf 127557308776552) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 16980353213)) (node (node (lf 125906229436579) (lf 1117010368419266646) (lf 125906229436579) (lf 125906229436579)) (node (lf 9445602264933595545760) (lf 16577593395) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 108203214755541699262988326) (lf 999906881227702340) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3277077)) (node (node (lf 103365905588388) (lf 8264925057125391384604) (lf 103365905588388) (lf 103365905588388)) (node (lf 1053962173398220994) (lf 130853695766579) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 13503584176538450182222) (lf 3293509))))) (node (node (node (node (node (lf 548883) (lf 3260743) (lf 548883) (lf 548883)) (node (lf 1360147564766552102) (lf 6862999529118679597084) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 14027432133) (lf 990895284127760444) (lf 14027432133) (lf 14027432133)) (lf 17114718439)) (node (node (lf 99516071190661) (lf 3441023) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362543157) (lf 7895981175048344272936) (lf 4362543157) (lf 4362543157)) (node (lf 15101255881) (lf 8560289130689348747284) (lf 15101255881) (lf 15101255881)) (lf 16443547861)) (node (node (lf 121508719730843) (lf 1026927928967725100) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100906021021) (lf 9150593961442522431532) (lf 139100906021021) (lf 139100906021021)) (node (lf 140202833862815) (lf 1044957170078908510) (lf 140202833862815) (lf 140202833862815)) (lf 115457138711704186634747966)) (node (node (lf 99517413499013) (lf 1117015865977405536) (lf 99517413499013) (lf 99517413499013)) (node (lf 581699) (lf 114359141818388) (lf 581699) (lf 581699)) (node (lf 131407143297191) (lf 990900781484572742) (lf 131407143297191) (lf 131407143297191)) (lf 3162395))) (node (node (node (lf 13221798021) (lf 3424599) (lf 13221798021) (lf 13221798021)) (node (lf 864788446912544936) (lf 9298023790048298139676) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1958095) (lf 127557308317747) (lf 1958095) (lf 1958095)) (lf 1908945)) (node (node (lf 14429642899) (lf 1144021517937393688) (lf 14429642899) (lf 14429642899)) (node (lf 12416524441) (lf 8486403086197690269736) (lf 12416524441) (lf 12416524441)) (node (lf 1117015867253227720) (lf 1044931880908816410) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 13872496543863466164280)) (node (node (lf 105014166282395) (lf 963877534721294388) (lf 105014166282395) (lf 105014166282395)) (node (lf 1564735) (lf 7822284277342989189172) (lf 1564735) (lf 1564735)) (node (lf 15101321425) (lf 8117414159328276348964) (lf 15101321425) (lf 15101321425)) (lf 70927023808609)) (node (node (lf 15503532199) (lf 7379400274593406222360) (lf 15503532199) (lf 15503532199)) (node (lf 8412634141899923931268) (lf 16577200170) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500509225) (lf 1153043562209738846) (lf 66527500509225) (lf 66527500509225)) (lf 3457321))) (node (node (node (lf 368669) (lf 3408231) (lf 368669) (lf 368669)) (node (lf 103916265447589) (lf 9298122869240100470812) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308438262509879364) (lf 738678309751390228) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 111830139851395718072385586)) (node (node (lf 50031738707987) (lf 1144000075715338268) (lf 50031738707987) (lf 50031738707987)) (node (lf 1126003273486450842) (lf 6862999537914772619308) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14698569883) (lf 90170691239972) (lf 14698569883) (lf 14698569883)) (lf 17114816747)) (node (node (lf 123708011454623) (lf 900827140743299136) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819325087) (lf 9298167925027583557696) (lf 12819325087) (lf 12819325087)) (node (lf 15772475619) (lf 130853695766570) (lf 15772475619) (lf 15772475619)) (lf 17249050849)) (node (node (lf 128105521160357) (lf 9371657643955939688476) (lf 128105521160357) (lf 128105521160357)) (node (lf 4899528773) (lf 98418103189540) (lf 4899528773) (lf 4899528773)) (node (lf 16712016073) (lf 1044949475913433156) (lf 16712016073) (lf 16712016073)) (lf 3424565))) (node (node (node (lf 14161191059) (lf 3408249) (lf 14161191059) (lf 14161191059)) (node (lf 1515699) (lf 9372080982320913285148) (lf 1515699) (lf 1515699)) (node (lf 134705007206549) (lf 1071953478270435348) (lf 134705007206549) (lf 134705007206549)) (lf 8121131109)) (node (node (lf 1946378261) (lf 900827139132686376) (lf 1946378261) (lf 1946378261)) (node (lf 35738221912093) (lf 8486403088396713525292) (lf 35738221912093) (lf 35738221912093)) (node (lf 8265136760400524181660) (lf 140749300826240) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 16980599005)) (node (node (lf 29140078338083) (lf 1144024264971190339) (lf 29140078338083) (lf 29140078338083)) (node (lf 141300197744817) (lf 9372081006510169096264) (lf 141300197744817) (lf 141300197744817)) (node (lf 15638241477) (lf 882808892869345340) (lf 15638241477) (lf 15638241477)) (lf 3383707)) (node (node (lf 10994736881380318601250) (lf 7379472334386467536924) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 12175328519692063703106) (lf 135802975027270) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 2072805) (lf 1071984268622545000) (lf 2072805) (lf 2072805)) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 1204357) (lf 1204357)) (node (lf 16040452263) (lf 9297969746852769595420) (lf 16040452263) (lf 16040452263)) (node (lf 1679557) (lf 135803646279748) (lf 1679557) (lf 1679557)) (lf 131407411994799)) (node (node (lf 7822122132367603810436) (lf 878287699444989976) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362543145) (lf 9150359772062875484200) (lf 4362543145) (lf 4362543145)) (node (lf 14430052505) (lf 114359947968538) (lf 14430052505) (lf 14430052505)) (lf 991351)) (node (node (lf 121508719730837) (lf 1144021519279570988) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557073053) (lf 9150611975841031946284) (lf 106115557073053) (lf 106115557073053)) (node (lf 9371954918371161194654) (lf 114360215486500) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304358756543)) (node (node (lf 8412526040113757855906) (lf 1035953271707844708) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630403) (lf 96767358427162) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 1153030368070205510) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293467))) (node (node (node (lf 1237127) (lf 3195229) (lf 1237127) (lf 1237127)) (node (lf 417827) (lf 8486403079600620503068) (lf 417827) (lf 417827)) (node (lf 1008921229322191048) (lf 130855843815534) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1712305)) (node (node (lf 1253401) (lf 878297595318222876) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 8265096200508301541416) (lf 1531963) (lf 1531963)) (node (lf 1117015867118911640) (lf 8117414153830718210074) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 16712114361)) (node (node (lf 14966595743) (lf 1116999922052169780) (lf 14966595743) (lf 14966595743)) (node (lf 8523358271) (lf 8265042167208377647162) (lf 8523358271) (lf 8523358271)) (node (lf 15101305041) (lf 990906278237405220) (lf 15101305041) (lf 15101305041)) (lf 70926889590849)) (node (node (lf 15503581351) (lf 9371846792941266337816) (lf 15503581351) (lf 15503581351)) (node (lf 98530627489893313900199942) (lf 135802303807548) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257893) (lf 936856487249608764) (lf 15638257893) (lf 15638257893)) (lf 3244331))) (node (node (node (lf 13892968607) (lf 3211631) (lf 13892968607) (lf 13892968607)) (node (lf 103915996881045) (lf 9150593952646429409308) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832804051) (lf 990879888884596756) (lf 14832804051) (lf 14832804051)) (lf 2007251)) (node (node (lf 10404369013426366930962) (lf 878300893987373086) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 35738222026797) (lf 7084387488397454164012) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725987057749) (lf 13959954474) (lf 68725987057749) (lf 68725987057749)) (lf 16846119099)) (node (node (lf 123708011454617) (lf 1026927930309902400) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114325151) (lf 9371900862525073948744) (lf 17114325151) (lf 17114325151)) (node (lf 57731139264581) (lf 1044938474622779434) (lf 57731139264581) (lf 57731139264581)) (lf 141303956119745)) (node (node (lf 1044931881915957412) (lf 7379454319987958022172) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14027399367) (lf 103358119960618) (lf 14027399367) (lf 14027399367)) (node (lf 1925227) (lf 999913479773864006) (lf 1925227) (lf 1925227)) (lf 3359031))) (node (node (node (lf 29138736029715) (lf 3506553) (lf 29138736029715) (lf 29138736029715)) (node (lf 2023609) (lf 7822194193255813709854) (lf 2023609) (lf 2023609)) (node (lf 12618104422856248672278) (lf 8560136008302017871892) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8389566549)) (node (node (lf 6241361947) (lf 1035935127954047016) (lf 6241361947) (lf 6241361947)) (node (lf 68723570810925) (lf 7896161321232462676012) (lf 68723570810925) (lf 68723570810925)) (node (lf 9298167940976408625308) (lf 1071960076145508412) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304224719069)) (node (node (lf 55528894341157) (lf 1026937276360065108) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197728417) (lf 9372081019704308629600) (lf 141300197728417) (lf 141300197728417)) (node (lf 15369543845) (lf 999902483181191228) (lf 15369543845) (lf 15369543845)) (lf 3178765)) (node (node (lf 4094009387) (lf 8486276978811053899804) (lf 4094009387) (lf 4094009387)) (node (lf 1925325) (lf 16577593520) (lf 1925325) (lf 1925325)) (node (lf 2072749) (lf 9445777922907221852254) (lf 2072749) (lf 2072749)) (lf 3506497)))) (node (node (node (node (lf 1335431) (lf 3342667) (lf 1335431) (lf 1335431)) (node (lf 11879702701) (lf 8264979100320919928860) (lf 11879702701) (lf 11879702701)) (node (lf 7449862223) (lf 114362498310214) (lf 7449862223) (lf 7449862223)) (lf 1958097)) (node (node (lf 7822230220957885309060) (lf 878307490654584856) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8120639513) (lf 8412499016312405999656) (lf 8120639513) (lf 8120639513)) (node (lf 15101239449) (lf 936838892781600794) (lf 15101239449) (lf 15101239449)) (lf 2040055)) (node (node (lf 990895282651873428) (lf 1026927929101942830) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 139100905971885) (lf 9298276000423524368428) (lf 139100905971885) (lf 139100905971885)) (node (lf 1843297) (lf 882802294994272292) (lf 1843297) (lf 1843297)) (lf 9445881521099734106302)) (node (node (lf 8412526040113757855876) (lf 1117019164512288870) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 55531042054213) (lf 114361223036954) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273498697) (lf 130855843790958) (lf 57731273498697) (lf 57731273498697)) (lf 3408159))) (node (node (node (lf 13356032135) (lf 3277151) (lf 13356032135) (lf 13356032135)) (node (lf 1466531) (lf 8265096193911231774748) (lf 1466531) (lf 1466531)) (node (lf 14698602707) (lf 140754065948800) (lf 14698602707) (lf 14698602707)) (lf 17248690353)) (node (node (lf 10805780631) (lf 900827138327379996) (lf 10805780631) (lf 10805780631)) (node (lf 67623924883483) (lf 8486529186987256873000) (lf 67623924883483) (lf 67623924883483)) (node (lf 6376087579) (lf 990906277566316570) (lf 6376087579) (lf 6376087579)) (lf 8523849851)) (node (node (lf 14966579351) (lf 900827140340645946) (lf 14966579351) (lf 14966579351)) (node (lf 4228243487) (lf 9371846811632964010042) (lf 4228243487) (lf 4228243487)) (node (lf 141302345474209) (lf 1153035864823037988) (lf 141302345474209) (lf 141302345474209)) (lf 141304359002337)) (node (node (lf 7046766631) (lf 6862900449926877265948) (lf 7046766631) (lf 7046766631)) (node (lf 127007083520135) (lf 120957017227315) (lf 127007083520135) (lf 127007083520135)) (node (lf 16712016103) (lf 999913479102775356) (lf 16712016103) (lf 16712016103)) (lf 3440941))) (node (node (node (lf 13825851550) (lf 3482023) (lf 13825851550) (lf 13825851550)) (node (lf 6936804533563976614036) (lf 9150611967044938924060) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832804037) (lf 114359141744660) (lf 14832804037) (lf 14832804037)) (lf 2056419)) (node (node (lf 102815008776339) (lf 1026927928028200990) (lf 102815008776339) (lf 102815008776339)) (node (lf 33539064504349) (lf 9150422824656682041388) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725718556701) (lf 103365905481788) (lf 68725718556701) (lf 68725718556701)) (lf 70926889361469)) (node (node (lf 1008911880453079196) (lf 1144021520621748288) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 11806492703664705601592) (lf 8486529204579442917448) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 57731139018789) (lf 114362497417258) (lf 57731139018789) (lf 57731139018789)) (lf 3195139)) (node (node (lf 25841543503907) (lf 8486258964412544385052) (lf 25841543503907) (lf 25841543503907)) (node (lf 15638077641) (lf 16577593386) (lf 15638077641) (lf 15638077641)) (node (lf 1958123) (lf 9445777909713082318918) (lf 1958123) (lf 1958123)) (lf 3506487))) (node (node (node (lf 46732801187861) (lf 3375485) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564839) (lf 9297933719155262193694) (lf 1564839) (lf 1564839)) (node (lf 14430134471) (lf 8117459186528457113620) (lf 14430134471) (lf 14430134471)) (lf 7852433461)) (node (node (lf 51131384569877) (lf 878300894926897196) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115557187757) (lf 9298113870836938735660) (lf 106115557187757) (lf 106115557187757)) (node (lf 69825498701855) (lf 1153030366996463686) (lf 69825498701855) (lf 69825498701855)) (lf 16980549853)) (node (node (lf 10773348927599370633253) (lf 1144030866671910996) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 141300197630113) (lf 9298276031209849946212) (lf 141300197630113) (lf 141300197630113)) (node (lf 57731273482279) (lf 891820490170613828) (lf 57731273482279) (lf 57731273482279)) (lf 3293453)) (node (node (lf 11879686309) (lf 7379481341585722294300) (lf 11879686309) (lf 11879686309)) (node (lf 1794243) (lf 127555160834099) (lf 1794243) (lf 1794243)) (lf 1135035764260307116) (lf 3195205)))) (node (node (node (node (lf 1597603) (lf 3490133) (lf 1597603) (lf 1597603)) (node (lf 106114751766697) (lf 9297996768450533867548) (lf 106114751766697) (lf 106114751766697)) (node (lf 14966972615) (lf 135804451684444) (lf 14966972615) (lf 14966972615)) (lf 17248936145)) (node (node (lf 5838725143) (lf 1026927927625547800) (lf 5838725143) (lf 5838725143)) (node (lf 16711622837) (lf 9297996775047603634216) (lf 16711622837) (lf 16711622837)) (node (lf 16711950537) (lf 891809493577941018) (lf 16711950537) (lf 16711950537)) (lf 2039929)) (node (node (lf 1288063580369010710) (lf 878304193998700596) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 9298023808194401697964) (lf 9371846805035894243374) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 193522637217884) (lf 1044931881579905060) (lf 193522637217884) (lf 193522637217884)) (lf 2105473)) (node (node (lf 6912598055) (lf 1144050657881211000) (lf 6912598055) (lf 6912598055)) (node (lf 11953940565911115702338) (lf 1044919782925033498) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 57731273269289) (lf 1071977669405294684) (lf 57731273269289) (lf 57731273269289)) (lf 3195173))) (node (node (node (lf 598041) (lf 3490145) (lf 598041) (lf 598041)) (node (lf 33538661720085) (lf 9298113862040845713436) (lf 33538661720085) (lf 33538661720085)) (node (lf 1744981) (lf 6936669407425293664276) (lf 1744981) (lf 1744981)) (lf 958515)) (node (node (lf 828750302635278484) (lf 1026927927893983260) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 138001394393243) (lf 9150620980841263448104) (lf 138001394393243) (lf 138001394393243)) (node (lf 14832853147) (lf 1153035864151949338) (lf 14832853147) (lf 14832853147)) (lf 17114833147)) (node (node (lf 106113677910173) (lf 1035935129162006586) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575599) (lf 9298276008120105762874) (lf 12953575599) (lf 12953575599)) (node (lf 9445746397716005126304) (lf 13960085546) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 17249067233)) (node (node (lf 128104447402149) (lf 8264852999531353325596) (lf 128104447402149) (lf 128104447402149)) (node (lf 8486430125394151096454) (lf 135805256597608) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712016101) (lf 8560280145480326545468) (lf 16712016101) (lf 16712016101)) (lf 3440943))) (node (node (node (lf 1812127763) (lf 3506547) (lf 1812127763) (lf 1812127763)) (node (lf 9002857884217955877012) (lf 9298194926834138529820) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295802005) (lf 114361021661204) (lf 14295802005) (lf 14295802005)) (lf 1859763)) (node (node (lf 981886983952629915) (lf 878296496611885096) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 68723570860061) (lf 9298023798844391161900) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053766813) (lf 120958091526236) (lf 139103053766813) (lf 139103053766813)) (lf 14020088513050675216444)) (node (node (lf 2886000675) (lf 1026930679290298440) (lf 2886000675) (lf 2886000675)) (node (lf 106115691421873) (lf 9298194951023394340936) (lf 106115691421873) (lf 106115691421873)) (node (lf 128108474425541) (lf 130855843250218) (lf 128108474425541) (lf 128108474425541)) (lf 3318163)) (node (node (lf 10994520702001000833058) (lf 6420241642551826022428) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 876621) (lf 135802303938620) (lf 876621) (lf 876621)) (node (lf 1925349) (lf 1153042464845594716) (lf 1925349) (lf 1925349)) (lf 3440955))) (node (node (node (lf 99516071190675) (lf 3539325) (lf 99516071190675) (lf 99516071190675)) (node (lf 2023591) (lf 6862963506918730334248) (lf 2023591) (lf 2023591)) (node (lf 15101255893) (lf 1044949472692207636) (lf 15101255893) (lf 15101255893)) (lf 16712114357)) (node (node (lf 103914654638235) (lf 900827139401121836) (lf 103914654638235) (lf 103914654638235)) (node (lf 103916399665309) (lf 9298122878036193493036) (lf 103916399665309) (lf 103916399665309)) (node (lf 105785658228184424664121374) (lf 130855843659886) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 9445872513900345000124)) (node (node (lf 99517413531813) (lf 1135024766928781398) (lf 99517413531813) (lf 99517413531813)) (node (lf 9445602264933595480224) (lf 806234503185203220) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 108203214782563847118569510) (lf 1044942877501489220) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3375385)) (node (node (lf 1433647) (lf 8412499009715336232988) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 130853897633902) (lf 1679437) (lf 1679437)) (lf 13503516619794991923246) (lf 3342661))))))
set_option maxRecDepth 524288 in
private def p25930 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8e4035425b8466096a2c6c69b0b1937d634d8df48b231a6c2c845898d3616220e4c675039115ee34d857a8b171a6c2c5458f8d36163a1dec38f0779152e1c9854a87470e341d143a9871a0ea21d3c38d074d11f634e847c8ae30e342b8420f884e083a32ac6551d7939d61c68eb090a71d0c73a46018c0213fc428c851106f214c41b4e9581ce017474a804a9e2f0a0c05c824b011915c6013840d08c615c41d44ecb8a663b2a78ac42107f93c1e25e8f069e270e3c1e68eb09d9710347654f118a6638ac05d845b06e2054c757803104120154787c3e907e6139a42ac209050520e641c88549e1b10341c6845707513c2e2138eb89c1b008c0c8476d815e046c0a941c78fce1db20cbc2650c8e38343e8418f838e0a0a008c1970022063a107c031041e0152784c29905460232783c4bb0cc13b7676e8413082a378a782c2a30532024a3ecc2650fe61f623c4c8750f113c0e00d80929e030e3420383a49df3131409a8ef8991b33ac0778c8c8ee321d43b84c07980e30241414eff87220ff277ec38d004e0e9a77dc94d12ae1c9c4a948319062214c3fd4ef99dce0372660c0ed01f23302763c1251d8d3b8636487188f573b843d54ef78126045a162c235068e0b1277ac0f901da3242779c48d0a153bc630685109ddf08d41624eeb9dd61442161c23505853bb60ab815305460dea775c60d00ad216e42d86469dd3005c0c84ee7802a014a3cdc8410f353b9608d80568ef7218c3bd4ee390d220f23c3c7871dc321cc3fa482790d6209a76fc4810a193b766e984171b9d3b6e2048535085d3b6600e83fc9daf137c1fe4ed58d8a0b0a769c3930cc13b4605e81589d9f146426d4ecd9d6a05623bcc7e70ef13b2e22b84e6905f21d44174ec989721442763c0651c493b160328ec3898a0372760c69d0d32145275fc69d0d32142a75ec2730cbe162a3fec55703721ff41ce4ebb821a056a75cc20d00a91e36429878c8dcb1b9437886609d6f02ec22f808e9d6b0da41ba82829d6708e411b80209d630094206846507493abe095812d0505144e0ce81808a1f144c1f9850e8c170fd41fd850c8c0b182c30283fc9c871a641a48e428e331a6438c4ead8552074a755c23301060a7412d42c1846a0b02754c0bb02b53a9e0778cde9d4b14cc2754817902e0f9a160c34705811dae431876a9cd7093c0e748819cd62202722ce4504853a8e0b48d0a9d430d0c3a08380857708b406182ba9d3f08b415d4e9d9106220274dc69705521aca74cc27907013a5e0a6837e8fef21d43fb4e9581963a4e701876e9d231de43f387fe8fe31fc43f9887e8f8f21ac3e34c7380ea090a3edc8830fb5310663980ef18813a3e2dd81a69d1b186473841a7834e1632745c0bb011d3a261be8279017d15762ae86609d0f027c21884709c771a5c1548e3a9d0b1a64281871904f211f2741c0711c97392c12145c58d2e17143594e818d2e38ea73fc44f0cc13966347828d1cb139f62e48e4e9ceb1a5c15486791ce939ee1508343044a0dea73cc37b04ee072a73bc697055239d62e486b29ce71a3c3348dfb0d4e208e73588229c130cac1aa47a584ca38243d247cd891e10ba3b2c7650f99090e11582429ce31a6435f87149cdf219c40dc87b103539b6119830d05321a1412d47cf84ca1a9c3e78e6b910621923d3c8570f4d39a611a86cb0591399e11a82f7058139963f6886990d621a2731c2e11cb539863b1886e84bf08cc12f4e5f8f4e215c4364e5d84660a6412d4e5b852a1a3c115866b02d23966353824119a31f144334c47831a05a46234c6d88b6025261fcc3f01de31b2649cc930562334272bc6850dfd39563b287f098771e0c61d4e5380da02ca424c8571091394634b867b1c8e09ac3594e4f8d2e19fc14f86b29c9b01d40594e4b9c9202ca3b3c8230ece1dfc05948598ece21643234e498f8a1e02723c5450b1939163f587c590f61f12721c6cb0e3139063b387cf04c9211644188449c7f0994704877e9c7b06bc304858e9c7719e43594e398cb60a0a71bc68904b91e0e0778c4e8ec71d8c3c14e35846a1a64365866084b308cc12c425d84660972719c33103b238c635d82b9845a0ae2717c883104538b635f87169c5714cc05d810b02b5389e713807a9c5305840d94e278ff61df6429877c9c4b12fc06e4e23846a0b0c329828284af08cc12b4e21846a0b023f4c32b06b6099470487e887071a6c0d585490b150dfe1c1826906fd0dce15381d286cf0dcc1b38282909b11e41de47fd8ffa16ac3afc75f10991fe643187f89c3f0a840e9888984ee0dea239c69508e5081e10387bf84ca1efc43587d2877f0e3c1df470b8d220ce4385820711121f0642b87c083ab069c2c741cf839e09ac0ea4e1d835e15142c54e1b90e61eaa70cc29906f9385e3ba8e1590a620c23d9c75f0f65384e2eb83fc9c230e141ce81751c1f1ff43d1c8390f451eb643a87ac9c1b21ec42d480190e62002705c2650f86382644187ce9c03007c0088e009c0f1eac439876e9c0b15e45734737869e1afc39b4e0390e61e1a700c407074d37fe3b987a190c61e826fec41d00a920fe420883e9bf710c42374df989a2146a39bc6990a0e1cdc38c4df78d36069c1414df5835e16422bdc1a70b150726143822b02de0b8412041c18392070414141818a8215ea0bcc17903020082350c68f0d41) (q (ReplayFast.packedGroup 6 0x1dbc3ea8d6b0eee1ecc3b781d703ee34940ae81e10aca1d5406381e48e3b35346b580e503ae36cc20a85d5005a0e1c03781f71a4a057438e804b0eee1dbc2b287b30eaa1f540f281e1018f031c0ff8cad024a015a38ec15d03ae36cc2ea802d070e101438e8db503fe042c08081e118d632b43d7805d0eb11c766d9802d070e075c07283dd080a36d4085810118d632b47a1805d1eba002c3c680cb023601440068f0c8acb075c3bb876f0f661d540f28565080a36d4085810118d60174656456590e61f546da80c7020232b226fc3490d961c72037c06f1b5e353426f8d6a8abb15942ae4f198a8a162a2acc5591086204226fc1d701ca100c0258779070a137c6d9861910f236ec09781251e5617546db8cad096e205a26fc1d701ca100c025876f100200b41e386191b7610547ac406f9a9a3c64692815d081e075c072806f18d6042c0128db5080a012c3bb87a31eba3d6a037c06f1e3234940ae81d701ca137c1fa85cf006621e402a811b025e04940ff8db7195a078425b805d0f621e3406544df80da137a7b0c6191b75137e0378f191a4a103c1c681d701ca3d842fb842300660ff402984df1ec7049408b4f6182ba103c1c68c03180a15842b58f5d0f421dcc02584051b6a108c78383fc80df01bc6b54f5f80a600bc1414f5d8a9a159c0b981b91b7101be6d98f191a4a057420781d701ca18a46dc81b900de31ac08580251b6a101402587770f4605cc2a68f5b88be0ea2037c3c9037200b41c381d71e8605c430c8dbb082a15e41d8880310161d5c0e3806f00893d0e0eb80e50f3a1e843aa877300ba012c6568405020236d278cc40f004e15bc1d383cd1ad6103c2b780270752300c6028f551e8636d430c84051b76175478c4f478c5215ca763c385005a0f1c3b087ff0735075e7a381d71ad515c6212851083af18646dd85711b5e100c0f48c03180a35342ea81d71b6a3b1c6d9803310f2108c02a813d027e04b4095812504120a0c08b81c30496008c008818d055a18a470e801b077e12640494ec7882a00b41e38ec710063d661d885790c5236e2763c3850fee20341cd84b508863b1a0ebcdbb1a9a17542b88daf08060e14072810b020231ac656805d0c5236e40eb8879023604bc7958db70bff12dc40b87910195075e6d783cb1a9a36ec6d9802d082a17541c286291b7215e41d8880310121d5c41c81d70bfd15c67a385711e9a36ec7abcd4d1b6a1014013840f0ade0e9c0f485d51ad60f3478cc027081e15bc1d48c03180a36cc0168f191eab176c2ec8f5388a211743304f19882a0e1c20783a7078636d41c686291e9617dc6dc862d0dfe15e436183b107fa200c2128f189ea312d40674f4f8aae0f141ce85790fea20041d84f4d8c3235aa2b8c1e90ae23d0a7a5c40f0ad617dc34183a89e9315843304f479a4a07b46a64571881e300c60285db0bb235340f68d25004e15c42b7866108a60ea27a2c8010ed13d0e20780270ade17dc27183a89e8310d40354f3f80ba03ac0654f3d8d9e0b1279dc05d01953a9640e8ea49e7305740f04f378012078279ac761102d3cce25a84b3195a1fcc6db4f31878e0e6a797c00d00a53cb60f087b5102d3cae20b812f1b6d3ca61e883be9e4f03f475e4f258ede012a439c425084636dc6d984b310e53c8e1f986cf00ae082c1614f2182c20082446c7e511193c7e07a804a9e3b00941d4487b81fa21ea1cfc443073d3c5e0118f169e3720e42ff4f199b6e12cc4064ef9896a3bae02e80ce9dbf15e41d84ed58bfe3b4641c88089d8f31ac07e8cac9d7b019406e4eb19d7235aa747c40d004a11941d44e8d896e3a5205ac0b501720a0a743c421077939661068dfb884e015a441c4230066016243dc065011d16062c083be90f3108c019805290eb0dc47684873870e1f52435c4271dd5218e2128ede8ffb0f2c3fe48618e6a3a3242fc66b1cb1217634a8e868a271a4c289478381ce1e0a426c41f1099060634981808afb1a4c2be457f8d2615fa1cdc38507350e7e1c2839e87330e141cc439d870a0e72237c69508dd215e34a8dfa8d4b1a3c35246a98d1e1aa2351c68f0d451a9e34786a688e31a5423847098d221c22386c6910e191c1e348870687630e1c1d8424184560902122c22b04890ebe1c383ae908303f4763481d846a3b523f9c4251df11f963f987e48f531fcc3d447858fe61e123e8c86b0fa11f9e435881c8ec31f9c3b047b58fce1ed23c8c7e70f21203643a880c8eaf21d43ab479f90ea1e7a414c8411051207e420881e8f2721043c9484390ae210a3dcc8570f71216e43d885a906721ec43c47dd90f61f723ddc8830f751e5644187948eb3218c3ac480590c620123eac8730fa91d564398754902b21cc419464790c2191a409c85f0c8d204642e864687cf204c1f3480f90220f9a406c80f07cd1f5e40a83e68fab20341f342658fae09923e9c7d504c91f463e982648eb71f44132400b8eb6002a3abc75700151d863b0800a8ebb1d7400547598eb2002a3aac7550015069e34d81a69ca31a6c7474e2d8d3238b22e2c2a90b8938f634d8e3c8b6316c47284e478d36391a73dc7411cf5387634d8e1c83ab1a6c0ea43c1871e0f021ddc38f07751c5634c8714859308d416442c7846a0b1a38ec6990e391c5e34c8716887b0e4421e46b38d2e1aca1d2c38d07491c6e34c871a80d7) (ReplayFast.packedGroup 6 0x1a7434b84aaa013029c01047fd870a1ff2803c68b04b940162018dc68c873a7434883391fae190c72050038d6e3f1436e88331109400622c8f069fff1d943234ffd9d3a20ea7fdc3cb07923702505ca0b142e0b645284ff98fb621da7fbc023011916ce2d98e46815b003c00680ac9feb00cc4264ff381de12d40654ff19c2e1362277c7f7018d13a627483ed09dd2076070881d01b93fbe20e842e9fdb1c0c27f4d338f1e1ecc0f14d1f9a3e18bc6994ef98202389226ecef900fa0b6426e4f3f896a3cfa7f5c1ff1bf93fa609881589fcf0e6c41884d89fcb10747f1c12500a53f8601683ae9fbf06340c885bf1c9d3f7633386a09fb718247ecc1af0b153ace04e828b01661dfc3c08e2f0f8a11bc31e82428d87131406f41a980423acc0d482828d831b0436183fc9e5700941e68f2a9faf0ce43834fd58b2a06027e9c00d002e06527e8c211025a015a7e7c38d081a0ff27e6c66b0d4d3f2e35e8e9e9f9319bc26b86dc9f8f0534185837c8f6300cc3d84fc58d6e1c1a7e1c66f05220b946394fc18e6a0d343068e2c9f7f1c947dec32f06ad3eee303871a9f730cb41ab46058c0a1c5a5acc3191d552d5e04d8e4c858b034c1624aa596ae2aa4553859515492d5e5ac85a30b3a2d5a5accb5d0b322d627dbc6b10a7a12aa7dac6bf0e313b3e2598ece9e1b009c7864fb38a9a16aa7d8c76110153ebe2d5875f10113e762988f9c9e5f10940978f2e8c17182c285834f0e2d057e0af819f03c11f263d387c8903b0d1c40e4fad825e05627d5c101097e139a7d4c3fb09cd3e9e2278459180902de05e80b705053e9607784b509b13e8e07e81291d793e860f6815d00961d643b94f9f884a04bc029446383fe015a229c5db0bb2118c22986609f3b1bcc2724f0d8ade3c327cdc15d02e53e6625a880c9ed714a428645ff80ba17fa2b8c12f0ae13c6e7b583fc9d8b04d476241898d1206223ebcf1b0fad3e5e36985f69ddf1b147774f9588be0f541d24f939c1e05ca0e3c415038d3e4642a8137826e014a7c7c4c309823dea7c6c015084a014a7c5c4c307f93e26402880e8313062412c4f7988be3de23d5c7ab07393e1e23c8f810b160f027c2c81510593e0e27584e70d061b0433042b787a20ada7c0c38f07a221327bfc6cb06921c5a7bec4c9098e3dee2b0856b0cc13de61e683a49eef20143c54f758a4213927b9c4170fa92156029885500a93dc614e825a9edf0d141614f6d88aa301242ac34b10a933a6082806501c101be0378ce89ed7038436682c29ed312e4272455f874a0e9c2af8f529ecf05f40104f65896e032a7b0c53109c93d7621380529dbf105476f4f5980ca3af427680e1026620727a7cc0507f93d26218846f0892206c4124f4386921b2c1614f33804a3cae207845f07493ae600b81929b6f0e3c6db4dbb806e0a0a6dcc475087916060d18212856f10842c042b5856a0adc0cb4db78bae3c526dac77d0ee936be046868b011d35ae36282c49a9b116c0484cad88d615d41e04c058bb617643304c03831a06442b6825a80df3d0c037471d9e0e19842ed83fc838f1754406406f8e3a071c0378d6a89fb16844ec406f9b6a10140378c03180a3ccc6568423006621e41df83bd1d7201546a6811b025e04942358dbb041217546db8f2b0b16197432b85d909963d6469285171b5e13f41c28db3901a20d2656cdb51b7236cc01683c9195a3d82692c38d081e0ff2656c38700de3ccc20284150af20ec44018cad1019071e38e8d6b00de300c60281c70a663d620e3cdb91e9236cc01681c71b5e100c6924f4d882a3d3a692cdb31b7235347b08387082201bc20a85790baa0ec440187f7101a0e6c2588c6b887e14cc27341c79b6636e47a4884f1a4a06e40e38c6b1b75213e207884e9e9310440378c03180a0f2c6d785331d96115c27784bd09760e8c37b8f489c1b006c0c8484f8ade3bf204bce0d04b5024604b800f01211c7638e8f4d1b5e0e142018f5d1b6a35ac019842300de300c6028eb91eb221e479980551a9a36ec24385290a7a3cac0ff85d5078236dc6de880d0aea1c0c42786029ebb01bc6018c050a6635ac7acc033084621e402a82091d5e0dc47abc0bd02b53ade208856d0ac63ada7a6c3cd0e390e8620785610ad60e8478384ed0bca0ff2793c4c70cc11c7638e8f4307b13bfe37b86e71e0e3bfc3304f11824a3c9a75bcf0709d6139c3738e7e8e3b0f5438e4eb1868a207238eceb71a4a36cc1e18db90372071c38e4c6b8bae0e34207842707fa01bc6018c0508ae14cc27786f71e0e1584786800d1d61071e016838700de10542bc83b11006202c3c481c7008a35ac0578c6b1b6a3ccc6568405101932b62ea8d4c98d701bc6018c051d9614cc78884b1097e054c6358cad02363cee0738f3a9d6f3adc7a1c6291ad53ade2b7840f004e0ea46d983c31b723c3422f8c6b0e3a36d4202802d082a15e41d888030ee23d5c78f4873804a3ada063c401018d1ec6211805483af155c1ce40c788860e6a037c06f1a9a031c211803303ae3ac46dd41d78baa35ac211803300aa07fc0eb80e503ee349443c815d023604bc09281e11b6e32b43d88e1b096e1e343b780cb009601742028c6b021636d22dec4ab0b7a12a2063c0c70e3b3d346dd4565804e15bc1d440c79b6600b41c38d4d00de075c07285d5082a1c746d784030096))) (q (ReplayFast.packedGroup 6 0xb2412386cf07fa42de009801f03192e261148bb116fa05d400882471d5e3d7c5c58319016e05420bacb7d185a2ec486690cf0452046c757812502ea42dc07280ef01ce0c8418e86fd04922e2285bc175046208b4064878f0f6642da866d0cd219f21e43fe50cd96fa08a4026804f1d5e049416487fd0cae3f6c1e083bf091e121c246815b05fe0ab25e0c24700212e7e03280e297170fa41fa85f682eb2e7c5c6817517152ef6344825883cf08b41178bc1177a2e942ea81e707961eaa865d0cb07813d7e7578f5ea1971a740548282a16f2f245e881ed21891ff62018c2d184e2f2460a85790ff905d6117822b03da155c0ba90c4a01f100c0f8900f216d40363d9900ca193380c7a841758f5e1e840ba50c78142215284cc24f00211fc639287f08abf0f542af50838cee4262814c72f21052b1e20b902885af2b1c16b4acf81ce2b3a5abc28b16ad3e1e20f8f86a12719b4849504b896a412a098c52d02610f8e00483e29447199c5114fc785323f1a42fc22b10bd22361a0888ca1030a348405075866a41d22bec5990af93e560128f949f9b0a347e64fcb866a3f2a7e8c4271fa136e62608db89ef300947bc4f1f880a3c7a289c5990a2541fe186907ea00f0a748034b598d0a2d622e2c67b0b894316116822f218717540f24097812e004285ec5d5217943061e28edea17f1ddc2ea904ca17b08b411781ef03c931ae08084bf18d542ee37e82bc9f630f147d84f2d83da3cb22dac4430b6942e628c8fec9ea303bc7a850b7845e08ac2ab81f102e942d605a808c9ea308c41168f508af715142bd45b5846208ac07a807c8af716d42bd50b38a4a139a824c023209142c6118822f070a42c43be800aa16308c4115844300f942be117822b02e142b6204852f1fdd3dd625c8f74857b12fc08384ec824f03fc15e812701b542ae09484c501fe037281dc409207542a61a58212a14f21a43ef4dbd8a763fba3ebc4170fad35d66de862f1ae9429603f8020856f00cc15b485990b221dc36e4f8180663e02851c3fd1da70e4476950a189b6173c7cb484d806621327d8cfb11dbd406628387189eb700947ad4fa3898a3e8a79ec56720313b2e25f81011d951596207856481b3036479e4f939f260e72830c3c91dbd3ac620d9060911b050c80f4305860a3ac2383c3350d7a0ae444687069f7f019406d4f21871e00dc79047f18d6e1fc47df509f8d761b7284ec6750485323677a8c8ca13713d4815509980ee13444d44f718d1602247b850978cce168c84ac2950d45424e177816f0481424614b9014a0e30cd4838508f9c5e21da846c49d0119422e04e80b2a1131f6c3e15087833606ea842c6710485420e149866505a61aec1ab87f18fe21b6a840c66b048141fe14c907d8d0a0962088c083022136ee3358dbaa0f71aec74f5079869a1c6a83bc6b70e11078e70d8e0303c6077c1f28005019d41d635e87088c7b18f4237507385361a240c2825ca0e31af427b8708a0df0d041be4f35853e096a6ffc29f0cfe09620eecdff02e1076e0ed81dd1e69203e3fc880e82631c3c098851090a3180c42884faa0db0c3c1bf506b8df61982833c4b90836419a834c12501fe036c02b82bd0425017e02f809b0195419e291851088c712d4158904b000a118a832c3f90c213fd61c78ff49fd700ac7f550638a7610ba830c52b085d417e14e8256a04b11e4812505d87f20082106c20d0f61416e0f8804aa0b30b9c1aa4ee9801a3ba282bc41507613b5620a8ed5076141562a28588a05f10648174f459e8a0112829c0af0a2e0562828c6570e2d3aee1b68eba87c70f8400383e320960ac4827c78f209b1ecc0f2504b856203c40675049849e0632762c1031d89411e084836f064940a62ea90288b5b15b42b186608b531a7c72785ad0b5206d42a680108c03014c02a811b03fe1802822c36f06da18e23ecc22d06661f622bec19d0af9410e0b08f168afb15042be4ed989920afc76c504188161bf429a810d0bee13ac2b685631e0d3bf62038efc8ab3174c2ac501d8a4e4072231ce031c3603340ef811b08c540fe201839aa0330f5422b9018a07b10441fd85e109d940ee20c852f205d0ec601683b0a073148c217503780a6056401780311d69382e7058fc2a06b16bc70e5033824a21e2818c3ed085d3fc67f8804aa05f0f3c217502d825e21e2426c38f079a21327cec4b908223e72726c28b1c9940ae04f8856889b133c337844c9b770a343524035806a36ea814c7030bf9409e43886a6a04b12e420f850aa04710541d74f0380463c0c0ca4f1583762c9e72f86a69447168435349a9886211224d2ca23134a01cc0388b26934b26a44d249ab871e3c524d4c9a900ee26aa0cbc541032d408601984230779407e151837c9db33b640704eb9801a3ae280ec41b085d3a261518e8899a33344122501b8046024c00d81929447269450480751445406620683a2a02f107402950158cd21a92809c50720230d3c38d4e938d1e0a5c04d87d09593009c1d44ac785ce0bb416d8b2293cb2b1c16b89e1059a279216bcac705a20b5c5644c6d846608e46364ad988063032567c05d019e3a4c0254ac793c62b1c1718ace959b404456f8acd059a2b62808d011159e0b64564501185a60b945634f4989ea3d22803c089200d383e0cf820682ef383c0bb500f8f4640363bb804aa017) (q (ReplayFast.packedGroup 6 0x3d6608284bf1eb133ae0828cea9ed310242918f68a19b039c8668f24a1c731fc65d8e8d1bc1438608784e89de33bc40ba50df970e317a628c10118a105561b780ff02a94376299845b09d12ec608084bf176141a605d845b20d12b6e2098ada9ffb0e4c0b180208a373ff428d50db848e0ab286ccc5d01ce327a86bc10d09d115662e88558a1ab0a6414147d7896e1f5a869c03308460efc3d881af189543463c5877b007e01ea867c2490121433620b8adaa193109409780589de314a4097842709723bc2862c1af042542fe75a81569063031c41884d8a17b014c00a808d0532054226cc4b5088603ac26c4ecd8a7a3b32858c791019d42be34e86990a1d42a61078fd1084e08cc14c8f5ea0d3042c047503d8176042412780909e53108c7944e2d8e7238b277cc1251df1403e7b8825b0d0a13a2800c10906d609240ad849301213fae0d181cc9fc30cfc1bd4fb1867e084a7c9c75106fd3dce1a1871a88c703c42314f678b0e0f027a8c1630a951bbe37784e49e4f00cc23c83c09dcf064c00d8094873315341cc4ec7812a3a9600d8194908f216c42385129d230c540c94e8b86820c3c1bc4e259a66032270bc233046e064a708c17f05360c5412b4e0d820603826dac0a105050d161a282129a0b006c0c642118422220a5dbc423176d340e21281351dce038a677cf430a2106fe1e38d84831f06fc0c74ceb897e13b2674c7dd0eb531ae03281031fed314625f80de973f13145cf4c4b90f242a43d84c3b83fe1ec2619c3cb078e374237dcc2109ce1bec7834c2189d640042744c1d897e33a25fec0f318991e0e3c18c3b01ea32425fbc18b1ecd2fc60078e0c97c703e467c4bdb83de07c46874bcf82322e7c08a4bcd9c2e012a09bc02f026d2f261b6832490ab00c442a4bc58416015a5e1c03310f204ac42a4bb78d361a7401983c09763049406f4ba9882240f42fb4ba5974a03e407a8c4a974b33ac0798c4e974333bc07c8d04972b049425f81011c4a037c00a8b891d492e3e0258e9107352e3620180ed056242fc0254b89841604b40284787818e1e1c79f4b87818e3a4478f4b858aae05747c94b839a0603d46284b7d8d360f0238ec4110e392dee20a8fe095b712dc3ea484180223f4c3d7c21b00a91e8625985d51ee516d601690c083cf070c5e041df896a12cc65c404f846608d41914039814a02847fb402b83ce16d402781e9046208b41178403070a00ac01c81df00961e84317884117b5077e3bb876f0f661d547f581de8f43079c3178ba8807300ac0f385b5009e2dec5e78bc3174a18bc3138841201e2fda015c1e7009e07a4118822d045e0e140fc81fb15b62f345e2875d005637f40ff81df0f5e1e8401c90ae95b71ecc0f481f9179a431430b8bfc83cf2b6c2da8411009e07a41188403070a2fa40378bd103ee2f245d881e7172a03b40258fa10eee00ac3d98f0b218a30b2420c0f301da2e144208b8e96f707dc5e64adb809e07e45f445b58b6a013c0f48b7d15b62e0c317840317b603e45bd804b171e43243b74b838b6a18bc5f84adb96fa16d402781e9046208b41178403070a2edc56d804b0eee1dbc3d98755005637f40ff81df17492df602781f917122ea22dacbe917622df402781e90b6a30740378231045e100c1c280f900961ddc3b787b31c061d547a8802b171a3c2c85e8ba08b6b100c60e85b5009603e403745b5824a08c4116822f070a1ddc3b787730f661d543bd802b0b6a014c02883f303fe3c440ef8b8296fb013c0fc8b888453109409a805283cf08c4115840310822e1c63580f300fa36d4025404f96fa079c114804f046208bc1c28bdb18421074313861717ee2ff46138b8f01da30cc43c805317c600ac7d84c33883a309c5c78231045a08bc08d80c90f161d64016903b17c5309e0808125182b3b9c71241e796fa08a4027840317b62fc407c8be903ce2dee20e8231045e049443c805317c60054006802b1d8e42c421f8b8501fa3a2a0f3cb8f1ea21e343ba81e7009508a660a8b7d021a1bf4208804f046208a4116822f0456100c5bd8c21083a3b6c29a83c309d613a41fd84b1097e10fc2fb9041171e0e6c2a68bc50fea38447018047019d30860278be8982b013c5c48b7c975b0f0c6de4b8997e22e245c78f510f1620145f4840b0a763fbc313861707860f3c5fb8bfd17c615e482b4b89824a2fa420e8053002a00c430b906896fb013c5d44adb81f22eb23fec0650206008c12780948f571324793435187da0c061fd85f683cf2f6c0f78bcc809f100c31486190c5e013c61681e70a9a309c0378bd107961eac85e41e78c5e2ec430c8c2d009e18b4314839503ce1ec40ba83d906021c6c738812d1716015a180cc2700de2f446198c21079607bc3818aec83cf2ec4616822d072a07fc105806f17a230cc60a81ef10f240b4092871b184238843818ada809f18b431786190c5208c4114822f070a013c3d88b7d17620db411381750ffa06f40e18eaf00a2015c00a802b005e1d64141878b024e2e547a881e70bce0614192810d1839079e7e98b8b060239c41a84175884a04bc02b404f8c5e1864314822908060e540ff821b0412082c10e8b890a9a177c2f385e903ce30b45be8175009e0c7c1238eaf2199013e5be81ff04520e5402790cd90f230566138bd1182a17547fd85791da9013e02781251d5e) (ReplayFast.packedGroup 6 0xb3c17482e116493d5e29e8f56968f1ca45a34f9b804e3e6a7dcc2911f712b6e1c38ada906310044184e8b827e3a2a3dacbb70f6940a61949028838f0e1c0e345838ac6160a5c9c2a51725000e0138002848b19dc1224bc3866a2f0a81cc409207101a626380689e5300cc794439f88020e7a300c4170c010ad611682b487430e341d04851882e2142820c1fb208116a62c985a89f070fec7c14f898baa3e2476f4ac79dbe15e45638808a27f1b1c1fe445f804a02ec22f887aa27b13d46b7513b884e44e61078fd11ebd3d5e1ba8f56a26f0f3c7fa458382c6160c0524d6f9ade01ba831c41d20c535be3178d6ea24b00948925135880e418a899c3d7215940d63049034984f1074613513184660a6c757512f864a1b14164512d81f2416a748ce91032144ae306834d0e2d44a619f834b02b12d1e3908727168d449e10c82a11fc13fae10d8feaa24b0f4c22f8f00a0c70f4c831512386d6056a307c60f035e151a5dac4c91769448623e84aaa1bb38ac0858d4d20fe437288fcbcf0d85114e2298fcea23b08a409a8d03068b00c41a28056a073106c81c5115826a1442889c1ab0a921632813c09b0fb2409a5c9c74d0b7e1aca122c28b00ea0912423c6930a82211a508cd6703e2345a4f2c0ef17250b5e4f282d71422281c1678a0894230b8416a8a109e8307c40f68d3881a3008c1278194814b17642a54081814a03440408f40a21701541a5805297871af415c47b588462f0a053c439014e01aa067c7910f6a033a882c3f100a93b560198423077d2cc659881d91da9353608580bb1a9908e611a8239024a03f406d42378dfa435a001c237046615bc0c940018006000287ec2350472049407f80daa09716343084f9b83ee08dc119856f03293c962088db69a0713146814a27944e0b645084b8d880607bc0258b8d0ede0014701904a9ceb07bc7924e0d880a100c6e14bb580ca0afc7064bb3976613aa2a3c5470b152ece23f84ec857b0d3c441406988ee01a20f2c1e50c520af41c38bb3176a33f476f88031f3601bc73a8cf9080a43f40e38cce9f3733f476f88030f3e0af42078f5b0a9a15bc66581b903e23e6c66750fd896612d467d8ec5191d3e562078f9483cb0af41c383ab0bf233c41e3840321fa008c0fb8ccf0c5233f41ec81d50af23b7c573880303de1fdc0e3806f03ca44140818cf9096a323a87ed115199507560ea905507060642830c1eb1e71403e36286fe8bfb17f44044e75881e0e3408786fd1cea119474783a107e613b26a7c56f081e3d6a5fec161012d2d7e34983b080d301a46a74b41853a403a305cf430a2916d609a8058857b18a415e83ab0bf2182c67e85790b6a200c3b887f718662d7c201839d0a9a33f41ca83d9199e18b46808b4100de2ff47c8c1ef00952d7e62680c719f1182e15e860b1e1a33c2305c629057a0e1c6788bb3176a33f467c838d081e159476f84051006333c0e38f55096212cc1fe842519f50fd61fa852108ea182a5aec4251f212d060fb86fd22122e2c2ec88410b12393c5ae8b5f154a1cbc1128b409b7301a46dc42bd9996444c15e4ec788223b1a15ecccb19e2442c62682bd19f23c7c3b788011dbe18a467e4edf805a418215ecc4d005a0e1c20684571e7a33f41e481b91dbe200c3cf911d0dfa0af4647805d21fa1d5a88ecc4d00de08fc87e8170a23701747d05119881e0f542b383a2958f20e45635117900e20dc27d511183d6444288accf1222718a467e8faf878e155c2bc81b91f5e16d25cfc135173d44461588d12a0af3ebc82b4f45879200b40dc8f451dbd43de14a81baa1cb301488450c383da357a827c3f301c53dde076905a9e5b10146ed4d4b896e3ddc79d4d298baa0574796490791ee05b44834d1382ba430a686c4b701d20ac40ae85d503d6413c7754b0d961a07c40f78d0c961b348c0f68d4a826f109409b4a8b961a2a2c2ce8b0e82ef075c2ab8176995f039c657407980f2344c0f78d28a0d7049487b4c3f987e03b407c8c44a0a71bf420882bd09263b1a2fec8390bf93b1e37e90e48dd71bac8354a25944a29443928a529c73194c71c4bdb97b601ba26cc0e3022d0c76084824f06390796127802309b1032606480cd000a0f940f24a3b93a228ec2ce8a3c9a9f113c21e41bd838606f414144d9873a0e6c2a6843f1d8d01ee17c80e280f307b40f88d4e8077031c3fd8e150efa110c3c3805d09b2046c829807a800305c4000803b00f143fe87f804a819f033c00281e4a16712e408590b2a21f100c886c0f9179a2e9e36b8ece97472e8c0f68ba6a217332c0f68cce9fe7016c7f951098dfa10442fb51078dfa2ea25fecbfd00dd33be6778d02a18f431c0295105873a0e6c2a6843f004607d4127810f1d8d440e0dc8f9aa203024c86ac23321a943fe400876ea1fb057466750fb9d3a1c2287cc3c71ba9375e1e58dd6a1ef03fc0a850f581f203b465b49a7939e00f44d34b95972a309a792c7a101f23c925cac3e917293c5e07e8f1683cf07d40f34fad82ea082c294812f215e3e7c01884251f593c5614a8f149f5b02dc7af83711f59375e1e38dd69d5314ec75450f382164372878c535081213aa877c249050543b629990d69e2f019478b50eb81e6012a874c43f10f5203e258880e83c70ac407681e31e49439e2728e7f88b239fa872c4bf020e13aa635c24f18d5)))) (q (q (ReplayFast.packedGroup 6 0x2bcc6fc844d0fce20f240ccb15008e297a19cc4e90b3a0ce45318047162d0ce64de8a3d14ca293c500844d067243ec40c49bd85e62c6456285fb17411ef64de8a490b3e16745188b1d16ca2d2c5a98ae916c6134c19c85fb0cde1ef2524ca490b4e2c4c541c04714b92926517804715cd26f632989bd13ae011c54649bd8b362a5455189cf15562ab45418aa1067217ec26886650f7b0bcc8014653951e069602389d881af2ebc14e833d058638e43de8379149226f471080d70c96096c0438f210466194c0de901f034a06cc04bc2230c66188482a809697bb397c3504baf853a0cf43de821d06f129263c88eaa937b0a7419e82c31c42192c4de825a938f2ee407c8bae8f7b02ec3de49bd9d7a0fcc1fb83ed164926b64d689bd148613e452949bd89ee13d452449ad937e26f427989c690c700c480b47ff8062082402847bd853a0cf412d87918c960b0a3b6c03100a10ae64f589f3099e27a2102c48f077e11f20ebc29d017d06960b08e2283432fdc5de418f810e42920b3c1a5034101f619881d9040a0ae43ee87bc805f01bc0178d6719ae101c831402f80de00bc1e586271ae100be3b6802f1a2a335c29d81671ada100403e8d6f0a32189c6b881cf0372075c55187f5079e200430b8862805f01f46b781671ada335c29d841d17be2f740178c5901761e4421f9101025a04ac3158d750a321ffc6b8818f07ae2a8c01e89ac8fff335c29d807d1ade102c30b902f1ae636f46b4479180fa35bc0b38d6d19ae14ec3ff840109663f9c28c876d8c5635d2017c76d00fa35bc0b38d6d19ae14ec3ff841d080212cc5ef8bdd00da2e1c221811703d23f9c7f181250a32003400b8031005e35d43188ecd017a0dcc601476d80fa35bc0b38d6d19ae14ec3ff841d080212cc5ef8bdd0f2231642218fe70eda146464e8d751fc60494018802f217d1e4603e8d6f02ce35b466b853b0ffe10042598bdf17ba02ec754802302a6046c092812b193a1e4421f903f1fce1fd428c8e03100235d406586311d6a016c6b8820f1e42218e6b98edf1ad11e4601181671ada100403e8d6f09660e1466b8bdf0122023c854805b1ae63d9420b8791102e175469c47ff82ce35b466b80e501de03d464e8c59017604940a9416780de102466b85351fde0f3c66b8dab1ad101f60378cd7083601f46b688631db501f666b8f9f002e00340ba81ad205a35a409b812f02ce359c03e84031ed214ac20d8fa3193a2f7c5ee80ef017644a40ac91011d9a4354893843f07361ffc3bc804b03d2063431386171a2a35c47d78d7282cf01f4892806e80fb31640378cd708363a3c03e8cd7087e110c78d8d6c80fb335c7cf8017001a05d40d68137025e44dc6b48403005a3da41c2852b17be2f7481f87fb0ffe1df43bc8cef193a389c02e80e7015e1d8403e804b02b23b3411d816703d2449c0c68d1499df335c097852b083613146774f69878e44dc6b4476d88060e6c3fa8e03018212d47138f3b022e1db27a7c60d042517762ee83fc90c7335c29184b9025e05d483388631f823da278dcf69025e419c7e081749b5714d4205841d1fde0f0c30b8d731b563a3e89a8d669b57189c6b88edf10061fdc3158d7508162f7c5ee903f087e36f46b784b91b55384e201839c9b7b2b1c69c4dab88ca3da26d3c40101d536860bf8b0a9b330a9c2e5821b03a506860d080208d8f1b1c38a4d8f821e441a118c38508021e82117c22f04621d823dfc7bf0405360e2138e1281d703ac01d45378a6e1bcc2744d498e1e0d2c2884d2187de3ea232bc65d0cae132a673c297211532ae0508507027531a62d28c0182da347a592ce21058601942648f1a8bcb0e347c78f4e883310646cc44658dce178437b90a2883311946d084090832369c2918dbd18d240e46738b252165119620c8da708ca44dc6c744658832369c2938cab0832369c20d85e51b0611946de8c6918020f1c673812f01763e7c0ba8153220205640068017021210fc04591271aea40fc3ff87790096416c0f4818d1a4132ae20c8da71b7a31a467380ef1f4632aa2f2cd991b7a449463444658832369c6de8c69080610146c18da11b32119474784b908363da42f28fce883336646a48d8f08320f3c0198ed50f62442c30490c49b53033c40b4d499b323e2c1eb8da919ce36f463491251b060f1c20180bb08260e1c30b8dab1dbe3ebc4018d210fee008c81f843f10f632ac25b8d48a28b393c257510182b2014c02b8015001a06b40179129220139161a0837a9b7b339c7228d831b32101c6de8d991c8a0f4c6c14fbd87a64072713c05d01ce389c81f4e4599ce3ef46d085331b3210246139133207645146558da91b1e185c6d58edf10061dc43fb840301ce40fc025843f228e12c4273810d1c89451e20a83851a933e246a45145878e363c8a1c53b205d3ef67c583c3018e36643fa880107ae0f3c6d48d8f1dbe185c6d54f8b99ce366429d840b1fdd3dd622c8f749c8b35d40f78d488abf0e347c5855e96472c8c2864b25825e05d424088631647143c261912a96170a6c83e435d84660a6c141435986ba09841ac4b018e7644aa57dc2871c8a3ef2530c9dd0b3e2982176cafb05aa0bbc1768a1e95f72bec50382f316492bee16e82db141d29e617782dd164529c65388afb14e613e45854a71960229c42798a78960313d427b8b00a283) (q (ReplayFast.packedGroup 6 0x20c12a822500fa035c04b86291b7e01e4446863700dd01e668f8fbf196203bc4e780791549025e32486850d12286c17982230106095403f822500fa035c14e8233012e2af486a8abf034b06940704abf8d0a1a2450d82f304aa01f406b80830446089404b80bb1919025e04b8aa50c5201e2179c225043a088c82f8ac105e528c65158a310e5a28ca50dc29d14361a247b886850446020c5d44aa580822722541c9e9142a0b7451f4a6189f240aa4e7c9cf145a05ac4f34a2f946a1c845184a1b957e2d040a780be903332540768cec8f7b206416e8a1d13ea1ef44e648199392277c4f887bd83361f9a2cfcc9519a633b4158859e8f2330cc6e3459f83de278a03ec59300fa0ce63a68e4e834b0fcc42a40979466284c16e89e680fb089406b8f71053a167c10e822300fa1a2412d8eab1586025c316888d1f7e0ce455285e70c3202ec80f8c8d0686069424787910b1506967df8c8d1aea123c28789ad034a35946f68cc5171a37c23c8cfbf0176123c646850f135a324c52f458b8a1e26b46b745458b3a274a19cc689053a096c2c980bb0a8a407c13b858a834b13a40368fbf05b626b42ce833910321aec50d40979586069403e86891d560a7412d80d7043a088c2cf82251ee208cc5308701012e28bc3c8871f0e921ef2517c3b904f60d041b28fbf1d6e32321dcca2f0b36169c4eb409795860a7403e868904b606940c5817d0b263dc42a283b91506069403e869b053a1a2412d807f031605f4112809694c32b0c0d2807d0d123aac14e825b00fe062c0be82230b3e08942c98f7114c21a6c2a283b91506025e86a80bb203e3c8404b4a8384ee2a0a1dcc1b10b1a0ee42534a6194c20d0c3a08790945f273c2ce8a2e9587069403e8689053a096c03f80d7043a3dc4119814f0ea2407c446827b06862b52530ca611586011c5764ac38b36169c5614a6194c228d256ac48b0ac6177c2f38ac907e6015a564c43d0da2198203ec0d7034a0874111859f044a01f47b882331dd22b2404380830322058456b8ae715aa12842c98a8b22260e0c210848b07792b561118af3160628640238ad496071c9c2c986bd160627544ff8a39052a167433486a514aa21941c18e9d0bf23f5a581cb03111a0142581c37706ce1d2427489c695e72c0c0238a4a95cf2c440238a5a95af1a641a190d49593088c0d282251dd208740288ac18286075a55fc149017d2ae63968dec950701fc7fe818f071e16321dbc3b71bf6163a2cfc21d0b3d06be19f869b035e43522cfc29d01ae069403e8a9504462a0c344825b00fe3dc455c89f115ea242c5fb859f09422a9458384d100621a2412d89f1157a301c2f38ad6957b0d041b28fbf1919167e4858225151e0a74344825b0b262ba42cf8b13137a186478c4a5d946227642cf8a5c95732a541128ab9008e28c455dc04113b12ae60d285931ee21ec42b28aaa956f223402b4aab8c5e0f62552c5e709d12a0e5418b0e952b0a740a48083017d2a0e0238a568e171924329c0bb04b501f61128223034a01f4316888d203e0cfc2a682f39dd2014203ec54d01ae3dc414e814f06ca05241bb822305e6087405d825b1cda2d04324864f0c96193432984a721aa2a94317807c885703cc61f42f3834a0d942a6829d05e6192c5fe8e3885e7123c385842b043a050c0d280d702920fb406f837706ca153477481490286053c06b829d0176096c7368b410c9243540b08e290322009c179470b829206941bb814306ca053c2a6859301ae3dc414e8ac9044608747748bf101b62a0c05d825b1cda2d04324864f0c96193486a8e290ca61c2c24782f30c460f3c2c442f38b260f642c38717152a168c03782db85b627344ed82dd13910b6e2878cc114e20bcc16d8a9e952b2a5458b8a63167e0b6c0374a95952a2a6e28789ad13e2287416e8d6e952b01bc1798ad68e1710bc03e84a68ca716942d0865280fb066454b807d0b0e1c5c38585a315462aac39684d31bbd1c2e5a58b5316c62d9426887231bbd01f62c9858908fa17e430384f10e162d8c58e8b3316ca2ba435b82f300f91c2e2d18aa315562a54556872d0e152a5e4e785a314612a0e05d8a8295172adc5524a83844639b45c54a5984b6193c03549ef8b0e0f620d2c29d04b21934324905f010641fc6ff8bbd0b26035c1198ae721aa0d9c1a1833f13de2a2c2c581a514b22ce452a8b7116e62dd416d87211ae9296652c859d1536275454b8abb157a1aec16d819f0bf601f252ccb3b16f22ae452b8b2116ee1aec16d85fb033a01f20d2ca591aea2a0c2cc859503492a0e54185a315821c845614ab7956e165c2d285a1157d2ade55b859b0b3e2ae255bcab70b4e2dc2545c29d0b2607424f7c29d0b26074482f808300fe0d0406d829d04b2193483f8dff177a164c7b889ef0b1718642c549ef86ca088c54589ef175232324f7c9f10b2a27ba573d05f04ee2b9a56bcb1713e20b7c56b4ae7817618b480f4ac594ba16644ec4a5f942e28743938a2094b3296416e82f3139a168c50e4a5994b20b6c4ed85a314c5296659e8599153d292677a89ed94b2286416e89ec937b06ac4de47918176407a06bc29d067a035c3c882589477135c269896c937b06c40c740d7867a0a741618e390062035a3f3d0f70cca2f7219cc33910321f9c51d8a5d149a19bc14a844d1cde1a923f3c2f3160a) (ReplayFast.packedGroup 6 0x111e7b88447089a19142ad89c28c8b3dc43228a1513be28fa322c55b143a298c83884cf0a35156e350888110ca287c74e9076889b29945208a2114ce1a8426786bb10ce20cc36c44479ee213a452489ad091e26cc0cd844709ee29945208a210d1e1a8414a84cf045a2194720811d1921111e7b889bb138626e426786a1072e21b4433884310361134223806d0c8a417c0b2855a9367277427b89b286d301e42a48369083116ee14e8a37149e294452986730d42286c43289ad1d3a123c7e28a2b0bf629342dd804113a516ee0bf85bb0399277e51e89df13a127b65338a4914a2220453146b193920a74516811103ae15241a0827b15ae01e4119867f04b61ef475a86b0910f27e44da89f5140a280c4ff89fd0ce613dc39190771102221c5008827213612444fd49c980f227224efc22d0d1e066c14a909510ca3a747209077023a322a3a7ca2d0222075c2a483410b162b5c03c80d70e9e00bc4e48f71150619cc4ef84e9148a27b42678ca3152a278c1588d40952b07bc6a049ed943e299c52489f3110207645318d430922143a440c72711011ef605d837e8e9f01e40178a2d0222075c06b829d13da1a2412d80bb053a2ef40c281d7145a04442a4834115ae01e41bf87bd0e9e1ac635884910a1e26b468347bd80f20dfc0b28f7101ae075c51681111506162c52e89df0f7a298c31a89da8f7b1c7c3de49df93ea280c16e89de94bb19a43378a6294b31cb43918a64949329444e284f714cd291650b8a9b14a10ee61dc8a5c89fb29142d284fc948b295c2d389d4945b2a542a483410b16035c06d80df002a0fcc02c4a1b949e285c52988818d42220483a49cf952e28b20ebc07903ae27260a78f9283af03942a4834100f2035c7b889c906fe075c7df8c8d0e9213a20ebc1d7139301e405d89c881ef03dc0178c6101d2328a07bc06f01ee03c462149c981ca2d0440c802f01e6318240cc0f9005d1c2e55784d715650fa61f483ed0a21152614e80790a91162e03c829d067e15261bc870b21a907067ae821280fb15241c183d10b2101e603e807907d206b610e805480f301e424789cf00fa0fb41ff83e9143620640e0803115ae142c1b28057135a162c0ff81ad173a2f640f1c1ef03c50d960a18341027506b619f81ad21a90b6e14e807f14b1063e327825a80fb01e425089c9044a0874111829d031e096433183651ee22ef478e907f1bfe286c40c81c100f201f406b82db0c6e1ec41ec49c9844a0874111829d031e0964331907f1bfe2ef41b28a1b1032070403c807d01ae3dc431984a105b713a4446848f0176407c1a1858b14922a0c16d8a451392285c54dc2dd13d5291653189f3140627a60b586349393143c4d68a9b099e2ae2460c72714cd1f9e5278a510b3f1c845294367915e066c45441c5806e10847b3418f82ca286c0e0807900fa3dc43f3818f111a18dc1b3838f071a23040e283d886cf063c446836501760d0440c813b00fe109403c86371392123c7b8829d06ce068478e82f38c660f620c7c62906ca02ec0c78215143620640e0807d01ae167a0c7cf7100fa070450d81650fce035c03c881906ca02ec4e489e91182123c250818f02f605841798ad70b1626b428781ef1ac527a610f81c50b3d272611289c904463ba24e4c29d03120d9405d8079143620640e0807d01ae17042cf48c1915222e45228669035e3c540ce88c085e727244f482f313bd291645788a905e622e23f3c365143620640e0807901ae3dc4250848f0176129451e87e715ae2af43378a63148a1d2480f4a45949e291453284f3157e287255eca1b038201e425284a1149e123c52287e715ae299427980d7143a02ec40c8abd157f0d042c5850f19252af60e080d7143601e42528a1d0fce2b5c53284a1149e123c52284f31ee228f405d806d203e1c7c83a8885103626a4267874914c51f9e0e08a1b00f2129446181610062063a1b2ca1b038201e403e80d71ee20a74119905f04b639b40b286490cc619fc25080bf06ca050c1bb848f016e06f40cc82230fce2af453189c3148a27c45278a1d0d76426c16e84cf211e1b7a55ecf15139a276c4e489d305ba1cb46ba47e7946e28f44e88a3f0e5a1f9a50dc81902230524088481980f2035c7b8829d103201fc0418fbf01c222341f983f707da123c1b386370c660f6478e856f17790d9e1198bb700660d9c1e04819853a02fc14e825b0d12192482f80d704660d940a18149037a088c55e41c180f201f406b829d0466039411181c11032286c82f825b15822afc5c186490d120d940de8abc9437206407280d71f7e30740a18a1a9033070403e8819029e02ec4f2c0e5168210aa0e0c0e50446035c0e080790b8218cc4468abd13ca08747b889cf1e1e015a55fc4a116812af67df80db17e2417a4f2c29d01ae18cc44689e5191a0d943ff90d493cb0394324825b1f7e2af44f28c08957b03e40768b9a89cf0fac1fb84e68383039403c80d71ee20a7411981c51616417c12c84a10c9213a455e81c0956f02ec215c42b187e03d46574a1b853a02fc07280d7053a08cc03f8abd138e069486a4367937a0d9a4e7c4a100f118d60cd8f1485e7066c87b82950cd22c9a03cc07d00f20bcc10e8cfd0c6e107455b42f3843a18d430e87b104ab33d40f28cfe80f30a7403c8652812f276c0208a3280f31a2450d82f30446))) (q (q (ReplayFast.packedGroup 6 0xc34185814f06760a7417a80870596276c45489cd13ba076439087070bf217ec4eb85af1e3226f405f454780f20c34185833b053a0bd43a882cb15ae122c1b281990942151c4ed89cd06620764719858b8fc21f0410145478d1e0a540208a13137228a4116833103b2027c3df44fd8a8e287c51f8a3314ce076452e84fd0d51151e51786650e42288435490a71c650cee03c830b06120cec55284a113cd113619f821d07010cee03c8309061a0cec54884a100822baa19dc57d00f20c2419d8a8f0afa01e418484a100822ba219dc07906120bd419d8a7f00821284568433b8c8a19bc26b875100f20c2417a82cb053a1aec19d854715261c842268fc910ee1f6c74e858a8a8f0b2c2458365150e29a404f80c30666151a19dc6bb045a1a3c33784d700f20c2416582950ca60ccc06d87df0fca21a443f833b0e421aa43588ad7091606643e8809f09422b8a358c0790612128457646a9852a169c3534653892e01e4184830d05961ac432986a88d631d4403c8309053a0d9402084a114d91aa6250804115d9194e35d87210ca63f22322c4970afa01e418482f5061a0b2c5428af515a60a5435d86b115f21c84354864501de3f2a322c6450fbd1ac624b807905ea0c24569822d0afa2bd4347875105960a7456b848b06ca06645778a6f0666036c04f8ce88d53125c03c82f506122b4c2be8af50cca0c3419d865390fa1916434859e889b29fc2268a6886cb0d0c0a785070e320d945da80be8b3f0a5425086a50d5219a433285a71699162e7e59075018213c41b2457d810e1a245c9455b86861c622a4d0c31a69151e06d811f8fc61e6c08f446f813e13d4237451f89ea030c199809f08df04843cc8797104e1f74237864101b5146e7fd879089fb21943ed8bc2885310a47ee44f78286014a253c041076d113635d80db1ff20cea0d2c27f034910d686a81a5834a1ffc09d842507690ee614e80bf049e33221b4c8631b210ae615c83b906d22c221dcc4d709a62bc21dbc3b9076e134c26789d087732ac455984d113b50ede38589d286d3134457b436387ee008219cc4bf097601aa088c50f0221063e053806b086a129a043c36915ae01e418683090616021c0a7836d02860d840c790d50d3a04465fa81111359021e14e8079061a0c245c583b9010e18941c08341067e015a043c08706d201e414e80bf07720c3418483510112094c03f8b8b04660ce413d8341067e0d8c1db840b0bee301421e848b0f990ce65fd90d4810f0da403c829d017e093c1dc81cb061a0c24044825300fe08cc2c98339010e164c13d834106c6113419f83b6889b164c1a88617081617dc2a38c051516123c21e43b79bf618e2043c59306720da414e80bf0112021c18090d501ae0e0434e84a70c560eda1dcc29d017e0224043830100f20da41af86290c5e089486a83390d362efc54583b7976e0f621dac27f10a90da603c830d06120de45c5829d06d2021c03f81a9806206a21b4cb8b06d10ece07780f518790da61b480be87531cb420c41a984ee09fc0d4437987d60fe42fb41a9835201521b4c14305750c0620783a8857700c4029418f97160fa418085108223011c53840d7829e1d441c04079853a01e4088827706f2050c06b81a30ed9059e1f5816681b70ccc15d40d7831e01e414e811104ee0de405d80d700f20a74088827706f2050c0a4814f13ca036c06f801507e6014a19dc2df213d063e14e8079022209dc1bd871f06f205240a1814f01ae3dc41d983b70772063c50a89bb146e28f44e88665212a219474e90710e8229020c7c29d00f2044413b83790292053c1dc83b707660dec0a1819901ae1d043698a5d0e3e063c4db8a21142e287419d844c831f1b4c52e8f71053a08b435d84f7137e293c52989d306661a3c14a909510ca21143ed8e9d1c821c2408e89ad1f9629140c48369031e0eac2be8a4d076a0104515418f935a13c414e847d0176063a27bc4cf09fa270c53284f70a3641c227ec4cf0da62974350842990de20fc28f43b9876e0ecc14e8079022209dc1bc81490286053c1bd80d71ee21d2450f8a3f14ba1d044f643b7853a01e40888277076e0de21d9c29d00f2044413b837907660ede33f865287670ecc14e8079022209dc1bc814902860b6c0d7876c87670a7403c811104ee0de43448652864f3b8c28e4111864e164c19c832700f2167c08841d7917e00820d0c8b7004104461938593145a04440eb85490682162c0d084fd139e0b6c1db805085b70b6c5628a5685b70b6c4ea859513ad0b6e2ce85a314a90686516855b1ee20c9c2c982db0a920d0413d858b15ae035c14e8bbd0772068402b83b3085215941ec41a1853a1a245de818b1ee208cc0d08ffd07ee0fe42478ac88b770fc483243b9864e164c516811103ae15241a0858b0772220c723459f8b260dca2adc0791cda1d243de4327864e1d2403c83270f7a39b2193ca2d0222075c2a4834115ae035c7b8829d0e9e06244e486b1064e0da2226c4f70ab50da650c89c114b628e452b8a4b09ee297444043278d622724516811103ae15241a08ad701ae3dc41b4832714be27b452c859f149d111e51b872d14790c9e7b881d7145a0444358832706d3199c3398a3c864f3dc406b807915ae1524193834103ae28b4088874f1392162c14e8189110e1ac42dd836906fe111c0bf86250399) (ReplayFast.packedGroup 6 0x7d639e80e70a1203cc072806f194214cc37e90d703ea07e45e490071d7507d62998b99172e07d420886fd1d6e0d4427546fb98421bec22786ea87771a7434d83ba8e7b039c07a8ca301ea039c3178cb68e172db45b7872f16911c1e03b82428dc31b8456f872115b91b863948725162d1b7658d8ae10e5e2c6236dc65f03f60de236cc1fb01a11ae61e389468d631b843768ed28d43127c4a3465f8dd21be4769465b8d0a096a26ec05d096a110c06387f50ff6380c3be8e1509b9194e13b826903a519160cf85fb03010816041905e8147028c102412186663a7c090879b0fc5190620383a28a8719b435c85430c8d18ee10b80548bcb1cf438b45878d76036a22ac30f06f9043e0338023021e093c22a80948afb106c26083fc8a8b442c109452587a6213a28fc62719b90efe885813a806f00dc2c383be8a13322c3178c8e89fb100c7a644e981de12d47f344a78cd2298441186a488df0a943594449849e008c77344478cd210c442d434b869636d221ac67105ca09021dcc2451c9239321d4c63b0c8211221cec3191cad0dbe414888a86bf19fc79a40ab8156402219dc21f20d90b5e1838eee84eb19bc12187cb0eca207c43f84490c821b7211ac3c7076107462ea8415102d071e20181ed170904460e38802809f051c0294003800618bc027811117a607b45e541118c52186432a804f046a18647cd8bd3181a30bc61483cb0222305c1c7804f03d23e6c56c8c0d070a18646178bd30baa197c13982330066108c7c38841184615342ef85e9082e0e7440783fc822317541d5857907b22cc2027c11100060d7c16b833b00de18a40fc8655185207447cd804f1ff60f64702836e809f0cec00181d1022218a416b806f03f2197c139827104ea08d4119838f0066108c43c88410bce177c2f4831f009e0ff47c3904501aa04ea0e8c33b000618b461a862904ce194435982710cb6044438b8c290caa0b5c03781f906be09cc0e88bcb03722a345498a8f0bf61ca453e821d15010b5e001862f05ae0dbc08882730cbe16441d4800306be18a47cd81f718523fec1ec8e048753000c088865f04e60b5c2c8836f0c5e000c1af827304ce2f2c0f286290c5a30a40e88c3517a606e4563857918462a3410b817485af0b2c001865b0ca208d4119838f08461ec410e8217159a0b5c31685e10bda3b5c37f436f800618bc60b4369884a14940978ec886c71664600435f822230bc19dc62f00050c9e20383d31fdd06961098174831f15e41e48aa680072fac31381a502222fac13982670caa2fe40e98003178e06e40c782b9879e3b520c7cbff17ca063c1e4905680072ffc139800317c20f2c201839d0fea200476f8c4b17c906965f581110ca209cc13882670a9a189c315865517f21acc0e981a5178e385c00682131bf906962a68a8b0aae0f4c5f0418f97fe15e45f241118c32185c5f540898a120d3c05487190cb211f2043c3370136390203fc56b0bc901e603c830d06120cec14e8087017e063c1af830b00fe022408882f50466069419390d505722ee2193c079031e0d7c14e8087017e093c03f830b05ea08cc5d18434831f01e4184830b053a021c05f808902220cec1868cdf05720ee40f68ccc812f170c0e740878176025c34e8485091e01e41b090d5010e41cc1b7814306da044419d857d06160c342378369094e063a0d7d0a70d4d025e04b8087017641cc14e8e3700f20dbc1b0814306da044419d857d06120c2c17a830d059611bc0d789d313b20ea44ed41af82ca41cc0d782b913d627c44f983690e5a30e486a41af864e1064274844706c619bc2678a43149e285c34a809f052a1c84116833314a62b5c0cc87d11e2a1edc27e81f3035e1512274ca5114c6287c51f8a470e4e1a3c14a809f2136299c4158ad703321f62237c36106da0c24185830d008e0ae41b1c36917e6435204bc087017641cc03c836f02860db419d857d06120c2c17a830d0596126c04b836308de011c5448a870a3e29a2237c41909d20a5402386450b4e194c53b80c308dd194e35d872d0cca29cc35390a701b519165368ae50a3e2b8a274c047160e2bf428f8a7488df2c2457f846f14ed0d8e20c836300822a6454e872d153d0d8e5978b330e5a2cd204bc097064f27144e183a9137d025e04b818f9462106204bc09715760c9c0c783a914850c9e1d48644831f199402089d30e5a13d419386a082230cec2be80870d1201e4184830b05ea0c3414e84e9200e02240be818b017e126c242836d02860d84628818f02220d8c2c58bf682230444329446f866611ba088c6990221194e01890d48c8b293c4e985a71455167e65280e718c5162e1c8838d07d613ac2344547831605f4344823317ee41741b1844a8a8b27ac50b81d913f913f65268545149d112e3688ed28677053c14e80870ea20cec0c28365844a170c1c0827703990cee1b2804706750d963a8814f053a113403c830b09fa272c1b284a113ed0d960a7849700f20c2c4fc857d14020c3450186650d52219c419881b10ca38bc17a89f50d761d44165829d017e122c03689fb0862112c1e3885d136a1b6c1b28721140913f619d857d00f20c2c17a830d059613f45318a1d13b20cc40ec8e330336162a27ec33b00f20c3417a830b0afa125c2a3864509420b2c27e859f008221945198a130fb638ca322c54700f2)) (q (ReplayFast.packedGroup 6 0x243216ec8fd05ba255226ec2cf059a23da241c897059e224a01dc471071a372c20c862908e200ec64180bb071e106487c838d00320fc41ec8899007a1ebc473403b88e2106401d800309061b9c201838f1baa0fdc1f5853309ca10fc87c839b0fea200430c86291bd63b7c6f4448388e230dc1fb83eb07263b4c37b853321cd00ee238838f1bbe00ec24180ff09ba43e45c344dd9aea07bc6b0448387ee007409280dc807711c46ef838f197e120c23880f50832100c1c78dd506da00ec1e284d58c5237a2241cd7521f21152238c62f08311156074840109b9112645a893505be25520c3c4250986177203fc40f00fd05ee0bd8187004110f671890890f7d10a61368e9887e7109c7e8820f00ae05d40928ee10cae412a1d4ca27059a0b9450f4359881a115c1e683a286af12fc792434b81fe1fca19dc01d01ba0c0c071431b9906146463e431781ce310218ac00d001e11dc21e83f307790c163a2846e85fb13042d642ef854e0d2a175c0750f7d0b9e15082251d410b8e1868749053208747f042d792361cbc48c42d1898a109488a42758cd21a9a10cc33f04320e0211ec67102d209043e49086843f0a2c038867105e2392a10ac74d1ced08166d984fe836f027472640bf8cf62d6c33f8b2b0cfa2d3c33c8b670c961aac05f89af036e2d0c16b82cb05de0b641788aed166e28d419e82c5043e29ec55682d102da0ee20dbc67f165602fc4d7828b0cfa2d3c03a86ab0d5a08ac33d8b5b0cf22d9c0db82e51f861f0c3e587651c5e207c171848916aa133c3988274817f1aac356867f165619f45a7867916ce128c2488b5516a202fc53d909b1056395410a8b43050e0cb4172820506ad085633e8b4f0cfe2cac05f8a7b0cf22d9c35586ad09462d54267849116a2198c1688f4900ee28d484d88250fba1f1441484f50a1e1a54115867b16b608540a48b1f066e08f4849826515da066c19d8aac847b0a2411e8aad1ade0cec17340bf8d561abc33d8b5b0cfe2cac33e8b4f0cf22d9c33180bf05d62d0c1a08143111a0e0416582fd05121fea17ed0930e0e2bb422a8a3485d719f45a780bf09222d4421886950cf22d9c35586ad09462d54267867f165608ac33d8b5b0cc60a1c1728205086a07243838d7515da28d4181813d166e1aec42c85511a1102fe050849116a219e45b384a316aa133c357867f1656198c3e5881f210626a451a806d027a02fa173c2f910862bb216bc67f165608ac33d8b5b16ce19bc4d780750516090c3e187cb0eca38bc3b1881f10fe0b5c171848916aa133c1d486de85c726bc337843f12ce2d4425486950862027442b84711352145c2a18413096613fc26a8db285af19fc5ab8b2a836f393c595828b04560b4408d832d05ae2d3c33e849509063a6c5aa8b510a1e2ab434a84f505c62d9c17287311f7237bc3f681b70fa10b8e14582e31d6635bc0388a3506362bb40b483550fda1f1c413863d04810b8e16582e3059a28d459b84e3201d0b5e7278b2b051619dc1dc8e4d0f021f146398fc305c22d9c5768e3b155a17d40b68b5a85a3026c04f89af09222d4210ace4f16561a5c19f82a508de3a04328864d0cfa19ec5a78215155a08640d183810506073405b809902ca0ee44d7421596b62d3c5b3833f165606d40b682d11a3e004410a8fe107020c3c22490ed146a135c03b8c8485a316647ed8b60840b0aac2518e8116aa1cc45b34189813a1e6a041cb6516860a4c1828b2b10ee21b43d382d7053a0b9c57682fd059606245ad82d116ce0bac1698a35166e020c7558e11040a192c55681650b46421c7b78b1e85a30a74165818916b60a4c5ac885b20fa28d4556816505a2168c40742fd85ce2bb41828b2b05ae0a745b28b4316aa1ccc17e8b5910b60c5c51a8aad1ee206245a78b5b09a2168c21442fd85ce2bb45b28305165621dc433883316862d543998b670ea619946ba82fd062a2cdc51a84d3213d0b9e16b8b65060a2cac43b88711caa2d0c5aa873306b20ba41738b6716b228d216bc84116aa2d0c4d78b65060a2cac43b88711caa21bc3b18733053622040bf8aed06b20a4c16582e905ae2d9c53d86850136394c12d4881860a2cac14d8b5516862d9443b88711caa1ccc1ac82cb04b21a2c257487796862d5439982930d4a199c5ad86650bce2d9a182cb6516aa2d0c3998dbb16ca2d0c5aa83050e6621c472a8358860b1ccc14982e105ca0b345768b67166e0c1458f8dbb10e2395442a42d785d20b5c5b34347813a0ee216bc2cf05ce2cdc51a80d381a60d1c16b485b862e368242ac32b06b5210e7198b36843f0a8410f837a90832ab401e89ae901f421c59b8305163d1fee1128aac81f741ec07d87930fc51f9601a83c08fc31a54132882908e5181689f86048f9b039c62247c181ce03ea090c0c302411efe14590848f7b01dc03988948f6f1a4c0cf80868f3719ac741479981361f623cbcfcd1cc202ca3c8c29906120dea3bed1130b1a0e4c01046e185b2278236ec6e10db91d3e1f990308e7b1bd412781fb208d0d2e0d1834a8bfb07ec87241f588ae43b2095c58f1c7a06c46fe40e781ce1424079806d01ca1cf40fa812b0c5e32721a8cf5f016e448a19cc703082e06a62bc85fd1dbd04ae29a86fd21ae115c87883f30c5e0fec1fb90ad0936054c0ad812b06d60ce45c8812b0006410475780290351) (ReplayFast.packedGroup 6 0x276e1a78145195527661a7901893ab02fc4b685bf072e260a4e9c38d07221a2c23449d1925201dc4b647bd8f7a2494038889a939f21fc4ab89550e4625324e6d08d0129272e4528965008623ca4e4c685108126fe4df8efa938b125c44b405980320fc402c485987ee007407088bf01b91cbe42c872f0e5226824e1c6990d7e000c76949c192ee01dc49949bf937e26343948986937f1ccc395899e937b23ac39988f08f5323ac39588f483771ea40dd49bb803e004c2df85c91d2126e62e481ce936f0d3430689b5843616024d9d01311b526be00c83f100a60154306901292cf026c496c0750f2d162e1fb867d0b1524461868e18921300f44524105820604141be906f067a2f3a483c0c30a1123de04d83b8917f141c72148b7843a16ea34dc393071e1a6a446c8f312ca264c63489309117222c446898d0e422622446c7270e5a2682445c99d133e1c8c4c3404f80320fc4027488987260e3c3048df4910f128c0218896910300f444b463d920e05a40b5892a817f0e3431e80bf1afe189c6bc487f90fe2684395898890ff1cc4392898c86930d2473446518ca22674399898890b3267c392899c8fe700ec4aa89530e421cb44ab9013129919463978731130d16ee00c91048b1b146c4a343178da216b436d41a7869a160205fc63d07260e3c2c98651017e0c5c2f785e70b761fcc2c685a30b4225840d388e68b770e4c1c6801f00260e3c4cb89911216069c478819102d6345a2c6c3170bce17bc00186510b2618f41fc83eb0726007c00983f1071e1fcc2d1858d0d321afc77f865f1cae06542dd869b8c0e16222ddc38d142224222c6c5e70bde000c01d88590e521c9c3fd858d11de261434d842d0b7618e234dc2a1003e004c17181951fd516361c9838f0d36163432f887784d6222242cc393071e266c0d388f48ff70e4c1c78951034e23923f9c5e7000600ec1c9838f131e1a6c2c4858d0c0e197c1358277132a0dec394894e862f0e3c2c983930c7a194405f83170ff6162430b87f290870e341c783d88ff7164c01d838d071e265c4cc85a70e5a25844c285e5885a0f6218bc0bf0ca2164c31e803b071a0c5c4cb86e7133223bc390872d0542266c4c28ea10a7635e218bc393071e0c5c2c445b187260e3c4c781a711d90c5e1c9838f034e181c47888f30e4223d205fc5930c7a00ec1fc83f707d60e4c1c6801f002600741c78e4f0bca16240d3858d0c0e16c430b819304d609dc74086b30bee19f405f87fb07020dec87682f7061e038404a885910860c5c4544843871e164c1c685a51086216e1ec896490b3004c00e8095071a0c5c45f48438b260e4c1c7858d0b120e342d289ef071a248c4ac88b702da135c69547fb92aa23944a789570b4a1c8c4a3849f129902fe2c98e4f0026007c0c9803b071a1fec05f89931a2e05b449840bf80761cc4392898d132a127c2d280be8ff723cc39288f48bcb164c7278697000619441c6801f002624b42f285ef0bce38ec33c865f03222424477830502d21fec4a845e58b26393c328892d00760e34009801d071e26642f2899b0e4626142518495093e2284049897112c201d41e48c708bcb19444cc85930c7a0e34421895108de0d0c32585e50c2e35e2421ce4f125a00ec1c68013003a1cc44c284a3092a2284049897100ea316a420c6990d7e3b4a413c9530b2a253a21ac923050e10d2407c3f907e20b9c150844d0c211fee1708d228ca3194430b863d0fe70e346bc47dd92c6259439089688ca318f432842d785ae2442328c38d071e36042bc8d768c7b18a431787f30bce18f440787f30bd618a430c86510cf61f723a2c74511e51f762f5862f071e0e4c2c487fb0fba209c0f7838d071e36b42bc8db0904f0e341c78d510af23552407c7f30bce17ac1c78629072618642c4801907e2203c02a467b87260e3400f80130cf5203e01d8393071a007c009821b043a1b9c33dcfdf0cf615ca3f9c38f0c520e4c30c85890076203c3f9898f104e088c11085ef12a223bc37389990b4a1cc44b0849f1309209e3148651071e0e4c30c8589101e1fcc4c7862f071a0de44138e3b132e1684419c3d912c1209e484838d003e004c0c88b0c901f18bc3fdc38d1b8d1fce31786190fe51f261ec88e68ca318a401d838d0ca230443e4861918251f261c6838f18161a6434b869b0af2265c4cd862f0e5225441b681e48ca318a400c83f10ca21ebc3e447f3871a0e3c3f985791b811fce1c68dc88dcf1b9c4cc47c9871a0e3c317851b03f20fe41f580030cbe17dc1c683930ae619ec344838f0c32162431783d90f911f7648589090b3a237a3e4c8ff11ce258c49189610b3a05a468f465183f20fe41f586290006197c2fb86190c5e007c009863d1fbe19423b2c38d071e146a328c38f07261624328474591ca1cbc47846e7932e1cbc4a84651871a0e3c1ec851b11ce258c4b0859d1b8d18f601d838d071e171411283d90a3618ee4a389630e5e259226cc3f7003a04f426c45f58176024a2eec9290e5624ca28fc0431149136e2028bcd09b500ee1c6803b19e6177401d86290a3d177620c862f0bea177401d863b0c3207946f9463b871e375c2ee83930c3216244b085791bd517d61c6838f1555032615880c886770fdc19d45dd80760e3c67b454380320fc431d44ff8d16097a27ac4870a290b7616e82cf05a6))))) (q (q (q (ReplayFast.packedGroup 6 0xa3411582450332074a10ac1cd12ea06ec01d87011116124c10a88f2848b1a4424b847f0d4e22944bf8865013a0eb44228e410e0a15fa0e6c1bb126200ec380888b051e073413b88f3048a170410a424591e62674146866b0b261a9c43387c5132617340b684a1048a229213bc03b03761c0405f85c30b96264c1cb87dc839b0a3c498818112aa00ec0dd870111160c5c13b81cc862f0a3c4cc89310376267447983630b3a067418b81690bd6243218bc9310cd63c5447941cd8302255401d81bb0e02000c44583f907ee0e441508225039a0594196838106fe09ec19e8316865b051c0a788db11ee229213bc3f907e209ac13b832d044a068c1c086110a7618e2196c26b003e00640d9804f08990a3e0dd899d00761c0444580bf07260e341c78e51051e23cc2d780410bca2592147c393071e39444798931003e004c4c98193072e168c0b689650b72347a10ac0410fb906ee0dd8215094a127c2e38499114a12344c48e4f12ea25fc49884f3013a01d4145876710ad08562df81bb132602fc4b283970a3e25d42e4849d139506ee2df8003051e1c0401d87230376260c24a8553094616fc495849f12be1254009801d113e024c10a85c9008623b210ac49512de227c03a895f017e0e3c244897b008616c41d683cb18f106ee35b803b0e4616fc14782a50e021a4405f83f907ee0fac00983f1003a19b40dd84a5093e171c24c889d091a393c4b684e512f2142c4948093086201d41968c87190a1c0c27c8a3b1912235445e85f70c323a2a0ddc03b0e460a3c0dd85410a9e25b424e867d113a085402188ea8a9f000c1478701092a154c2518495124a153c0b2816f02da240447482231371153e24a848912d6004c00e80930b7e0e4c00f838f13da23a411285c91ca225c42cb83ad1a3e31e40ca87bd11720534836454192ba12544ac41bb8d6e00ec3918003051e0a943808691017e10fc1cb895d0a9e164c2db85c912c2239c2a98923037612244ad41bb82da0a240ce80bf072e19b435b8431037615022a9c69707f20fdc009801d094619fc76986d1067a0bd47e3808f06bd15062a086911096191c322822b045a244c4918937043a0bd47f0454f817e0e5c21f866d0b7e000c34b803b002600742518e4f09122264491809312b608ac03a8431065a153c41086471352154c36b8d1f0db631ba2a7c785036d0cb611585570a9e3ffc122428f8e02060405f803b139e12544a482758b7e127c4a78197872e251a0c0c0bf00760d4c0c087010e4a273c397849f092a16fc4b28975072e264a0c0c3530076065c4d0828f133a09d44c981810b26165434d86e68303065c4d0803b051e0d4c4ce829304ea264c333832d0302211443286a6865b065c4d0803b051e19441a9899d052609d44c985a10c76121c4bf842d0cce1a3c8098f7f11b6250c196822d013e1f3c01d8393071e06642b985910e8a1b9c2e5819f0c72086c16b45a1933a02fc01d85a1072e25d4511886510e2211471781812026236c7bf89430cf611fc4bf467b8d1e027c3ec829f80760e4c1c781990b221b9c0cf83ad05ae11cc2789078830317e4306860705ae1b9c0cf818084eb00ec1a9828f032e2684328899d05260a7c13a8745008218ea337c5af0d3515ce0ce819b0dce222416b427580760e4c1c78e510dce09d40cf89b705ad09d64ce803b0c760e4c1c78e510dce166c13a866f0ae625d2337c59b0cd21a9c43288451c5e122c4bf83ad0afe21742fc89b284eb267401d863b07260e3c72886e70b361a3c452857312ea09d443884ad071e140c0448e4311b61e644a145738b860e4c1c683910d0e38d42b985eb128605940c282dd10be24c214fc28f007619441c6838f0b821792147c5bf032e264c05f829f0b92171c4798965072e0a3c4ba429f832e268414f89990d26393c498822b050e147c4b2849912ea0d8c73b848d094a192c4bf88a51602027448d8e4d0656067c71f43639262264c00f801311e6064c1b1451f9c9e264c05f801f00260f0c1cb89750cfa39dc0c9888c853f16dc34d428f893a147a12ec67d04ba393a0cbc03b0e62277433d819710fe44ac3258e7713a9097614f808b04b626ec12e41978cf6277405f84950b7e127c44489e509120d34306912b20261c6c32586b50d9613c42518e77032e234c196866f11d225c444d896b051e24e2337c39711da263c44f897b127a0a3e147819d013a0eb411687e0832f239c4ac895f1132256c49b8961051e0674337809d0d2a10c41168329032d19ee4ee80bf00b2261424a89eb0cf6127c2df89e48cf702fc24488bf2026276435a84a3093e16fc2fc867b11ce25644af895b126e181c3378431045a211c4b0467b93de0e5c33d88ec93df23a44f6c043113527ae05f85c5093e27944ec864b1ced27964b48995072e25da4c2c03b0e6202fc1c9838f10fe2454044832b12f21a544f285c51cfa172474d8e51130624a433e898504560a1c4b6819f072e2574252889d013a382a4f2c03b10fe275647589d513ca260c2dfc5eb0b7d27562e3895d13aa1274021889c93cb1534475801f0026393c34d819312520d8c4c2467b8086227a2dfc5c50b7e19ea469c8d7072e234a4f0c393071e258472888e693bf26d4303860d0dce067c16b49b5833200ec1c9838f0b221b9c0cf819d05ae1d141a689b493bb00ec32889af0e5d) (q (ReplayFast.packedGroup 6 0x22c40eb88b3117219c435d84cf072e1b7c0d0887d094a1f1c175888e828b0fac1f884d3028a10bc0738c7a828b12940a241898b1622f44e88a3b18c105163de8c60823f0fdc1f5810d09d5036e06185bf06f1035e06185bf04460de2061c03b01ae1cb406d80c3023e051444e82230292241402388bc828b05340a7888f044604860238892823f00ec06b872d01b6030c1118225023e053401e88df008e22a208fc03d11d5030e06d81810032030c78587f28187060406b803b0e5a25340618897023e24d41168297010e255c06d868f11a2026c1998121136a0ccc1168e930fbe00f44728221043623f416e8e3305ad04862fc860d0c0e0b5c70786e6823f021c0c0812112ad030e01d80d70e5a06044a6808712ae05140a588590692030a06dc03b01ae1cb40438181023e255c4a680db024314a472140db8076035c3968181023e253404389570d1e0e3c49a822d0d76036c3f981410112051430686070892252c44b82d70dce027414b8331033e1f4413287df10fa1d8c0dd8e9e81b7060408f8935045a00ec06b872d129a1a3c46883330186052c44b82970136036c16c82dd124204843bf8e41033215cc472829b02fe072a090c18900da384401e874481b7026c14b83330d7600ec34781210fbe21f474f80db0efe06ee0c481bb007e18ea0ddc03b0e5a199405f83c310621b7a0c4c2970165036e04d8333045a021c0c08957007639044da860d0c0e0b5c3db86e6818700741fb80e30302234449a86bb00761cb44a688b50892036c06187df0fc61e4c3e084d712922714090c333045a021c0c089570076277c749411f8076035c396801907e2047c02788bd027e014a08fc03b01ae1cb404383f7003a039408f821f0376222c49482f10312037409041bb828e06ea10fc33d05320bd41bd41bb81ca00741fb80dd067a06ec16486cb008e243a0ddc33d1ccd047e01d80d70e5a047c027893a823f06ec16f80870076087c4458147029e237408f88a6843f0b7c01d80d70e5a00641f883430f22013c494805303130a341c78143011222740c4897883770b7c01d80d70e5a011c4828147029e2334449811f8666030c2c3809b023d035e043818112a6267c1a180d7053206ec3c8837b12160c2c02388c2837706044a981bb0302087c4a940d78302254c06b81bb043f09dc46141bb8292228c11280fb807a23c206bc18112a6021c4cf834301ae0b2c73d837b11e20a8c01e88a281af06044a9892f009e19c406b80fb11460a2c3df8c7300da01c44b988c3005e0fe41f5838d07220c3c08684690d0e17da07dc9870302254c043899f07ee0fac00e81430292236406e88c309d6134c09089410666030c3e6806d01f504861a18e6881af06044a98087133e0d0c1fb801d0f861f6c06b88a30286052446c80dd1186161c734894081af021c4cf838f01ae026c04e88d9011225f206bc7c50302254c043899f125e0a2c1158393071e00f401f88f112c60a8473d8e510b96265c0e986930332068c3ad8919043e0cc446182f91281021e0c0803b0e0206ec44580d70e42254c090804f00761c841448243010d0a2611288f1007a228c02084a112c5090e19e892f003e004c00e837f07020bdc17c82a10546242c46188f1031a228c046816900e2314a043c03b0e4224bc35b869107ee0e4c00e838f12820cd4121837f051e0c3c46180e1010e23c41508e51101e11341c0899712320d042fd88d9018632a2043c42905b20a2418b89190336021c1c08341120e2362043c22b04d20a8c4518071210a1f0c04383091c810c5e14482d904560cfc444844d132e0a8c0ce88a300e242143e187db1c82036c184c09d11b225f4282813a851f00ec3908941048610a449782d9066a19c411586b70d220e441c7890b0612246419f8889089a265c135828505420a8c147821311e2228c3e185f9033a3a743868e4109e2027423e897c861300ec390890b1282090c1c9838f03b20c24728880f132e17ec66a4309921624bc00f801311e20634751428f850a0a84120816911e1090e497801f0026088c10e82251216063448c88f102d2076466341218376060401d80d70e42254c3808003111604841858fc71d2e0854111868906f10486090803b0e42230c147830904850a3e461837f04ef088c121c0471215073614c833d05ea0df2090c03b0e420fdc00e8147029e053446c80dd1146230c04d812112820cf417a8e2082431adc16f80db018604843f184f90f2625f43e084d708fe25ca06bc03b03761c04445818107ee0fac009801d12aa26740e6824312ea035c25088a5052e09dc0a3814d11b6037427688c5011e026c039842b01660b2c17a877f12861f6c35e80da84ef06044aa81cd0532091622685ba81af090c4ba818112aa073414c803b03761c04001888b017e0e4c1c68019003a1f741cb89930d1208547e38245029e01e406b837d05023d1c17a8546848b004c00e808f20e6272a121c701007606ec44584930fba125c01f88a4842b0fe41fb827b067a112a0e6c1bb133a06044aa803b0e02222c1c9838f12620a343358215054208947288999039a164c2e185cb13261f74511886510ce21143e2864512360cfc893821901ae0b2c0a688a5048601c446241cd8376267401d870107260e3c10a8e511332222c0e6897509261f742cd818112aa089415089310cd6) (ReplayFast.packedGroup 6 0x1624419407180e226744798093094a2422038c62d0302255410e818112aa021c4d083430d32091447982950d1e0e4c1c6801f0032246c038819b1efe1c5c4a1864b045a0cc47a382230cde059485b81b3133243542ce80990f4a43da122c245123609740c08955044623cc4c985a30cce27a4486425d91e60e341c7804112ca18dc179424591e609140ce8889133109164c988f30b46091438f909710da1e9c87b816b042e2432122c181043a255209dc4bb0275090e1a68f4e847b1cfc4d7421f8cee1c1a10cc3910af907461c381d0842b0ba453c407d835601f20ebc1a31b3107362038fbc837719e41824037884200da0b4c3431c59010e3698042817302e485e41459c06118a09dc65907e903ee2008fe681b7101473a40d787de3e0a061c0ed1719027e05d900080e3010c038409391e601044b24071871a0e3c30e86230a36216a021c03b0186024c06b804311161a6400180710546027c75040718126030c01d80d70086222c17380710e5a03ec451407191d600f444e40438086128404980c3010e007c009801d027626bc45388b706fe051448780db067a073417c83811266232404682a100e2311c47a40db810e030c049813b135e010c45b814506fe0b2c08d83f7003a25140718333120e2324185893302d20cfc06d4169921e229c48e81d9087a124c03a8976828b0dfc08d906d05ee0cec4648907128904ee4d7813b008610b404980c3010e237445b837f026a414c29f413b8126030c0438013003a26bc46e8341116e10a41c0813b01b60a64464808d0a421e0a06dc0870126030c1c082a111ea09ac137837f01ae267c001804307f20fdc1f5801f00260e441c78fc7126641b417c890f031a1b440b485f70aba16cc68f859d1335027e00c83f10546431a021c0d70126030c04380bf00760e4c1c7800300860a8411282e71ca208641c0899f0fba266c48e8341067a085434786650b36067c46e8945013e27943458933051a409c0dd409f854215b41b24043935e010c06b80930186021c01d899f0fba23d433282950b4e036c499809f123a0874226837f05460b2c45386a71cb6219c48787c5061e1efc03888c8813f021c021803b01ae1f7447a80db1266267c2d382950cca024c061819b028a0a8c04f838106fa088c165823d121d027e14a868f06820cf446e894509162604354809f0fb221c206dc0870006024c06183f907ee073434486d11da60a0403c80da8087035c04380bf007626bc4f287dd11ea010c0ddc497114d06be01e80411131068631e88ed11c605bc46f414591ea036e02188a681af024c15280c30489024e0c080bf01b616fc0c4894f112e024c1cb89490cfa39dc0a240938302036c0d0894d0312035c1fb83eb128e126427280928343036c0c086a1030212544a480bf072e253c2e2888711c9052e24a894904ea02fa06dc18101ae2484338822b010e255c01d8391071e254c396828d129a036c721893505b2052c4a5808908fa122c468847f04f2225c4a4871b1f7631cc30686e70f861edc16b414b80760604061808712ae035c490867112a60a34396894d01b6390c49a82d9029618ec35d81a103761fcc4ed860d0c0e030416b86e70662166c0d78e9e837706840c089530076030c043895701ae2484338828d0e5a253406d8e43126a0b640a5863b017e234424b8949072e253c33786e7075a166c42e88230d4d068601d81810186021c4ab80d7124219c44a9828d0e5a253406d8e43126a0b640a5863b032f00fc44b414b885a121c29f894b099a12842498897129201d463989a9103e1f2a06dc1810076254c396894d01ae248414686710456021c4ab84f10a06141c4a588d1013e052c49a86bb05b2036c44b81970c7606ec42b81a0837706044a9828d104a1f1463981a1892625220cbc18112a608ac146814b126a027c347803b032e20ac41487d910de15cc7e685930b361fea0cbc18112a6027c347808712ae02fc23983ad078a25448138607053d052e04f818112a61a3c01d808712ae0e4c1c886cb1c6a3dfc89585f90c0e0b5c3738337033e1f4c132884910523f5442b894f0d0e252206dc181010e255c01d89530e5a2534281894b0a0e234404f84f101ae2484146868f0456125c4a488571ce620944158593088e1f6434d85770dcd035e0c0808712ae035c4a9803b0e5a26bc4a640d78302393c2e389470302062473e8145112d030e0c083f707d6030c06b80db129a062444b819709d6024c7278e7d0b8e052a0cbc18101ae030c2df894f017e0684727825d0b8e065c4a441a18302030c06b80db129a06240d08092831316fc4a780bf093a25241cb84a5128d024e49085bf129e02fc009801d112e06244a48093099e0e5c03a89470b8e1234642894b0aae0d1a0c4c67d093206220d0c18101ae030c06d83f707d6139424e867d0932225c0c4ce770297251c0a2c04311c9036e0c080d70186036c0a58897093e00fc4a340db81ae06040618495129202fc1fb83eb116a13b426b84a3116a2524009801d071e225c047807318ee127c35c40d7809e030c04383f707220fc41c780d704f209c41a18341067a08541b0898d128a2374288867f08fa24cc4c082d92279035e06b80c3054a0dec009801d01b60c3c3c889cd061e030c2c5801d05ee0fdc07085bf023e0b2c06b80bf003e004c00c8189028a))) (q (q (ReplayFast.packedGroup 6 0x4863a48042810b0214341809b871a0e44271846880f3006403c804307e20b8c02a407980f2010c3a4822c80f301e40908013087e00740828095013606d4021801f002617bc317818d033e314a03cc0430e9202fc2218121008610fc03c810509ce026c0da801f002617bc317814e8243010c3a480bf087e01e408284e70026026c0da801f0242110c0a681810bde06340cf88ad1a4e07bc6884181836a007c009831106da053e0c6819f1a350536090843f003a04141fb87bd028603740734121802610fc00e8105012a01e4273809b008600641f8814d117a014c092814308560c44090414d802610fc00e8105012a01e427380430e9200647cf831b18f50416021874900860c4c00c83f1020a06b41bf4105827e06ea03cc43f00860fdc009801d0e9601e4189814d09c2067408a8f05020901e621f8043002600740a78e6d0302023c13c8078829f004c04d843f0086007404a81cb029e17bc090414f80861d2c0a78e888397004c21f801d012a010c3a5809b036a0fdc00f82cb05f60c44070818d033e0484251814f03961e0c073839307222dfc5c086ea8397026c021819f02420a8c0da88b1116622b4461844d210222bc1b387c3066207643dd82028243048401e888e824300f4090419f836a179c0d0419d80860c4c0a684e102310606736874b002600747e38911029e023a0a3c1ef005d026e02181810136067c11282a1087e007c00985e7033a051c186831104fe06540e541478302026c0cf843f028e067600180431082214c11282a10e3e0fdc00f801307220fc400e838f06f6067413c834103ae065403c8e5d011e3a5c288912083af17bc021419f8086007c00986490d021a140a3819d0bde06520cec2250e3e0a8473c41478006197c021409b80860e4c1c8809b11ea1a6435f81690006181c0a3866111de211434086790d0a219447688f111c616547e641478bf21afc34c83930722000c7e086070cc2238447786810cf2067c4768fd511e1026e0218181033a23ac38f809b02d602fc021842d03ad026e0c0871f00860674475819b11e210fc009801d0b2608b40a78147029a224404788cb11520a5c039809b1cda1e5c471422d8006010c00c83f100aa08741bf8bab0cbd075e47383970bce23b20ddc01907e2014a0cdc0bf0b7e127c0cd88ec833b1c7c05f872711e216fc0dd88ed0b8e066e1cb88e68303010c3a4803a810f26442ce898e80e30e341c783d90b19010e043807107ee0fc40ce862b0c2e010c0c0819b1ee623cc020803d12ca229421682a3091e3a840a1850c833b021c03883f907d60e341c781d7045a09d40218181033625941a183d90b7217042e385931332264c2fb899d033a1e44333893102da3c5213ac08700e2075c1c9838d071e189430a83d90b122584132cd951b0a15e46cb422d91e605ac312804283af0e341c7851b0082189402188f2834f00f4450419985ae12aa0bfc9870c6a245208fc66b05b1022601e816d1129021e00c83f104ea0b7404388a503ae0152043c27504ca0b74044897f010e05fc4ce8393071e39444cc8071013a047c0c089550e3e066448d860d013a06640d3891a83330a5c349819f10aa1fa43f6863f10d20a2208fc087047a021c73d82cb05ce09d413282dd011225fc0bf899d052e02740578393071e39444cc807107ee0fc4255811f0332143409f88c50f3624c473589d283331d0414b809d0d260e341c8855b1ee6390c325860d128611a448d822d066201b40cf8e3f19cd05fe24c84a50e7625d445281811cfa11bc73d89310c960b2c03a855b09e23aca043c275011225fc16e826500060e4c1c889a1010e1c7c0bf8955065e06644ce8697093e126425286ab131225d4452866109e6027435a885706de1c220ccc9a1010e0e341c7869f0bca1d4a0bfc2751342021c044897f05ba0e4c1c78e511332099403883f707e20a843a8874d1312142c4ce84f302fe229442181d70c3e246c2fd8da482ff13cc043871f013a0a5c0e981990346147448d883b0bf6190a044c27505ba12344ce848112ea19a4243848f114a0994038838f039e05940bf893100ea0ee416c809b0e3e222c04488da82ff01c413281cf07f20fac0c2817f0bed0b7613a8965071e09941f5838d07e20b74217851a85bb09d44b2838f04ca0e3428d8393071e394429c853b0a4e021c0c0880f1ee62682147c26d051d0b661468cd11b7509d613a862b00850b5e1c8838f015211f214fc3f707e204a4288428f84fa074a144c2970d4909d6132838f071a0f64132807104ea09bc14442758006099413a828f036a01c400c83f10eca27844a3829f0bf6244c0d182d705de014a16bc89905123ab4148829b12c6248c33282e50fe10a7e13a828f00e209943b28947065e010c38f8fc5110a1f140e7828902ca0a6c21a428f80e20994150828980320fc4140c1d30346015213ac26500e200641f88055034609d4121838d071e146c4b4427590860996309826504e909de00c83f1221509d613a82a100e20064021808713423a841a1871b0b02432213ac18104cb186c038801907e20154885858084bb39941ad42458a8a0152038c07103670fc400c87ae8303060402189548337010c04389a082d70e341c7851b0f9101c6038862d008502661c6838f0a360f644af816b11fd024e2cc85a507260e341c786210c6e) (ReplayFast.packedGroup 6 0xe4c1c7808500321a0433c801d007618843198086803b06d40238043137e3f042f782268033021403b8003009e011c02188410c5a00ec4df85bf0032171c044872b003902260208968803b010c0018047009e0214316803b00ee21044df85bf0032171c0c481ae8033011c01d808b137e06d4021801f0026006400e838f1c9e3a040c9826b05561df404980891a3d024e2cc81a68117253c3958994810f16240458093010d022e3198637036a007c00985430322026468f40858006013c0238043010a21040d988e50f52022a042c04f008e010c1c9801f00260e3c34086790d0a02144a788e51242088472888fd032a25440b788270c52347a042c0430cf2013c04289bd011700ec31b863302d502160d9804e80ef011c4a6804f0086022c49480850cc61a0433c898300ee23ac0b6809a80ef088410d8905122a0cac03b409b930e168c731817f042e2412042c047129a0a1c001804307260e44420898d065e021433086c512760b341aa87ed0f8e17bc2f389050392260a045c003009e011c0218685108218b4314803b1c9e26fa042c0f70c5a00ea03bc28707260e3417083550fda1f1c0e48241130605943408f46809f038401d8077009e010c1c9838f0e861cd408281d7023e39440458085029a026c497890b05c21bd4017409b85260d6c3f6886901461a0c04d81091b76051a051cdbb0d4a19a44924085808e010c1fb839100320fc4069830702b2144401780850146055c170892f12662494467814f124d022e02380430d0a0c645ac8b0b011605640c280d3029a00bc0b48941127a24fc149825d025105a6167848312162404148825d2121053619783291289047e0eb80e10086013c00f8013023e0c640a685e70321053602186850076000c12c826f0d61047e0708043029a047a0abc90b121e24044668903029f0a4c253414d8dea00ea08fc04f00ee038408281d7023e053401d80430e6a1d0c00c83f1022e0a7c0a786c5058a014a0a7c04f022e01dc1fb801d09b20664071414d80ee004c00e85f4823f00ec02187350e86011c341809b010a01b408480fd02b235ac0a385e70342047c4c8890b133e19d41708afa828f247c26e802e8117022c04d4105808e038401d86250c5601c2070c04f008e010c00f80130e3e03844df86bf073a000c2f785e710820654082894f11fa24840b786f9028e342a082c043008e26fc0018841029a1ccc49781051215053602189051252041617086f9005d03860218853008619e40018841008619e402380f70e3e038447281051101038633c83930722000c33086c50e3e05a407085ef1bfe00bc2ee82e109ba23e2070c0030cbd01de027807701c2010c38f8047000621044df816910a605343d485bf02ae053c66f41578086055c4c1416990a6007c00985ef1fbd055e664816d12520c646ff414f808e26fc1fb83eb07e2146466e8ce11de610ba0a6c04310a6011c0c4888111c904862f7890a81c3000c021803b17561ac203bc0430cf201dc023803b137e01e6021801907e23f0402a40778dda010a027c04300ee1bb403c8047009e056c0018043108201dc07088c90d620fdc1f8869d1d7e2eec27988ba81c301dc023804f02b6000c0218bab07260e4437280e080f301dc023804f02b6000c0218393072222f403c89c701c3053c3304077808e013c0ad800300860fdc1c98391003a00ec07b8077117a048433086c501c23a9c2844121917a011c0ad80430026007434186790d0a36bc0ab82cb174901de01d8047009e056c0218013003a05340c0808f00ee19e4342816880ef1cac02380f70006010c0908841033a23244bb89c100ed06761fc83eb07260e441f8823306be21043308ed90f0623220c0c03b008e013c0ad804307d60fc4341819d0241053601d8047009e056c02183eb071a004c1c883f1003a05340c08469011a08cc42089bf033b12642178cdc8303225c45a8013003a023c4a484d100e6313a0a6c047116a010c009801d0d061a146d789a5129201de2688c4e809f011c0218013003a013c165814d0d061bc433c8685007602540ab8169116a252403b892082d3004c00e80950e6625cc461892f00ef134403b8c6082af011c4df8043129a22f44b6898712520a4c10f87c51f821fac7048914829b013c023804307d60fc403c803b01ee0484252842f17d6197a094c6670b2a1a8a082c047008600ec0828047031104860238043020b270c4df40f78d2e1a644df40798dea010a027c04f003a010c1fb881c809f011c02183eb07e2013c64688b5117a3374217848f0936129445d88b911861ccc149803b202a1cd443788c9107e13cc28e404f956e010c02381571ad622cc02388b5008600bc16680bb017a196c458404784ee22dc021804f008e04841c082670301011e027819f00860c441868013020a01e41c68391003a023402386830dfa11a2027c8b7008603dc3a5804f06fd03de45b8043029a22dc03c8043035a25b407b8977033a0dd4152803b0e4e25ca07bc105035a139c03c88b9116e010c39c81691f6a0dec77681290376185c07b41ad835a010c45b8105033a06ee009801d1e1106b61c6839100861a0c23488b707d60fe41c983f100061d241bd826f1dfd067e00c83f109ed06763a4837a830309bc32f414f87ee007436286e301c23232023c8b9008e24020a6c74906fd)) (q (ReplayFast.packedGroup 6 0x12cc22180fa8017184c1d586190016146c0ca80b19af234646ca81c71a7d02666bc8d3f1942100c0f1400b8c32083c7e884270c2602640058109039e2fac5f78f5f016a0dac12482ad02b61254048400b8132109c2eb8d25096218641078fd10c2617e45f58bef1ebe05341428195070e34645f48bed1b2a317c69f8ca1005a039c0f683c902ba01743ae87550ec2002c7d087b30ed2202c3c683db07be01141d88f3b1e72057c05881aa83bb1bf40fa414d824a014c006840f1ebe067c1b583a70602126c8354099881e18647e884270c26053404c8e21039e06540ecc06f03fa346469f8ca11e820ac453f409981fa0264038414d8c320e1c03781d9037600b40a641d99a32184c0ca8d9100de317c69f8f41047e05740ee8f1e829b346462f8ca1029a34fa0a2c1450095075e69f81ef21bd072e0fd8bc08393022c72b41c1880a12d40778ff0828b05143b741bb882212fc04d414d82ba0ac40f5814100ba05320dbc0e7223506d620181ac8367039c0768c42836314cc2088d4d021602ec0d7845b0466402c1ec8f0f07423c720d7c53321e6353405d845b0de645120d6c2b1159d06662b481fb0332006c0684071824a01c20d5c337040d067620785d71e9617dc30a819c834f0f644f3417f817605fa0d0c08b00eb01d437f419f9efa02220cec08b0dfd066e0108163887601aa039c5d7084e34942b28433004e15bc20785f700e6022c147865302c63d4a0cacd9503723462055c09b01560bf20b1c1630a9616141ae81948333093c0848ff6832f11441d241918dc63d820c4c4112175061e2338f6c830b07ec8844181909e124c2b2417f849e04247fb8091003610fc1cc86d881bf03fc15f80de82f713bc40140f18bb603c20bcc5d91ea105be1ea884e808f011c3be416d9ef60e8a0b5c7b9102105a608686fa82af03e45d3414f8a660d420a6c75d07ca41320a5c53d084e083c7e88147816e40da0a0c0e900ba057415887590f163baa078c4c3011101de0788076825310942da41219d8a2e7c26281350c15047e0fd9098820b176404940f78972109404440e19f4e1392069c6f71ee902fe04584ca8027004c0bd40ab8026061a051c0130c09027600980aa8137004c6c1409980262c92049c0130e39022e00986c08113004c1fe4087802605e2010c013004101ce00985f70d8201ca03dc4c500f63b0a042c2b100ba389203cc6cf058d01de2ea84b50562033c0e840758c9e132a039c1910022058c345866080e303f47df405988223d6437e8cea809f0cfc135829905423ae40e04047802606ac0d880208087004c770913f0e3100ee073804a803f0f3c810401d812a126c046401984de09ec1bd4013808e007401d80190026007c24f84930085007e00980190a2e007c24a84a30a8200fc44d401f8026011c00e803b0032007c021c9730e5208f44bb401f800600640218683092e210400f803f008e007403b803a803f011c00e80710075004e009804f003210b421f801d017e010c00f805913c9007e00e80bf003210b4023803b00861ca403a84a300e5004e21f8047003a02fc01d80190026007c251804f00f22794394807592c60e5c4c840598e6e3f0402c401f8026011c00e803b003201d42448087003e0214038c8a30e52229a00fc43f008e007405f803b003e01c44f283970e52258a043c01d0032010c1c8838f0d7e3a12042c0470006007401d80430d02210401f807792c61ca44b44071808e0a4421f8003003a02fc01d801900860e341c7899112be1ca428d89e50b261cdc42088d712ce01c203ac013087e007400c8043095a01ce42981af0335007e44c8397113d004e0238019093e121c250801305220a4c4514013808e007401d80190086004c00f868100e2264444f897b04561ca404e81b7132a24b43bf87371f82164c46b89170d361edc4c7401f808e007401d8043003e1ca42f3899080e31a04342892a803f000c0218841009e2652009c38d071e004c2c983d8802719cc023804300e2004c03a88a30bde1a9c44988670f8a0722009c07100da1534021801f002601dc49788a30d0a01cc46185ef0632196c12f829b032101de023801d00761ca4042801d0076011c3948076810b000c02188951392229a03bc38d071e0f642e5803d0006010c47189c911e901c63398003008601c403b86a710de1d8c04288410d0a249c6738894810b007401d80470e52260467388a680ef011c001801d0032010c497897d11461a1404e88410166267c3bf87810ec60cbc717881b0fde215c53089a909e22364266853f0282230c2f79059121501c6021807112fa228c04e83b902de0482038c673008e010c353886710de1f143b181c900e217bc4814071808606dc2f78892808f007405f8019008e010c0a5895300ee01c434186810d0a25244a78921072e0a344a384870942252c44b809d125901c6023801d0032052c4a98071010a17044a786670b96239414a85b912a2000c021884112ae01dc01d8493090e128435389491296225c432809d108a39cc381851280e302140238019085a01c2042c047009e253c00e80bf0032251c1cb8949092e065a03bc047003a00640a580430bce164c4a98827129e168c3fd404f8bce010a00ec0430e8e006600e804701ee006402183f907d60e4c1f880031dfd007600c80430de600ea00cc04f0086) (ReplayFast.packedGroup 6 0x18542eb80190bee1be437480111b6e132c21b81c502c60dcc0e58ee9010100662f38018806f146467c4019803a009400981fb0c2a36dc2b68619003200dc72786b3063e09a436782c8803b17b400e40119c9e3a6c008401d8c3200940098047003a2edc123800319ba10841b081f4803b18540238013004a091c12885e90c32000c00e81fb0b06108402786990c1a181c721832100ca060c32981d30fca059c05380ff19b9019634c84211dd238a41e0847b08ee0a0c3888660809f186466e8025002607ec30c80470bae10840018247009e17a4774820300c900de01b820680cb000c2109138808f17a430c8025002607ec2108fd30022011c1508280808f18640238cdc809f194c14781d31bee068c3084047802600940fd86150c3217a47e9801d081e108402a86091daa0f0c02740379b2214646c9401d802600740848046803b0094009801d049e07ec01b8323064a0cf430c85e9023e0344164828f0542058471c40378026009412781fb084217cc0da401d849e008c635806502061ff400e84852041006630682bd1dc1004e01280130ada18642c180030bd617a42f38019176e023408b842b006e39746db8079027900de00c80130bd200942b6803704b605f40c5826d0066066c04d40378026179c2f485eb0c32025200cc6150c32019c00c86190c2a019c1bf80130bd6009409f837f1c3e42a4075803680cf2edc00980670bd2000c012856d0b06108404681150142092c89c40a1804a160c009856d0bd2000c04686190bce17ac04acdb700f20282033cbb70026179c2f485eb0006009430c8095002a019c6db85ad0d9e02841258080814306ac0174095804a004c00185eb0c32108401b824b014100de0118095003a3fdc01b8373031a005c0a2413d837600ba075c00f1a09028689c8cdc81031084029910b03f9004e30a86190842009400985ef0bda022c6db8e571fa63374029902d034100e60de806e8027186430a80130142194c70f803908422fbc66e803300a61ec410780b12262049430681170856388404081d681433ab40e2848d006d004e30c86150842009466e80eb0392050c075861919ba04f407580250842186466e8beb00260044774829d040644e2009c0eb0c3200e40c2842b10f2009405082c1005e00cc009819c81d7084430c8cdd027e084443c80250c3200e430a8cdd06820dec14c82a5002207a401787b1205a0494304842b1daa0b6c1e680ea8423084443c8039022e18640928cdc8423186466e80b102b507262f785ed039200420a1c14310f104f609e8878827f04fc43c41a1824a06820b1c437086612aa040c0811449004e2f8801302c6026a058c0330842015430480b0833b0ea45038a0f05a6282201cc039004a092c0238003032710845db9138825b054c722815a81330d3c02140878fce020652c88c114c500e630c8039084200943298eb9221500e643c8047007204b401c8047027a03f40128619084200cc02a81ff0c1202040ce8f028103021c0408565013200ba096c13d004a2edc75c901b027a04fc001842100aa07d430482ad09323b5201cc039042200e430c802500462edc0238615000604b40c98e1f01760542096c0230036058485a4039808e04b401280390c32008c5db80470c2a000c10a81931c3e085a10dc4610121085e001842100661ec430482ef0782024423f815a842b006c82142078e162d1c5b587251689080e34e8b7c83fb000c21087b1041e1824865419d8066067476a41f5841e3d7a075c0eb1b8d076687a806e83af35d40eb80f901da330a0ebc3a9141a28245079029140d06f607c80f318f506ee17689f30dc2278a0dac0231d4a008c7fb8fd3012a121400e83bc836311e428a41ab83562b3410a8b2905aa2cb20d5c35322822b32035c1bd031900860358020833b12041e040d98df217da05ac6cf058502c60198ed5090e0f02000c7a30ef60002012c0251a320094005820d1a59009600580250c323612012c613004902363d58db6804b02c4012808d0dfa18640fa8cdc811b00941068195041a073c208809b06ae21e406c81d8804b186401281ed1a7d009630c8d910162103c04d84b1176e00cc30c8421080a061466e8beb0f62083c43c910b1ebe32840ff811b1a7e03bc74a81e30096317c037876f004a042405a82490119061630c903319b902c630c8d79072a18640ca8d95079602c20afc109219d052e1df8052811b380c7f9808c828b121474340eb9bb637a48878de080e707b478f404d81ea0532005c00b008f186466e400b8c260eac2eb800b0c322fac5f7804708223c3404d84bd097616b40c2806f0362104404d84b1037634fc62f8d79194207bc0da4047884e002c30c8beb041e3f445f78f5f04da184c1d5804703f60dac1238615009a146c0af804f9c1a364462f8d79083203d4075814d19420d2c6c9404d801618645f78beb0c2601ca023c427001618645f5820f1fa22fbc7af826d0c260eac03780470a3638340268f171b2234fc650881903de0512026cd9103ae35e2023c06f084e002c30c8beb041e3f445f78f5f04da184c1d585d70aca009c2b7884f1a9e34940ce843303d2060405b814b09320fcc027811b025e049402681b3022e01ac023808705b63cb4871415f82120c7478b912e809f013c0ac414b884e083c7e88f5f02963d8c7ab414d8a32)))) (q (q (ReplayFast.packedGroup 6 0x1bc3d88b5d1c3a079a040c01d199e33fc04080cf0a12030c03740b780fe007467a407f8c5e44dc00e8cda80f701ec0018409083612e4044813b0209007611e80b702ea14ac00e8153025e01fc0cb819a816f08f405b81110e2601fa088c153016e007421281b4816f054c1b485290ae204bc00e823d02420fa4287847908d60fec1688d91080a02dc0888d78816f000c0978529215e1094797855e803b000c00e407f82a604bc21282bb0349007605b812f0a5a42bc2128247047a02dc23c8147026214b438f812f09e2084c00e8625032a073c1ec851b155229ac5518aa10a3a20f441d88690f2a405413082630245007600e812f0a5a42bc212807f1e5e0c02109c0b7025e14b48578425092240da05bc12f0a5a42bc2129037025e14b4287870f084a42bc15d80b6828f04bc29690af084a05d481b81471a920d34126850e828f14b409790af10c610940a34131825e14b48578425042609040019037049a04c4125424d891e1d3a125c12f10c602da120c213048204bc29690af00061094123c485206d09062b28f9d1c1a3e7c0198015042611ac296815300063eb41208d7902223642120c12f098a0b4407190ab1e8504466508d971b0a34fc0df84b502222dea109c23d04263e7a11ec0031f59084e296812f0a1e1c3c0a981750062084a0a9c00b047a13141f68ef11f3e003400a812f084a187c2958fef02ea42bc0018b23091e120489d815302b242a41b58ef6847b14a4097886a838b039c0e28c7a846711c46f24127824e084a116c41d1db508ae2bc8b68844f04e45e240c99dca03220dac717027206d2112cdeb1bca35846ea84b3080a009426a41579a62343c6968d3509660742045c3cd0ac2055c7bd40758116178403a80888443108c5db845280870d3402141b5869a015a087c217036a043c2b68092843f2edc60d41a78a36069a003c00707c2032a10dc0f51899066e20e812f0a563ac40ba82bb1646084c7d8848f033508661fd85d90bb6178487341698a6605a209dc13b0431085e32e864d0ac617f2101ce7f0405023e7bf86c280c7023c048806321dd06c620f81b0842b3e1410342119b2e36547a68d18841f07bc69f40678a5e019a106cc49224a3362103c4b32171019e37e806681a310fc81e408d811a03443304203881213920fecde7037234d20fac4511b7107ae0b78d1881af30346078dc31966104429981011f56061c22785d901ad075e2bc87030a322da20bdd0c1078a05ea0e5c8771f61072625b82b10baa07bc69980cc838b03d40778c42837b0c0c6818112837710147d2411f823e0542053cd4d21ba093c053409d83de027203ac0fd021201d20c3c4bf011102fe05f808880b312fc044818700b106d688481871b1d059e2028166828b43f40a240c981da0322068c53101a10076260801c806b09ac01a419f8c5e002a04dc19f013506b630b800a809f17b402741a99ce21c5436484e481bf132406f41a1880a44b20cfc40b001506767bf812c833714a47f44197869a0fa2068c4590ddd033e068857b209102e615880ce8053014c00680b880431974014802082bf04340fc86fd17923aec8038236813f1ed41b68103013e06440af40e18112013c0704193905e12d48508f9882f305e405d836d20d5062e0c58f76829f04340a7419188fe40820c6c5212049062e7039110830b12dc01240d9879a0362023c3df008d060e2fb8b8b040630120bec425223905b620785db1eaa05b20bcc1251e223c8c038416781de12d40b3413f879a04fa0b3c5d503de0ac41f18da882c70eec0a1415f8f6a02f40af4161881e446470e83a28287103c2b5814281430b0c36680a082af3d4c18a83cd032d05161b6812520d61ffc05b8b89002a049a028c5d51e72344c0ff82af00a2015c00a904e828730140cf4141879a408209fd021027b108c019847b08f2052a096c4c5223d04860058638814f029c86e411f86d60d8414141179da2180a08ac2530435040e05d810902b503ae07e815280370424439400f8036003a06cc3591c3a3b52055c4050155034e25b81ac819307bc06440b58d8e1c543648088816305740f6900d03c1000611f81eb096e050415880e91dd61e3c000878a815707c488640a7821614cc6a680bb049604b2050c0b50111007623a801c808f10540d44025882a011a00ec4250049003e007801c813b100c5c74095880a055a046c4bd032102062128120806b09cc01a407b8822034a03cc56302f1019e22d90e080cb104477f404f80061192023c3871f1100de20284e8806b09f41da4025825e3daa00ec439003900461e1884f0a35002e30c80110016361200ec09d08f90046309820d19ba00441348271032500460018011006e00945db801d0dee116402380350101011e357824d0d1900760128bb7003900de5db8011000600942b6801d8b063c1c79240199a0200dc67d4013826a01ea008c61919ba004c294801080270044012801303f6160c2eb8019003a17dc00186f90dd2011c5db8660808f13044d5401d804a006430c801117d62edc05540198c32337400883ed0ae218343d84011802618645f5801d0032004430a84210066011c214814a808f2edc210836b22710046058801d0c320064008861508310066012801303f6160c2eb8db7176e131c2648beb0f5616b406c40118c32009400981fb003a) (q (ReplayFast.packedGroup 6 0xe40018f0d07b206bc64080c300de07bc06940c38822043204ac02d070e18a401c801d1dba004c2ea80c31e1a18b41ec8095035e2b1c63f8cbb01ce017486684b703b642c40e840c38baa18a40088039003a3b74009862d012a2b1c65d8ddb15b6059c28c882d00de06ec21f8565207a371c0268c7e812b004c65f81851bd1020e05086290072007476e80131ab635746ab8d5f19362f445ea83871dbe12dc40188070ee220bc40688370ba617440418d5901de012c04a80a38c5a358204ac7030a32025476784fb03e61b54236816a810718a46ae8d5f1aae3b7c404875f10061fdc2bc8039003a356c00881f7002610442998f0d0c5a0f646a98d61035e3cc43818c57087e16a407381a9095e020c0a48a34814318a401c801d002634d464b8d311a5a347c25b80251a1d00066af8c81000201ba03ec013005a32f4028cd5f0083004c0db40398c5e05a43178041007233ea020c033084618bc00985090016010467f8cf1070a100c3d8813d03fe333c1e085d50aea1f5a027c00303ee009c2b2816f03aa01e47a94041802604fa01cc62f0c5233f4316819f084a09541d5887900fa04e467c84110972028c0c64019997231f40748084802718bc005801301c618bc00c8041172a00e470686292066146c092801d00de18b4028804f1b8e354c6e48dc11b962b1c6e240519906315c0f78050809f013c87581ef1ab235840268d5a809f1dbc3b988010ff2031c06e8ddc808318bc12a862f0c5a340402081070185010643c8197097e108c20880890c5218bc09d801300de18b409a813320220284020804f0bc606ac72786dd03de333a071c0f10c5e038c092813b0006046421180598822016208cc62f01c6049412a40f181e2038c083c62f002601bc0928be3026a0064678811b011e041c0988152820f18bc092813519f503c6317801901c604946788385026a004c037862d1bbe37ac0cd823281c705e4061c879028d006600c845f00323b2c00c81251cb240cc00e80130c5a18bc01c80c3044a377a061c019024a3964819801d0c5e004c0378629011e030c02884051e5a35646ec8ac71b99030e317801300de006400e81251cb2023c207862920661ffc2c7800303d22f6c0f781810aca15bc6ac8bd71aba355c6ad8f550bee15e428c870310c22da2028c08f00961dbc40080dd0dae1dd470a87770f663b3c06180511ab503766ed8edf1b99030e3ba8e150ede20043bc8edd02ae3b3c0088dcf1bc215e41d8408f9bba357c6f186d703de12cc28c80f08033030c00c840d097e18bc009806f0c52000c2118f13030e173c110856519fa31346658ccf17b606e40ae823f02e21e7470d8c3b20c1006606e81330c5a18bc0018013001604ec047853f0032103c0378be30186108c7bc83cd0282028408c884f08ee058c0b683a3011213fc22e84c90dfe282a06ec879018718bc0b4408f881e109409a84c503ea04b40448f7f024613d40b640198a2e006416881350339004e0cf8012802f124c0c840138c5e005c0928013020e12fc2088ec70dfa06245d984932042095200bc013020e005c317808f084604a2047c013020e305200bc62d084a04d4290808f1d91004e00980c31d8a131409a800301c6005c06e40e3826a3e32061c62f0c5a030c29f801901c6051467c862d0c5e10146808cfb19fe12cc3818417131621e408d82050baa333a0a2c62f0253030c12a40e38c5a18bc06190792022220c12a40c38c5218b43178145034a3092009c62f0026307c0a28152802718b40618135098a071c009820b0412038c01981b120a23e1a071c62f0186007412a4013898a04d4212801d0c5a220c0948175002a038c06e80131efe0c1c18186dd05a2122428a41c7803a18a4317854903ca01f468f81bd83da3572061c62f0c5218b406181bd028a06940da41bd8c5e030c0de81ed199506f63178cce836b34c40f68d5a818718bc0618c25028a33ea061c4b3036a18bc316903300322edc2118629000607e40618cf1079a05042078f3308ee086c0b1816d1f2e136a0dac62f0c5218b40d2814504a9069610f8c37185630c45638bd68337036c6b041758c5a18bc0ba8dea832f18bc3168d0082eb07946ea416980160952061c62f19fa332c66783cb0185054e3178cf8828f18bc12a413b843e07946184041843a1ec201fc9a7007e01044d14137854e0aa425541318dae04c2082c40b09920412098c4170802085476740f181f2136a03fc56f0ace073a035c07f19c5005e2128227026e00740898119026a13146818229037a3b0417f800d002e01aa038c62f039a44dc00e8627035a337c6248cd919c6336c0388ce480f7102407b85d9084a03c425c85231d7e000c03d40c983de032207ec40f03f615bc2b28f550bed01c6016817a805310740388239024a03f4014913a80e310740388fe5024a0d12097c523083604d416888630486015a082c5db0209048e09a82d11e8604b2088c40b021b085c0b44105883a0222067c703045501ee03d86f30a5e080a040c6fd083a18ac205801d0a6a08b408680b5010208da064c4030096078c3bb876f03fe1ecc70180c881031264043407f8372332203ec4250b26007403f821f016e00cc23c884d1fea0f0467883c300fa337466780811996030e0dc81c681030074667842500660f0432a81f70102086c6268443013a) (ReplayFast.packedGroup 6 0x14942b38016803f000403f8010801b0004203906307a642b466f8395041a03d45d58327224a000c008841d001a3c042288497007e050c089400d8002101c8318021003e336c1e98011001a37f481a8567035a338c0c78ce480430004203906307a642b466f8395041a03d480e83270022107423f848b074a00340138053012e02a401f814b01aa177c044401b8062068c6fe40198132010c02b4011835a004200bc00100d5004e0008418802300041e98641064e005c24b8495083a101c1d3800d1bfa115c228845d1c023bf489290630006189c0e78e3d151602945c1803f02260414330827f0489001e0fd810e800318bc00040058af2045a000c19f0072007400180130002108c0198bb710f200d45c4811b000a001c0a780370032006c0088c571936356c6ac8f3b082e1e2441a8040803700e40008423006a00cc5c48bb70006001c0a787b1003a004c1ff8e0d02820f3431481f908ee3b540b681611c3a02fc22e8182802300142ea801300720004211803500662e245db8003000e053c00c81c50f6207fc3da80bd06e218a400d80b10022070c0f390db206a123476a401b8032000c01c87b504da1ec40198423002605041e083831c3a3f640f38020803300e4001809e8023000c01c800100662e245db8007002600742118035029e00dc0028d311a5e18b469b87030a321802003c0050072000443c811b0f6207fc00e801300de00440d98007008a17540f78019010a105c02390eb00361ddc3bc87b303c2002440b84b1000600e42998bb7084610440704047807200043d88423002610142018cb7008e035a022c039003a00043d881ff10f2046c002806f0022001c00981b31936356c02e8f650f1e1e2441c88350089011e79e80d8808b00746ad84170026326c25b887902361ec40ff8033084618b46b087030c0632b4280401180de001401c80010f6207fc00187b506e200740098e2b03b2004400d8d591ab601144168ba7014501160028039003a00046ad841710f2046c40a8041840e028a00dc0130baa07bc0f1804b197232dc3bb80db0f663cda008c3ff1ef23832003c01318fa310c0d981c918ad0016000887902361ec40ff8423002632f46af800500de03b40f781e301920f7c1ff8dc9010a3de46404005807200746f1800110f2046c00187b5017a0dc40198b89084600d45db814f1bba001464081030212092400b8090800b10140098cbd096e3a3479d85490f16079c3fc854d0ade0e7c6e44001802600440038cbd1ba60e1c01680011bba1014002805119010016002806f007204240fc8013000e32f40008ddd01de10146e9802d070e00440b286291abe15247d081a700b6006a002c013000e32f40008ddd01de10143148de71ba60f240168387007200746f184b7002205940fe8c2d03e20684055807d0eee1dbc3b98deb19021e8c701876b0a7a0ddc05d804502b2046c0024001800e374c1c38013197a00e400e8de30022059429990dd02be0002003c0110c5200e400e8013008206e40038cb9196a00b427e8edf1966200c2078771009201340ee862d00de32fc82d8703008d01360098007002218a40208cb50072007401b8cb7080a009464d4049802632d476f88090ebe15e41e480e718863ecc7ad40078c52004402081650072007476e8013000e039407380ef01da01bc1b6862d00923b7c7a28807015e20dc0ad81510a2e14cc08d80371bb23fb46ef404998ea43746e64007802218a402081650072007476e80491b9e001c20284031b9a370486e81dd18ea01bc6868d56800f00e400e8dcf096e30640dc8d5703da05742ea818b009601bc3bb876f06da07e43d187b31c061f5488181711e72344c003838b071223ec2aa8201023a0a1c15a4049802218a402081b902ca00e400e8edd070e00b427e83c91dbe15e440188090ee21d7c0248f77009601bc0f68771009607a401c801d036a354c20781dd1ab218b46b085190b5615340c94049805a0e1c314801100823b7c405822f10061eb43cf87891e8a02bc2bc84fd07ba1014024800502361ffc2c7804d02ba344c0628760809b059401c8d531ab2077429990dd00de21d40ac8c57047e095c1118aca800b017c0dc8f3b01960334002806102e205cc33a828b0aa202cc3c087630f8a427415882b317aa204a020c165007200740098cbb1bc237441c3802d00823cb480290dd03ba31fc0378d0d1ab901060098cbb009a31fc0208d5c809b05940268039003a378486e8ddb009e1dbc0de804a809f1e846ae404d802632ec01c80e701de31fc86e8dda806f077c6ec84b7196d00460088405080600dc69a8ddd1e1a372201bc01107be18a401c801d006e34c46968d1f0c5a0ce469b4037880a18a401c801d006e37646e68d590c5a3cb45638dde806f100c01c801d1e1a18b46e08dc5200a354c5638dca802318a401c801d0006004c0508083002232e46128de11bc6373c0128edf096a200c6ec8771018601bc0768f90802307dc01c801d1dba004c01b85d5012a32d425b801100de03b40f7816701a602e46e68c75102e042c4554011806e025410f8629002200e400180c3009e37343168dc10462375402687f502fe31d201bc629002200e400e8013186232f406e8ddd0c5a37ac047851900de013c6e4804d006e0344640404f8006013c37480fc81bb004c65e8c310c52))) (q (q (ReplayFast.packedGroup 6 0x100c00680d90132007404f800f023202b4063400f8132002401180a9001a036407a844310f2046c092808500ba3cfc8688786801b0024201802301520034007803701320074299809f002e00ec01087f51e6210fc11b80648043021401b80090806002c06e80ab15b5005e00680850012100c00780370132007404f84b7001603743bc81d100a5003e0068085001e027c004800b01ba105c01180a901ce100c1c28879023602ac2ff400f8846104407b8f810f62183c793400d8016003421187b10276104421181870bb6176425f800b019a000c0348e7f012602340c486f701c6004c05a806f025a1ab409885e30db9003600580230152026400e812517623be4080809f09be003c2998ec7135a03cc0374009804e003404c803f010a002476580d88013009c0068099007e0214092803301ba007404f80cd000612cc2028017002614f400480ff02aa189437a805300fe03f4012811d004200dc1db848502810026013800d0132008c05480f5080a007404f84b300660374037806b00961ddc3bc87b300a6175406d81d1001200dc61d81e080d7009c0068065826201ba00bc027001a026401180a901ea007404f84b30a32005c03786d70262136a00bc027001a026400e809f0a3200cc06e87030e3e00fc0428023015203d4202812501fe037c029871514a6231c0c087a1002e1dbc039403f804e003401f80d90132007404f80650252446421f86250026146403581c080cb009c006803f01b2101404c801d013e12dc01980dd00fe019401b802500a501960328027001a0f34427801700d707b40294065804e003403f803f01b2101401980c101ba026400e809f004602a478f8e8d0ede046c4008edf006e108c1e688831daa183c7ec86571a4900fe013800d019a000c206803f084601942b0856b012619640454065807e0d64013403f804e003401f807f004602a402e803301ba00dc1c3802d1dbe200c3ab8f0d004e003400b815d00a500fe79e80268067009c006800a804f009c01f80e1006602f431380830c5606b400980a1158e01aa02ac1ad00f5009e0708027207602e2019c01d01a5009e069801d017a038429d841d035a0284013803f0816189c31580830256004c00c81d6804f038420591428047008c01380368047026401182b70046018c1e8902108d63ca406c80330c4a004a019c01d013e12cc06e85750066108c28c870310a207fc02a40238132009c0118f2b006d008e011810900de03841c2801d00ca002c06c80dd013e036c029402380ee03840328e0d001602ec00e80910476036406e809f01c6105c29e807900461cf443d806f010a059c029407980fe0f2c08e8021002e0edc0bb86f5024101de21f800b003a019403f80d901ba027c07083cb207e1fd4118805280cb0264031c45b021614dc05340278132018c0708d4f004d018e0318027003a002c05d806501c606640378077011e37aa03bc02700c6038c0cc806f0262014c06c8063072a38341e38027004600741c380f901b601dc04e90e91971019605d8063072a383400e83ab00163b741e38027004600b429e873d00de019443d81d9022e0f6403c84a8822f018c013873d004602ec43d81d900de00741d5800b1dba00b47db807988d604c487f83ae80cb018c1ca8e0d003a0eac0058edd078e10fc1cd87f5100208d40058625022d018e085806308b614da031c10b004e008c00e83ab01c6116c29980bb21e641a46368d211e1e402c032800f0b7a01e2013d0dd005a009c03180d901c21004005813280c7009c016801d070e036400b809f01c210042598413078e002c06e80bb0c4a004c28c8703026e11ac031843f1e6202b63fa87a100a5018e00e809f00160374259840100c60f9c055c5d500a5018e00e809f015601bc00580dd106e081c08d806300a612cc2008d2903fe1db2031c109019a000c08f8279015a018a09bc413222e408a013c01d07563e54010811d00fe036400b809f07921014209800b081e045c7ad845f07624154042880301de1dc44eb804b0212048200dc01b026e009a000c00102f900a600080288277000488e412f800204ba09cc0010b3d04d600090d8824f0004093413380020842098c001041d029e00080a6825b00040e54129800207aa091c001076504860008f40823b00040ca4119800206fa08bc00104c900be000802e82270004869410f80022eaa086c0011949041e0008c9e820b000467140f18002368a074c0011b3503960008ce081c7000409040e1800235e206ec0011b2d03660008d9081af00046a040d58002329a069c00119b103460008bf4819b00045f740cb8002367a062c00118c1030e0008cde817f00046d240bd800235f205cc0011af502ce0008c648163000462440af8002318a054c00118bd02960008c668147000467240a18002360204fc0011b2502660008cdc812f000464c40958002328a044c001195102160008ca0810700046bf407f8002365203ec0011b3901ae0008d3a80c300046a1405f8002351a02dc0011a89014e0008d3e80a30004666404f80023152026c0011b0d01260008d8c808f00046c440458002336a021c00118b901060008d3c807f00046bb40398002362a01bc0011b0900d60008be6804f00040e940218002073a00fc0011a39005e0008d1880230004664400d880e418c008801f001a) (ReplayFast.packedGroup 5 0x4ac2bc8b61085a033a003c0050002010c00180af001618ac0d68013014a44cc0598ac7009d000e0028001003a02c2000c0090806000400e80070006011c074801d00160344014810d096a189c07881ad017e00940304003800e002c315801300060134313807d035a032c56380d68007002c000862b0026146400e841d0816006400386270a7602ec5d681ad001a04ac007800301de035406780888007002c29d80bb001a06b420e86270c56004c28c84b3003a102c00c800901f610fc00880150006022200ac0bb0212040c08a809108de0c34043400380161074004802f0006017a008c02d0a3212cc38189b1026e00f4235801b1569003e005862b00261464205801d083a0124083870301de294c0848075005e1b5c5b7400d824a03aa003c06300030004022400381da0322000c10f0002002c20e800900060164284800d035a189c0828011000e0144064802e801b000c000800b083a043c02c850901da019c0174001808a030c0078509001a12c4259809b00020392007c4b5001b0024201800b0c4e041402880250045001600a8005001a01b4005807101d10036006800500da003c00480c1035a002c20e80032266009c07280d1017e03c47d7801f022200bc09c80c900c1009e02a800a801f002c007801d025e1422007c00b01ca309c086400d800a02dc0234005800a0054026800b0a5e00240058015000a0134204841d001a004c01a806d000606b410c8187026a041c0228081005e03240204005801e009c0028105035a028c5638050800b009c0d68413005a002400a800b083a00ac02b81ff00621c0c002807d03fe002c20e8009184e039c040802f000a0354064805a800b001486040318016107400480cb184e00c2015c00b083a005400481250056032c018c08901ce020401780c900bd00ae092811b005a0054005800901ce00c401580810066035456380968067100c20983c7070a12dc7468f3b0bfe04843c587f9100a40fc7098b5f1dbe110422285588063002403e80951a964302013c6270015005e808907900ad004600480111f5e028a00ac00b001200541e383cb0c4e00e200ac4cd001601b4038801501ca002400584b3008a00b400b8519002618c4082817b004706b405140178012110c07a80fa802b002406387f51c061334005806d00e210740018015002e04340688f3f08aa369c08d802f06c20dac15d8f5e802f002c0048015002e0534010c62b0025005e0368122802b03d4005841d024a015c00484cd00da01c400b8b87002a00bc0f78060802b002c7f28031002a06b4093401780120534007c013001b18ac005c009070a008c054800b01ba)) (q (ReplayFast.packedGroup 1 0x1400181ad0149000e0028001000e031400180af0a321c7c0048043078e002c20e85f90e06005c00683d716aa14ec058400d8e0617e4021800b0166) (ReplayFast.packedGroup 0 0x800b0f62000c30482b88007000400583cf0225000600580210002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25930 : (runProg 6 (evenMask 217) (s25930,get4 s25930 0) p25930).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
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
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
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
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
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
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h4 h6 h8 h68 h70 h71 h85 h108 h118 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u6 (R u4 (R u1 Z36 1) 4) 6)
  have u7 := (R u71 Z300 71)
  have u72 := (R u8 Z353 8)
  have u16 := (R u8 (R u6 (R u4 Z364 4) 6) 8)
  have u24 := (R u8 (R u6 (R u4 Z365 4) 6) 8)
  have u40 := (R u8 (R u6 (R u4 Z366 4) 6) 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u54 := (R u118 Z2753 118)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s25930 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3642,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1161,Z5112,Z1161,Z1161⟩,⟨(R u37 Z1910 37),(R Z6492 u24 24),(R u37 Z1910 37),(R u37 Z1910 37)⟩,(R Z2830 u56 56)⟩,⟨⟨Z492,Z3880,Z492,Z492⟩,⟨(R u91 Z1392 91),Z5316,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2251 108),(R Z7270 u40 40),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 Z2977 121)⟩,⟨⟨Z701,Z4336,Z701,Z701⟩,⟨Z1533,Z5487,Z1533,Z1533⟩,⟨Z2408,(R (R Z7467 u16 16) u40 40),Z2408,Z2408⟩,Z3211⟩,⟨⟨Z921,Z4648,Z921,Z921⟩,⟨Z1657,Z6180,Z1657,Z1657⟩,⟨Z2626,(R Z7650 u24 24),Z2626,Z2626⟩,Z3433⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3715,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u120 Z1240 120),Z5137,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u101 Z1996 101),(R Z6609 u40 40),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u120 Z2894 120)⟩,⟨⟨(R u91 Z544 91),Z4104,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1425 91),Z5373,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2267 108),(R (R Z7335 u24 24) u40 40),(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R Z3073 u44 44)⟩,⟨⟨(R Z747 u16 16),Z4428,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1550,Z5574,Z1550,Z1550⟩,⟨(R u108 Z2462 108),(R Z7511 u24 24),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3265⟩,⟨⟨(R u91 Z964 91),Z4732,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1752,Z6285,Z1752,Z1752⟩,⟨Z2661,(R Z7677 u24 24),Z2661,Z2661⟩,Z3491⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z3763,(R u8 (R u4 Z160 4) 8),(R u8 (R u4 Z160 4) 8)⟩,⟨Z1329,Z5164,Z1329,Z1329⟩,⟨Z2126,Z7178,Z2126,Z2126⟩,(R u57 Z2924 57)⟩,⟨⟨Z618,Z4172,Z618,Z618⟩,⟨(R Z1494 u85 85),Z5410,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u101 Z2313 101),Z7383,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3136 121)⟩,⟨⟨Z807,Z4504,Z807,Z807⟩,⟨(R u91 Z1585 91),Z5712,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u57 Z2490 57),(R (R Z7572 u24 24) u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R u120 Z3299 120)⟩,⟨⟨Z1022,Z5067,Z1022,Z1022⟩,⟨Z1817,(R Z6341 u16 16),Z1817,Z1817⟩,⟨(R u120 Z2685 120),(R Z7733 u40 40),(R u120 Z2685 120),(R u120 Z2685 120)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z424 1),Z3841,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u27 Z1363 27),Z5186,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2159 108),(R Z7232 u24 24),(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z669 u69 69),Z4260,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1511,Z5463,Z1511,Z1511⟩,⟨Z2371,(R (R Z7429 u16 16) u24 24),Z2371,Z2371⟩,(R u118 Z3186 118)⟩,⟨⟨(R u65 Z859 65),Z4572,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1635,Z5782,Z1635,Z1635⟩,⟨(R u118 Z2573 118),(R (R Z7611 u40 40) u85 85),(R u118 Z2573 118),(R u118 Z2573 118)⟩,Z3327⟩,⟨⟨(R Z1065 u5 5),Z5089,(R Z1065 u5 5),(R Z1065 u5 5)⟩,⟨(R u37 Z1882 37),(R Z6454 u24 24),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u120 (R u118 Z2781 118) 120),(R Z7808 u40 40),(R u120 (R u118 Z2781 118) 120),(R u120 (R u118 Z2781 118) 120)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3649,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1180 71),Z5116,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u101 Z1933 101),Z6512,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u120 Z2839 120)⟩,⟨⟨Z501,Z3884,Z501,Z501⟩,⟨(R u27 Z1396 27),Z5320,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2255 108),Z7288,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u121 Z2981 121)⟩,⟨⟨Z709,Z4352,Z709,Z709⟩,⟨Z1537,Z5492,Z1537,Z1537⟩,⟨Z2427,(R Z7485 u16 16),Z2427,Z2427⟩,Z3234⟩,⟨⟨Z927,Z4668,Z927,Z927⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6209,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2641,(R Z7655 u24 24),Z2641,Z2641⟩,Z3443⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3722,(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨Z1254,Z5149,Z1254,Z1254⟩,⟨(R u120 Z2043 120),(R Z6614 u40 40),(R u120 Z2043 120),(R u120 Z2043 120)⟩,(R u120 (R u118 Z2898 118) 120)⟩,⟨⟨(R u91 Z557 91),Z4128,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1429 91),Z5379,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2271 108),(R Z7341 u24 24),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R Z3077 u44 44)⟩,⟨⟨Z754,Z4444,Z754,Z754⟩,⟨(R u27 Z1554 27),Z5606,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u108 Z2468 108),Z7518,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3271⟩,⟨⟨(R u91 Z973 91),Z4980,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1763,(R (R Z6301 u16 16) u24 24),Z1763,Z1763⟩,⟨(R Z2668 u56 56),(R Z7684 u24 24),(R Z2668 u56 56),(R Z2668 u56 56)⟩,Z3515⟩⟩,⟨⟨⟨(R u8 (R u6 Z263 6) 8),Z3789,(R u8 (R u6 Z263 6) 8),(R u8 (R u6 Z263 6) 8)⟩,⟨Z1345,Z5171,Z1345,Z1345⟩,⟨(R Z2140 u44 44),(R (R Z7190 u16 16) u24 24),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u121 Z2930 121)⟩,⟨⟨(R Z639 u5 5),Z4188,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1499 u85 85),Z5432,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u101 Z2322 101),(R (R Z7399 u16 16) u24 24),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3143 121)⟩,⟨⟨Z815,Z4520,Z815,Z815⟩,⟨(R u91 Z1592 91),Z5737,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2529 121),(R (R Z7577 u24 24) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R u120 Z3305 120)⟩,⟨⟨Z1033,Z5073,Z1033,Z1033⟩,⟨(R u4 Z1828 4),(R Z6369 u40 40),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 Z2691 120),(R Z7746 u40 40),(R u120 Z2691 120),(R u120 Z2691 120)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z450 65),Z3860,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1379 91),Z5193,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2168,(R Z7237 u24 24),Z2168,Z2168⟩,(R u57 Z2949 57)⟩,⟨⟨Z677,Z4280,Z677,Z677⟩,⟨Z1515,Z5470,Z1515,Z1515⟩,⟨Z2378,(R (R Z7436 u16 16) u40 40),Z2378,Z2378⟩,(R u118 Z3193 118)⟩,⟨⟨Z894,Z4588,Z894,Z894⟩,⟨Z1642,Z5846,Z1642,Z1642⟩,⟨(R u118 Z2580 118),(R Z7634 u24 24),(R u118 Z2580 118),(R u118 Z2580 118)⟩,Z3351⟩,⟨⟨Z1095,Z5093,Z1095,Z1095⟩,⟨(R u101 Z1889 101),(R (R Z6461 u24 24) u40 40),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u120 (R u118 Z2791 118) 120),(R Z7814 u40 40),(R u120 (R u118 Z2791 118) 120),(R u120 (R u118 Z2791 118) 120)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1194 71),Z5127,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u118 (R u101 Z1939 101) 118),Z6556,(R u118 (R u101 Z1939 101) 118),(R u118 (R u101 Z1939 101) 118)⟩,Z2858⟩,⟨⟨Z508,Z4060,Z508,Z508⟩,⟨(R u27 Z1400 27),Z5325,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2259 108),(R Z7301 u16 16),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z718 u70 70),Z4380,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1541,Z5498,Z1541,Z1541⟩,⟨Z2432,(R Z7495 u85 85),Z2432,Z2432⟩,Z3252⟩,⟨⟨Z932,Z4684,Z932,Z932⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6248 u24 24),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2646,(R (R Z7661 u24 24) u40 40),Z2646,Z2646⟩,Z3449⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3746,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5154,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u57 Z2067 57),(R Z6624 u40 40),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u120 Z2902 120)⟩,⟨⟨(R u4 Z567 4),Z4140,(R u4 Z567 4),(R u4 Z567 4)⟩,⟨Z1455,Z5388,Z1455,Z1455⟩,⟨Z2276,Z7349,Z2276,Z2276⟩,(R u108 Z3095 108)⟩,⟨⟨Z760,Z4464,Z760,Z760⟩,⟨(R u27 Z1564 27),Z5667,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u108 Z2473 108),(R Z7541 u40 40),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3280⟩,⟨⟨(R u91 Z982 91),Z5041,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1788,(R (R Z6317 u16 16) u40 40),Z1788,Z1788⟩,⟨Z2675,Z7695,Z2675,Z2675⟩,Z3522⟩⟩,⟨⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),Z3822,(R (R u71 (R Z347 u69 69) 71) u72 72),(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨Z1351,Z5176,Z1351,Z1351⟩,⟨(R u108 Z2145 108),(R Z7198 u16 16),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z2934 121)⟩,⟨⟨Z645,Z4212,Z645,Z645⟩,⟨Z1503,Z5444,Z1503,Z1503⟩,⟨Z2342,(R (R Z7418 u16 16) u85 85),Z2342,Z2342⟩,Z3155⟩,⟨⟨(R Z824 u72 72),Z4536,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1603,Z5767,Z1603,Z1603⟩,⟨Z2545,(R Z7588 u85 85),Z2545,Z2545⟩,(R u120 Z3310 120)⟩,⟨⟨(R Z1039 u68 68),Z5079,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u108 Z1852 108),(R (R Z6417 u40 40) u85 85),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u37 Z2712 37),(R Z7772 u40 40),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3574⟩⟩,⟨⟨⟨Z471,Z3864,Z471,Z471⟩,⟨(R u91 Z1383 91),Z5214,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2194 u44 44),Z7248,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u57 Z2953 57)⟩,⟨⟨Z681,Z4304,Z681,Z681⟩,⟨Z1519,Z5474,Z1519,Z1519⟩,⟨Z2382,(R (R Z7445 u16 16) u40 40),Z2382,Z2382⟩,Z3197⟩,⟨⟨(R Z904 u2 2),Z4604,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨Z1649,Z5854,Z1649,Z1649⟩,⟨Z2587,(R Z7639 u24 24),Z2587,Z2587⟩,Z3373⟩,⟨⟨(R u6 Z1112 6),Z5099,(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨(R u101 Z1894 101),(R Z6469 u24 24),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u120 (R u118 Z2795 118) 120),Z7848,(R u120 (R u118 Z2795 118) 120),(R u120 (R u118 Z2795 118) 120)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3707,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1232,Z5132,Z1232,Z1232⟩,⟨(R u101 Z1985 101),(R Z6571 u40 40),(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u120 (R u118 Z2889 118) 120)⟩,⟨⟨Z512,Z4084,Z512,Z512⟩,⟨(R u91 Z1421 91),Z5356,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2263 108),(R (R Z7320 u24 24) u85 85),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z723 u70 70),Z4412,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1545,Z5507,Z1545,Z1545⟩,⟨Z2438,(R (R Z7504 u24 24) u40 40),Z2438,Z2438⟩,Z3260⟩,⟨⟨Z936,Z4704,Z936,Z936⟩,⟨Z1733,(R Z6264 u40 40),Z1733,Z1733⟩,⟨Z2651,(R (R Z7666 u24 24) u40 40),Z2651,Z2651⟩,Z3463⟩⟩,⟨⟨⟨(R u8 (R u4 Z147 4) 8),Z3756,(R u8 (R u4 Z147 4) 8),(R u8 (R u4 Z147 4) 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5159,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u121 Z2106 121),Z6672,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u120 Z2910 120)⟩,⟨⟨Z603,Z4156,Z603,Z603⟩,⟨Z1469,Z5405,Z1469,Z1469⟩,⟨(R u101 Z2304 101),(R Z7372 u40 40),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u71 Z770 71),Z4480,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u27 Z1571 27),Z5693,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u108 Z2478 108),(R (R Z7567 u24 24) u85 85),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3294⟩,⟨⟨(R u4 Z1005 4),Z5063,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1811,(R Z6328 u16 16),Z1811,Z1811⟩,⟨(R u120 Z2679 120),(R Z7708 u40 40),(R u120 Z2679 120),(R u120 Z2679 120)⟩,Z3531⟩⟩,⟨⟨⟨(R u71 (R Z352 u69 69) 71),Z3833,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨Z1355,Z5181,Z1355,Z1355⟩,⟨(R u108 Z2155 108),(R Z7227 u24 24),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 Z2940 121)⟩,⟨⟨Z660,Z4244,Z660,Z660⟩,⟨Z1507,Z5452,Z1507,Z1507⟩,⟨Z2351,(R (R Z7424 u16 16) u24 24),Z2351,Z2351⟩,(R Z3179 u54 54)⟩,⟨⟨(R Z828 u72 72),Z4556,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R (R Z1630 u16 16) u24 24),Z5776,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R Z2563 u54 54),(R (R Z7606 u40 40) u85 85),(R Z2563 u54 54),(R Z2563 u54 54)⟩,Z3321⟩,⟨⟨Z1044,Z5085,Z1044,Z1044⟩,⟨(R Z1867 u68 68),(R Z6432 u85 85),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u118 (R u101 Z2732 101) 118),(R Z7803 u40 40),(R u118 (R u101 Z2732 101) 118),(R u118 (R u101 Z2732 101) 118)⟩,Z3579⟩⟩,⟨⟨⟨(R Z480 u2 2),Z3874,(R Z480 u2 2),(R Z480 u2 2)⟩,⟨(R u91 Z1388 91),Z5221,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2201 108),Z7261,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u6 Z691 6),Z4324,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1529,Z5480,Z1529,Z1529⟩,⟨Z2401,(R (R Z7462 u16 16) u40 40),Z2401,Z2401⟩,(R u118 Z3202 118)⟩,⟨⟨Z910,Z4624,Z910,Z910⟩,⟨Z1653,Z5861,Z1653,Z1653⟩,⟨Z2600,(R (R Z7644 u24 24) u40 40),Z2600,Z2600⟩,Z3380⟩,⟨⟨(R u118 Z1136 118),Z5106,(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨(R u101 Z1899 101),(R Z6478 u24 24),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2806,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3644,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1169 u7 7) u24 24),Z5113,(R (R Z1169 u7 7) u24 24),(R (R Z1169 u7 7) u24 24)⟩,⟨(R u37 (R u6 Z1912 6) 37),(R Z6502 u40 40),(R u37 (R u6 Z1912 6) 37),(R u37 (R u6 Z1912 6) 37)⟩,(R Z2831 u56 56)⟩,⟨⟨Z497,Z3881,Z497,Z497⟩,⟨(R u91 Z1393 91),Z5317,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2252 108),(R Z7271 u40 40),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z2978 121)⟩,⟨⟨Z703,Z4340,Z703,Z703⟩,⟨Z1534,Z5488,Z1534,Z1534⟩,⟨Z2414,(R Z7475 u16 16),Z2414,Z2414⟩,Z3219⟩,⟨⟨Z923,Z4652,Z923,Z923⟩,⟨Z1658,(R Z6181 u85 85),Z1658,Z1658⟩,⟨Z2632,(R Z7651 u24 24),Z2632,Z2632⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u120 Z1242 120),Z5139,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u101 (R u71 Z1997 71) 101),(R Z6610 u40 40),(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,(R u120 Z2895 120)⟩,⟨⟨(R u91 Z548 91),Z4112,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1426 91),Z5375,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2268 108),(R Z7337 u24 24),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3074⟩,⟨⟨(R (R Z749 u7 7) u16 16),Z4432,(R (R Z749 u7 7) u16 16),(R (R Z749 u7 7) u16 16)⟩,⟨Z1551,Z5587,Z1551,Z1551⟩,⟨Z2463,Z7512,Z2463,Z2463⟩,Z3267⟩,⟨⟨(R u91 Z967 91),Z4905,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1759,(R Z6296 u16 16),Z1759,Z1759⟩,⟨Z2662,(R Z7678 u24 24),Z2662,Z2662⟩,Z3495⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3780,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨Z1330,Z5165,Z1330,Z1330⟩,⟨Z2135,(R Z7180 u40 40),Z2135,Z2135⟩,(R u57 Z2925 57)⟩,⟨⟨Z621,Z4180,Z621,Z621⟩,⟨(R Z1495 u85 85),Z5411,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u101 Z2316 101),Z7387,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3137 121)⟩,⟨⟨Z809,Z4508,Z809,Z809⟩,⟨(R u91 Z1586 91),Z5716,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u57 Z2493 57),(R (R Z7573 u24 24) u85 85),(R u57 Z2493 57),(R u57 Z2493 57)⟩,(R u120 Z3301 120)⟩,⟨⟨Z1026,Z5070,Z1026,Z1026⟩,⟨Z1818,(R Z6349 u85 85),Z1818,Z1818⟩,⟨(R u120 Z2686 120),(R Z7742 u40 40),(R u120 Z2686 120),(R u120 Z2686 120)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z434 65),Z3854,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1365 27),Z5190,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2160,(R Z7233 u24 24),Z2160,Z2160⟩,Z2946⟩,⟨⟨(R Z670 u69 69),Z4264,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1512,Z5465,Z1512,Z1512⟩,⟨Z2374,(R (R Z7430 u16 16) u24 24),Z2374,Z2374⟩,Z3187⟩,⟨⟨(R u65 Z866 65),Z4580,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1636,Z5786,Z1636,Z1636⟩,⟨(R u118 Z2574 118),(R Z7623 u85 85),(R u118 Z2574 118),(R u118 Z2574 118)⟩,Z3337⟩,⟨⟨(R Z1066 u5 5),Z5090,(R Z1066 u5 5),(R Z1066 u5 5)⟩,⟨(R u37 Z1883 37),(R Z6457 u24 24),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u120 (R u118 Z2783 118) 120),(R Z7810 u40 40),(R u120 (R u118 Z2783 118) 120),(R u120 (R u118 Z2783 118) 120)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3651,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R u71 Z1182 71),Z5120,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u118 (R u101 Z1934 101) 118),Z6536,(R u118 (R u101 Z1934 101) 118),(R u118 (R u101 Z1934 101) 118)⟩,(R u120 Z2840 120)⟩,⟨⟨Z504,Z3885,Z504,Z504⟩,⟨(R u27 Z1397 27),Z5321,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2256 108),(R (R Z7295 u16 16) u24 24),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 Z2982 121)⟩,⟨⟨Z710,Z4360,Z710,Z710⟩,⟨Z1538,Z5493,Z1538,Z1538⟩,⟨Z2429,(R (R Z7489 u24 24) u85 85),Z2429,Z2429⟩,Z3236⟩,⟨⟨Z929,Z4671,Z929,Z929⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6237,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2642,(R Z7656 u24 24),Z2642,Z2642⟩,Z3445⟩⟩,⟨⟨⟨Z88,Z3724,Z88,Z88⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5150,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u120 Z2049 120),(R Z6616 u40 40),(R u120 Z2049 120),(R u120 Z2049 120)⟩,(R u120 (R u118 Z2899 118) 120)⟩,⟨⟨(R u91 Z558 91),Z4131,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1430 91),Z5380,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2272 108),(R Z7342 u24 24),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u108 Z3090 108)⟩,⟨⟨(R u71 Z755 71),Z4448,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨(R u27 Z1558 27),Z5616,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2470,Z7525,Z2470,Z2470⟩,Z3274⟩,⟨⟨(R u91 Z977 91),Z5003,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1765,(R (R Z6304 u16 16) u24 24),Z1765,Z1765⟩,⟨(R Z2670 u56 56),(R Z7687 u24 24),(R Z2670 u56 56),(R Z2670 u56 56)⟩,Z3517⟩⟩,⟨⟨⟨(R u6 (R (R Z272 u2 2) u5 5) 6),Z3792,(R u6 (R (R Z272 u2 2) u5 5) 6),(R u6 (R (R Z272 u2 2) u5 5) 6)⟩,⟨Z1347,Z5172,Z1347,Z1347⟩,⟨(R Z2141 u44 44),(R Z7191 u16 16),(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z640 u5 5),Z4192,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1500,Z5438,Z1500,Z1500⟩,⟨Z2325,(R (R Z7403 u16 16) u40 40),Z2325,Z2325⟩,(R u121 Z3144 121)⟩,⟨⟨Z816,Z4524,Z816,Z816⟩,⟨(R u91 Z1596 91),Z5758,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2537,(R Z7578 u85 85),Z2537,Z2537⟩,Z3306⟩,⟨⟨(R Z1036 u68 68),Z5074,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u4 Z1834 4),(R Z6370 u40 40),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 Z2692 120),(R Z7747 u40 40),(R u120 Z2692 120),(R u120 Z2692 120)⟩,Z3569⟩⟩,⟨⟨⟨Z455,Z3861,Z455,Z455⟩,⟨(R u91 Z1380 91),Z5198,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2170,(R Z7240 u40 40),Z2170,Z2170⟩,(R u57 Z2950 57)⟩,⟨⟨Z678,Z4288,Z678,Z678⟩,⟨Z1516,Z5471,Z1516,Z1516⟩,⟨Z2379,(R Z7438 u16 16),Z2379,Z2379⟩,Z3194⟩,⟨⟨Z896,Z4592,Z896,Z896⟩,⟨Z1644,Z5850,Z1644,Z1644⟩,⟨(R u118 Z2584 118),(R (R Z7635 u24 24) u40 40),(R u118 Z2584 118),(R u118 Z2584 118)⟩,Z3353⟩,⟨⟨Z1100,Z5095,Z1100,Z1100⟩,⟨(R u101 Z1890 101),(R (R Z6462 u24 24) u40 40),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u120 (R u118 Z2792 118) 120),(R Z7817 u40 40),(R u120 (R u118 Z2792 118) 120),(R u120 (R u118 Z2792 118) 120)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1196 u85 85),Z5128,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1969 37),Z6564,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u120 (R u118 Z2886 118) 120)⟩,⟨⟨Z509,Z4064,Z509,Z509⟩,⟨(R u27 Z1401 27),Z5326,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2260 108),(R Z7302 u16 16),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z719 u70 70),Z4384,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1542,Z5500,Z1542,Z1542⟩,⟨Z2433,(R Z7497 u85 85),Z2433,Z2433⟩,Z3253⟩,⟨⟨Z933,Z4688,Z933,Z933⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6252,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2647,(R (R Z7662 u24 24) u40 40),Z2647,Z2647⟩,Z3456⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3750,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5155,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2096 121),(R Z6625 u40 40),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u120 Z2903 120)⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4144,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1457,Z5401,Z1457,Z1457⟩,⟨(R u37 Z2278 37),(R Z7354 u40 40),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3100⟩,⟨⟨(R u71 Z764 71),Z4468,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u27 Z1565 27),Z5669,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u108 Z2474 108),(R Z7542 u40 40),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3283⟩,⟨⟨Z985,Z5057,Z985,Z985⟩,⟨Z1798,(R (R Z6318 u16 16) u40 40),Z1798,Z1798⟩,⟨Z2676,(R Z7697 u40 40),Z2676,Z2676⟩,Z3524⟩⟩,⟨⟨⟨(R (R u71 (R Z348 u69 69) 71) u72 72),Z3823,(R (R u71 (R Z348 u69 69) 71) u72 72),(R (R u71 (R Z348 u69 69) 71) u72 72)⟩,⟨Z1352,Z5177,Z1352,Z1352⟩,⟨Z2148,(R Z7203 u24 24),Z2148,Z2148⟩,(R u121 Z2935 121)⟩,⟨⟨Z647,Z4220,Z647,Z647⟩,⟨Z1504,Z5445,Z1504,Z1504⟩,⟨Z2345,(R (R Z7419 u16 16) u85 85),Z2345,Z2345⟩,Z3158⟩,⟨⟨(R Z825 u72 72),Z4544,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1606,Z5771,Z1606,Z1606⟩,⟨Z2551,(R (R Z7589 u40 40) u85 85),Z2551,Z2551⟩,Z3313⟩,⟨⟨(R Z1040 u68 68),Z5081,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u108 Z1855 108),(R (R Z6418 u40 40) u85 85),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u37 Z2714 37),(R Z7774 u40 40),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3575⟩⟩,⟨⟨⟨Z472,Z3866,Z472,Z472⟩,⟨(R u91 Z1384 91),Z5215,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2195 u44 44),Z7251,(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u6 Z688 6),Z4308,(R u6 Z688 6),(R u6 Z688 6)⟩,⟨Z1520,Z5476,Z1520,Z1520⟩,⟨Z2388,(R Z7452 u16 16),Z2388,Z2388⟩,(R u118 Z3198 118)⟩,⟨⟨(R Z906 u2 2),Z4612,(R Z906 u2 2),(R Z906 u2 2)⟩,⟨Z1650,Z5855,Z1650,Z1650⟩,⟨Z2591,(R Z7641 u24 24),Z2591,Z2591⟩,Z3375⟩,⟨⟨(R (R Z1117 u24 24) u54 54),Z5100,(R (R Z1117 u24 24) u54 54),(R (R Z1117 u24 24) u54 54)⟩,⟨(R u101 Z1895 101),(R Z6472 u24 24),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u118 Z2796 118),Z7851,(R u118 Z2796 118),(R u118 Z2796 118)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3708,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u120 Z1234 120),Z5133,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u101 Z1986 101),(R Z6572 u40 40),(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u120 Z2890 120)⟩,⟨⟨(R u27 Z518 27),Z4088,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1422 91),Z5357,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2264 108),(R (R Z7324 u40 40) u85 85),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z724,Z4416,Z724,Z724⟩,⟨Z1546,Z5508,Z1546,Z1546⟩,⟨(R (R Z2458 u16 16) u44 44),(R Z7506 u24 24),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3262⟩,⟨⟨(R u27 Z941 27),Z4708,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1734 u2 2),Z6272,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨Z2655,(R Z7673 u24 24),Z2655,Z2655⟩,Z3465⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3758,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1307,Z5160,Z1307,Z1307⟩,⟨(R u121 Z2109 121),(R Z7173 u16 16),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 Z2915 57)⟩,⟨⟨(R u108 Z604 108),Z4160,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1470,Z5406,Z1470,Z1470⟩,⟨(R u101 Z2307 101),(R Z7373 u40 40),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u57 Z3112 57)⟩,⟨⟨Z773,Z4488,Z773,Z773⟩,⟨(R u27 Z1572 27),Z5695,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u108 Z2479 108),(R (R Z7568 u24 24) u85 85),(R u108 Z2479 108),(R u108 Z2479 108)⟩,(R u120 Z3295 120)⟩,⟨⟨(R Z1011 u24 24),Z5064,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1812,(R Z6332 u16 16),Z1812,Z1812⟩,⟨(R u120 Z2680 120),(R Z7710 u40 40),(R u120 Z2680 120),(R u120 Z2680 120)⟩,Z3536⟩⟩,⟨⟨⟨Z406,Z3835,Z406,Z406⟩,⟨Z1356,Z5182,Z1356,Z1356⟩,⟨(R u108 Z2156 108),(R Z7228 u24 24),(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u121 Z2941 121)⟩,⟨⟨(R Z665 u69 69),Z4248,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1508,Z5453,Z1508,Z1508⟩,⟨Z2353,(R (R Z7425 u16 16) u24 24),Z2353,Z2353⟩,(R Z3180 u54 54)⟩,⟨⟨(R Z829 u72 72),Z4560,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R (R Z1631 u16 16) u24 24),Z5778,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨Z2565,(R (R Z7607 u40 40) u85 85),Z2565,Z2565⟩,Z3323⟩,⟨⟨Z1047,Z5086,Z1047,Z1047⟩,⟨(R u37 Z1873 37),(R Z6449 u24 24),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u118 (R u101 Z2734 101) 118),(R Z7804 u40 40),(R u118 (R u101 Z2734 101) 118),(R u118 (R u101 Z2734 101) 118)⟩,Z3589⟩⟩,⟨⟨⟨(R Z481 u2 2),Z3875,(R Z481 u2 2),(R Z481 u2 2)⟩,⟨(R u91 Z1389 91),Z5276,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2205 108),(R Z7266 u40 40),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z694 u16 16),Z4327,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1530,Z5481,Z1530,Z1530⟩,⟨Z2403,(R (R Z7463 u16 16) u40 40),Z2403,Z2403⟩,Z3203⟩,⟨⟨Z914,Z4628,Z914,Z914⟩,⟨Z1654,(R Z5906 u24 24),Z1654,Z1654⟩,⟨Z2616,(R Z7646 u24 24),Z2616,Z2616⟩,Z3415⟩,⟨⟨(R u118 Z1139 118),Z5107,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u101 Z1901 101),(R Z6480 u24 24),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2824,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3645,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1170 u24 24),Z5114,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u37 (R u6 Z1914 6) 37),(R Z6504 u40 40),(R u37 (R u6 Z1914 6) 37),(R u37 (R u6 Z1914 6) 37)⟩,(R u120 Z2834 120)⟩,⟨⟨Z498,Z3882,Z498,Z498⟩,⟨Z1394,Z5318,Z1394,Z1394⟩,⟨(R u108 Z2253 108),Z7279,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 Z2979 121)⟩,⟨⟨Z704,Z4344,Z704,Z704⟩,⟨Z1535,Z5489,Z1535,Z1535⟩,⟨Z2415,(R Z7477 u16 16),Z2415,Z2415⟩,Z3220⟩,⟨⟨Z924,Z4656,Z924,Z924⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6185 u24 24),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2633,(R (R Z7652 u24 24) u40 40),Z2633,Z2633⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3718,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u120 Z1245 120),Z5141,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u101 (R u71 Z1999 71) 101),(R Z6612 u40 40),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,(R u120 (R u118 Z2896 118) 120)⟩,⟨⟨(R u91 Z550 91),Z4116,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1427 91),Z5376,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2269 108),(R Z7338 u24 24),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R Z3075 u44 44)⟩,⟨⟨(R u71 Z752 71),Z4436,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1552,Z5596,Z1552,Z1552⟩,⟨Z2465,(R Z7514 u40 40),Z2465,Z2465⟩,Z3268⟩,⟨⟨(R u91 Z970 91),Z4910,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1760,(R (R Z6297 u16 16) u85 85),Z1760,Z1760⟩,⟨Z2663,(R Z7680 u24 24),Z2663,Z2663⟩,Z3508⟩⟩,⟨⟨⟨(R u4 (R Z165 u2 2) 4),Z3784,(R u4 (R Z165 u2 2) 4),(R u4 (R Z165 u2 2) 4)⟩,⟨Z1331,Z5169,Z1331,Z1331⟩,⟨Z2137,Z7182,Z2137,Z2137⟩,(R u57 Z2926 57)⟩,⟨⟨Z630,Z4184,Z630,Z630⟩,⟨Z1496,Z5428,Z1496,Z1496⟩,⟨(R u101 Z2317 101),Z7391,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3138 121)⟩,⟨⟨Z810,Z4512,Z810,Z810⟩,⟨(R u91 Z1590 91),Z5735,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2516 121),(R (R Z7574 u24 24) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3303⟩,⟨⟨Z1028,Z5071,Z1028,Z1028⟩,⟨Z1821,(R Z6353 u24 24),Z1821,Z1821⟩,⟨Z2688,(R Z7743 u40 40),Z2688,Z2688⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z437 65),Z3858,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1377 27),Z5191,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2161,(R Z7234 u24 24),Z2161,Z2161⟩,(R u57 Z2947 57)⟩,⟨⟨Z671,Z4272,Z671,Z671⟩,⟨Z1513,Z5466,Z1513,Z1513⟩,⟨Z2376,(R (R Z7432 u16 16) u24 24),Z2376,Z2376⟩,Z3188⟩,⟨⟨Z883,Z4584,Z883,Z883⟩,⟨Z1640,Z5787,Z1640,Z1640⟩,⟨(R u118 Z2578 118),(R Z7626 u85 85),(R u118 Z2578 118),(R u118 Z2578 118)⟩,Z3339⟩,⟨⟨(R Z1067 u5 5),Z5091,(R Z1067 u5 5),(R Z1067 u5 5)⟩,⟨(R u37 Z1885 37),(R Z6458 u24 24),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u118 Z2784 118),(R Z7811 u40 40),(R u118 Z2784 118),(R u118 Z2784 118)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1184 71),Z5124,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u101 Z1936 101),(R Z6538 u40 40),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u120 Z2841 120)⟩,⟨⟨Z506,Z3886,Z506,Z506⟩,⟨(R u27 Z1398 27),Z5322,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2257 108),(R Z7296 u16 16),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z2998⟩,⟨⟨Z713,Z4364,Z713,Z713⟩,⟨Z1539,Z5494,Z1539,Z1539⟩,⟨Z2430,(R Z7491 u85 85),Z2430,Z2430⟩,Z3237⟩,⟨⟨Z930,Z4672,Z930,Z930⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6241 u85 85),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2644,(R Z7658 u24 24),Z2644,Z2644⟩,Z3446⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3742,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5151,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u120 Z2054 120),(R Z6621 u40 40),(R u120 Z2054 120),(R u120 Z2054 120)⟩,(R u120 (R u118 Z2900 118) 120)⟩,⟨⟨Z560,Z4132,Z560,Z560⟩,⟨Z1446,Z5381,Z1446,Z1446⟩,⟨(R u108 Z2273 108),(R Z7345 u40 40),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u108 Z3092 108)⟩,⟨⟨(R u71 Z758 71),Z4452,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨(R u27 Z1559 27),Z5661,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2471,(R Z7531 u40 40),Z2471,Z2471⟩,Z3276⟩,⟨⟨(R u91 Z979 91),Z5014,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1773,(R Z6305 u16 16),Z1773,Z1773⟩,⟨(R Z2672 u56 56),Z7688,(R Z2672 u56 56),(R Z2672 u56 56)⟩,Z3519⟩⟩,⟨⟨⟨(R u71 Z343 71),Z3799,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨Z1348,Z5173,Z1348,Z1348⟩,⟨(R Z2143 u44 44),(R (R Z7194 u16 16) u40 40),(R Z2143 u44 44),(R Z2143 u44 44)⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z642 u5 5),Z4196,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1501,Z5441,Z1501,Z1501⟩,⟨Z2329,(R (R (R Z7411 u16 16) u24 24) u85 85),Z2329,Z2329⟩,(R u121 Z3149 121)⟩,⟨⟨Z819,Z4528,Z819,Z819⟩,⟨(R u91 Z1597 91),Z5759,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2541,(R (R Z7580 u40 40) u85 85),Z2541,Z2541⟩,(R u120 Z3308 120)⟩,⟨⟨Z1037,Z5076,Z1037,Z1037⟩,⟨(R u108 Z1846 108),(R (R Z6401 u24 24) u85 85),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2697,(R Z7770 u40 40),Z2697,Z2697⟩,Z3570⟩⟩,⟨⟨⟨Z459,Z3862,Z459,Z459⟩,⟨(R u91 Z1381 91),Z5212,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2181,Z7242,Z2181,Z2181⟩,(R u57 Z2951 57)⟩,⟨⟨(R u6 Z679 6),Z4292,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1517,Z5472,Z1517,Z1517⟩,⟨Z2380,(R Z7440 u16 16),Z2380,Z2380⟩,(R u118 Z3195 118)⟩,⟨⟨Z898,Z4596,Z898,Z898⟩,⟨Z1646,Z5851,Z1646,Z1646⟩,⟨(R u118 Z2585 118),(R Z7637 u24 24),(R u118 Z2585 118),(R u118 Z2585 118)⟩,Z3359⟩,⟨⟨(R u6 Z1101 6),Z5096,(R u6 Z1101 6),(R u6 Z1101 6)⟩,⟨(R u101 Z1891 101),(R (R Z6463 u24 24) u40 40),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u120 (R u118 Z2793 118) 120),Z7836,(R u120 (R u118 Z2793 118) 120),(R u120 (R u118 Z2793 118) 120)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1229,Z5129,Z1229,Z1229⟩,⟨(R u37 Z1970 37),(R Z6569 u40 40),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u120 (R u118 Z2887 118) 120)⟩,⟨⟨Z510,Z4072,Z510,Z510⟩,⟨(R u27 Z1403 27),Z5330,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2261 108),(R Z7303 u16 16),(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z721 u70 70),Z4396,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1543,Z5501,Z1543,Z1543⟩,⟨Z2434,(R Z7501 u24 24),Z2434,Z2434⟩,Z3258⟩,⟨⟨Z934,Z4692,Z934,Z934⟩,⟨Z1712,(R Z6261 u40 40),Z1712,Z1712⟩,⟨Z2649,(R (R Z7663 u24 24) u40 40),Z2649,Z2649⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3752,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5156,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u121 Z2100 121),(R Z6626 u40 40),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u120 Z2904 120)⟩,⟨⟨Z592,Z4148,Z592,Z592⟩,⟨Z1461,Z5402,Z1461,Z1461⟩,⟨(R u37 Z2285 37),(R Z7362 u40 40),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3105⟩,⟨⟨(R u71 Z765 71),Z4472,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u27 Z1566 27),Z5670,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2476,(R Z7544 u40 40),Z2476,Z2476⟩,(R u120 Z3292 120)⟩,⟨⟨Z989,Z5059,Z989,Z989⟩,⟨Z1799,(R (R Z6320 u16 16) u40 40),Z1799,Z1799⟩,⟨Z2677,(R Z7706 u40 40),Z2677,Z2677⟩,Z3525⟩⟩,⟨⟨⟨(R (R u71 (R Z349 u69 69) 71) u72 72),Z3824,(R (R u71 (R Z349 u69 69) 71) u72 72),(R (R u71 (R Z349 u69 69) 71) u72 72)⟩,⟨Z1353,Z5178,Z1353,Z1353⟩,⟨Z2150,(R (R Z7215 u24 24) u85 85),Z2150,Z2150⟩,(R u121 Z2938 121)⟩,⟨⟨Z648,Z4228,Z648,Z648⟩,⟨Z1505,Z5448,Z1505,Z1505⟩,⟨Z2346,(R (R Z7421 u16 16) u85 85),Z2346,Z2346⟩,Z3170⟩,⟨⟨Z826,Z4548,Z826,Z826⟩,⟨(R (R Z1627 u16 16) u24 24),Z5773,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2556,(R Z7595 u85 85),Z2556,Z2556⟩,Z3317⟩,⟨⟨(R Z1041 u68 68),Z5082,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u108 Z1858 108),(R (R Z6419 u40 40) u85 85),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u37 Z2716 37),(R Z7775 u40 40),(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3577⟩⟩,⟨⟨⟨Z475,Z3868,Z475,Z475⟩,⟨(R u91 Z1385 91),Z5219,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2197 108),(R Z7257 u40 40),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u6 Z689 6),Z4312,(R u6 Z689 6),(R u6 Z689 6)⟩,⟨Z1527,Z5478,Z1527,Z1527⟩,⟨Z2389,(R (R Z7453 u16 16) u40 40),Z2389,Z2389⟩,(R u118 Z3199 118)⟩,⟨⟨(R Z908 u2 2),Z4616,(R Z908 u2 2),(R Z908 u2 2)⟩,⟨Z1651,Z5856,Z1651,Z1651⟩,⟨Z2594,(R Z7642 u24 24),Z2594,Z2594⟩,Z3376⟩,⟨⟨Z1132,Z5103,Z1132,Z1132⟩,⟨(R u101 Z1896 101),(R Z6476 u24 24),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u118 Z2797 118),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3710,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u120 Z1236 120),Z5135,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u101 (R u71 Z1988 71) 101),(R Z6605 u40 40),(R u101 (R u71 Z1988 71) 101),(R u101 (R u71 Z1988 71) 101)⟩,(R u120 Z2892 120)⟩,⟨⟨(R u27 Z522 27),Z4096,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1423 91),Z5360,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2265 108),(R Z7332 u24 24),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z737,Z4420,Z737,Z737⟩,⟨Z1547,Z5548,Z1547,Z1547⟩,⟨(R (R (R Z2460 u16 16) u40 40) u44 44),(R Z7507 u24 24),(R (R (R Z2460 u16 16) u40 40) u44 44),(R (R (R Z2460 u16 16) u40 40) u44 44)⟩,Z3263⟩,⟨⟨(R u27 Z945 27),Z4724,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1735 u2 2),Z6276,(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨Z2656,(R Z7674 u24 24),Z2656,Z2656⟩,Z3488⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z3760,(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,⟨Z1319,Z5162,Z1319,Z1319⟩,⟨Z2112,(R Z7176 u24 24),Z2112,Z2112⟩,(R u57 Z2917 57)⟩,⟨⟨(R u108 Z610 108),Z4164,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1476,Z5407,Z1476,Z1476⟩,⟨(R u101 Z2310 101),(R Z7375 u40 40),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u57 Z3118 57)⟩,⟨⟨Z804,Z4492,Z804,Z804⟩,⟨(R u91 Z1580 91),Z5700,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u108 Z2480 108),(R (R Z7569 u24 24) u85 85),(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3297⟩,⟨⟨Z1016,Z5065,Z1016,Z1016⟩,⟨Z1813,(R Z6333 u16 16),Z1813,Z1813⟩,⟨Z2681,(R Z7711 u40 40),Z2681,Z2681⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z411 1),Z3839,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1357,Z5184,Z1357,Z1357⟩,⟨(R u108 Z2157 108),(R Z7229 u24 24),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z666 u69 69),Z4252,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1509,Z5461,Z1509,Z1509⟩,⟨Z2354,(R (R (R Z7426 u16 16) u24 24) u40 40),Z2354,Z2354⟩,Z3181⟩,⟨⟨(R u1 Z836 1),Z4564,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R (R Z1632 u16 16) u24 24),Z5780,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R u118 Z2568 118),(R (R Z7608 u40 40) u85 85),(R u118 Z2568 118),(R u118 Z2568 118)⟩,Z3325⟩,⟨⟨Z1051,Z5087,Z1051,Z1051⟩,⟨(R u37 Z1875 37),(R Z6450 u24 24),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u101 Z2740 101),(R Z7806 u40 40),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3591⟩⟩,⟨⟨⟨(R Z484 u2 2),Z3876,(R Z484 u2 2),(R Z484 u2 2)⟩,⟨(R u91 Z1390 91),Z5313,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2222,(R Z7267 u40 40),Z2222,Z2222⟩,(R u121 Z2975 121)⟩,⟨⟨Z698,Z4328,Z698,Z698⟩,⟨Z1531,Z5485,Z1531,Z1531⟩,⟨Z2404,(R (R Z7464 u16 16) u40 40),Z2404,Z2404⟩,(R u118 Z3204 118)⟩,⟨⟨Z918,Z4640,Z918,Z918⟩,⟨Z1655,(R Z5922 u40 40),Z1655,Z1655⟩,⟨Z2618,(R Z7647 u24 24),Z2618,Z2618⟩,Z3417⟩,⟨⟨(R (R Z1142 u70 70) u85 85),Z5108,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z6485 u24 24),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R Z2827 u56 56),Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3647,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1173 u7 7) u24 24),Z5115,(R (R Z1173 u7 7) u24 24),(R (R Z1173 u7 7) u24 24)⟩,⟨(R u101 Z1932 101),Z6510,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u120 Z2837 120)⟩,⟨⟨Z499,Z3883,Z499,Z499⟩,⟨(R u27 Z1395 27),Z5319,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2254 108),Z7283,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 Z2980 121)⟩,⟨⟨Z707,Z4348,Z707,Z707⟩,⟨Z1536,Z5491,Z1536,Z1536⟩,⟨Z2418,(R Z7479 u16 16),Z2418,Z2418⟩,Z3233⟩,⟨⟨Z926,Z4664,Z926,Z926⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6201 u40 40),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2639,(R Z7654 u24 24),Z2639,Z2639⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1248 u72 72),Z5146,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 (R u71 Z2000 71) 101),(R Z6613 u40 40),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,(R u120 (R u118 Z2897 118) 120)⟩,⟨⟨(R u91 Z554 91),Z4120,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1428 91),Z5377,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2270 108),(R Z7339 u24 24),(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R Z3076 u44 44)⟩,⟨⟨Z753,Z4440,Z753,Z753⟩,⟨Z1553,Z5599,Z1553,Z1553⟩,⟨(R u108 Z2466 108),Z7516,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3270⟩,⟨⟨(R u91 Z971 91),Z4911,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1761,(R (R Z6300 u16 16) u85 85),Z1761,Z1761⟩,⟨Z2667,(R Z7681 u24 24),Z2667,Z2667⟩,Z3512⟩⟩,⟨⟨⟨(R u8 (R u6 Z261 6) 8),Z3786,(R u8 (R u6 Z261 6) 8),(R u8 (R u6 Z261 6) 8)⟩,⟨Z1344,Z5170,Z1344,Z1344⟩,⟨(R Z2138 u44 44),(R Z7188 u16 16),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u57 Z2929 57)⟩,⟨⟨Z637,Z4187,Z637,Z637⟩,⟨(R Z1498 u85 85),Z5431,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u101 Z2320 101),(R (R Z7398 u16 16) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3142 121)⟩,⟨⟨Z813,Z4516,Z813,Z813⟩,⟨(R u91 Z1591 91),Z5736,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2525 121),(R (R Z7576 u24 24) u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R u120 Z3304 120)⟩,⟨⟨Z1030,Z5072,Z1030,Z1030⟩,⟨(R u4 Z1822 4),(R Z6354 u24 24),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 Z2690 120),(R Z7744 u40 40),(R u120 Z2690 120),(R u120 Z2690 120)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z441 65),Z3859,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1378 91),Z5192,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2162,(R Z7236 u24 24),Z2162,Z2162⟩,(R u57 Z2948 57)⟩,⟨⟨(R u6 Z676 6),Z4276,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨Z1514,Z5468,Z1514,Z1514⟩,⟨Z2377,(R (R Z7433 u16 16) u24 24),Z2377,Z2377⟩,(R u118 Z3192 118)⟩,⟨⟨Z888,Z4587,Z888,Z888⟩,⟨Z1641,Z5788,Z1641,Z1641⟩,⟨(R u118 Z2579 118),(R Z7633 u24 24),(R u118 Z2579 118),(R u118 Z2579 118)⟩,Z3341⟩,⟨⟨(R Z1068 u5 5),Z5092,(R Z1068 u5 5),(R Z1068 u5 5)⟩,⟨(R u37 (R Z1888 u5 5) 37),(R Z6460 u24 24),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨(R u120 (R u118 Z2790 118) 120),(R Z7813 u40 40),(R u120 (R u118 Z2790 118) 120),(R u120 (R u118 Z2790 118) 120)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1193 71),Z5125,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u118 (R u101 Z1937 101) 118),(R Z6540 u40 40),(R u118 (R u101 Z1937 101) 118),(R u118 (R u101 Z1937 101) 118)⟩,Z2845⟩,⟨⟨Z507,Z4052,Z507,Z507⟩,⟨(R u27 Z1399 27),Z5324,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2258 108),(R (R Z7299 u16 16) u40 40),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z716,Z4368,Z716,Z716⟩,⟨Z1540,Z5496,Z1540,Z1540⟩,⟨Z2431,(R (R Z7493 u40 40) u85 85),Z2431,Z2431⟩,Z3247⟩,⟨⟨Z931,Z4676,Z931,Z931⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6245 u24 24),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2645,(R Z7659 u24 24),Z2645,Z2645⟩,Z3447⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3743,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5152,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2059 u72 72),(R Z6622 u40 40),(R Z2059 u72 72),(R Z2059 u72 72)⟩,(R u120 (R u118 Z2901 118) 120)⟩,⟨⟨Z565,Z4136,Z565,Z565⟩,⟨Z1447,Z5383,Z1447,Z1447⟩,⟨(R u108 Z2275 108),Z7347,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u108 Z3094 108)⟩,⟨⟨(R u71 Z759 71),Z4460,(R u71 Z759 71),(R u71 Z759 71)⟩,⟨(R u27 Z1560 27),Z5665,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u108 Z2472 108),(R Z7540 u40 40),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3277⟩,⟨⟨(R u91 Z980 91),Z5020,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1787,(R Z6308 u16 16),Z1787,Z1787⟩,⟨(R u120 Z2674 120),(R Z7689 u40 40),(R u120 Z2674 120),(R u120 Z2674 120)⟩,Z3521⟩⟩,⟨⟨⟨(R u71 Z346 71),Z3820,(R u71 Z346 71),(R u71 Z346 71)⟩,⟨Z1350,Z5175,Z1350,Z1350⟩,⟨(R u108 Z2144 108),(R Z7196 u16 16),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z643 u5 5),Z4204,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1502,Z5443,Z1502,Z1502⟩,⟨Z2341,(R (R (R Z7415 u16 16) u40 40) u85 85),Z2341,Z2341⟩,(R u121 Z3150 121)⟩,⟨⟨Z822,Z4532,Z822,Z822⟩,⟨(R u91 Z1598 91),Z5760,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2544,(R Z7584 u85 85),Z2544,Z2544⟩,Z3309⟩,⟨⟨(R Z1038 u68 68),Z5078,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u108 Z1849 108),(R Z6405 u85 85),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2700,(R Z7771 u40 40),Z2700,Z2700⟩,Z3572⟩⟩,⟨⟨⟨Z462,Z3863,Z462,Z462⟩,⟨(R u91 Z1382 91),Z5213,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2193 u44 44),Z7244,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u6 Z680 6),Z4296,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨Z1518,Z5473,Z1518,Z1518⟩,⟨Z2381,(R Z7442 u16 16),Z2381,Z2381⟩,Z3196⟩,⟨⟨Z901,Z4600,Z901,Z901⟩,⟨Z1648,Z5852,Z1648,Z1648⟩,⟨(R u118 Z2586 118),(R Z7638 u24 24),(R u118 Z2586 118),(R u118 Z2586 118)⟩,Z3372⟩,⟨⟨(R u6 Z1103 6),Z5097,(R u6 Z1103 6),(R u6 Z1103 6)⟩,⟨(R u101 Z1892 101),(R (R Z6464 u24 24) u40 40),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u120 (R u118 Z2794 118) 120),Z7845,(R u120 (R u118 Z2794 118) 120),(R u120 (R u118 Z2794 118) 120)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3670,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u120 Z1231 120),Z5131,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u37 Z1972 37),(R Z6570 u40 40),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u120 (R u118 Z2888 118) 120)⟩,⟨⟨Z511,Z4080,Z511,Z511⟩,⟨(R u27 Z1404 27),Z5334,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2262 108),(R Z7312 u40 40),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z722 u70 70),Z4400,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1544,Z5506,Z1544,Z1544⟩,⟨Z2435,(R Z7502 u24 24),Z2435,Z2435⟩,Z3259⟩,⟨⟨Z935,Z4700,Z935,Z935⟩,⟨Z1726,(R Z6262 u40 40),Z1726,Z1726⟩,⟨Z2650,(R (R Z7665 u24 24) u40 40),Z2650,Z2650⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3754,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5158,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u121 Z2102 121),(R Z6628 u40 40),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u120 Z2905 120)⟩,⟨⟨(R u108 Z598 108),Z4152,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1467,Z5403,Z1467,Z1467⟩,⟨(R u37 Z2291 37),(R Z7371 u40 40),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u71 Z768 71),Z4476,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u27 Z1570 27),Z5671,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2477,(R Z7545 u40 40),Z2477,Z2477⟩,Z3293⟩,⟨⟨(R u4 Z999 4),Z5061,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨Z1801,(R Z6325 u16 16),Z1801,Z1801⟩,⟨(R u120 Z2678 120),(R Z7707 u40 40),(R u120 Z2678 120),(R u120 Z2678 120)⟩,Z3530⟩⟩,⟨⟨⟨(R (R u71 (R Z350 u69 69) 71) u72 72),Z3830,(R (R u71 (R Z350 u69 69) 71) u72 72),(R (R u71 (R Z350 u69 69) 71) u72 72)⟩,⟨Z1354,Z5180,Z1354,Z1354⟩,⟨(R u108 Z2154 108),(R (R Z7219 u40 40) u85 85),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 Z2939 121)⟩,⟨⟨Z656,Z4232,Z656,Z656⟩,⟨Z1506,Z5451,Z1506,Z1506⟩,⟨Z2348,(R (R Z7423 u16 16) u24 24),Z2348,Z2348⟩,Z3174⟩,⟨⟨(R Z827 u72 72),Z4552,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R Z1629 u16 16),Z5774,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2557,(R (R Z7597 u40 40) u85 85),Z2557,Z2557⟩,Z3319⟩,⟨⟨Z1043,Z5083,Z1043,Z1043⟩,⟨(R u108 Z1861 108),(R (R Z6420 u40 40) u85 85),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u118 (R u101 Z2729 101) 118),Z7793,(R u118 (R u101 Z2729 101) 118),(R u118 (R u101 Z2729 101) 118)⟩,Z3578⟩⟩,⟨⟨⟨Z478,Z3873,Z478,Z478⟩,⟨(R u91 Z1387 91),Z5220,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2198 108),Z7259,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u57 Z2956 57)⟩,⟨⟨Z690,Z4320,Z690,Z690⟩,⟨Z1528,Z5479,Z1528,Z1528⟩,⟨Z2392,(R Z7460 u16 16),Z2392,Z2392⟩,(R u118 Z3201 118)⟩,⟨⟨(R Z909 u2 2),Z4620,(R Z909 u2 2),(R Z909 u2 2)⟩,⟨Z1652,Z5860,Z1652,Z1652⟩,⟨Z2598,(R Z7643 u24 24),Z2598,Z2598⟩,Z3378⟩,⟨⟨(R u118 Z1134 118),Z5105,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u101 Z1898 101),(R Z6477 u24 24),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u118 Z2804 118),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3713,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1238,Z5136,Z1238,Z1238⟩,⟨(R u101 Z1995 101),(R Z6608 u40 40),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u120 Z2893 120)⟩,⟨⟨(R u27 Z531 27),Z4100,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1424 91),Z5361,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2266 108),(R Z7334 u24 24),(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3052⟩,⟨⟨(R (R Z745 u7 7) u16 16),Z4424,(R (R Z745 u7 7) u16 16),(R (R Z745 u7 7) u16 16)⟩,⟨Z1548,Z5550,Z1548,Z1548⟩,⟨(R (R (R Z2461 u16 16) u40 40) u44 44),(R Z7508 u24 24),(R (R (R Z2461 u16 16) u40 40) u44 44),(R (R (R Z2461 u16 16) u40 40) u44 44)⟩,Z3264⟩,⟨⟨(R u27 Z954 27),Z4728,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1737 u2 2),Z6277,(R Z1737 u2 2),(R Z1737 u2 2)⟩,⟨Z2657,(R Z7676 u24 24),Z2657,Z2657⟩,Z3489⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z3762,(R u8 (R u4 Z159 4) 8),(R u8 (R u4 Z159 4) 8)⟩,⟨Z1324,Z5163,Z1324,Z1324⟩,⟨Z2117,Z7177,Z2117,Z2117⟩,(R u57 Z2918 57)⟩,⟨⟨(R Z612 u68 68),Z4168,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1483,Z5409,Z1483,Z1483⟩,⟨(R u101 Z2311 101),(R Z7376 u40 40),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3132 121)⟩,⟨⟨Z806,Z4496,Z806,Z806⟩,⟨(R u91 Z1584 91),Z5705,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2485,(R (R (R Z7570 u24 24) u40 40) u85 85),Z2485,Z2485⟩,(R u120 Z3298 120)⟩,⟨⟨Z1019,Z5066,Z1019,Z1019⟩,⟨Z1814,(R Z6336 u16 16),Z1814,Z1814⟩,⟨(R u120 Z2684 120),Z7719,(R u120 Z2684 120),(R u120 Z2684 120)⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z417 1),Z3840,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1358,Z5185,Z1358,Z1358⟩,⟨(R u108 Z2158 108),(R (R Z7230 u24 24) u40 40),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z668 u69 69),Z4256,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1510,Z5462,Z1510,Z1510⟩,⟨Z2365,(R (R Z7428 u16 16) u24 24),Z2365,Z2365⟩,(R Z3183 u54 54)⟩,⟨⟨(R u1 Z842 1),Z4568,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1634,Z5781,Z1634,Z1634⟩,⟨Z2570,(R (R Z7610 u40 40) u85 85),Z2570,Z2570⟩,Z3326⟩,⟨⟨(R Z1063 u5 5),Z5088,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨(R u37 Z1876 37),(R Z6452 u24 24),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u120 (R u118 Z2780 118) 120),(R Z7807 u40 40),(R u120 (R u118 Z2780 118) 120),(R u120 (R u118 Z2780 118) 120)⟩,Z3593⟩⟩,⟨⟨⟨Z488,Z3879,Z488,Z488⟩,⟨(R u91 Z1391 91),Z5315,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2250 108),(R Z7268 u40 40),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u121 Z2976 121)⟩,⟨⟨Z700,Z4332,Z700,Z700⟩,⟨Z1532,Z5486,Z1532,Z1532⟩,⟨Z2406,(R (R Z7466 u16 16) u40 40),Z2406,Z2406⟩,Z3207⟩,⟨⟨Z920,Z4644,Z920,Z920⟩,⟨Z1656,Z6178,Z1656,Z1656⟩,⟨Z2619,(R Z7648 u24 24),Z2619,Z2619⟩,Z3432⟩,⟨⟨Z1148,Z5109,Z1148,Z1148⟩,⟨Z1905,(R Z6486 u24 24),Z1905,Z1905⟩,(R Z2829 u56 56),Z3641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25930 ok25930)
