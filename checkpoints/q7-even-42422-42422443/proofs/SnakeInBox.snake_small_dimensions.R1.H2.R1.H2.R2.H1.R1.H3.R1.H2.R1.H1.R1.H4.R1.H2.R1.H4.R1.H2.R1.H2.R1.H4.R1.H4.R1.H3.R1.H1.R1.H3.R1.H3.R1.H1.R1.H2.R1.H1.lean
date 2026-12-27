import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s41914 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 68727732019293) (lf 8191147086930162090010) (lf 57349)) (node (lf 89464347826477860678582308) (lf 3539321) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 56630687899719) (lf 900822184887795756) (lf 56630687899719) (lf 56630687899719)) (node (lf 59930430972003) (lf 96766553096206) (lf 59930430972003) (lf 59930430972003))) (node (node (lf 3288457229) (lf 141304359002337) (lf 990882084149657636) (lf 3288457229)) (node (lf 4362477613) (lf 116561319460908) (lf 4362477613) (lf 4362477613)) (node (lf 14832738445) (lf 9150548936441364922432) (lf 14832738445) (lf 14832738445)) (node (lf 57731273269289) (lf 130852890460196) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 101165808427156) (lf 3195173) (lf 8707854103567829532742) (lf 101165808427156)) (node (lf 4362543129) (lf 131954818703432) (lf 4362543129) (lf 4362543129)) (node (lf 1108007568553951382) (lf 16577052686) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104396091597) (lf 140753058660456) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 35736342749209) (lf 3473749) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575583) (lf 8265006119719660945432) (lf 12953575583) (lf 12953575583)) (node (lf 1826911) (lf 1112496871106445348) (lf 1826911) (lf 1826911)) (node (lf 1859763) (lf 720654011073822734) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1335429) (lf 141304224768189) (lf 8707655924293503942688) (lf 1335429)) (node (lf 1044936280432255142) (lf 878297595049787416) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 48933703852103) (lf 1117009263874179116) (lf 48933703852103) (lf 48933703852103)) (node (lf 107598678076773038304034852) (lf 103364025614356) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 14161191059) (lf 141303419248833) (lf 96762929479728) (lf 14161191059)) (node (lf 1532083) (lf 954870335063883822) (lf 1532083) (lf 1532083)) (node (lf 16040845519) (lf 9298122893429356281928) (lf 16040845519) (lf 16040845519)) (node (lf 136904835915977) (lf 12617187388) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14832378011) (lf 3522869) (lf 1153042459476590672) (lf 14832378011)) (node (lf 11585104751533025091634) (lf 1035945575126450262) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 53332287332377) (lf 655411) (lf 53332287332377) (lf 53332287332377)) (node (lf 132507192058031) (lf 6493974566855176880140) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 15101075617) (lf 3162463) (lf 15101075617) (lf 15101075617)) (node (lf 96718788228421268288241712) (lf 8265105198911463276568) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 122610245099679) (lf 135802303217724) (lf 122610245099679) (lf 122610245099679)) (node (lf 16712114389) (lf 7305757407988951777294) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 10000375941) (lf 9445872513900345000124) (lf 999887084515360800) (lf 10000375941)) (node (lf 59927477723149) (lf 878300893987373086) (lf 59927477723149) (lf 59927477723149)) (node (lf 876621) (lf 8265006135112823734324) (lf 876621) (lf 876621)) (node (lf 134705543946405) (lf 108861986488346) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 117110136316053) (lf 3195149) (lf 8781532987974186729532) (lf 117110136316053)) (node (lf 6936804533563976614036) (lf 1116999922052169780) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 51133264076869) (lf 1135039060915486792) (lf 51133264076869) (lf 51133264076869)) (node (lf 9150634525732254580904) (lf 13288210502) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14832607373) (lf 3375425) (lf 14832607373) (lf 14832607373)) (node (lf 35738221977645) (lf 1135032463510175844) (lf 35738221977645) (lf 35738221977645)) (node (lf 8255168603) (lf 1112477078286237708) (lf 8255168603) (lf 8255168603)) (node (lf 141303419363561) (lf 8707655913298387664908) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 88253503491431971867082756) (lf 3408231) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197695649) (lf 1035920280117411880) (lf 141300197695649) (lf 141300197695649)) (node (lf 70925010329681) (lf 16576610384) (lf 70925010329681) (lf 70925010329681)) (node (lf 2023639) (lf 1062927584633421838) (lf 2023639) (lf 2023639)))) (node (node (node (lf 106507) (lf 9445881518900173848766) (lf 7231916400593078714404) (lf 106507)) (node (lf 11745419407) (lf 954870334661230632) (lf 11745419407) (lf 11745419407)) (node (lf 1925339) (lf 1080969476167958586) (lf 1925339) (lf 1925339)) (node (lf 128108608643271) (lf 120957017227296) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 14429642887) (lf 3424537) (lf 1062957271447371844) (lf 14429642887)) (node (lf 2023609) (lf 963877535526600768) (lf 2023609) (lf 2023609)) (node (lf 134704470204565) (lf 1144046261780856928) (lf 134704470204565) (lf 134704470204565)) (node (lf 1925347) (lf 14898937944) (lf 1925347) (lf 1925347))) (node (node (lf 122606352326811) (lf 3260743) (lf 122606352326811) (lf 122606352326811)) (node (lf 16980123837) (lf 7379454317788934766616) (lf 16980123837) (lf 16980123837)) (node (lf 68725987057749) (lf 98416223453204) (lf 68725987057749) (lf 68725987057749)) (node (lf 958515) (lf 990868890010124300) (lf 958515) (lf 958515))) (node (node (lf 1026919682362613892) (lf 3285391) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1613893) (lf 9150611973642008690728) (lf 1613893) (lf 1613893)) (node (lf 141302345490653) (lf 96766418878476) (lf 141302345490653) (lf 141302345490653)) (node (lf 2056315) (lf 792714903646765076) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 548869) (lf 70926889492541) (lf 999883785980477466) (lf 548869)) (node (lf 10920940896786848227364) (lf 3391869) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 98531217785703672605851654) (lf 1008911876090232876) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 55531981545509) (lf 9530114062) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 5436219407) (lf 141304358904033) (lf 7231970450385677025328) (lf 5436219407)) (node (lf 132504104607919) (lf 126456924258348) (lf 132504104607919) (lf 132504104607919)) (node (lf 6376005711) (lf 1080990367291850816) (lf 6376005711) (lf 6376005711)) (node (lf 66527500509225) (lf 108863462883376) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10404369013426501148682) (lf 3408169) (lf 8781650087062056714310) (lf 10404369013426501148682)) (node (lf 8120639513) (lf 963886874261880899) (lf 8120639513) (lf 8120639513)) (node (lf 53332287348821) (lf 12013797408) (lf 53332287348821) (lf 53332287348821)) (node (lf 1135039063399416012) (lf 6493893502061884063756) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 6509830169) (lf 3473751) (lf 6509830169) (lf 6509830169)) (node (lf 17114325179) (lf 8265042148516679974936) (lf 17114325179) (lf 17114325179)) (node (lf 69825364418591) (lf 990890335318802468) (lf 69825364418591) (lf 69825364418591)) (node (lf 8389599349) (lf 8781370833098833657870) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1597575) (lf 141304224719085) (lf 8781496943784004911136) (lf 1597575)) (node (lf 15704998062) (lf 963877532842246168) (lf 15704998062) (lf 15704998062)) (node (lf 57729796874309) (lf 131956696973356) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307497681093) (lf 9932832788) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 46732801155093) (lf 9482770506746634698944) (lf 1062946276331094064) (lf 46732801155093)) (node (lf 31339638464533) (lf 131954482987054) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223433) (lf 9150593976835685220424) (lf 6510223433) (lf 6510223433)) (node (lf 132506789388489) (lf 129754989428796) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 12684845197) (lf 3473719) (lf 1062977062656868432) (lf 12684845197)) (node (lf 138001528627387) (lf 1144031966183538774) (lf 138001528627387) (lf 138001528627387)) (node (lf 66526963769417) (lf 1466456) (lf 66526963769417) (lf 66526963769417)) (node (lf 140203773485231) (lf 720652912099065868) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11208532131) (lf 3293535) (lf 11208532131) (lf 11208532131)) (node (lf 96718788228420168508112928) (lf 9298167903037351002136) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 9371954918371161194654) (lf 107764152729668) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 16980549813) (lf 8781496933888400261134) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 13221666949) (lf 2089087) (lf 1153009474127659040) (lf 13221666949)) (node (lf 11142112670088899641358) (lf 1008913529518686238) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 647179) (lf 8265042163909842763828) (lf 647179) (lf 647179)) (node (lf 9003056068993060733092) (lf 122056126218266) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1237015) (lf 3326221) (lf 8191246184813662093372) (lf 1237015)) (node (lf 9002857884217955877012) (lf 900827140340645946) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327672045637) (lf 8265105231896812109908) (lf 64327672045637) (lf 64327672045637)) (node (lf 7449976939) (lf 127556637229126) (lf 7449976939) (lf 7449976939))) (node (node (lf 990895282450497676) (lf 3506497) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 11658900736126696767540) (lf 1135033563021803622) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 14967087323) (lf 1112485874379390988) (lf 14967087323) (lf 14967087323)) (node (lf 132507057856689) (lf 8560136003903971360780) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 88255274414894044026257412) (lf 3228009) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9445602264933595545760) (lf 8486313014205142695976) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 70925010313305) (lf 135805658841168) (lf 70925010313305) (lf 70925010313305)) (node (lf 66527500640313) (lf 999877188910776334) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 9887797121270128132100) (lf 70927023841377) (lf 8707655926492527198244) (lf 9887797121270128132100)) (node (lf 131403384938639) (lf 1035935127954047016) (lf 131403384938639) (lf 131403384938639)) (node (lf 7315529805) (lf 1080987068354265146) (lf 7315529805) (lf 7315529805)) (node (lf 131407143297191) (lf 130852622024736) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10330428900450345598996) (lf 3195163) (lf 1153029265337024580) (lf 10330428900450345598996)) (node (lf 1564839) (lf 131954280783936) (lf 1564839) (lf 1564839)) (node (lf 1098995421161226388) (lf 1135039062928752742) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 59930565189677) (lf 17180917848) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 122608365609119) (lf 3244363) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362592315) (lf 1008889885857513496) (lf 4362592315) (lf 4362592315)) (node (lf 12839492374438441861196) (lf 1071955127940530202) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 2023669) (lf 1071933684510752780) (lf 2023669) (lf 2023669))) (node (node (lf 6912598055) (lf 3359091) (lf 6912598055) (lf 6912598055)) (node (lf 97926681079912863791333380) (lf 1144046258022760488) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140752589668572) (lf 9395896332) (lf 140752589668572) (lf 140752589668572)) (node (lf 8523833403) (lf 882786896194338836) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 548871) (lf 68726792364093) (lf 6493992592248802672672) (lf 548871)) (node (lf 101716705222821) (lf 3359103) (lf 101716705222821) (lf 101716705222821)) (node (lf 8486466157489772093634) (lf 1008916274136809516) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 57731139018789) (lf 127552879132686) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 5436219425) (lf 141304224751841) (lf 882802289357127728) (lf 5436219425)) (node (lf 131953275027624) (lf 136352529055788) (lf 131953275027624) (lf 131953275027624)) (node (lf 7449731143) (lf 1144046259633373248) (lf 7449731143) (lf 7449731143)) (node (lf 13282196222757233557544) (lf 122057602613296) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 12550660251) (lf 3359023) (lf 120952453791824) (lf 12550660251)) (node (lf 16711622837) (lf 1026937276360065108) (lf 16711622837) (lf 16711622837)) (node (lf 53332287348809) (lf 16577232932) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826438324327) (lf 639588118269378572) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10805829785) (lf 3227993) (lf 10805829785) (lf 10805829785)) (node (lf 1581121) (lf 9150485864056349065240) (lf 1581121) (lf 1581121)) (node (lf 105785658228184424395685918) (lf 98418102501424) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 8389566565) (lf 738668409583337486) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 873787397950718084) (lf 141304224653501) (lf 8781532972581023940640) (lf 873787397950718084)) (node (lf 26941055082509) (lf 131951596429336) (lf 26941055082509) (lf 26941055082509)) (node (lf 127556839325892) (lf 9150422825756193669166) (lf 127556839325892) (lf 127556839325892)) (node (lf 130307766132933) (lf 129752305074196) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 10182981059645083369476) (lf 3195139) (lf 1062946276331159600) (lf 10182981059645083369476)) (node (lf 93091568025198314593337364) (lf 878307492533633076) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916691) (lf 1080989268317077576) (lf 14295916691) (lf 14295916691)) (node (lf 128108474212521) (lf 13153992772) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12684894357) (lf 3391803) (lf 1153052355081388112) (lf 12684894357)) (node (lf 9224227824150620029082) (lf 131956429316192) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 103971162662587912732344344) (lf 14899142750) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 9372026984762366017710) (lf 6936714439023520940044) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1859747) (lf 3514795) (lf 1859747) (lf 1859747)) (node (lf 141300197744801) (lf 1116979577059901470) (lf 141300197744801) (lf 141300197744801)) (node (lf 1843297) (lf 1112516664463523908) (lf 1843297) (lf 1843297)) (node (lf 9298276040562678857908) (lf 891790796914212878) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 4764852231) (lf 141304358985951) (lf 1071944679627096096) (lf 4764852231)) (node (lf 12819243183) (lf 1135014319085289502) (lf 12819243183) (lf 12819243183)) (node (lf 1679555) (lf 9371846808334429126708) (lf 1679555) (lf 1679555)) (node (lf 61029942616163) (lf 140747824168986) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 5838725143) (lf 3522835) (lf 8781695117560772362300) (lf 5838725143)) (node (lf 516135) (lf 1026927929907249210) (lf 516135) (lf 516135)) (node (lf 102762974726248130400632852) (lf 1144046260975550548) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8255299691) (lf 720976) (lf 8255299691) (lf 8255299691))) (node (node (lf 18144022454287) (lf 3195205) (lf 18144022454287) (lf 18144022454287)) (node (lf 106115557187765) (lf 138554572824700) (lf 106115557187765) (lf 106115557187765)) (node (lf 14967070931) (lf 135799081926668) (lf 14967070931) (lf 14967070931)) (node (lf 9445818464107210014896) (lf 8707745985290935238668) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 125906229469349) (lf 3244397) (lf 125906229469349) (lf 125906229469349)) (node (lf 565315) (lf 8265042157312772997160) (lf 565315) (lf 565315)) (node (lf 70925010313249) (lf 1112519964743286878) (lf 70925010313249) (lf 70925010313249)) (node (lf 113643749955258445145505848) (lf 8707908115977032499214) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 3154370575) (lf 70927023611969) (lf 882795692287361060) (lf 3154370575)) (node (lf 26941189365801) (lf 1135014319756378152) (lf 26941189365801) (lf 26941189365801)) (node (lf 5167947789) (lf 7822320312737077985344) (lf 5167947789) (lf 5167947789)) (node (lf 9076870068535266164902) (lf 107763145932836) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10330573028833030774804) (lf 3326235) (lf 999907975236288582) (lf 10330573028833030774804)) (node (lf 2023575) (lf 1144021520621748288) (lf 2023575) (lf 2023575)) (node (lf 52232775721031) (lf 1144052859924365436) (lf 52232775721031) (lf 52232775721031)) (node (lf 13429788191944845590572) (lf 130856648556636) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 122608365592719) (lf 3178833) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228341807) (lf 7379508360984463310872) (lf 4228341807) (lf 4228341807)) (node (lf 14832853205) (lf 98417028759584) (lf 14832853205) (lf 14832853205)) (node (lf 2007219) (lf 6493920524759159963662) (lf 2007219) (lf 2007219))) (node (node (lf 15503532199) (lf 3539315) (lf 15503532199) (lf 15503532199)) (node (lf 117111478853765) (lf 900818886352863276) (lf 117111478853765) (lf 117111478853765)) (node (lf 140752589652128) (lf 127552744914956) (lf 140752589652128) (lf 140752589652128)) (node (lf 16980598971) (lf 990873288056635412) (lf 16980598971) (lf 16980598971))))) (node (node (node (node (lf 548899) (lf 114852565098911132447113276) (lf 7231916398394055458848) (lf 548899)) (node (lf 828759099802173604) (lf 3211649) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1646665) (lf 1117002666804314156) (lf 1646665) (lf 1646665)) (node (lf 107598678076773038304280644) (lf 84672327663636) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1812127763) (lf 141304224555201) (lf 8560172052492199690288) (lf 1812127763)) (node (lf 434227) (lf 878300895061114926) (lf 434227) (lf 434227)) (node (lf 7449731087) (lf 9371900862525073948744) (lf 7449731087) (lf 7449731087)) (node (lf 128108608659625) (lf 140749300564016) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 981886983952621714) (lf 3391797) (lf 130849266401360) (lf 981886983952621714)) (node (lf 12416524441) (lf 1135023667417153620) (lf 12416524441) (lf 12416524441)) (node (lf 48934106505241) (lf 13154803780) (lf 48934106505241) (lf 48934106505241)) (node (lf 13503584176538449985582) (lf 8781289767206029213708) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 123705863954585) (lf 3244381) (lf 123705863954585) (lf 123705863954585)) (node (lf 70922862567457) (lf 1080980469002698776) (lf 70922862567457) (lf 70922862567457)) (node (lf 123710025162911) (lf 882808893070671932) (lf 123710025162911) (lf 123710025162911)) (node (lf 7852564533) (lf 6936768483318561112078) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 4630618117) (lf 139104664395965) (lf 8560181050895361425440) (lf 4630618117)) (node (lf 59926672416781) (lf 1144021517937393688) (lf 59926672416781) (lf 59926672416781)) (node (lf 15570903238) (lf 1135039059170656302) (lf 15570903238) (lf 15570903238)) (node (lf 128108474179749) (lf 90170288537626) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 117110136283283) (lf 3514795) (lf 7305793462074738245692) (lf 117110136283283)) (node (lf 101716973625493) (lf 1008913530995081268) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 1080990367828721736) (lf 1744981) (lf 1744981)) (node (lf 136904835670185) (lf 127556503011396) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14832607393) (lf 3277117) (lf 9445732885811436437596) (lf 14832607393)) (node (lf 68723839311931) (lf 1144037463741677664) (lf 68723839311931) (lf 68723839311931)) (node (lf 6241869907) (lf 15839158380) (lf 6241869907) (lf 6241869907)) (node (lf 9372022478413690945710) (lf 6936768482219049484300) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 29140078370853) (lf 3424613) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197728433) (lf 1080987066475216926) (lf 141300197728433) (lf 141300197728433)) (node (lf 53332690051105) (lf 1112510067527876678) (lf 53332690051105) (lf 53332690051105)) (node (lf 974935) (lf 8707754993589701623822) (lf 974935) (lf 974935)))) (node (node (node (lf 11208351879) (lf 140204578824415) (lf 8781650066171335786528) (lf 11208351879)) (node (lf 131403519221927) (lf 878300894658461736) (lf 131403519221927) (lf 131403519221927)) (node (lf 1794255) (lf 1080989266974900276) (lf 1794255) (lf 1794255)) (node (lf 108203214782563847118798886) (lf 107762877497376) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14429659287) (lf 3277077) (lf 107758045757508) (lf 14429659287)) (node (lf 1515699) (lf 1135014320964337722) (lf 1515699) (lf 1515699)) (node (lf 117112149942421) (lf 9150621006130030886998) (lf 117112149942421) (lf 117112149942421)) (node (lf 1941739) (lf 15838576720) (lf 1941739) (lf 1941739))) (node (node (lf 52229017165839) (lf 3342661) (lf 52229017165839) (lf 52229017165839)) (node (lf 139100906021045) (lf 1144050657881211000) (lf 139100906021045) (lf 139100906021045)) (node (lf 16846119067) (lf 98415820800014) (lf 16846119067) (lf 16846119067)) (node (lf 1153054011597586608) (lf 8707754992490189996044) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1026919682362613922) (lf 3162479) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1614019) (lf 9150485872852442087464) (lf 1614019) (lf 1614019)) (node (lf 70925010214945) (lf 81373255860236) (lf 70925010214945) (lf 70925010214945)) (node (lf 9445854497302812360888) (lf 6493947549655459119124) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 113261375774854) (lf 70926620958785) (lf 8781532974780047196196) (lf 113261375774854)) (node (lf 3288719401) (lf 107214866432044) (lf 3288719401) (lf 3288719401)) (node (lf 14832738501) (lf 1080973874617188416) (lf 14832738501) (lf 14832738501)) (node (lf 57731273498697) (lf 120957285662756) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 87971199107220) (lf 3490079) (lf 1044943972181147718) (lf 87971199107220)) (node (lf 3825639465) (lf 1008916280780783688) (lf 3825639465) (lf 3825639465)) (node (lf 103367511432038939215052822) (lf 16577036300) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13429788191944442740780) (lf 130856782774366) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 8191210140627843072142) (lf 3293521) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523341871) (lf 9150395792063801491480) (lf 8523341871) (lf 8523341871)) (node (lf 15101305045) (lf 806241101328810020) (lf 15101305045) (lf 15101305045)) (node (lf 2056419) (lf 693632413309550606) (lf 2056419) (lf 2056419))) (node (node (lf 1384489) (lf 3424633) (lf 1384489) (lf 1384489)) (node (lf 8412670170696942895236) (lf 131953475354668) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15772475619) (lf 81373390077966) (lf 15772475619) (lf 15772475619)) (node (lf 16846119099) (lf 990873288056700948) (lf 16846119099) (lf 16846119099)))))) (node (node (node (node (node (lf 90117) (lf 68727731888189) (lf 882790194729222170) (lf 90117)) (node (lf 10920940892388331929636) (lf 3187075) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 56630687948871) (lf 1008908577555300396) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731139264581) (lf 103363622961166) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 5435940877) (lf 141304359002305) (lf 1044925280483409956) (lf 5435940877)) (node (lf 4362477609) (lf 117660831105068) (lf 4362477609) (lf 4362477609)) (node (lf 15906480269) (lf 9298122889031309770816) (lf 15906480269) (lf 15906480269)) (node (lf 66527500738633) (lf 140748495257636) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1269787) (lf 3227941) (lf 8781641079862801956934) (lf 1269787)) (node (lf 8120705081) (lf 1117002671837872200) (lf 8120705081) (lf 8120705081)) (node (lf 1108003719927611542) (lf 12013699092) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9298240007368016167116) (lf 130857722298476) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 4362346527) (lf 3539285) (lf 4362346527) (lf 4362346527)) (node (lf 17114341567) (lf 9298023787849274884120) (lf 17114341567) (lf 17114341567)) (node (lf 69825498701911) (lf 891802890870874148) (lf 69825498701911) (lf 69825498701911)) (node (lf 1728691) (lf 720654011610693646) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1597573) (lf 139105067180253) (lf 8781442900588476366880) (lf 1597573)) (node (lf 1044936280432255140) (lf 878307490654584856) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 57729796874311) (lf 131956428505132) (lf 57729796874311) (lf 57729796874311)) (node (lf 130307766132963) (lf 107762072190996) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 14161207443) (lf 9482770506747171700960) (lf 990888681219424304) (lf 14161207443)) (node (lf 1466531) (lf 963877534318641198) (lf 1466531) (lf 1466531)) (node (lf 14966972559) (lf 9371909869724328706120) (lf 14966972559) (lf 14966972559)) (node (lf 136904835915945) (lf 120958896275516) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10403094669) (lf 3359031) (lf 1062971565098647632) (lf 10403094669)) (node (lf 94905178124558541550665754) (lf 131955758227542) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526426865737) (lf 1466448) (lf 66526426865737) (lf 66526426865737)) (node (lf 140203907735727) (lf 6936696424625011425292) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 123708011454617) (lf 3211615) (lf 123708011454617) (lf 123708011454617)) (node (lf 96718788228421268288241696) (lf 9150548914451132366872) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 140202699579551) (lf 891820490371940420) (lf 140202699579551) (lf 140202699579551)) (node (lf 16712114357) (lf 846754801177296910) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 11074117765) (lf 9445872513899808129212) (lf 1044923081460154400) (lf 11074117765)) (node (lf 1433647) (lf 878307491057238046) (lf 1433647) (lf 1433647)) (node (lf 647235) (lf 1080969475765305396) (lf 647235) (lf 647235)) (node (lf 9003074085041039229124) (lf 10335420442) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 14295670933) (lf 3244301) (lf 9445615774628938547260) (lf 14295670933)) (node (lf 9002857885867424759972) (lf 1135014320561684532) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327672078421) (lf 1144046260170244168) (lf 64327672078421) (lf 64327672078421)) (node (lf 9150666052579047833768) (lf 13288276038) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 990879889287708812) (lf 3408193) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 68723839311925) (lf 1144039662764933220) (lf 68723839311925) (lf 68723839311925)) (node (lf 6376087579) (lf 806234502648332300) (lf 6376087579) (lf 6376087579)) (node (lf 132507192074417) (lf 8781442889593360089100) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 88255274414894044227608610) (lf 3457383) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 141300197630113) (lf 131952669982760) (lf 141300197630113) (lf 141300197630113)) (node (lf 53332689952801) (lf 120958292295760) (lf 53332689952801) (lf 53332689952801)) (node (lf 2039929) (lf 1071934784022380558) (lf 2039929) (lf 2039929)))) (node (node (node (lf 122891) (lf 9408965512754617893054) (lf 792723699739787300) (lf 122891)) (node (lf 16040452263) (lf 963877533915988008) (lf 16040452263) (lf 16040452263)) (node (lf 1053962173398220994) (lf 9298023806540972556346) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 131407277777095) (lf 122056528871456) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1253401) (lf 3473689) (lf 1071964470836330564) (lf 1253401)) (node (lf 1564851) (lf 1008913531800387648) (lf 1564851) (lf 1564851)) (node (lf 1098999269653364932) (lf 9150621013826612281444) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056427) (lf 15570108504) (lf 2056427) (lf 2056427))) (node (node (lf 88521357582479) (lf 3293511) (lf 88521357582479) (lf 88521357582479)) (node (lf 16980091061) (lf 810731499300421656) (lf 16980091061) (lf 16980091061)) (node (lf 105181121531399715726983244) (lf 135799618863124) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 811091) (lf 999876089399083020) (lf 811091) (lf 811091))) (node (node (lf 1368103) (lf 3309935) (lf 1368103) (lf 1368103)) (node (lf 55531042054213) (lf 1080990365681238056) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025212065) (lf 103363488743436) (lf 123710025212065) (lf 123710025212065)) (node (lf 8523849851) (lf 8191147083631627206676) (lf 8523849851) (lf 8523849851))))) (node (node (node (node (lf 90119) (lf 70926889361469) (lf 1071941381092147226) (lf 90119)) (node (lf 97318121824421) (lf 3416479) (lf 97318121824421) (lf 97318121824421)) (node (lf 98531217821735768159698950) (lf 1135012667535654956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 59930430971973) (lf 9530179598) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 3288604685) (lf 141304358904001) (lf 846773492874969136) (lf 3288604685)) (node (lf 132504104607913) (lf 16106676268) (lf 132504104607913) (lf 132504104607913)) (node (lf 7449747535) (lf 9298194946625347829824) (lf 7449747535) (lf 7449747535)) (node (lf 13282196222757368004680) (lf 11811815472) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 10404369013426299748362) (lf 3424553) (lf 8707908146763358076998) (lf 10404369013426299748362)) (node (lf 12953526453) (lf 963886881576763476) (lf 12953526453) (lf 12953526453)) (node (lf 48934106603593) (lf 10738393120) (lf 48934106603593) (lf 48934106603593)) (node (lf 1135037413930598604) (lf 6936615359831718608908) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 53330676293657) (lf 3490135) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819226783) (lf 8412616101106624823320) (lf 12819226783) (lf 12819226783)) (node (lf 105785658228184424664186958) (lf 1062947929356861476) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8121131109) (lf 6493992582353198022670) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1335443) (lf 141304224719069) (lf 882793493264105504) (lf 1335443)) (node (lf 15704998050) (lf 1008913529116033048) (lf 15704998050) (lf 15704998050)) (node (lf 57730333745221) (lf 1144040757645852716) (lf 57730333745221) (lf 57730333745221)) (node (lf 130307497681061) (lf 120956211920916) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 10182836929063844724740) (lf 9482770504547611443392) (lf 1071953475720052784) (lf 10182836929063844724740)) (node (lf 33538661720085) (lf 1116999921649516590) (lf 33538661720085) (lf 33538661720085)) (node (lf 12396644407632502292552) (lf 9298167929425630068808) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 132506789388457) (lf 130854501072956) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14832328845) (lf 3506487) (lf 1071984262045827152) (lf 14832328845)) (node (lf 12685107355) (lf 1026943873429831776) (lf 12685107355) (lf 12685107355)) (node (lf 53332287234073) (lf 14765416540) (lf 53332287234073) (lf 53332287234073)) (node (lf 140203773452463) (lf 8707583855704349605900) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1351843) (lf 3318163) (lf 1351843) (lf 1351843)) (node (lf 106115691421857) (lf 8264898036627138740254) (lf 106115691421857) (lf 106115691421857)) (node (lf 9371954918371161129118) (lf 135802840088644) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 16443547861) (lf 882783597659455502) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 13221798021) (lf 70927023726687) (lf 990879885126467616) (lf 13221798021)) (node (lf 91277957943850287122137102) (lf 1026927928028200990) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 876635) (lf 8412616116499787612212) (lf 876635) (lf 876635)) (node (lf 9003074083391570215076) (lf 127553684439066) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 2080579607) (lf 3162383) (lf 8707755018878469062716) (lf 2080579607)) (node (lf 516153) (lf 954870335869190202) (lf 516153) (lf 516153)) (node (lf 51132995510293) (lf 9150548947436481200212) (lf 51132995510293) (lf 51132995510293)) (node (lf 7315742819) (lf 129755660517446) (lf 7315742819) (lf 7315742819))) (node (node (lf 990895282853150860) (lf 3522881) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 11658900736126696767532) (lf 1144040762276560998) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 14832853203) (lf 846775145632071692) (lf 14832853203) (lf 14832853203)) (node (lf 141303419347121) (lf 882782498147827724) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 88255274414894044227608580) (lf 3309929) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 9445602264933595480224) (lf 1080962877890134056) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 53332555800609) (lf 140754065293392) (lf 53332555800609) (lf 53332555800609)) (node (lf 113643749955258445950943288) (lf 1071934784022446094) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 13691363460) (lf 70927023841345) (lf 7231970443788607258660) (lf 13691363460)) (node (lf 131404458745999) (lf 131952670171176) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436448781) (lf 9298167921729048674362) (lf 5436448781) (lf 5436448781)) (node (lf 9076870068535266394310) (lf 140748226822176) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10330573015638421454868) (lf 3244315) (lf 8707854102468317904964) (lf 10330573015638421454868)) (node (lf 1564823) (lf 131954483134528) (lf 1564823) (lf 1564823)) (node (lf 9003002017000365523092) (lf 1144046262183510118) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68726792478765) (lf 122060555403356) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 87421577519247) (lf 3260747) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592303) (lf 1116976278525018136) (lf 4362592303) (lf 4362592303)) (node (lf 12839492372788973043788) (lf 1112519960179884058) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 2056437) (lf 1152998479011381260) (lf 2056437) (lf 2056437))) (node (node (lf 11342766243) (lf 3391859) (lf 11342766243) (lf 11342766243)) (node (lf 97926681115943859833552900) (lf 900815587817930796) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 123709958095008) (lf 9395961868) (lf 123709958095008) (lf 123709958095008)) (node (lf 17114833147) (lf 8191237155624174780436) (lf 17114833147) (lf 17114833147))))) (node (node (node (node (lf 155659) (lf 114852675792889672658419772) (lf 6936714450018637217824) (lf 155659)) (node (lf 128104984289445) (lf 3383707) (lf 128104984289445) (lf 128104984289445)) (node (lf 7896134315035445444742) (lf 1026930672914726956) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 64328745918533) (lf 129751902421006) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 1204243) (lf 141304224751809) (lf 882802289893998640) (lf 1204243)) (node (lf 131954281685166) (lf 138546787147820) (lf 131954281685166) (lf 131954281685166)) (node (lf 5302181903) (lf 8265096218100487585864) (lf 5302181903) (lf 5302181903)) (node (lf 132506789404901) (lf 127555160834096) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14698373275) (lf 3440943) (lf 122052099637328) (lf 14698373275)) (node (lf 12953526441) (lf 1035944475614822484) (lf 12953526441) (lf 12953526441)) (node (lf 66526963769431) (lf 12013928496) (lf 66526963769431) (lf 66526963769431)) (node (lf 69826438291503) (lf 639588118806249484) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12953329823) (lf 3490139) (lf 12953329823) (lf 12953329823)) (node (lf 70922862583841) (lf 9371846792941266337816) (lf 70922862583841) (lf 70922862583841)) (node (lf 123710025195735) (lf 135801497845808) (lf 123710025195735) (lf 123710025195735)) (node (lf 8389566549) (lf 738668410120208398) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1089541) (lf 141304224522429) (lf 891800692518862880) (lf 1089541)) (node (lf 59926672416805) (lf 131954482806808) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490503876) (lf 8412616113201252728878) (lf 13490503876) (lf 13490503876)) (node (lf 130307766132901) (lf 130851816718356) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 10182981059645284720644) (lf 3227907) (lf 8191345257408394657840) (lf 10182981059645284720644)) (node (lf 93091568007182266614972436) (lf 900827139937992756) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14698602707) (lf 9150611991234194735176) (lf 14698602707) (lf 14698602707)) (node (lf 136905372803273) (lf 13154058308) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14832378005) (lf 3440955) (lf 999920069864292440) (lf 14832378005)) (node (lf 1548349) (lf 1117015865977405536) (lf 1548349) (lf 1548349)) (node (lf 103972048137830297449857048) (lf 16577708126) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8855513644349823500462) (lf 7231862344203410636812) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1351717) (lf 3195235) (lf 1351717) (lf 1351717)) (node (lf 106115557171377) (lf 8265006123018195828766) (lf 106115557171377) (lf 106115557171377)) (node (lf 53332690051161) (lf 1112519962998456388) (lf 53332690051161) (lf 53332690051161)) (node (lf 991351) (lf 891790797451083790) (lf 991351) (lf 991351)))) (node (node (node (lf 4764917767) (lf 141304358887647) (lf 8191345248612301635616) (lf 4764917767)) (node (lf 11879702671) (lf 1144021518340046878) (lf 11879702671) (lf 11879702671)) (node (lf 1794253) (lf 1080987067951611956) (lf 1794253) (lf 1794253)) (node (lf 57731273482279) (lf 90170691190816) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 10268893331) (lf 3178773) (lf 891820483728162884) (lf 10268893331)) (node (lf 516119) (lf 1035935129162006586) (lf 516119) (lf 516119)) (node (lf 102762974726248130400518164) (lf 1080987070233313366) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16040960235) (lf 14764703824) (lf 16040960235) (lf 16040960235))) (node (node (lf 34636831121435) (lf 3227973) (lf 34636831121435) (lf 34636831121435)) (node (lf 12953559227) (lf 139654083887171) (lf 12953559227) (lf 12953559227)) (node (lf 16846151899) (lf 135799081992204) (lf 16846151899) (lf 16846151899)) (node (lf 1085498367919587504) (lf 891789697402585100) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 125905424130181) (lf 3260781) (lf 125905424130181) (lf 125905424130181)) (node (lf 581699) (lf 8412616109902717845544) (lf 581699) (lf 581699)) (node (lf 70925010280529) (lf 1071984266676387944) (lf 70925010280529) (lf 70925010280529)) (node (lf 141303956283625) (lf 8781695092272004923406) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 81605370723245044522893318) (lf 70926889590881) (lf 8117450188125295378468) (lf 81605370723245044522893318)) (node (lf 35737416622125) (lf 1144021519011135528) (lf 35737416622125) (lf 35737416622125)) (node (lf 7315628109) (lf 8265042170506912530496) (lf 7315628109) (lf 7315628109)) (node (lf 9076870067985174806694) (lf 108862657576996) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 88520954929301) (lf 3359007) (lf 1062958370958999622) (lf 88520954929301)) (node (lf 9076653869361316282518) (lf 954873085252239432) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 52232775720983) (lf 9395658764) (lf 52232775720983) (lf 52232775720983)) (node (lf 13429720636300764741676) (lf 140752253354076) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 8191075032088930599054) (lf 3211601) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4228341791) (lf 7822230218754297856024) (lf 4228341791) (lf 4228341791)) (node (lf 16980353243) (lf 135800424103968) (lf 16980353243) (lf 16980353243)) (node (lf 2056439) (lf 666610815545278478) (lf 2056439) (lf 2056439))) (node (node (lf 15503515811) (lf 3252619) (lf 15503515811) (lf 15503515811)) (node (lf 8412670172896167502018) (lf 954862082686615596) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6913040483) (lf 129751768203276) (lf 6913040483) (lf 6913040483)) (node (lf 17114816747) (lf 999880487445594132) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 77978150488493595035746308) (lf 114852675792886373586534460) (lf 792721500716531744) (lf 77978150488493595035746308)) (node (lf 8560118009301034123428) (lf 3309953) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535120453701) (lf 1144024264971190316) (lf 44535120453701) (lf 44535120453701)) (node (lf 107598678076773038304280612) (lf 87970862596116) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 82814444134824463330082835) (lf 141303956250849) (lf 891809488611885104) (lf 82814444134824463330082835)) (node (lf 483379) (lf 878304193596047406) (lf 483379) (lf 483379)) (node (lf 14966972615) (lf 8265105225299742343240) (lf 14966972615) (lf 14966972615)) (node (lf 136905372803303) (lf 107764756545596) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10805797013) (lf 3424565) (lf 140746079010896) (lf 10805797013)) (node (lf 16711622825) (lf 1144030866671910996) (lf 16711622825) (lf 16711622825)) (node (lf 66526426882073) (lf 16577495108) (lf 66526426882073) (lf 66526426882073)) (node (lf 13503584176538181550126) (lf 6493920523659648335884) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 123708011454623) (lf 3277149) (lf 123708011454623) (lf 123708011454623)) (node (lf 70922862534689) (lf 9150539907251877609496) (lf 70922862534689) (lf 70922862534689)) (node (lf 140202833862863) (lf 882808889044140092) (lf 140202833862863) (lf 140202833862863)) (node (lf 7852433461) (lf 7231916388498450808846) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 2483200005) (lf 139104127525053) (lf 8707755003485306273824) (lf 2483200005)) (node (lf 33538124849165) (lf 878294296917508126) (lf 33538124849165) (lf 33538124849165)) (node (lf 15570903236) (lf 7084387492795500675124) (lf 15570903236) (lf 15570903236)) (node (lf 134706081079493) (lf 96767358402586) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 10268876933) (lf 3547567) (lf 882808886963765308) (lf 10268876933)) (node (lf 134702591025317) (lf 1026927929504596020) (lf 134702591025317) (lf 134702591025317)) (node (lf 51133264076883) (lf 9150620998433449492552) (lf 51133264076883) (lf 51133264076883)) (node (lf 9150666052579048063176) (lf 129755526299716) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 12684796045) (lf 3309885) (lf 12684796045) (lf 12684796045)) (node (lf 33539064504365) (lf 1035953271707844708) (lf 33539064504365) (lf 33539064504365)) (node (lf 8255152219) (lf 15973376110) (lf 8255152219) (lf 8255152219)) (node (lf 132507192107241) (lf 7231916387398939181068) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 55528357437477) (lf 3457381) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197728417) (lf 1135039058096914462) (lf 141300197728417) (lf 141300197728417)) (node (lf 53332690018385) (lf 1062958375723958342) (lf 53332690018385) (lf 53332690018385)) (node (lf 2040055) (lf 78071231807502) (lf 2040055) (lf 2040055)))) (node (node (node (lf 13355835527) (lf 9445881521099734106334) (lf 9445732852826087604256) (lf 13355835527)) (node (lf 105015240155279) (lf 878304193193394216) (lf 105015240155279) (lf 105015240155279)) (node (lf 1925327) (lf 9298185932829023305780) (lf 1925327) (lf 1925327)) (node (lf 108203214755541699262988326) (lf 108862389141536) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 10671546515) (lf 3326229) (lf 990899676335702084) (lf 10671546515)) (node (lf 1564857) (lf 1144021520219095098) (lf 1564857) (lf 1564857)) (node (lf 134705007206597) (lf 1080990369439334496) (lf 134705007206597) (lf 134705007206597)) (node (lf 16040943843) (lf 15972810832) (lf 16040943843) (lf 16040943843))) (node (node (lf 52228882915343) (lf 3162439) (lf 52228882915343) (lf 52228882915343)) (node (lf 16980091067) (lf 1144052856904466556) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956933029675162) (lf 135799216144398) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007733) (lf 8781541968785162420236) (lf 1007733) (lf 1007733))) (node (node (lf 1026913085091496068) (lf 3211631) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1630403) (lf 9371846801737359360040) (lf 1630403) (lf 1630403)) (node (lf 106390194929471084095537184) (lf 84671790792716) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1153058410315284664) (lf 720657309608706068) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 113261375897743) (lf 14167680482238421270592) (lf 891802891542118436) (lf 113261375897743)) (node (lf 4362477615) (lf 107215269134380) (lf 4362477615) (lf 4362477615)) (node (lf 15906480325) (lf 9150485886046581620800) (lf 15906480325) (lf 15906480325)) (node (lf 57731273498665) (lf 122056797306916) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 828750302635278484) (lf 3178785) (lf 1071965570348023878) (lf 828750302635278484)) (node (lf 3825639449) (lf 1026930679290298440) (lf 3825639449) (lf 3825639449)) (node (lf 122609976631495) (lf 9529876494) (lf 122609976631495) (lf 122609976631495)) (node (lf 132507057873125) (lf 140752387571806) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 8191210140077751713934) (lf 3342673) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341855) (lf 8264979098121896673304) (lf 8523341855) (lf 8523341855)) (node (lf 16980386013) (lf 846775147242684452) (lf 16980386013) (lf 16980386013)) (node (lf 2056403) (lf 693632413846421518) (lf 2056403) (lf 2056403))) (node (node (lf 57727112241189) (lf 3449251) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670172895966150788) (lf 1116991671687872556) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007331) (lf 84671925010446) (lf 15504007331) (lf 15504007331)) (node (lf 9372081034554964132026) (lf 720660608143589402) (lf 9372081034554964132026) (lf 9372081034554964132026)))))) (node (node (node (node (node (lf 155653) (lf 70926889558125) (lf 891797393983979546) (lf 155653)) (node (lf 10920940896786378440740) (lf 3219847) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 98531217821735768226848834) (lf 1135009369000722476) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 57731139264549) (lf 107761669537806) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 3288604687) (lf 141304358969585) (lf 1071946878650286116) (lf 3288604687)) (node (lf 106114751783081) (lf 123158389325868) (lf 106114751783081) (lf 106114751783081)) (node (lf 1695823) (lf 1080987068756918336) (lf 1695823) (lf 1695823)) (node (lf 66527500738601) (lf 103365904662576) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10404224882845061103626) (lf 3309861) (lf 9445723866517553774662) (lf 10404224882845061103626)) (node (lf 3825541145) (lf 1135017070347386952) (lf 3825541145) (lf 3825541145)) (node (lf 1108007568553853078) (lf 12013748250) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1135039063399416036) (lf 140753461313646) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 6509830175) (lf 3359063) (lf 6509830175) (lf 6509830175)) (node (lf 12819325103) (lf 7822320290746845429784) (lf 12819325103) (lf 12819325103)) (node (lf 53332690001951) (lf 891811143516471332) (lf 53332690001951) (lf 53332690001951)) (node (lf 9224480056518695862450) (lf 8117288046444081840142) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1204359) (lf 139105067180221) (lf 7231970441589584003104) (lf 1204359)) (node (lf 12483674274) (lf 900827138058944536) (lf 12483674274) (lf 12483674274)) (node (lf 57730333745223) (lf 1117015860944044076) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108474425541) (lf 108861583835156) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 7748434236364146507923) (lf 9482770506747171700928) (lf 999895880608383024) (lf 7748434236364146507923)) (node (lf 1466515) (lf 1008913530592428078) (lf 1466515) (lf 1466515)) (node (lf 16040714383) (lf 8412724213885960978504) (lf 16040714383) (lf 16040714383)) (node (lf 128108608430249) (lf 122058407919676) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 12684845205) (lf 3408183) (lf 1071978764487606352) (lf 12684845205)) (node (lf 11585104751532957909018) (lf 1117010368419266646) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 48933972287513) (lf 974928) (lf 48933972287513) (lf 48933972287513)) (node (lf 132507191861423) (lf 7231844329804901122060) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1008911880453079192) (lf 3244383) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 96718788228421268288176160) (lf 1080987066072563736) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 9371954918371161194702) (lf 1112497972765573188) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 16980549861) (lf 8117414147233648443406) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 13221601413) (lf 9335178535360133824700) (lf 1062937480238071840) (lf 13221601413)) (node (lf 61026049777679) (lf 900827138461597726) (lf 61026049777679) (lf 61026049777679)) (node (lf 745551) (lf 9298023803242437673012) (lf 745551) (lf 745551)) (node (lf 9003074085041039229092) (lf 10335485978) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 117110136283269) (lf 3260685) (lf 891816085681651772) (lf 117110136283269)) (node (lf 9002857885867424759956) (lf 1144021519816441908) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 51133264076821) (lf 9372062992111659581512) (lf 51133264076821) (lf 51133264076821)) (node (lf 9150666052578913616040) (lf 120959567364166) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 990895282853200020) (lf 3440961) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 68723839311917) (lf 131956831969382) (lf 68723839311917) (lf 68723839311917)) (node (lf 6107586587) (lf 1112479277309526028) (lf 6107586587) (lf 6107586587)) (node (lf 141303419363505) (lf 7231970430594467725324) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 88255274378863047984037892) (lf 3539303) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7121298999747529801888) (lf 7379508369780556333096) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 70925010329633) (lf 127555362160720) (lf 70925010329633) (lf 70925010329633)) (node (lf 66528306077785) (lf 1152999578523009038) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 221195) (lf 2105473) (lf 792723700276658212) (lf 221195)) (node (lf 12819226767) (lf 1008913530189774888) (lf 12819226767) (lf 12819226767)) (node (lf 5436448837) (lf 1080973874214535226) (lf 5436448837) (lf 5436448837)) (node (lf 128108608413863) (lf 127554087092256) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 48929945346069) (lf 3490073) (lf 1153029265336959044) (lf 48929945346069)) (node (lf 1466535) (lf 1026927930309902400) (lf 1466535) (lf 1466535)) (node (lf 990909030104334484) (lf 1135039062794535012) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1941613) (lf 15838576728) (lf 1941613) (lf 1941613))) (node (node (lf 105014166282383) (lf 3162443) (lf 105014166282383) (lf 105014166282383)) (node (lf 1135012671898730676) (lf 837753097467297816) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 12839366271999406669900) (lf 98416626106394) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 679987) (lf 1044912086343876620) (lf 679987) (lf 679987))) (node (node (lf 3154452519) (lf 3342703) (lf 3154452519) (lf 3154452519)) (node (lf 97926681115943860034904130) (lf 9150620980841263448104) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 141302345490593) (lf 107761535320076) (lf 141302345490593) (lf 141302345490593)) (node (lf 8389615707) (lf 7231970434992514236436) (lf 8389615707) (lf 8389615707))))) (node (node (node (node (lf 155655) (lf 68727329366109) (lf 1153006175592775706) (lf 155655)) (node (lf 128104447402149) (lf 3441021) (lf 128104447402149) (lf 128104447402149)) (node (lf 127008023060679) (lf 954873077803057196) (lf 127008023060679) (lf 127008023060679)) (node (lf 59930430971941) (lf 120955809267726) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 5436088333) (lf 141304358772929) (lf 8707709976285125509168) (lf 5436088333)) (node (lf 105564995961000) (lf 16107724844) (lf 105564995961000) (lf 105564995961000)) (node (lf 5436465167) (lf 1117024661869101120) (lf 5436465167) (lf 5436465167)) (node (lf 13282128667113555558440) (lf 11811881008) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 85232590957989897410068490) (lf 3457321) (lf 8781713137456840015942) (lf 85232590957989897410068490)) (node (lf 12416622761) (lf 1008922871206674443) (lf 12416622761) (lf 12416622761)) (node (lf 66526426882133) (lf 16577200160) (lf 66526426882133) (lf 66526426882133)) (node (lf 1135039063399366860) (lf 7231763265011608305676) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 6510092321) (lf 3539287) (lf 6510092321) (lf 6510092321)) (node (lf 17114325167) (lf 8486403077401597247512) (lf 17114325167) (lf 17114325167)) (node (lf 105784551419033653416149022) (lf 882803945067020336) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8121131093) (lf 6936714440123032567822) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1597587) (lf 141304224719037) (lf 882793493800976416) (lf 1597587)) (node (lf 128655344124066) (lf 1026927927625547800) (lf 128655344124066) (lf 128655344124066)) (node (lf 57730333810761) (lf 136355548954668) (lf 57730333810761) (lf 57730333810761)) (node (lf 125909316706469) (lf 122055723565076) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 10182981044251920580612) (lf 9482761497348356702400) (lf 990888681219489840) (lf 10182981044251920580612)) (node (lf 64324987297813) (lf 1135014320159031342) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839167571) (lf 9371954905720602493000) (lf 5839167571) (lf 5839167571)) (node (lf 136904835899593) (lf 140750105870396) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14832607387) (lf 3522871) (lf 1153049056546455632) (lf 14832607387)) (node (lf 16845873339) (lf 1035951072684589152) (lf 16845873339) (lf 16845873339)) (node (lf 66526963769369) (lf 14898937907) (lf 66526963769369) (lf 66526963769369)) (node (lf 140203773255855) (lf 8781370831999322030092) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 15235063971) (lf 3342687) (lf 15235063971) (lf 15235063971)) (node (lf 106115691323553) (lf 810734797835304990) (lf 106115691323553) (lf 106115691323553)) (node (lf 9371954918370892693662) (lf 1112511166905303108) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 16443547829) (lf 8560172033800502018062) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 882795696851353733) (lf 115457138711704186634747966) (lf 999887084515426336) (lf 882795696851353733)) (node (lf 11142328850567594819598) (lf 131954482855966) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 99740291233317385855844362) (lf 8486403092794760036404) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 9003074085041038983332) (lf 129752707727386) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5838675991) (lf 3211535) (lf 8781541995173441486908) (lf 5838675991)) (node (lf 466983) (lf 963877535123947578) (lf 466983) (lf 466983)) (node (lf 102762974726248130400632900) (lf 9150593983432754987092) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8255283307) (lf 130855172161606) (lf 8255283307) (lf 8255283307))) (node (node (lf 1302559) (lf 3547567) (lf 1302559) (lf 1302559)) (node (lf 11658900734477227950124) (lf 136355548954691) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 16846135515) (lf 882803942651101196) (lf 16846135515) (lf 16846135515)) (node (lf 141303419314353) (lf 8117450174931155845132) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 125905424130211) (lf 3178861) (lf 125905424130211) (lf 125905424130211)) (node (lf 9445602264933327044768) (lf 8486367057400671240232) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 70925010313297) (lf 135804584968280) (lf 70925010313297) (lf 70925010313297)) (node (lf 113643749955258445950812216) (lf 8560280120191559106574) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 1171471) (lf 70927023808609) (lf 7305757420083579682852) (lf 1171471)) (node (lf 8781505959783715618958) (lf 131954482937896) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6241755205) (lf 1080989267377553466) (lf 6241755205) (lf 6241755205)) (node (lf 9076870068535266394278) (lf 96768029491236) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 84628054252200188107210772) (lf 3277083) (lf 8707908145663846449220) (lf 84628054252200188107210772)) (node (lf 2023615) (lf 1116999922857476160) (lf 2023615) (lf 2023615)) (node (lf 1098999269653250196) (lf 1135043461646352504) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 68726792429613) (lf 127558113624156) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 122606218076303) (lf 3293515) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362592287) (lf 1134990677302935576) (lf 4362592287) (lf 4362592287)) (node (lf 12839492374438441812044) (lf 1112479278651703328) (lf 12839492374438441812044) (lf 12839492374438441812044)) (node (lf 2007267) (lf 990868890010189836) (lf 2007267) (lf 2007267))) (node (node (lf 11745435815) (lf 3424627) (lf 11745435815) (lf 11745435815)) (node (lf 112713432342661) (lf 837768490630152236) (lf 112713432342661) (lf 112713432342661)) (node (lf 1153045214564941984) (lf 120955675049996) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 16980599019) (lf 891794095449096212) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 286739) (lf 114852675792889672658288700) (lf 7231862355198526914592) (lf 286739)) (node (lf 128105521160357) (lf 3408255) (lf 128105521160357) (lf 128105521160357)) (node (lf 8486430125394151096454) (lf 1035937872303685676) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 64328745918501) (lf 130851414065166) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 1812111379) (lf 141304224686305) (lf 8117450194722365145136) (lf 1812111379)) (node (lf 1080969475564880040) (lf 138551552344108) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 7449862223) (lf 1080980472223924296) (lf 7449862223) (lf 7449862223)) (node (lf 136904835916005) (lf 129754184122416) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 102815008776339) (lf 3457327) (lf 127550328864848) (lf 102815008776339)) (node (lf 12953526425) (lf 131955624009812) (lf 12953526425) (lf 12953526425)) (node (lf 53332287348761) (lf 16577331248) (lf 53332287348761) (lf 53332287348761)) (node (lf 13503584176538450182222) (lf 8117206980551277395980) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 15100813471) (lf 3178845) (lf 15100813471) (lf 15100813471)) (node (lf 35738221944865) (lf 7896161310237346398232) (lf 35738221944865) (lf 35738221944865)) (node (lf 140202833862875) (lf 1044933531652653104) (lf 140202833862875) (lf 140202833862875)) (node (lf 8389566517) (lf 8560027918612425900046) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1409392645) (lf 139104664527069) (lf 891800693055733792) (lf 1409392645)) (node (lf 33538393350157) (lf 1116999920173121560) (lf 33538393350157) (lf 33538393350157)) (node (lf 127556839325892) (lf 9371846805035894243374) (lf 127556839325892) (lf 127556839325892)) (node (lf 134705812644037) (lf 140747421515796) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 10268876947) (lf 3260675) (lf 8781650074967428808752) (lf 10268876947)) (node (lf 103916265447589) (lf 954870335466537012) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134419) (lf 9298185943824139583560) (lf 14430134419) (lf 14430134419)) (node (lf 136905372803241) (lf 120959433146436) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 12684894349) (lf 3506491) (lf 1153042459476590680) (lf 12684894349)) (node (lf 35738222026805) (lf 1135030264486920288) (lf 35738222026805) (lf 35738222026805)) (node (lf 1794139) (lf 15570722920) (lf 1794139) (lf 1794139)) (node (lf 9372026984762365821102) (lf 738667310071709708) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 29140078338083) (lf 3375461) (lf 29140078338083) (lf 29140078338083)) (node (lf 106115557171361) (lf 9298023791147809767454) (lf 106115557171361) (lf 106115557171361)) (node (lf 53332690051153) (lf 108863664291910) (lf 53332690051153) (lf 53332690051153)) (node (lf 1040503) (lf 8117459183229922230286) (lf 1040503) (lf 1040503)))) (node (node (node (lf 4765048839) (lf 141304358887615) (lf 8781641058972081029152) (lf 4765048839)) (node (lf 16040468655) (lf 107213658357800) (lf 16040468655) (lf 16040468655)) (node (lf 1925325) (lf 9298167918430513791028) (lf 1925325) (lf 1925325)) (node (lf 61029942616135) (lf 96767761055776) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 10671562903) (lf 3195157) (lf 891820484265033796) (lf 10671562903)) (node (lf 319511) (lf 131954483085370) (lf 319511) (lf 319511)) (node (lf 121510330785989) (lf 9150593984532266614870) (lf 121510330785989) (lf 121510330785989)) (node (lf 15906726115) (lf 14898937936) (lf 15906726115) (lf 15906726115))) (node (node (lf 52229017165851) (lf 3260741) (lf 52229017165851) (lf 52229017165851)) (node (lf 139101174472891) (lf 139654084452478) (lf 139101174472891) (lf 139101174472891)) (node (lf 14967070875) (lf 1153057303689166860) (lf 14967070875) (lf 14967070875)) (node (lf 1153054011731837104) (lf 8117459182130410602508) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 125906229436549) (lf 3309933) (lf 125906229436549) (lf 125906229436549)) (node (lf 680003) (lf 8486403086197690269736) (lf 680003) (lf 680003)) (node (lf 53332287299617) (lf 1112519965414375528) (lf 53332287299617) (lf 53332287299617)) (node (lf 141303956185273) (lf 9445777878926756741134) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 95668115988614) (lf 70926889590849) (lf 8191237164420267802660) (lf 95668115988614)) (node (lf 3288719405) (lf 107214061027372) (lf 3288719405) (lf 3288719405)) (node (lf 6241755149) (lf 8412616123096857378880) (lf 6241755149) (lf 6241755149)) (node (lf 1908841) (lf 11006509092) (lf 1908841) (lf 1908841))) (node (node (lf 101715631349909) (lf 3440927) (lf 1071965570347958342) (lf 101715631349909)) (node (lf 1515577) (lf 963880284506996808) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151126) (lf 12013633548) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13429788191944845393964) (lf 127558247841886) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 8191210140627843104918) (lf 3244369) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341883) (lf 8264952076524132401176) (lf 8523341883) (lf 8523341883)) (node (lf 123709890928845) (lf 135800424169504) (lf 123709890928845) (lf 123709890928845)) (node (lf 2023635) (lf 8117234003248553295886) (lf 2023635) (lf 2023635))) (node (node (lf 15503581351) (lf 3375481) (lf 15503581351) (lf 15503581351)) (node (lf 7822338331541218279556) (lf 963869282075574316) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 106993846205060452603936802) (lf 130851279847436) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 17114816731) (lf 1071938082557263892) (lf 17114816731) (lf 17114816731))))) (node (node (node (node (lf 1106053) (lf 141304224768237) (lf 792721501253402656) (lf 1106053)) (node (lf 1044931881915957412) (lf 878294296514854936) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 48933166964805) (lf 1008922871206674476) (lf 48933166964805) (lf 48933166964805)) (node (lf 107598382910851810972958756) (lf 90169885884436) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 10134659219) (lf 141303956250817) (lf 891809489148756016) (lf 10134659219)) (node (lf 417811) (lf 878307492130979886) (lf 417811) (lf 417811)) (node (lf 16040714439) (lf 1080981571735568456) (lf 16040714439) (lf 16040714439)) (node (lf 132506789404873) (lf 108864268189756) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10805797005) (lf 3473717) (lf 999920069864292432) (lf 10805797005)) (node (lf 16711622809) (lf 1008923977362178134) (lf 16711622809) (lf 16711622809)) (node (lf 53332287332425) (lf 13289021510) (lf 53332287332425) (lf 53332287332425)) (node (lf 132507192090855) (lf 666609716033650700) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 12953329817) (lf 3293533) (lf 12953329817) (lf 12953329817)) (node (lf 70922862469153) (lf 9298113859841822457880) (lf 70922862469153) (lf 70922862469153)) (node (lf 140202833862815) (lf 1112496872717058108) (lf 140202833862815) (lf 140202833862815)) (node (lf 16980582645) (lf 8191147080333092323342) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 4630683653) (lf 9445872513900345131228) (lf 87966836457504) (lf 4630683653)) (node (lf 59927477723173) (lf 107212987269150) (lf 59927477723173) (lf 59927477723173)) (node (lf 647245) (lf 8264979113515059462196) (lf 647245) (lf 647245)) (node (lf 134706081079461) (lf 103364428267546) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 12147957909) (lf 3383707) (lf 8117450201319434911804) (lf 12147957909)) (node (lf 103915996881045) (lf 1035935128759353396) (lf 103915996881045) (lf 103915996881045)) (node (lf 48933972369429) (lf 9371981927318366765128) (lf 48933972369429) (lf 48933972369429)) (node (lf 9150666052579048063144) (lf 130855037943876) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14832279693) (lf 3326269) (lf 14832279693) (lf 14832279693)) (node (lf 68723570860085) (lf 131956697751652) (lf 68723570860085) (lf 68723570860085)) (node (lf 6241869851) (lf 16577839214) (lf 6241869851) (lf 6241869851)) (node (lf 141303419363565) (lf 792710505600253964) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 55528894308389) (lf 3539301) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115288670369) (lf 810740295393443880) (lf 106115288670369) (lf 106115288670369)) (node (lf 70925010329689) (lf 1112518863621029958) (lf 70925010329689) (lf 70925010329689)) (node (lf 2089207) (lf 990869989521752078) (lf 2089207) (lf 2089207)))) (node (node (node (lf 13355901063) (lf 9445881521099734106302) (lf 9445804910420125663264) (lf 13355901063)) (node (lf 131404458762415) (lf 878307491728326696) (lf 131404458762415) (lf 131404458762415)) (node (lf 1794243) (lf 1144046258828066868) (lf 1794243) (lf 1794243)) (node (lf 108203214782563847118569510) (lf 10738073632) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 14429642899) (lf 3375385) (lf 999906875724660804) (lf 14429642899)) (node (lf 1515687) (lf 900827140743299136) (lf 1515687) (lf 1515687)) (node (lf 121510330671253) (lf 1117024664016584800) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846282987) (lf 17180917840) (lf 16846282987) (lf 16846282987))) (node (node (lf 86441664369572614550765582) (lf 3211591) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12953559221) (lf 711652306961285144) (lf 12953559221) (lf 12953559221)) (node (lf 1810525) (lf 1153057303823384590) (lf 1810525) (lf 1810525)) (node (lf 958563) (lf 9445624755439914237964) (lf 958563) (lf 958563))) (node (node (lf 8412526037914533249156) (lf 3244399) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1728707) (lf 8486529186987256873000) (lf 1728707) (lf 1728707)) (node (lf 106390194929471083827036192) (lf 87970325725196) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1121531563521933496) (lf 738671708118220820) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 927837191354310790) (lf 141304359002361) (lf 8707755005684329529380) (lf 927837191354310790)) (node (lf 35737416605737) (lf 109955995164716) (lf 35737416605737) (lf 35737416605737)) (node (lf 13758931085) (lf 9371846814931498893376) (lf 13758931085) (lf 13758931085)) (node (lf 66527500755017) (lf 127554355527716) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 101165338640532) (lf 3277089) (lf 1153030364848652358) (lf 101165338640532)) (node (lf 8120639541) (lf 1035937878545055816) (lf 8120639541) (lf 8120639541)) (node (lf 122609976533143) (lf 12013649934) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104396091627) (lf 129757942218856) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1318945) (lf 3375445) (lf 1318945) (lf 1318945)) (node (lf 12953575611) (lf 7822284261949826400280) (lf 12953575611) (lf 12953575611)) (node (lf 16980353237) (lf 882803944261713956) (lf 16980353237) (lf 16980353237)) (node (lf 2056371) (lf 6493974567954688507918) (lf 2056371) (lf 2056371))) (node (node (lf 57727649128485) (lf 3473785) (lf 57727649128485) (lf 57727649128485)) (node (lf 1630279) (lf 1135006070465789996) (lf 1630279) (lf 1630279)) (node (lf 8634112179769926238370) (lf 87970459942926) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 2072701) (lf 720660608680460314) (lf 2072701) (lf 2072701)))))) (node (node (node (node (node (lf 286725) (lf 70926889492573) (lf 990876586591518746) (lf 286725)) (node (lf 10920940896786848227366) (lf 3375485) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 98530627489893313900199942) (lf 900825483422728236) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 59930162520101) (lf 108861181181966) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 5436088335) (lf 141304358969537) (lf 8781695104366632828964) (lf 5436088335)) (node (lf 132503030849705) (lf 125357412614188) (lf 132503030849705) (lf 132503030849705)) (node (lf 5436465223) (lf 9298167925027583557696) (lf 5436465223) (lf 5436465223)) (node (lf 57731139051561) (lf 107763951239216) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 10404368998033136959498) (lf 3375401) (lf 8707863110767084290118) (lf 10404368998033136959498)) (node (lf 8120639529) (lf 1144024269602144328) (lf 8120639529) (lf 8120639529)) (node (lf 9076798001593970114710) (lf 10737836064) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1080994218402152652) (lf 5903597691702104670220) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 4362346521) (lf 3408215) (lf 4362346521) (lf 4362346521)) (node (lf 12819325087) (lf 7896107267041817853976) (lf 12819325087) (lf 12819325087)) (node (lf 69825498701855) (lf 98417297195044) (lf 69825498701855) (lf 69825498701855)) (node (lf 2007157) (lf 8707583856803861233678) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1335431) (lf 139105067049149) (lf 7305757417884556427296) (lf 1335431)) (node (lf 15704899746) (lf 954870333587488792) (lf 15704899746) (lf 15704899746)) (node (lf 48933703852101) (lf 1135030259721961516) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108474425509) (lf 9932767252) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1220629) (lf 9482770506747171569856) (lf 1044931877553176624) (lf 1220629)) (node (lf 1482805) (lf 1026927929101942830) (lf 1482805) (lf 1482805)) (node (lf 6510223439) (lf 1080987069293789256) (lf 6510223439) (lf 6510223439)) (node (lf 136905372803301) (lf 127555966140476) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14832328853) (lf 3424567) (lf 1153043558988234832) (lf 14832328853)) (node (lf 12819341499) (lf 1135024766928781398) (lf 12819341499) (lf 12819341499)) (node (lf 66526426865689) (lf 2023504) (lf 66526426865689) (lf 66526426865689)) (node (lf 131407411994799) (lf 720652911562194956) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1335331) (lf 3277151) (lf 1335331) (lf 1335331)) (node (lf 96718788228421268019740704) (lf 9150593950447406153752) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8265145767599913156766) (lf 107764152664132) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 16980549845) (lf 8560136005003482988558) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 11074183301) (lf 9445872510601273245884) (lf 1071944679627030560) (lf 11074183301)) (node (lf 61027123585039) (lf 954870333990141982) (lf 61027123585039) (lf 61027123585039)) (node (lf 876623) (lf 9371810779537410097204) (lf 876623) (lf 876623)) (node (lf 8707908163813707907236) (lf 120956614574106) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 7822230218758660702340) (lf 3293453) (lf 8117459208518689669180) (lf 7822230218758660702340)) (node (lf 9002839869819446395028) (lf 878307492936286266) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972254741) (lf 9372081006510169096264) (lf 48933972254741) (lf 48933972254741)) (node (lf 1925227) (lf 122059079008326) (lf 1925227) (lf 1925227))) (node (node (lf 990895282853200012) (lf 3473729) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 68723570810925) (lf 1117019164512288870) (lf 68723570810925) (lf 68723570810925)) (node (lf 104576584825608357357961242) (lf 806241099718197260) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303419347177) (lf 7305757406889440149516) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 88255274414891845003001860) (lf 3178857) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 9445602264933595545776) (lf 7896017203845363302440) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 53332555800657) (lf 129754385449040) (lf 53332555800657) (lf 53332555800657)) (node (lf 70926621024345) (lf 990869989521817614) (lf 70926621024345) (lf 70926621024345)))) (node (node (node (lf 1155085) (lf 70927023841401) (lf 8117360116132747804708) (lf 1155085)) (node (lf 16040452239) (lf 1026927928699289640) (lf 16040452239) (lf 16040452239)) (node (lf 6241787981) (lf 9371846811632964010042) (lf 6241787981) (lf 6241787981)) (node (lf 131407143526599) (lf 129753110380576) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 48930482233365) (lf 3162395) (lf 1062957271447437380) (lf 48930482233365)) (node (lf 1466519) (lf 1035935129564659776) (lf 1466519) (lf 1466519)) (node (lf 1098999269653364884) (lf 1117024664419237990) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68726792478821) (lf 15972810840) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 122606352326799) (lf 3195211) (lf 122606352326799) (lf 122606352326799)) (node (lf 1564735) (lf 954846689523761176) (lf 1564735) (lf 1564735)) (node (lf 12839492374438441861204) (lf 135800021516314) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 111830139851395718072385586) (lf 1062926485121794060) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6912548903) (lf 3482023) (lf 6912548903) (lf 6912548903)) (node (lf 97926090784102505085681668) (lf 1117024660258488360) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 141302345474209) (lf 108861046964236) (lf 141302345474209) (lf 141302345474209)) (node (lf 8389615675) (lf 7305793440084505690132) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 286727) (lf 68727329366077) (lf 999883785980543002) (lf 286727)) (node (lf 128104984289447) (lf 3539325) (lf 128104984289447) (lf 128104984289447)) (node (lf 127008023044231) (lf 963880277192015916) (lf 127008023044231) (lf 127008023044231)) (node (lf 64328477483045) (lf 122055320911886) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 5436219405) (lf 141304224751857) (lf 7305793455477668479024) (lf 5436219405)) (node (lf 1080969475564880040) (lf 136347495456812) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 6375989319) (lf 1135039060378615872) (lf 6375989319) (lf 6375989319)) (node (lf 13282196222757367775272) (lf 120958090969136) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 10671579283) (lf 3522857) (lf 9445795924111591833670) (lf 10671579283)) (node (lf 12416622745) (lf 1008922877850550356) (lf 12416622745) (lf 12416622745)) (node (lf 48934106603545) (lf 12013830180) (lf 48934106603545) (lf 48934106603545)) (node (lf 1957999) (lf 7305550241306580729868) (lf 1957999) (lf 1957999))) (node (node (lf 10625756967207516225560) (lf 3211609) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 17114325151) (lf 1080973871932833816) (lf 17114325151) (lf 17114325151)) (node (lf 105785658228184424664121374) (lf 1112496871911751728) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8121131061) (lf 7231862345302922264590) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1597603) (lf 141304224653533) (lf 8707745996286051516448) (lf 1597603)) (node (lf 33538393350181) (lf 1035935126880305176) (lf 33538393350181) (lf 33538393350181)) (node (lf 128106595147973) (lf 139654083887148) (lf 128106595147973) (lf 128106595147973)) (node (lf 134706081112293) (lf 127553281785876) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 10182981059645284720658) (lf 3162371) (lf 999895880608448560) (lf 10182981059645284720658)) (node (lf 93091568025198314593337380) (lf 1144021519413788718) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430150867) (lf 8486529204579442917448) (lf 14430150867) (lf 14430150867)) (node (lf 136904835899561) (lf 108864805060676) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10805747853) (lf 3359035) (lf 1071986461069115472) (lf 10805747853)) (node (lf 16845856923) (lf 131956428505099) (lf 16845856923) (lf 16845856923)) (node (lf 66526426767385) (lf 14899634270) (lf 66526426767385) (lf 66526426767385)) (node (lf 9372026984762366017742) (lf 6493992581253686394892) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1368227) (lf 3490145) (lf 1368227) (lf 1368227)) (node (lf 141300197744817) (lf 954849988058644510) (lf 141300197744817) (lf 141300197744817)) (node (lf 9371950412022486253726) (lf 1044942877702815812) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 16443416757) (lf 8707745986390446866446) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1105927) (lf 115457138711704186634616894) (lf 1062937480238137376) (lf 1105927)) (node (lf 11879702695) (lf 1116999920575774750) (lf 11879702695) (lf 11879702695)) (node (lf 1695949) (lf 1080973873811882036) (lf 1695949) (lf 1695949)) (node (lf 1892455) (lf 130852219371546) (lf 1892455) (lf 1892455))) (node (node (lf 5838659603) (lf 3326223) (lf 9445624781828193304636) (lf 5838659603)) (node (lf 466967) (lf 1008913531397734458) (lf 466967) (lf 466967)) (node (lf 102762089264516544363790356) (lf 9298185950421209350228) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7449960547) (lf 140750776959046) (lf 7449960547) (lf 7449960547))) (node (node (lf 18144022454295) (lf 3178821) (lf 18144022454295) (lf 18144022454295)) (node (lf 11658900736126696718380) (lf 136355549569144) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 14832853147) (lf 98415686582284) (lf 14832853147) (lf 14832853147)) (node (lf 1153054011731837160) (lf 8560172032700990390284) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 125906229436579) (lf 3195245) (lf 125906229436579) (lf 125906229436579)) (node (lf 9445602263833815416992) (lf 7822320299542938452008) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 53332555735073) (lf 135805524607064) (lf 53332555735073) (lf 53332555735073)) (node (lf 113643491687329514818043960) (lf 8781650056275731136526) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 2080497671) (lf 70927023808577) (lf 8707709969688055742500) (lf 2080497671)) (node (lf 1450033) (lf 1116999921246863400) (lf 1450033) (lf 1450033)) (node (lf 7315497029) (lf 1144046259230720058) (lf 7315497029) (lf 7315497029)) (node (lf 9076843046387410583718) (lf 103365099356196) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10330573028833030774806) (lf 3293467) (lf 990900775847329862) (lf 10330573028833030774806)) (node (lf 1368215) (lf 1135014321366990912) (lf 1368215) (lf 1368215)) (node (lf 1761367) (lf 1144050660901109880) (lf 1761367) (lf 1761367)) (node (lf 13429788191944845590604) (lf 129757136912476) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 122606218043535) (lf 3342667) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523358271) (lf 7084360455804573614104) (lf 8523358271) (lf 8523358271)) (node (lf 15101305051) (lf 1112485875721568288) (lf 15101305051) (lf 15101305051)) (node (lf 2007251) (lf 8781650055176219508748) (lf 2007251) (lf 2007251))) (node (node (lf 11342766215) (lf 3506547) (lf 11342766215) (lf 11342766215)) (node (lf 125908377215173) (lf 864790088797028396) (lf 125908377215173) (lf 125908377215173)) (node (lf 140752589668512) (lf 122055186694156) (lf 140752589668512) (lf 140752589668512)) (node (lf 16980599003) (lf 81369766690836) (lf 16980599003) (lf 16980599003))))) (node (node (node (node (lf 548883) (lf 114852675792889672121417788) (lf 8781388857392947822624) (lf 548883)) (node (lf 128105521225897) (lf 3441023) (lf 128105521225897) (lf 128105521225897)) (node (lf 8486466157489704943750) (lf 131954817695788) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 59930162274341) (lf 140747018862606) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 5570207763) (lf 141304224686273) (lf 8191237171017337569328) (lf 5570207763)) (node (lf 131954281685160) (lf 139651063988268) (lf 131954281685160) (lf 131954281685160)) (node (lf 6375989263) (lf 9298113886230101524552) (lf 6375989263) (lf 6375989263)) (node (lf 128108608659657) (lf 130853695766576) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 120409073901723) (lf 3375413) (lf 129749620555856) (lf 120409073901723)) (node (lf 16711688377) (lf 1117009268907638868) (lf 16711688377) (lf 16711688377)) (node (lf 66526426882121) (lf 12617932860) (lf 66526426882121) (lf 66526426882121)) (node (lf 13503516619794991923246) (lf 8707502790911056789516) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 106113677910169) (lf 3195229) (lf 106113677910169) (lf 106113677910169)) (node (lf 70922862567473) (lf 8265096191712208519192) (lf 70922862567473) (lf 70922862567473)) (node (lf 140202833862871) (lf 1062947930162167856) (lf 140202833862871) (lf 140202833862871)) (node (lf 7852564565) (lf 8707601871202370748430) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 2483134469) (lf 139104664527037) (lf 8117459193125526880288) (lf 2483134469)) (node (lf 59927477755949) (lf 1135014318682636312) (lf 59927477755949) (lf 59927477755949)) (node (lf 127556839325892) (lf 1080987067548958766) (lf 127556839325892) (lf 127556839325892)) (node (lf 134705812644005) (lf 87971265249306) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 14295408787) (lf 3318163) (lf 8781695110963702595632) (lf 14295408787)) (node (lf 103916265447573) (lf 963877534721294388) (lf 103916265447573) (lf 103916265447573)) (node (lf 8043744303020015894674) (lf 9371972920119112007752) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132506789159081) (lf 122058944790596) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 14832377997) (lf 3178813) (lf 1153043558988234840) (lf 14832377997)) (node (lf 35738222026797) (lf 1144037459110920203) (lf 35738222026797) (lf 35738222026797)) (node (lf 6376104027) (lf 16577790056) (lf 6376104027) (lf 6376104027)) (node (lf 9372026984762097385646) (lf 8707601870102859120652) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 55528894275619) (lf 3391845) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115557105825) (lf 9371846796239801221150) (lf 106115557105825) (lf 106115557105825)) (node (lf 70925010329693) (lf 990900781685899334) (lf 70925010329693) (lf 70925010329693)) (node (lf 974951) (lf 8191246159524894654478) (lf 974951) (lf 974951)))) (node (node (node (lf 10134610055) (lf 141304358756543) (lf 9445723845626832846880) (lf 10134610055)) (node (lf 97318524477583) (lf 878297596123529256) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695939) (lf 9371954894725486215220) (lf 1695939) (lf 1695939)) (node (lf 61029808365639) (lf 103364830920736) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 10268893319) (lf 3227925) (lf 9445624786226239815748) (lf 10268893319)) (node (lf 93696104730989123072213014) (lf 1116999922454822970) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 121510330785941) (lf 9371954913417183887446) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846266603) (lf 15570108496) (lf 16846266603) (lf 16846266603))) (node (node (lf 52229017165847) (lf 3293509) (lf 52229017165847) (lf 52229017165847)) (node (lf 12685107381) (lf 1135043458626453624) (lf 12685107381) (lf 12685107381)) (node (lf 14698569883) (lf 1112479277443743758) (lf 14698569883) (lf 14698569883)) (node (lf 1153054011731804336) (lf 8191246158425383026700) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 810740302977712260) (lf 3342701) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 811075) (lf 1080973873006575656) (lf 811075) (lf 811075)) (node (lf 70925010280481) (lf 78074720927756) (lf 70925010280481) (lf 70925010280481)) (node (lf 1153058410315284712) (lf 9445804900524521013262) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 113260302033030) (lf 70926889394241) (lf 8707745998485074772004) (lf 113260302033030)) (node (lf 35737416622121) (lf 107214463729708) (lf 35737416622121) (lf 35737416622121)) (node (lf 7315496973) (lf 8486403099391829803072) (lf 7315496973) (lf 7315496973)) (node (lf 66527500755045) (lf 11006574628) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 828750302635278484) (lf 3473695) (lf 1153030364848586822) (lf 828750302635278484)) (node (lf 4362543157) (lf 1008916274136809539) (lf 4362543157) (lf 4362543157)) (node (lf 103367511405016791359471638) (lf 9396215820) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 110016824868412175078228012) (lf 129757271130206) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 8191210140627843104910) (lf 3260753) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228243487) (lf 1080962876816392216) (lf 4228243487) (lf 4228243487)) (node (lf 139103322218709) (lf 1112511164489383968) (lf 139103322218709) (lf 139103322218709)) (node (lf 2023603) (lf 8559955861018387841038) (lf 2023603) (lf 2023603))) (node (node (lf 8486285992611741450374) (lf 3408249) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412634141899923931268) (lf 1008905279020367916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504023779) (lf 140746884644876) (lf 15504023779) (lf 15504023779)) (node (lf 17114816699) (lf 1153002877057892372) (lf 17114816699) (lf 17114816699))))) (node (node (node (node (lf 1204357) (lf 141304224768221) (lf 8117360113933724549152) (lf 1204357)) (node (lf 1044936279962468516) (lf 107212584615960) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729259987013) (lf 131955623100460) (lf 57729259987013) (lf 57729259987013)) (node (lf 107598678058756990325784612) (lf 96766955749396) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 10403094675) (lf 141303956119745) (lf 8560181059691454447664) (lf 10403094675)) (node (lf 1482931) (lf 900827139535339566) (lf 1482931) (lf 1482931)) (node (lf 13893165199) (lf 9150548940839411433544) (lf 13893165199) (lf 13893165199)) (node (lf 132506789404841) (lf 12617121852) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 12684894363) (lf 3506485) (lf 1071977664975962192) (lf 12684894363)) (node (lf 1531963) (lf 1026938375871692886) (lf 1531963) (lf 1531963)) (node (lf 66526963769429) (lf 16577511494) (lf 66526963769429) (lf 66526963769429)) (node (lf 140203907735783) (lf 693631313797922828) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 15100813465) (lf 3342685) (lf 15100813465) (lf 15100813465)) (node (lf 96716463925156082222497824) (lf 9371900836136794882072) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 140202699612375) (lf 1112497972228702268) (lf 140202699612375) (lf 140202699612375)) (node (lf 16712114405) (lf 8707655914397899292686) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 4630814725) (lf 9445872513900345131196) (lf 990879885126402080) (lf 4630814725)) (node (lf 59926403915789) (lf 878297595452440606) (lf 59926403915789) (lf 59926403915789)) (node (lf 745549) (lf 9297996781644673400884) (lf 745549) (lf 745549)) (node (lf 130307497435301) (lf 107762474844186) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 14295441557) (lf 3178765) (lf 8560172059089269456956) (lf 14295441557)) (node (lf 134702859460773) (lf 131954483036212) (lf 134702859460773) (lf 134702859460773)) (node (lf 51132995625029) (lf 1117024662405972040) (lf 51132995625029) (lf 51132995625029)) (node (lf 8855486620552901755048) (lf 140750642741316) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14832607381) (lf 3350935) (lf 14832607381) (lf 14832607381)) (node (lf 68723570860077) (lf 1117018065000661092) (lf 68723570860077) (lf 68723570860077)) (node (lf 6376087635) (lf 17181335680) (lf 6376087635) (lf 6376087635)) (node (lf 132507192107185) (lf 8117360102938608271372) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 55528894341157) (lf 3359079) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197695665) (lf 900812289283031080) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332690018337) (lf 12013207632) (lf 53332690018337) (lf 53332690018337)) (node (lf 2023655) (lf 999877188910710798) (lf 2023655) (lf 2023655)))) (node (node (node (lf 13356032135) (lf 9445881521099733975230) (lf 6936768495413189017636) (lf 13356032135)) (node (lf 131403519221903) (lf 900827139132686376) (lf 131403519221903) (lf 131403519221903)) (node (lf 1925315) (lf 8265006138411358617658) (lf 1925315) (lf 1925315)) (node (lf 131407277777123) (lf 10738139168) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 14429708439) (lf 3408153) (lf 1044942872669454404) (lf 14429708439)) (node (lf 1515671) (lf 954870336271843392) (lf 1515671) (lf 1515671)) (node (lf 134705007206549) (lf 1135039062526099552) (lf 134705007206549) (lf 134705007206549)) (node (lf 1958123) (lf 14764703832) (lf 1958123) (lf 1958123))) (node (node (lf 88521357615247) (lf 3227975) (lf 88521357615247) (lf 88521357615247)) (node (lf 139101174472885) (lf 8264852997332330070040) (lf 139101174472885) (lf 139101174472885)) (node (lf 68725987057755) (lf 806234503185203220) (lf 68725987057755) (lf 68725987057755)) (node (lf 958547) (lf 76971720179724) (lf 958547) (lf 958547))) (node (node (lf 1026919682161262724) (lf 3260783) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1859779) (lf 1080989266169593896) (lf 1859779) (lf 1859779)) (node (lf 106390194929469984315408416) (lf 90169349013516) (lf 106390194929469984315408416) (lf 106390194929469984315408416)) (node (lf 1153058410315186360) (lf 7231916391796985692180) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 2214715405) (lf 141304359002353) (lf 90165859713060) (lf 2214715405)) (node (lf 3288703017) (lf 109964249595948) (lf 3288703017) (lf 3288703017)) (node (lf 15906611405) (lf 7896161332227578953792) (lf 15906611405) (lf 15906611405)) (node (lf 66527500754985) (lf 129753378816036) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 101165808427158) (lf 3326241) (lf 8191345269503022563398) (lf 101165808427158)) (node (lf 4362543145) (lf 131954817695811) (lf 4362543145) (lf 4362543145)) (node (lf 1108007568553951430) (lf 9530433550) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104396091621) (lf 130857453863016) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2214846489) (lf 3391829) (lf 2214846489) (lf 2214846489)) (node (lf 12953575599) (lf 7896071238244798824472) (lf 12953575599) (lf 12953575599)) (node (lf 9298167940976811344076) (lf 882795694904606756) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1859795) (lf 6936696425724523053070) (lf 1859795) (lf 1859795))) (node (node (lf 10920724719606218145828) (lf 3506553) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 56630151028807) (lf 864793387331960876) (lf 56630151028807) (lf 56630151028807)) (node (lf 1876069) (lf 90169483231246) (lf 1876069) (lf 1876069)) (node (lf 70926889607277) (lf 792718202181648410) (lf 70926889607277) (lf 70926889607277)))))))
set_option maxRecDepth 524288 in
private def p41914 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24472d52a584ce01e247ec9e111f9265e5028996a0db1b7c116802f08c5129e246848b20da129a951c0570a054a864e991870ad14a7e2a485aaa0fb1524429907ca53b152483ec5e10b5541b68368fb9046e3e82836d07d21964334119929b20d941f6117823720fa443494dc26725331b7c8e144a7888e10f476586f513a627844cd84a7011e024472d8445087a379c09b85691d894a5e36f822ca52b433c42990cca5271f043de85aea5231f043de85a4a51f0b943c0866c9397272c1f4528d84be01e2476c9e111d94a2e3a28734a513214c2d54821904220b43c252878356076a942c6f5250749a44ce528187620f04179527fa2c61bd293ed27d0b8e1754829527da266173c826527b8b8e3b8293cc663085e105293bc8ad0e46229a93ac1670b4d49ce93992750b76171c89c5275a4e644842d99126a4e716f42e985c9223949c6024847909ba0fd28c1c47f230549be0b1816505e549b60f3913aa4d711dc01a806922c61bca934c9ab13a916b602583f88b5316b422c85a8a4cf037428051f18f7a0e248f8485f8f7a217a932c31b0441498e14f80bd061e0b120bdc2df05b605ea4b7c96f089949864a88972a4bf232449f897aa4bb0e0c1e347db8f761f6a276c7bb09d9496e3dd86b323491f7e3dd87dea43312e42bf4a11a432284292cca05139d45de3dd9176a4af0c748bb52558d6a4932929c38311160f32191c29b064549464a0924f94262842926c7bb06361f62925c54302b6041a924c2eb0799491e0d083caa48b02540834951940a2542921c95b13994906083923fa2ca22fa276c6b909d948f606f923b895e140a91cc8c9127e2562507c9a1140625c24a5c94b129a283a48dc9fb12353dc605482b0925f284c4974f1b9ee23f840418f1aa46f3794853c0831c091a7e34f9232a13f429c84f841b213148d61868220a46707c433752318c461e12917d1e7056147b63dd831b23d948b63dd86af0fb148ae3dd91eca4531e9437f883ca4071ecc17e9202a44f1eec18d879d0d6a1f62912c38d0e65481e3d29206a4471aac0ef522186260e0c14583c6a2d71ecc3c691570f9e261690c898492430b5c8b58906917722ec49042b185320ac290fc7bd0fd6216a90eca0b12fd486e14f835f06161ea41625219942627d2906c3070f664832486c9e71219485e4a289f993f627e290ac3412409484e3d28840a42322e44ff42c9853e0b22907c7eb107d483610387cf241724344f389fca4130a7c18582c4a40f1bfc41f5205860e1ecc14c878f0372480e3e782af23cf24644fb4177811a479a0b9c17305d605da900c7a9108147fe45d894aa3fb020c71348e193f623824e1c9e7138547ee3dd879f23e60b743ec51f98f761e8c18887d893d3282c46f48bd917a27a43b351f79232237a8fac0a9037a38728f9c5f70cdd24665058918a3e31fdc42f4923917a248c16b490b93f6242a4dfca13137d47be47089fb128947b63ce87d8a3d71df417951e9860a081c077890d13ce238a8f3c0831bf947964a0839ea3c71ef41c6885f10c21df48f0c25905e5477e20d8d1c91cb3a2c744841b1d0d22e645c88e4a3bb39d420d8e70a3b70a843de87f70f090b0e14f82c2858f0a7c16351d986e2475e3f3832185360c828eac0831bc1474e0418e0ea3a337a40408e8aa39f284c4c251cd8fd621728e5cec12393020c70351c79bd2379420d8de6a38b1b648e1c1ab044d47065b5851f16cd46fe0d481f6a37b255446cc9e111b1211e25784e885830a7c1604843908e1dac42151bb8f8203642578500a3371eec3cf919aa3731e9c42251b786d646561d382d722d62502326c7bb2329191e3df81f30bf619b21e7c76b0ef6139a080c6470eda193207cc10105be03e21e5c3cf05b60f2a676cc8d19da21ac67751b58f56190a8d9c88d0706217a1d7c3bf075e0bca4e5c9570d1a22de45b89caa363120c8d7c04300d546b64e891ab93e6254a8d4c3130442469e17483c689f31ee427c51a5862e1f7a4c7c951140a263a8d1c24b12270b5c48989fb124d10561ed8414a3431eec276519f808a11f403544ed86361f7a272c4e50ede13b28cec76b0ef6138a48ac9e71229088e0f88670843b087416e8222a3370c6c3ee5193a3262e6c5d18509174d466606084e8a32f0c743ef5195863a1f728c9cb95174214345cb4b958a26147c5ca519183ea17dc336518f8f3e1f5a8c6c2550e65462e237860b0de54626462918793c2266a8c2c3d108de185c01f83e8a3071b6423151818da6118a8bfc03f07a20fa40e4917d92ae24164d58904a2f715443c251798aaa118a8bbc79d0fb545d601f81fd0c2207128b9c25300f145c618c821aa2df282c4f5495b9406256a8b6c2d7122e45ae5098922a2d300bc01386630829459e32a8c1481770e3c3f580ba9197280c46551659406239a8b1c9d51356231a8b0c1c522bf230c481c9f31205457630686f2a2b70b3c16983a2935f26c44d7515986d20a6c19b8320a2af12b427a40bb8f7a1674440885e816b02d405d8030a2ab128439b515387121fdc1985151894a01f28a7c1cd03a600c28a6c31901b203f2395c7bd0e56452e0fa8672a29319e465f514783e219b28a2c2f7053206fc1a082aea28703642805141842e083c1794cd98f6e1ee466c4c3186d20dac618513f80ba105a89ec2f7066a0e8289dc5f30cb1) (q (ReplayFast.packedGroup 6 0x444a224c4a7090e112476c44858dbe1cd2224c17f094e124c2438447088a10f411b844913aa0e5411b8487090a111c222843d170623e437a89d313c224e44cd834b1da615a42e8831f1dba349c42982670dbe254a5c1c2370922121c2238445087a447c40886f513a627844cd85690b9644624eacfbd10221bd44e989e1133615a42e58fba92a71ce439a822d0e8206c40d7866e91f3204476948e7804e076a224c23702fe129c2488493090e12142248447088a10f481f8f81208e204437a89cd1406239c47c814d02da4aac7fd48fb84ce1b7c7f648f9894e121c24284931f02124422190468e3b1214221c26700f5100e4d888f882ff110c6e385ef094e367c253844312a6371c13783cb1e220e542a484910926121c242817f1f863f1440484810af62bbc95b417f894e110c4a98dc704de0f2c78883950a92124424389d502fe05340b68599090216c42438485027a15ec47d8809191e2bbc641846308061c7464548fba2363fdc47d900c82ff09bc1e58395027a15ec07c8edd10122ed40bf8b829e23121c72e4dc7894e110c2f0903691f7491407388e711f6063a4ead1310eaa20242bd8c8e8887129c2488493091e121c1378485088e10f422183cb12a627547df8fc31f823e047e28237072a202437a89cd13a6280c4f088e71272371c0a6848709263de42438493248a04f47b94dc78a9216ac1a58481063e1b7c83684630e462baa4eac48f090e3b544ea8d9e926f459449b4d9f890e3b624eac54912a612042488487090a111c21e823713aa371c37a89cd13a6280c4f088e71272367c0a6816d072a1204242834b063e04f47a38491090e402c9228ff49b3f16ac03d80771b3e3b6a6e3c48710123b724eac23712a612442438485088e10f4824904710121bd44e68a0311ce27542a484810b5601ec03b8d9f8e52367a4a9c4871cba121c7b24443894e1244249848f090e12142218dc722463f0489790450a9241f40b8816d01163d9c2408fb9103e0cc47a34443894e1244249848f090e1214223843d046e110c37a89cd1406239c4a98f111f7e3f0c83e814d027a3dcc9228f7982563de2788cf11206d410e6dc8784a06f121c2478ed49e23120421e8447046e1bd44e989e11272273450188e70922121c24285491e220e5476d834b063e3d1e133906c9e2312442438485208e41f44eac14d02da3fec09e92451fb5254e2538493090e254c4ea8f1092a7123c243895293ab129c11b843d088e110c37a8f47090e121483e814d02da27547b2c08b1bd1275679389d51ff53d1e24884871e8d356e0458f688887129c2488493091e121c24287fd088612046ad84430ffa129c24784871daa12042488487090a3ee476d44438ffa129c2488493091e121c24284431eca356e6ad8fbf1f8615248804f65894e110c3fe8491091e121c4a984851f723d1e8628f688887124c24384431e233c440458f8088871ff424784870886254e7b1808b2081110e23c82370922121c13784850892111c2228443087a40dc7b48f4b20fa3d1c0a6816d0e823c7c7b2841f0c16462c4e689d1140627cc4738953020e00141f4503788f208dc248848704de12148628f470e82022c81590372085431604590469e8f214c8814db78b9615926cfc02908c5129e6db90cb094e431424490c91e8e431c40390cf1b3e179487f4fb58aca3e864cb89729b3f36dc862848b0912432486584a71e8e431c4039295219e12347d090cd1b3e121487f81671f6a01dc2d485512545273e4e78a0512e5440e45488a3062e0f140b8826b0b56118439a4f479b6e43147a3813721ff02448134fb9a0fa05bc7dc4f479b6e43140478f469ebb11e47ae48d5940a235281dc0e303493d761ec8f5d0afd40de2248447087a00e48c5916300d13d7626d84d520093d5e3e080df0a05235e4f988d69e1f239c501894e9b7b4a4c2d38077095e4a8a6ddc1ab03b936e61ef86e108c536de6db8ec091f7280c47d4db7894e1214246848b09123c3c7ab903b1b6e024481b4db79eba1ff40b3807b00ee016402b8db7102236f46dd910d21fe443a6dbc1671b6e36e4881910521ff4a0413585e510a6229c0d2831d05e540ee87f8811220d40de81d8811206d3c3e7878137254d23fe49f88fea20341f4429857f247a1692802cf5508c53ee62a485e110a615fc2d28f598f8248ea7aac6dd0db61e12787c4a71e1e3d540478f589f6b059c9444f5d9012202c8804f59a1e620448774f579f7220447da4f559eb220447aa4f0f894e4ac47878f5d1ead3fb6116802700f93d7695687fd0892111421e85490bc615fc0998121097244247a98fed200a00d404a8f5d00d144260478de69ebb22fc4618a0313e6239c46b810b067a02c2787cf0f1eaf3d5c7604f5ba5020bcc3ea88ac9eaf12247ab4f0fa5623b04787808f1eb13c3e2468f5b011e3c3a7adc4a71012122c229848502ce023c7ae92891eb543d60ee82b905e543c64f490f5092a43c24f4c48b091244224bfc9e912fd4af60d8822ca513179494452bb8f3a211295cc3df0f094ade36f8462a56b16dc2b452b3804e4a5a4eac449088a10f44e689d5140626ac47388c7020e001403444a7894e3b02958ce5b0116379a922c449088a4912957c9e112714ab611b82351eb1232649f88c89eaf023c7ab52ab82120c7c13386df045a4aa60138078a54f) (ReplayFast.packedGroup 6 0x4bbe3a486330e0d4bb63f883ad0786254c0908840a5d71e141978148a5d30e144a949618b1a269c4b052e78226155c2ac822b03621e12972c47b0c761c2c3d383faa5c7030c16252e18d1e06ec34552df8e164b763d38840a5b7152424d9182a5b312e405652d788f61d243188706a5ab1c2c2be83faa5a34b4437544b189620292969c7f906611bae04a81068dd3132c01e84730dd61ba42b5899b25194b46787928ca59f198c20852cd929e14f449352cb894a110a964c5b30ac945e62509178a58f00ec0e580b10bfe12e41fd52c5814a00c2961c2270452069c18f88b311d6042a960c9950ac94afe12a8294a2c706b48b152bd8ef6140a95dc4c107cd4ac60d48030a55b14f408452ab89b21e12953c3c30e8a0a52951c03500d14a8602483faa52b1bd42258568a51f008411346418c5a19043c249f38aaa27ca946c4cb07d5102e327840aa513278c38b5275a2ca14f493a8106a4f3459429e810b24eb005c49352718a7a49b604a810aa4d71954204526793c6258a92dc479009213741fd524b885e48f2901c6630e6546662a18a04a2d703cc07a82f2a2c7189c32f85fca2af097c252807aa293116c113513d893e016c03e513b804e08b27fdc6df04513efe33184149b7b016c4a64b95893e016c03b4a1b84260a5a509c31f11f7129447d4a0b894636f24e5c3d113952826030926a940b00d48b14a038f1e480a4fdc50d22d527ce250928893e3019492549ef8f6e49b24f6c7af233127a62968b9493cf1edc89d465b8f6e196a32ec7b70cb919663db865887cf0f441f343eb87a20faa1f2c3d107c90fa61e883e8864b0a6c19244f58f7213d24ecc7b922ad1f363d987cc8fa31ecc3e847cb8f661f2a3e7c7b30f9d13de3dc84f6909f1ed4427484d8f6a2132205c3d308150436032810c820b0194082410b80ca042a084c065021110161e9840488130f4c20449c98cee4522083c065020d0abe14c82ae85670a64159407380c601ca203c3d3080d26ee1b4913c80d3018403449b193623fea4dcc4a51f7d26c624389e8929b127493c409b929a026a487c94d121d259e4fd896691a327ec468493f93f626e249ec93f127923c649f88f091b724fc46d48cf927e233a2faca050be924ae502892a916328144584901940a24022a3c9b10a8d262e4d8898a936f279c4dd4449941611224d9ca0b141126ae50589b69263282c498491194262442479ca1311e526864d58a1a927726ac49d48b393e622ca4c9c9f3139126464f9899092bf27cc4af49279406249a457ca03115d25b650189d892d7280c4d0476793e21d9a4b4c9ef0ecd259e4f687668beb26cc2fa45479326151a226c96b089925964b4844c9257259c226492992da1132493c96508990b5e49582d6924b24a416b48d1924e0b5a45ac92505ad026e468809a803722d400d48b19162006a459c8b3003522be457801aa18f11bc86352578f76495a922c89d24b548ce3df92328d3f1efc34f5241896a499a8e6c7bd239948b618d922c8b5b0f642d651fb8d2a47ea8f9c7bf23e548864459220a3671ef48d9518f8f76463a8d2c7bb234946463df919084471efc111441787b6105a208c3db082144fe1ed913e90b71ef442d48638f7a218a42ec7bd10b912de1ee84b68fbb1eec3ee47d98f761f623ebc7bb0fad0fd61ec83f490c31ef443040a5854a0292162c29f058919be3df866ea2971efc8a546738f7e19ca335c7bf0cd545163cc9144a28f1efc8a3466d8f7e19b2338c7bf0ce1104e1ed84128bfb0f7c2fe43f387b20fca1fdc3d907f50fe61ec83f887ef0f641fb5169893a45a28a1c7c1228513fe3e084fe8a0f1f0428345018f821402282c7c10a0945461ec915084d3129413447778eee4a3a91ec3d924e1489e4479226a3371abc8cd4cd98f66336291dc25302be01ec22d91c2a32f016c24f9172a2df1c642c789e193be269e4f089a6a2c7018404a924100d1454e10981daa2a3012c23c84db0c820fea897c49d08c5402e2a6900aa24b13c4226840712ce28144ae512384ae0bca4f1c9ab13c5443e31286350f09443623c910987b210e41fb510784a606ac11291c308b61b8c882c33100f5440e4258718a203128c2a485e324e943fe252928ca1e3011c0ed50cf875a097414a50cd8d921c62865c0270449432632a868aa18f0fa4862d1ad0de5430e0418e9ea17b1b7c83ec255044d41b64088568a06f0b5c3b3916f1249078610a82f283b3078401081d884d301641348078a017152c3c24ffba1e2123c24891249fdb0c5418580c6925b0b5c4a6892c9f8722a495d88aa91d328144744fbf84ce12127dec6e125793ee63e988ac9ef310cc35f4f7382be110a460ca0511813d961ee84629e8f0f6402583f69e2342f440390c29b8f0a848a94d9f95c62bc44368aec9337266c4f0895499170c7c94b4c838fea217a5dac8110de92e0e13282f291f3031c0a4433185420e1c198444584ce454221ec447088a10f440888f893d71eec8cb49d58ba215a24a9c2a10661129e13386df044d05fe2538493090e05fc704471d835608aa281c7c10a0505fe0bf84a7091e121c38e81671da91c76253871d0922121c76d4939895e1e120bfc4a7090e05fc74f48f9a5421bd2224c9eb0ecd05fe253848f090e111c222843d02fe112488e91232082204411b86f513a627844cd85690b96))) (q (ReplayFast.packedGroup 6 0x31666728c6d067a3162665c60b1961332694b8fbd0546402a4f4d19313d2332428a850f19993326665852119a927a629389e90a363322a4ac42908464352a49c6c90916249a945c853251552460a684ef0b21523e11c86f4a91b05342d3548b8a7a041aa44c537091224aaa43c051081152163f88bd8a907461c2b654819096163aa3fc96b129d279646489e4a8fb0c6410f527f88ee49fc034547b84a651e61db8292a8ef13c4a3ac051080d51ce1438226a8e349c4058833d0ad551be408856aa8db14f4375546b8db208aaa34c4c52591519e4cd856a927b24f44cf546591e2267aa31c8bf00d151861f3899b0ac9517e23283e6a8bb075c0ed86a723f1516e430885b05b61c363b587da8e0b1c1422a870ca8b3106c768545783ea19b2a2ac6890a5e48328d9c7eb0b2e46ca3f7c59723661dec8a147ed8fda1fbc23154538cee279aa28cdd71c02023c704544f803a009c0ef426b84d6059403d544d87b211e4231544b8f1e1f3aa24c7e90645511e1be8952a88b06841ae83c8a65f016c99754438fc62132a20c79306020d0c7b8543f90fe0e3439191cca87b1e3429380ed287748443e654398f521fc44a982db070a4714161543790d650d61b783a2a8671dac3b785970a020bac42f54318e3e2182a17c50d13b1498e1b19262a85b147c3e64cbb815203b25ecc11106612f5665d8bd917aa19dc5e94cbb99761a1433f8cae997732ec33d8cb291e7020c077815d11e62372a15c36d285321d418187cd242e0e8aa13c6d30e1150963f5885ea56b14dc95a54238a9212842315153809606ac31c9152a21b012c88653c387a64f0aa10c5b5095545564299154a20f48ec883541f8fe208aaa0ec1ab08c2153c2a691c3045609444a9541b9cae021c7015419871e218aa0bc5cd095550563fe857e8abf157c3775413924e273437a5337921a2472484c2011212186a3b2c743266d13d63b284f4a7db15249f6541188c21c1a484c9ab12110ebe02b83aea5571384955540f889a461c2b1540d8f761af29b0c70d0e0e1fb49b0540b8c62496aa04c04f2805501e3189300a80b101c9db85150159500e251816700ed5006025863907f54ffe121807aa7fb15fc9fdc6d70daa136c26a8784a7f30f0c14b48cf919e25ea9fbc92712e14f0e9c686c927854fd625b93b8a7e720bc2bf510d8c7e44329f8c4ab27df257c4ba53458da61cfc12f84a504d24d1438353ed8946169a9f5c53d12554bee04a92faa7d3059c8ab53e792ea12aa9f2c0831bc540161ed9004a7c7126c20a50c787a2431a9f0c6df22f14d3e36f934ea5134a2449453df8fe2254a9eec23327b945d601f9174a7bb1b249e493b2a7b745f40e253d980824f5e241806aa7ab448c0b7c16f00ed4f4e129806b00f211549e8c027044d4f3e2fb8784a79b154c3718462a797154c2a893b8a79349a449453c7894601da9e2c03f0c2e0faa9e1c95f12c9401624e9004a5ef11b4265932113364bda9e0c2fd0f9545d6995917d22e9431e30590c6a77f19b420b53bd88de0f9a9cbc095272d0e263fb838910b94c8601e9320a77715642ab93b98c5218ec3c253b78a3a142420353b58c7207726dbc4c11b6d4ece30b898ea763197c99953af919201a29d6c0df0a09263e36486f28a630f9c4c78530a7571d2c38452c18a7a4e5c2dc916525814ea63d28644a74f1254493512380ee448c03c5381898e4e048de83e6a74b4d9403453a391b6267a26bc4d726c52e0e1308b82a74305bc0b882f2a2470e2c891539f896a140a97bc5b925ed4e76050939b89f612da9ccc1cf00614e5e0aa93958a86041a9c9c647082d4e4602b938f80b20bca9c6c49124d54e2e9b18462930326dc4c053899246241c10353878e6a1a4c39c537387b64dca9c0c4c727014e1602f82f2a7070254056538181ce02b29bfc6d322f14df60d885fca6f718fc92d5379861e03fa9bbc227045607b49bac38504d93efe24e8fbea6e71b4c897537191ae23aa9a0c7a326814dbe0ad8a04a6db13c49b3536b849e089a9b4c7f106614d9e248865508094d9691c83e8a6c71b5c9b0c6d50f094d2623f9348a6bf1c2423187fd0a6a15aa9aec7ad05914d6e04a89f0a6b31d2c9abc82f0e114d563a58840a6a713c42035351a0161e1436b8462a69f099c116534d8bfe0fa29a5c3d908f6118a9a4c7070e1620bc3ab53478cda1dfc2805345a3e61cca99fc47b267d480e369849d0e76480a9a1c1ad0cc217f29a0c3110fb54cfe31f8f46a1e343c4162533d8a9a153c4a9533b8db2089a99cc5570f094cde8ab825f04d205940b1926f22820ef414a533584ce4712999c47f0e063d9641a882320163d943c253318e8e210296bc6d925ad4c862369320a65f127c03c532d898e0f9a995c41f26454ca625292a4a64f11fc992c82f0e054c8e30883e8a643132c1f3531f861a0b1298ec30d0f5e0b1298dc04b0c7e0fea98cc8ad11561fac431531787121fdc43152318c5e48c298ac5f70cd94c4e227845b0e0d4c4632a843918294c3e03b805705e54c363fe856aa6171b4c39f8706a613254c3b587790fe24bd697a8708a60f1d24324530591da1132981c5ff0e0d4c06369873b0e0d4bd63a492f4a5ff024c08552fd84a6471297dc54312de23c408352f98a7a042a97bc5370ac94b2629b92c8a5eb192438552f387d2253c978c95b0811) (q (ReplayFast.packedGroup 6 0x403aa91c7af108d548618687ad03a20b1aa8fc7e90b0e213aa8bc7a32a2d54761c083c8aa370254058551986220b12a8bc3110fb9545618887a30585544e3d780c3241141363a588310e113f263bd885c9f0741347c181551f9141360ad81512099544641d8708aa1f11dc0344965a356259292ec0831c1527861ed83dd247d215e18b888724b919363d0864c82d3215c0b485aa8e371c6c4f0858aaa1b0e5c405887aa347468c3e5483990721e12a85c05b0061542622f8738a5ff0c7c97f54e9872e53a2a83c14d00f5541624f805b172a104c0a684ef0b19540e18782c0aa0312bc06354df80b625e4a6f89e308961c52a44c467291153fe028938ca9fb3e842b454fb8d520402a7cc45f006153de12f932ea9eb08ec03453f7a7ee12aaa79c87118f5239e00e88e6a9e3009c3238414a9df17dc33554ed81c616c40d254eb8a7a054408454e990160d2aa73c2bd03ad539602d8fbea9c718f43158784a9c31f0c8fc868f0d1607e42ff81d8a2df01dc03c814d048645baa6fc49f12f225c44f1896b0b1e162c0a684ef00fa105c121864f0e3553760ca8b94a9b70eec1db8756a823114ca0854d99022535e364927ea9ab122c232932124c2505aa69c0871c2507fe18281fea9a30a6c1b9892ca99f17cc32d54cd865608a29e9c6d308fe508c6418462a51f094c947806b003a00848a48078a51f094c2278455251e4f4a984c2270456094498454cb8b72532629b94c788e641b2a62c47100720f9aa46c4ef2919530e0d5832b045553064ca899922ca46ac083800507cd016603b81a500ae016494054bf92ae49a437754bd81be1402a5dc6330e0952e63499190a96f057c5ca54b58f4e139aa59c167172948d60ed81df03e248d29f9c8310e093d1e1d98211052d32ee2a485e127e51d7e2178f4689a715248c144cf89a61d7c26742cf85f632ea078c0d113b103ae07882cf01d552c617e87cca70b01749c254af94021f3aa56c54909361692a55c04507f552961009475a4161f3aa28c1ab03bd134625684d0a54f4cdc15951178d0a4832873d0e71db2109c75d50e7a22e4a9c873512f87b644baa1dc5f3206d4f8e02d849f08254b3e24e92cea54f109c7725277862a0f2291fc0d90a05468e4d589f6a117479c159506f88f20fea834c047018e00ac0ee4fd18d6e08727dcc49328e93e6623c83f29f2f149c3c687cc9f2b16741c788609f1f3e647c78f950c163e5a7cccf990c22185c7e84f999f5e18347d64f418a064f8c2804f378f660c2406588d09e371adc21c4f178c82302e02583fa980b025401a810b247e01a25ffc501082d2ff65d38f4097df20ac7dc4bed97da302c5fe833518092fb65f68bff067a2fba5f6c33906862fb24a3c915128d2dae06889fa8df3030479b46f19c4e3b64a528e428ae7100487c417b83d2468a06bc57302f5034e06b80d300611a5637884410df105ee09c869502f615342a78b6b033a49da664ccfd1a4602246894bfb9a6a10a468c469582661a525d7d4951d611f4e0fe8bde8d2b04e43e9817b063a1f743a087bb1f3e153c2308459175e1a543978bb19b8e08aa5d7c461175e402c17380fc975f197c9be47d388c2116409b9069232605ec09c87d3063a118422c82550e8a5074953873303e2087a5b6c8ed12ed2dae6e39447114d2d960fe82ab039505ee09b845908c241a40bd826384c609bc6f4808928a12d8e237860b08520fa2131c26f010251420bdc54f0a9a04e4837845308b2118409b90690ae6098c0bd822904aa52a478b8cd484c704e422c8461026e41a4a0e8b6282f7332422c84610a9e153409c8133026e41a42b985710a92098c1e182550e8a06949538733115a05ec0f886a3043d2d7691c806884c73c6c1318b5d16ca2dac0418f8b05563e625b5cf3905563cba5b2ce9f0556418a5b1d45123aa3a2a5aecb5d034a2f640bd82c117ee2ff45f78bed0672422c5b1852117e52d761e082c10f6222745fc42638f0e1dc43b4817d10ca1eb43cf94ab034a511c7fd8263250203245ae8b6517ee2fcc5b18bfb0a420c245b54b6596ca0bec0548c21183a14b45b5d43b01dd2d965b68b6916d62d948e082fd0f9a0cf45d6c7e706e627d4497832096bb2eb45d88baf16ba0c24054943ca957064c5ec9277a4ee3feaa54c73d284d3c367a580891e19529e8be81caa3a3188c805508d81ba00c2664d08d1992095409b846108b241a48c9d451215347548e84f9f854606c48054cc99f3e3322846c54f0a9a04e4837cbd9288e0692834c26720bf4f4403c4fc18cce105a7cfc46108b21efc3de87389e6f1ebc1634f17993e464c79c4cd599aa3d0478b80891ecd335666a90a901063e7a66ac08f01023f0264fc241047e417a5d3cba7211a08ec8344ba7846a08c48374ba3845e3cda5d0ce0501123a1a5c3cba1170e2e8c5c4851317212e8e28d851519512e1e5d08c9b170e14b464f4ba1974e33545d0852917453356297852b19a92e9e28885170a322e9a8dbc27703ca46daa52c4771409528e028849300e5475604491d49f5702047d55495885a5252a50c4890b7612aaa4fc03d28bd527611c8233046e3cc29e0c78f2781526e230845929331efc3de872ea92f108c212841f21b1464e11e8f2e9f7b017420a4ce588423b8a666cccd19ca10947684ce59d823336211842d1d8531b6305860d1af9) (ReplayFast.packedGroup 6 0x58ecb1f8243227a037cb1194caac7f125438b89df134e3b4472185bf2c7b05542a1858cac773974364846f02523a7c11b928502563b4ab1cc0650a864c149cb54cb892a1b2423783d11cea390c2fa95dd13994a16a658811250958de49888b4abbb0194aee55bb8aaa56eab1ac4271d1a109cb17563387b6010c02d81ab006244f48e1822502da05c437180a50276254ab17c0911cbd588e02d83db008606acb178030a13f1c5c121932ea073588c24f962d07c210a481c8091213d588e20c83e12c56016c20a96271bd248d4080821d1dae588c7458e750c1607f45ef96310ea548d602181ab253648d42fb95830c861eb40eb563184ce4cbab13c4292c4d58be89e8225022b0e1c08a8174ac5758acb16ced7083e3b02b15c42908363b22b13d62701223a4a897c481225d58a64b689ccac4f3974b12c4291cc9588e76c84291df9588671384c71da1587e12d807b07020a4a9ccc1d5273158760ec921b052d586e10882b903b158662d08416ac2f052cadd8146ac2b11c401c96112c274624034416f80ae05bab08c53d0ad1583e76785c11d8d583622984610e11582e02d8b9502c6448aafac7bf0f82016c20b540d8e9218cc109940d03b20a7cafa56098916581e2e984aaac0b131c91cc06924720f9ab01c25b02ca01d2b00c53d0a6e3922affd3211e1e51b2afec48b090e3b32afdc5b50b9a3beaafcc3b707863ab2afad3132bea095c12d930f2bef0ef410b8296abeb01e403d829100ae05948a055f3890e122476355f190761c12af7ce1b1cc257b699092392b3d57ae73585cd1cc157a636c8706a0bb106c72d5059a0ba170482c505b8b6a173482d55e78f7e105a81cc429083640e29a8c47f26a1579623f870308c215faacbc44f2b2d578e24584aaabc3389c72193971da9577e24495dd8a86249aaedced108563b5aaecc74929750ad610882b4abaf14f429b9008abab150c0aa8108aba71b641298228aba31b6412994cca273170c2ec9138ab9f128cae6c16d00ed4ce62ac9338a5d308ac9748226ab97077ca1c870aab93011c15e9450ab8f114c230870aab8b128c0b3807aab87008c01781d6ab83140c2d755bf894601f2adec84b19790ad615a81d8ab77027c08c55b9889e116c38555b78f5a0b0aadac76b0ef21922987d26f261d56ce3e080df05e550363df940cab6305ac8a055af85220a4c189821eab5b0d5411555ab92f212aa881c495220556a620f83e899d719544258ceaab4f1e9432455a5898e527aad1c0d501f5568615e81d8a7b700fc9ed55538922554a4a5c86b1295536612094d896cb00ec5b251b785fe46da973c46125cd4b4601e92d0a70300f49c0527980ca49e293ac06524e9282e5ca8a0aaa7f21d4a9f548f88ee523a9b7c54326dd524e2349492a87b0c24a1e542b8f1250aaabac48b282d4bb61db92ec8dd3112c374556588de55d2aa4c46d2ac9532617e94c8a8ef1e44aa441698bca05a2249c49328ed33962118ce4a8b31074a2c4c9f8472327a06bc5e701ad51163a48a1aa85b0c2ca22532b8f1a50b26e5c03f265517d62378dca853b0f5c2fa409b853a026a946c03d2519280e14c8a028e6f0e0439b553b85fa54eaa96c36f2a59521e2499486aa4b0dd4a924fc1893a3f029e2c46f278950e61ac9438a8970bf4a25544986ea5122135c4a504d5567e23a92a293e705844f949ef8cf627ba862c46f218a0fa2a89c35d2a2554e61af9538ab3b1b6438e559b9122495aa55c47d29554df6370937c8df30c3c37c52638f52498aaccc0d91eb1458e36d9162a4831f04920522d8f3e48b2acbc45b0e110afe3c282bf03bd544623f9510a1e343c40ec512f8a9e44baacac41f2719564e93083e8a5b70f6c96d55918db21c22ac7c5370b195636507858eab17130420e94c4ab131eb4321558784aa0a4aac2c25529994896912872eab0717dc34c9146a9cf011ca7345ad8c7216b2ac0c8db12f54ece2a693b89b9708cc9d94d5d88ca122c9959261095535566e58d5501063572abfc32704a20892abec6d9064e08a2abdc0372af308fc03455778dd6131c47591ab298955d626393c4aae718cc0ed5571863a1f6aab7c655139555b629e8db788da36daab5c4c50ac955a624d8462aacf1254944556589824b22ab1c04f26a555868a08296940f4d043624815917a281c40a555f88c64ae61ee92b8aabb1e843eb555b8dbe1d0c8c6555987a614dc2478926aaaf1ccc398838f0dba55562ce885ea2130124884531b8c620fda969c47b2635045e08b92d2a7b74f6c1f4555380c6014421293c2aaa312bc27f53a78a6e4e9aaa7c42327191cde0cb92768e631cdc22d8730a99354ec8f393c0a86f16d4a49899529914ac61ed805f25614d4e24793528e5b192423d86448e531ca43968462a533095494c494b8fc6252ca1b48138f22204aaa6c78b0d0a552e18387caaa930d1c0df82ae90271bb43f3833f10253e5e1848f96aa8f1c3c426551f86ea547aaa2c7890f99550e06680ecaa531e3ca94554183ca0802a9fc3030f120ce43f383a31297252c409553d8d6a4682a9dc78f055d54e618595378f520b0aa9ac893062e45daa99c52d29631e3ca5855318fce0c8aa97c38d10c154b6435952b8fc6213aa94d2172961549e00a810aa3df1d3450d40eba3de03aa8afd15f039150a63c49428aa4b1fa4427500f82b2)))) (q (q (ReplayFast.packedGroup 6 0x9c02d8e890866099c09a95c5252e3a14748850512a6204427887f11941322e64596a2996b593ca504c8b88ca0f8409b9329009e016c2198c8b196a5a94a10897312a2461494d8e76996b3b7c76294a127de4d4a645d32900b6009c08e826b094a5abc645929b04ce1b7c09a95c5252e3a9473d8dc712a6204430b93870fe232d2b58c9cf0955322e252929b04ce571403d8ec71c923bd473d814d19155abe09b8eeb2d5b099cae256a39dca047409b8e4d1dde14f4b578ef72d46013c02d96ad1d9625749a956a3ad5e3bdc2448ee5026e3bbc2e384a507c201dc0a696a31346563c277968d09e23b2ab57cee5026e3bbc2e3811d1c9a14f423294b31d96121cb56897309555ab67728eef0982171c23289970ac95aae24584892bfa52cc77c56a99cf659a477c56919d4a3be47248eeb046e019429e9690ad4f01ac2298455176216aa2d4c7c10f7a16a2b51c951264236ee0978e308007000c4b2c4271bd524ae2a1892b13b51b9e32a868c83c325948c2409d84ca0984018809d05e6078415c8dba800740d46f98deb00065a8c6f6400388ca0f442e384c12d4a37bca01805b1bce121c255897312e2254437395a528be3764001811b124e14f46ed56a58982171c23283d1294225cc4a886e728be000ca4456a39bd65a8c027805b1bce121cb52895d12a256940998dd8ad4b4d4c2038def09de4402b51cdeb08ca0f44b518dd90236376c03294031bde52842a1897129264ca46fa56a388ca56948d589752942500c6f7542189125082b50c88323995a3e4ba94a0acbb07b410d529586fe0f1a81ad0352cba4a54b47569f88de0fa48d686f6ad3b0e5c824569b8d2e105ab4cc6c90922249ab4bc6c9092224aab4ac4c727054a5676c92951d1558ce45083caa52b58cc76d86c91da211bc72e83d1252a000c002803d1c4e048c721813d1da614f46db899522ca249ca458491029a2e5476052959da211bc72e96951da613042e593bd12ae255493491871b6e4a5429e8e9f0252390ab4aced108de04f40958e2722ea390ab19c4a51da239741f096331daa4a6c73a9185129e25548b291872d2a3b4c29b8db6ad2b1b7c7688ed509025a542a7912f256e3b0421983dd09e213fc57a5695827a5782b19ced108de4a6c73a918512aa461cb198e4322ea389c09e956d1da54c1676a8e43260a5782b49c2372d232044a09568facba37a2b3bc38310c14a96252804f2549597681a96772cba5a3cb4996908a8f151c4b456919caa3a5c24584652d2a3a3cb4b89732d215a5e4a88e8d2b4a04f470f5695891611941e885cf095625cc4b889512cde4c8471d81231c3d5a4eb18965d1caa5a3c744848725365a4c736453189e214c2b49d185235625d423296919d1a17542555483a9062552b47d65d1d295a3620984170cc610eab41c43b082941a625c9068acbb024473396831ca6597436386c91cd2417e13384a520bd5a0e733846507a25a24730929b1cd21b24b4193211c3604ec72b823710221bd44e6966f024638dab41c6c90916255c4a791ab13c625d425585b10b6a398c251966f1c6e15540b6807b2d0616aab37c0652cdd5a2e2da8e62ad1312048d756878cc6105ab42c6c90de95a0e42482430e315a060219286a52b08dc40892948dcf112c4a8899707ca1b9c2b1567f809e01e2b3bd6771bc159f64e189fcacf7116c03c567980ca577ab3bc0911bb9270622489c113dd59d645e89f4ace712943de87bf04ce1b7c39c538182da2e52298c0e70a6145d604a9380991746144a79165046600fc23790c722ea112c6455671800a4594a45566f8a7a524ab36c14d2bfd59ae03285c70a7a083610684aaacd31b24b2e566789c6031ab32c95724d21a5297dc06525f54f6e30b93daacc70d0ca6456618c2e5922b2fc53d29262732b2ec03f0c2e08cc862565b8f96482c1025659853e0a8c0ee4531807a131c2985657807e4c8ab2ac6c92bb9594e06a82f2aca306aca73564fabbe25c2b26c031013a2e0ab25c07908ae116c2518031045a01d408ac0db0229592636490c4ac8f528493095a48b87170c93e55f58056075a81ad035213e349c20d8d1ea13f127cafa5035a13e348c84f90352c8558ce13384a52c5f05b403d55cd846e2ed291ac3e30ad540d6b17909f206a255c93492352b9a3b64745841929ca58d2ae6c0430832127c02d841307b606ac01880dd248212d4ae69632ac8b49040185235a13e40d44ab92691d163b6491a96312c6b39d42fa8edaa46b127c20c805b082a0f8491a962fa13e37a2645c015034e322c086509f8836427cb1a56278a7a159284fc427206a255c4f1841900b6127c20a864f2c4e539484f8e6701223a5284fd62f1d2e122c364909ea06b40d46918d13207302446845035a07240d4b21d4591d81504e3649412ac8321244dc563f802a02c2982c0650a864c129eec3d127b94b160d592c4841b524c4b841e1841a0782b1ad05d2c47024474450358836109c81c909d012240d2962c32b044940e681c96351bd2016cb11841907c2439c24f841309f613f4ae696331da24b1473a8ed309824f12b19c05b07b6010c0d5963300622e0c05282150572075a962c4fb09fa016c1ed92c51cea4f1409e9620a58b010c0d5813d2589588e76c96231d1558ee93486f6ac473b5424f841900b61054327841309de539476d86c91cba) (q (ReplayFast.packedGroup 6 0x562e01c847116ba562a7d2cfa509823e8ab46c6370f5207627dfc49d0cc63efc3618fbd00be1f54179885584ba215439856358e9a0f0c50d5563893a198caad55018c9e556a84dc05b082540ee76f841d1d89275640389d4981f00e42bf84b9247107863da87b70e29027693095e28007078474a81e11d1a07840018c0f013a40ecab19634a077027460781e10006426cb46929b2a0225548d588d912ea387c81d848b1d2d40ee2638241084e11c401c8e851d2e047cb048e3b294212ac74c80951d2216c41dd80ad02ce40eab46cc0f0006078404e9635884e11c401c8e1f16ba5692a80c4272b4a387a04ec1e100060274a809563847e39b2a80c00303c2303c04e842708e200e4736936596ba461204ec1e100060274120909b25a304c4742506988e200e41f494c50bfe41a204ec1e11a2634546078427000600e494d8e9725a21b2402d90c5218e17fc04e8e92a5a3426c001847100722d740f08e890006562c0998e8ea137303c00181e1298102761ed809d265d303e0f08e8a888701a42ff936483c307842218ed88de31ac421d4443ad86078400184431da2303c11c96211cea4f144ab92692c6a099c25286f0981f303c02d93292966046c84d4c0fac863b0473a8617230a5acc4a7895b04ce4ca4ae2804f26a63b52221c1e11da20784b64800304725b0c2218c0f25a2016c25296b4a5a34b4425284711daa389c760932d129e256cab196b4981f011c22196c9094a5b0c0f083e11a46349c134826b261e45ac16f82b9181e016cb4692412a021402607d6c900060784b61844304d2348c69384a504d64c3c16f8ed525a208e41f084331d8214142788c0ea54b256c952935288875b2425296c302ce110ab64c1e12d923b42b59c23908e200e41f489572d663b6ab64c00304725b0c0f096c92d9a590c02d849f2d695b3611c84710072581471356c983c25b2476d409d808e06ac04e56c980065b0c0f096c908e200e41e88ed52d9a046c72156cd8d9208e4b6256cbab923a7ab64c0032d860784a59823908e200e476080690236390c238806107a222fcb4c853d2d8f04cc76956c5ad6e518ab61c1e12d52000a968c41925a15b06364918aad7f182cb5e55a988e200e430595a8ad7b11c401c841f2add51be265853728dd5aee0908e42ad73201c93f46f1ab8a1bc403d56b5a80601dc378ced5029a057c37885431c855abe2a18c04ad57123caee56a981163972b51c3df035a00c2841c6170c16420a2a0c6d10a82249ab35c00d081159a63d2864aaacf122cb5145478a8a205204bc097012a151aa65c64f0e2d53060468e5492ff1b8c11344d181da25fc268503586160bca0f0c08f00070f841e890350006078420c96b5023a530487396431db611bc02d849f2966105499786c90c9e090c76a90ef1c8553060f0841900064b46b21805b1f7e576a965c53d25a143be03285432acd426e76d94cb1da907860f08003206a5ad408e8e4283c340d4b5a806500060f4409b96b908de07845ca909b259659a429e96af026a3a7c0bf8811046e504c88c90850982519c8c2509ba06a5ad40f08b952d7211bc09b806500060f4409a8e9f253643bc85090a32156426c260853d10225a644ca856aa1df4a6c00190352d6a04d474f81e1172a5ae4237813700ca0f841e8817f046e43bc29e88112826446409784330982139460650ef846e2e541f09111025e10cc2728ff1098e30320f0d6b908de40d4b5a813700ca000c0a681672cd643bc0f096690a7a04d474f88112d521304a60856aad5311bc83f91132d564462877d66b206a059c0a696b908de5ad409b80032d5243bc29e84c1026a3a7c4089467230a39d2877d11d210246144a7895b04ce4ca4997804f26a643bab54c137222257fc0978feeacd74a6c00190352d6a04d474f8167029a5ae4237813700ca0f44b35853d2bfe204409796a8ad73000c76c56b7892a5772996c03d26595ad60018de8ad6749a44c756af88de0f4483190ab21364614b4c894eacd3420488f96692145078623783d1214a418c855849503c15aae24a93dcad533f847f98ff5046e1254a09566b80ca11bc1e8911d223e150c364849512de23c4375812f1fe1322e251816700f9000e81a80032cd6322ab48c6c9251159ae213841b2cd65a4420c846507c20f4408e90e71d863914b558ee71dc2016c24f932f082a01942a186c90486193c94456a7a70e5194a3656a38d921c5ab48c41b0852109c20c8ee329ca3b0ab35d4b31d854a0e941869483c301942a186c903c1593e990899b270d517e0a68b94a70f14f465ac4cb0ac9322e81a800308ca0f4464593872d5632d474b8e8d023a04dc71d966b1d1d32d6645938708ca32d400e80430082500cb54945f294225cc4a891852b4a3872a2fcee72cd239da65ad38719165aac23283d1023a04dc65a945f2c9e5084b5289711c8a59bc773564f88ca0f4409a9690a8bf047425181672966500c0b78027026a01ac229845504564ba46e3877b2b8132d609b811d270e322c23283d11de23b7c72386c900ca517c65a8eeaa8bf04dc08e938719160f8425181672966500c2198027026a3a8cb5382370bca1d5460b538799165aac7728465023a04dc7268eef0a7a171c2608fb59f6a12aa650d26128bd322e6458e9504d609a42528d151a264c3c16f8e8d07c2047409b8e8f2652) (ReplayFast.packedGroup 6 0x39ba7c8c3b720d12d761208b5d1d3e2d7407a842704823a825aecb5d1f213f560418e109fa7461c2b54f919f223e9c7e6c55f08e201841e88e091db65b54b108edd1da2126409c8ed3100e1724b6f940e9f4f03d47d2c42724b93e8e40386c908e201841e885b70a6e4e9ca0789cd07c655e25aec0f516ba576c7c9c4271dc52d765ae8f9181ea08fc73a84271ced30a6330937c96bb084cb2846e99f22109c7c940f5807211c43748fd716ba1ba461480f50abe00e494c8fa301063a7c89690cf22553e8e7ea8fd3219e3e9a5aec03908e22d7430583e912ae49a43748c291f46020cb6a918a9eef59941f44b5d81ea5b0c3748b5d01ea3ddcaf681391f991ba67d2955b274a3e945ae855f007211c430583e90106255c93481391dba389c3748ed2a74b03d4b618fa4a59b4b349904d359a6e34d41794fa58482380c7d1c55f1f46385a374c471100e1ba27d1cfa3007211c430583e912ae49a461492991f4a201c09c8e0c9f1f082c127828c96bb03d47c78b5d007211c4b618fd78c164e927d4c5270f9d2d767c78c290abe00e423881311f46182c1f4895724d25b0494c8fa916ba3f5a7d1c0f51c213e3e7c781312ab53e3e1208c2901ea157c01c84711f1e182c1f491ab12ea04c475692991f523e8cb048e9eaaf31b243774fa59f4a1bba7c7c1311f4d30a62af8f8f010630a476e53db8f7a1cc2614c55f01ea3e3c01c8471010655e461496d107d2255c93493daad87020c76b53dbad861a52614cc2908e255e404183b71cea095485e828d034e4f6a614d5792da21b941f081010e9e30a2b68c6170c1639f2374c6e90ddd5b0e4048e9e9f1f03d401c84710dca0f847c783e912b22324b6b80689f1b08fc1208f8cac0b1bcc22384aaaaf308fc50d555b8482430a9edc1f927b54f9e01c84712c09497e9a081dca397256c9db50698e86561a7e5c6172cca46127d2c6c91c2931ee30b8b5d90121a52503d25f095510362ff928681eb03d411f840d140e286e0418e74940f1034b6b80f4881b03d4120855f007211c4109840d01063a7c1db96dd051a1d0c12196511dba5b5476896211c4e3b6c996849912ae255493489e311b2433450385ff0d4e1aa4377886b10ce31ea503c1d9023e0a9ca8d8e42881b03d4704855f08e2103470b8e0b1bf2569494c8a1a881b084c12096511c050af6023928681eb03d415e808300723b4473a8617230a59244a78edb12b6558c8e58493290e3b5432784a12ab50af607a855f1c1200e42388e171bfe382c30b91850ba643148d5844727cd03d607a82bd01065b0a15ec0f50426157c15e87431c12382cb709578857b157cb6e8e0908e2382cb688fca81eb03d4109855f00723b74b6a90c50bfe5684b728e9e81eb020c07a8fa50426157c2068743057a382a206c2130abe00e423896dd1c165b441f490690bfe281a07ac2130abe00e41f08433081a5b0c5ae80f50d521d0cad08edb2dce3a7a07acd271a46084cb6e8e9f01ea3b6cb73d4d92d8d5b0e01c847123c35884b614b5d842600e45ae86a92b423a7c76e91bf90125b5493f4b5d87c210cc10980392dba3a7c76e880916ba198c76d90cf8d925b925aec213007211c4b6a8b5c81eb03cc07a8213219e198c8f0916b270a46fab72c80924fd2d76b4f85ff0d7a4d045ae9068881b0f84219840d01063e962af8fa50e86382cabc96e12dca55e601c84712af24ef2b72c4c102663832b71c97324b25a12b70c4c71bf13e961098e0b1f4a068c14b56dd876e0a5a7d2c55f1f4a385a206c0830426157c238840d0e86382c15e8fcb2af3385c50dce15235625d4b0442bd88e2385c70a960912e649644a8968520d2202415e8e02881b10340d08a1a881b157c20686a91c2e382c7d2c5d318451036109855f007211c4abc83b71c165b449de840d0e863e947e5440d88e2382cb68932d1bf200e423896d1277a41a425c93410d7a10344f456d192ae46ac93489751c2e380c2e988090956111c37a5579807211c403488c323564ef450d87431f4a382c7e5c471265a37e27d2c039026604c47d28e0d098253647e54fbf8f761ef4455455f9f7e157cb6895db007211c484183e912b22324abc8e74ada3157c7df8ed72da25b6e2158ed0ada33efc2af96d11dae5b74b6d82411d3e182c01c847107d2253c03083d125323b6c3648499124e5b7e29e811f1c855b76b6e82411d3e04e476956dd9dae5b6e30596d9807211c49d256d58d924a6476d51e1a19e4782b68ce090abf020c7df855f2daa5b44b6bc23f1bfd5b561e187452b0d157e2af8fbf25325b4412096d38272380a2afcfbf0abe10a4708455f9f7e4a64b698e0d1c2a46ac4ba895724d2253c238806107a23844305855eada700e45b18e108abf1b24af1855f29255b4601c8e110c1610a4b248e14ac6b13042658feea57f13c4ac74fbfac6a4afc7df823f1ce93efe73a803908e22d749e28e751f7e3b4c09996209f7f00e42388b5d2d664f1242ac74d093a198c7df8fbd10aa4502b67c3c32b0d5b361509296a57f020c7dd8083257e07e4b1a803908e237fc30b823f27b659240d390bd1c294afeb1a874d0786020c01c8dff0c2e08fcb2492bf1c293efe3a68fbe9f77109c7054fb3a67204627d8cfb31f7610747d84fb3884e106c7d956c982d213f417956c396ba4ef2b5ace9f2ca2389ab59c4c11da1))) (q (ReplayFast.packedGroup 6 0x84c6578d231a4e184c02391c303560894943965103ae117c371838712a604549cc82b902d64e3a657c6130946329c03d8ca717d6184c6258c751cea084c01c847102e205b403488c323560fa42ff91c3035608940ec86e306ae254a653c2530c2531d601c847126c9312e5f58613047e090473a82530356089418f82132d6a094c74f92c51c8602548e1845b2a0e00e4238810511d646ac1f485ff189530ce2f093ec97d702343098beb01ea396c61984872532129407a8e53230a253c87f895b009e54042044c3381ea39a43098039186659242ff86171ca6084c625c2532386239cb3d4c33811a090411f80f51ca6395c1098253238606ac22d822500f20a3400e835103ad2fae8cb861297a725449a64b5d8e9a19461dc82928c2719443094947811a39aa488c0831c2d194607a81768c2703d42a0ce090a7f01fc72e424b810637fa07ac0f5194e4cbcb0280f5237e092c07a8ca7265e150429f8ecd1dfe1944ad4424b8a820f8407a8ca7265e10d429f8b5d00da05f413786e502023e9c7828c33078631d41b5861317a6088c65781e9049624444a083a7074a0bdc181833318965454659461386d6079417f824b128e0e9a2a0cca716ba14fc78283c30e9a0a4a29fccb101ea329c99780390a7e1a443648b5d02fa09bc1f08541086a0f0c6e883332db60a4c6038beb04460dac1d28c15218a2514389861313f2306c4428c1906061f2a6e8c0f5220e00e46b4d6d12c9132c607a8ca71962084cb704cb1994e2d7429f8cb11ad20f0c1494d838c2e343a6b4cb5d007259847414cb18d9200e43a690c50c2e3a0a348c6c9218d15063648039218a182c780453f96ba03d401c8471047e090429f8ca71f7a3a042a0860b07d219464a780f508e201841e895c5220e470c7eb81ab2476116c363820b042255fc11280790542015c9878d691b92577c6e845419ba6375486891c31fae06ac22d820b042255fc987453f8a7e03d4653932f16ba08fc1208fbd07c210d4ae286e5007211c40d5910723863f5cabf822508b61b840fc820b04220a8498b930f0ed2190c69b860b139630cc3898cb68a7f03d4653932f2b8a26c45ae823f04823ef41f084350d921b9401c847100c20f440808e7d0c160fa473d8cb112ae253c3a7926913c622dc9d38541124e0f0cabc81e10a7e0a340fc89cb2d7e1a443288d830f1220527ded5f905260a343a682131d05329e12980f496bb3ef46538b5d2bb53ef65ae8ca71f7a43bc07a825f265e4a641f084350dca0f840809083182543be5ae8fbd10ca1b943a780f507c2465c21a8c169f7b03d48df8ca704823a7c1db8b5d10ca03d4372874f1f27094c1494ca796ba3e4c7de8ca707c210ec87792990dca0f8408096d1182543be1f0843b10ca1b943a78eff1dce182c3e38cb1231e32fa7dec0f516ba3e4c65386e5048221948df874f28f63aaa7c9c4291f25332e4049684994f21945ae86e50e1e1d3c07a83e10876332c2c0884b0b82330c65388610342096c1494ccb81ea2d748cb8ccb1f7a5b0477a93a50c1607e4b5e4fbdad823b1a665cb5d10ca1b94387874f0d9200e46659649218e462a665c23f0dca0f840808e7d0876332a688c30729492d766888fbd01ea43bc5ae960508325394b2150efac0a52cc81d4d119a22084c9d24fc98bfe0fa48d695789a233ef4403886501ea00e47e490ef277a12943a196731a221b1c30b969ea77b201c7e58e80a1df201c01c94d69f933ef411f8e77100e00e423885c90982520c9de4fbd9f92106407a8fbd29ca58127decfc90832219407a847107a23ef481d96052c86212c24f8b95265e016c84d84150d9212540a6815f048613bc327910321de277c72189a70b821642b21cedb084e3b9ab02d4592c86109c761503b9daa109c7704fbda9663ef481d4fc981ea58141098fc904be455c3a1819305293f26b028fc901ea00e4b3290c50d8e094c8e15665ac0a084c07a96652dba441ab32c3e101ea58142ff96cd04263f24b3284332dae5b8688396db876e0a32b6bc86504b60a240ec8861180e4d0460d886f18315b3610988e7280559ce12f95c504d65264b6b8734ac0b03d4b0290ff004e097cb3996cd0ec95b5e3b2877d10bd34466888d0f0ec95886b049261265958167e480f508e2581443280f500721b24b2486172cca58844d88e7b1cea11c41e885c1095639dc4b9897112a25adc9968e3902363872b02ce810c2e46144ab91ab24d225d4b608ef91db61704b0256c184a65712b32d19701e958867de8e78aab70ba43394fc981ea3f241098fd6a75f170425553a581ea3f5e7eb91069f7b178c7de51bfa1fe421e01390bc9faf0edc7e6c25305193f2611f8e79048208fc09c8e6e9f7b500c88081670a92128cae280570a0616ac12d8fc89f4f185c30590869f4739dc20e8e729ad7198c9678fbd0e5e4894280877b10bd35a66b48d6b05e52d7624a8fa28dd3201cb42455fa3f2077207acfa70abe576c07a455f81ea157c7d395632c85157e7d38edb1f4e03d4aed803908e22d74364855f1f4e3b7437485ff1fad1ba637482131f4e2d7401c81ab03b6011c7e691bf1d3d4df64aa88d90165462e30b8e7c8dd31ba47d38edb0c2e2d7401c84710d923f5e3798f91a75e275a374c0f514361ba25aec0f516ba10a4b6d4b5d848208fc5ae8f91253239f27c8cf912532) (q (ReplayFast.packedGroup 6 0x1f943038097015602b415481b7097a22bc096876700aa014c721892d02a70e4c0a9818e986711dc11f92a31186235c45f895b006e12448678edd01ce5b5c0068095080e4d4c72184ef1daa05b461950cb9c4e37a423b823f254622fc36480611da64e9c29e8ed51c86128c0b6814b04a60cac865807ca5b311e42ae806108ee0f4c7138e5d047e4a8c45f96990a6a230c46b88c724d21b2401b8d211a4a124476880e72e163a7c98285812e1e3b74b428a09100a1f942ff8607012e4b641f9570f906617842bf812d09724e0c721530587a604b4982570b88ee08fc95188c311ae00dc15596d70166005425c90ef0bfe3e62aeaceb11cb256c60468de493974a3c758970b139656c2adfc74904a6574cb6680272b7e01e2ad8ce5d1db237a476984712b62094cae996cd2ba20c7c0138e43255a23ac8d580792b7e372c3a48ed6ab7f0a4c1aa9596a55b57549568ed5029a56faad8cde908e2348c74f94f5118646ac6e58ed7189b1d2412996cd004e56c40a349cb9d625c2c72e8ed91bd211c462689cb1d3d3136238823b29ea231c461893b2356372c76b874908fe574c36c831f0e121ff4417834b07323b724e5c03f07fa1c3cb6686d9035e06c48c595110ce617fc3a484352c5a3b5c32486550f5a272c60a81b918995c3611d96cd2bd2069c2ff90eeab630a4c1488075070256c2addc16d2b755af63a4847f04a6574c36c829306fa0a4438482172d795c2e758928f07fa581408a8de88dd311cc3745709a71a490c3795707860e0802b82c8110ad95c0e0968ddaae031ea416456ffa6c6462ab7ec5ff24b55bee3e3868aadf34a3c79655818baa039c25595812dad58f6b1e9396adef128c26956f5ab3e4624a3456f388d2119c87554f5806e53d2b78d4a10a862db437556ef806e5b12b76c0952dad5bae3a595e8ac7b58f44d6c8f113595ba642596beadcf49d44ca568f88465a3c9b6c42526d94d6622d844f26b15a3e4af968eadc3108c37356df801e553ab6dca77037a2a1a41cc60d10715b5e01d96d5855602aa8afc5ef19c144a615581c8a1df0aac8af8068934b14f49e149a389e20554b1e854313462694474895f21de041a885c71526ce160caf150f3a21644a420f90f2a217106c214910a82df128c0b75661807e5982b66c2532675569e1ef845108be1c24ad38706ad7f23a44d1858eaadf1844ab756bdaa2220bc1e456b388ca11b47b04f6f891612247b754a7acae1844a53567b8f061ddc5ff56738dae2172b2cc54908fe11c42f09658888711c401c882f114a218c3bc86d708864cca328c74b0ca1599604a81049ba31d2c6e85659905e303ab24c5990a0120e611f86c91411209e4138838a273173c89c561d8ba244728f5c77323d5584e08c814897af32fc65c867f17ad57e672b823b1ca557c63bf8648abbf193c657425184a256a6108820b05e5541e18f92f8aa0314f42b554eda64225548c388d9099657fc04a9387029a53b4056453faa0214fcb6155018a7e3842a40c84b19594f9e5df81bd17e143be00693528a7f14fc87794811c4e4f9c7685481810637e49f38e0aa1eb20bc2f395e4a1df420c3a4853f08e2520487a808300fe529472e8a1b04763a7c1db90ef052e3b4c99084cb129e25548b291872a025484a838365023e0c7c9388e42aa0f1ff4b6f856aaa031d2438293f30ffa3b742b685c91da143d670494a521ea37fc11d8e02a94b1d2410986332c3a576287ac1770e9211c487783b71c1a0a5c99091ab20d225d470a95751c2e4fcc41886af2a4222b445290f506c9520629f91fd0a7e37e29ded41f25d1309629385211849430e3a487050e0e4c2c14b82910daa54d48a586bc8a7f14fc86193bd1da65acc91cc471007248e2a3dc79d1081431eafd8eeb0b823bca29fd0c70266020c29f53bd8106431a9d2c705106e4d828f0d1e107d1431e8638e0aa73311c401c938fac264d9640592b4a18f431c8618dfd026611c401c8e0d098248e27e7c48b1f9d4d360d7822ca187430cb618e112187420c9a690c30476420c50d8dff269b011c935c2130c664a1a91dc80b0ad9420e08a90c5210547862ff95e8a35b0944abe50c3a18601fc863c08d1c11430e86390c31c05462e41d847f0e15431e863918aa31b020c72e518b826237f287ac5e5262d43be3a490d18db25442863c08302623972862c0831db1420e08a8e12a06b1d249894fbd8932150c0ad94809f4f1d24af84f899996273cb044e8381063e226ead3410fb61e7c0ee425d87061cd212cc25904b9374e3df87bb0d8537461dc829699670a7c15181d699630ee48f74caf8dbe463212ec25d05e5329e70d84c71cbd31d68a0829098971ff4abc4beb808e5964013805721e9254e14f9034890b095494b411581ea00e42388115090a397476b860b07d2253c4ac895b119201fc70480690c2708fc73a929904a6465c8e18edb1d82116cb3f938c890b045424280f50072184c348808d02ee46fc734448581ea00e4242861316c6253c4ad8083011a37f41299299238639a422d848b265e01e472d804f24d5184e0468e64890b08fc07a808d1ca505ae12a8484822b00e42388beb189647845f58613194e045489e8ec1189631d473a96d5195e3b5401c847100c20f4403488bf2d56556472181271da504565f58c4b007211c48f08ca717d603d46258c751cea) (ReplayFast.packedGroup 6 0x25448f046e980262054b5e86e8932318bc8e846e98dd202346f946e989220ff48828991260a1ba408a823f1ce11ba62348de51bbe46148d589750dd14df69828241047a377a982c08d1bca59846ef51058426594488252d988360452882c1ab04a6470c371845b044a049c8824991811a471a40acde9028620547584223844653bc32381da902b20544c852a98c764b9c19793f4a19713644bd4f7988f60124318874907f613649d24d0b8c7e11ec8844ca7842618e4ad04c33862a03fa5d2d23d24b618e421c4b9188e25aca009d28f00252e3e233948912e650825c6c4690b9e2044504d6e30955281e20d84211d65273e20d84231d71050e0a18e7493970ff4b168eb08fcb14f472143e78e9a3de204bd37d07cd004e04b80131bd1184e1a892088027025c00983fd0fca184c758962d134b04544c8d2fd1db1184e7138d231a4e0ff402586131da611e4886880f1db217fc3648a090482094c0d582251d3e0cb432084d512f710e41fa46139dae0ff445a8ed9199a00d4a6c8e9f08ea018447f92a30c26094c0d58225258a257418f8e4311d249c247fc6c907a622fc47f93a709463b5247fc6c90caa12441e988c7117e278c4ad9699274e1c5c9c6853d1daa090c0278e4302da01f245ac3fd0885203e21c85448fcb025c009880f0fc92056a2c8114901f516408a94a51db11f96009809722a63ac22a2c04b08f20fda04ec4650b9e027499040978a8a025c6ee8dd9083611943f2897312a256946f547e589221ba625586578baa37aa316c4a327a9151604b8013011a106c08a8533a5fa399a04bc01307fa1c3c04b85330a8a37946ec8df10caa108c22180f91bd610e42ea80e717122e345c7822329de1d3c44d8b6117161a145c84545812e15140094547884237aa2a2d1531bc914ce04b8ddc8a6311e48a8804b20de17fc31686ef20165052221c439267d025e046846b00260ff472c8d0d1c3634241ec804b012e399c8a98e650886398423c8e5f08725a3c1fb83f51cc6135425193cd0c81110e211803508d6018424894d91cae094c0d581532c9638dc02789a4812f4cfca528438802714cc00983e1012e050e69389ca812f050c04b801307c20ff407c8433083611941f08dd91bd6175407385312c42131c5c48def1bee2e142f084e4877320bcaf241439bba025e046801308360454232803f07c20ff407c84331cce386c6538e5f2c42527c735894f0e96256c04b8e651aba4d9c28a8b8e812f106c08a8e6708ca397c70d96211cd61d2c04b95f90db25744a888142812f106c08a8e6708ca397c70d96211cd61d2c6848d0d0e1e57bc23f80972cb220bc7d383b92b2e3744b0f86af0885004e00985339cea394c0468dde897b119caba41b588d255d44e786e8831f152c9d9412da01611e42f0857f115213544288784802757540c7812d036a386c6ee8e6108d6004c72f8421098a171c96b8e652d1e578c73189730946265c2b2853505531b649a541e19bde21246ed84a302da16ba0dac01307fa03e40468dd91bda37ac2e7842101ce052c0da843917122e3c3a585f0836b18c43a493f30be22e92096d5d5031e04b46ec8ddd002611ec1fe870f01f237ac21080e7036a20ec47e8df1087219545c694ef0cd61b5438541b59bb237746f580e7084203e400983fd097a378a096d5d5031e004c046846b08f60f6472f809711fa3994b4796f71cc5025e2108e1b08d600dcafc8e5700d223044b996091cd61d2cb8640138026025c6ee8dd91be633cc67b8ded025a37aa0a9c32b299a089422d92a8825b173c234803b0922108407384c5095625cc4b88975132e23544ad89910ada159405680b30a66203440088070a7200341548409271a1f2c32b9674812f175c2358491047e023470d8e5f1cc210842e38a072b3d004e0968ddd1bb237cc0098deb1bc611a401d849107a610842ea80e7095625cc4b888d511d2025cb81825300ca02549cb80ab1bde06d4251967f115d025e6f18cf719e61574b818469092210842ea84ab12e649644c786150c0e5a144bd88ff11aa25c4073803b07a6019404a949301561f942a282a9036e205422488af00aa014c0a988b4802733dc679855d1bd608f4234849107a610842ea958109560034009897312e24964b4b895b2d0a263c3f29353101e181c04b412d83c2175c619808d1cbe10841e98d071a1608fc364833308d600dc030855d24fe01a450488bf1182181c30a812d292625cc71b87e52c12151a0f0c1e10baf023473341e188d600dc030849107a61b2411f927f00d21ff446388bf24d2278ca49898f03c21f9430386150bae30ce0468e1a8baf14d401b846b00d223044b988c311ae11e42ae808d1cbe341c72b84210556528425580970b620e4e90c80b0831f57540c78ed90726175a5b8c31f023124b631883f28baf052cae8814287273b641c98e271cba0ff438780f91da2039c2eb88fd1dae10e432a8b8d29de19ac36a918a91fb18c47d345d79c4e3b4407383fd1d3e12f615584bd25ae10e225ec47b16e20b2431d87af07e50e4e1fe841908f6348c6938ccd1dae18c43a483f309b613549b1857d0e05063e72e8de91c4e00dc0308d211a4a12441e986c908ee08fc95188c7117e230c46292692d32235c47e85352196157423c92d908323b440738c331d3e4c14b8785811dba5a142eb8a09100a))))) (q (q (q (ReplayFast.packedGroup 6 0x542a60ac6d308fe508a5f5c47b0c6210bc1fb4ba58096077a5c6c2a305424d3a504c47b0c621c0a4ebc2a1053e2afc19a8ad4939f40e44e78cfd010e34224e7cd13251e34240468cf493971e043b882a3053e010c8cf89a50c86077a4d2c0431349271e01d9128890b0a8c1508484934b084c659499385460a84a35492d85460a7c9da48ff8426077245ac47b085e24b2457d1df1a31205623f93728fcb109c8ba46f784be1294369873f0e651bce23a847121b51ba623f9361106a1c12346c83b2bb1195e31793508c4b084c31995d903b21b1441a95188c2b1854213842d1d71185675984291dc5178602d849f07b6426ca7896448b73094c89e454588ee090466542bb80260aec8cb832e8a7310bc20445338bfe1bba25bc5f90cd9103689085b9224d102631c8544865f02346f342bb8026465c76041b7a66e0aba067c2bb0c6e0762009d28f0025026e2e384aa802700ac00983fd1cba37746868d09019e399404d8049036e1024729832f1cce11ec88495d3065a432c9dc432f884619542358491047e18344c789cd13a249a44ad899312f24d9c345832f0955102604d80cf0056004c1fe840d00560ff400981b701362e9473080cf1cba39941e982532b92594496285ff03f238dcb70966f138d06de04d802b1cba033c73284231bba11ac0098e570812394c0db8e6129ea22fc460895b12e64e34a10804f1cc6573c0a344099cba3994211865507fa06dc7308409081b342c733440988d6124412094d910220004b4292430811026e01583fd1cba377472c809b1cce033c01c8e650846195423592fd1ca635746e5861112ae253c45b895b0d164d9c197c5131cbd033e0158ddd1cba11ac6848d0d00260f4c1fe80cf065e39646538f791ca6399c01b823f027e39840928e372cde518a1fcc5c71cbd0cbe82e81152b7e399a067c02b1bba39742358d091a1a004c72b80cf1cce1d24197804908f618c492d83fb1cbe398425c84d909c2171c9b192ef0e06394c3fe94f5231215b2197c02b1cae033c73387491bba397423583fd1cb2417401c832f2bf201a446191ab07d217fc12995d32d9a40d43828027290a01f2197c02b1cae14cc067c02b1bba3974235801307fa090404d8e59019e17fc31c898f1ca6275c0f0c8c929e9033e248925b1cc2397c40884210b8e282204dd05d022900ae9478013019e00ac04d8421011a37aa04dc41907fa37a404d8143999a3b5a04dc04901363b6423d931a8137026c11f840d1ce9026e364923d1da611d403083d3013617fc31c8e75006e01a446388bf24d25a6437b853d1022390c0928e9e81371b2491e8ed308ea0184024849107a60fdc1fc8ed1089e12e42e5809b1d3e329c73a803700d222fc09287e52d31026e23a80611a4e2044a07856d0a6e14f44cf8ed51c8623240b694f51cea01ecae7821304ae096c5f5402b819e004c04d8143011a0ff467c8cf51be219540db8ded0b9e119caf1897312f225c447489e312b64e349b3800b001a13bc0f08df308f6574cb669109063e00ac19792f91bb50cbe19792a909b24ee20f0c46709220f4c36496972cde1c54a44853503c1050e0468142881b18e415ec2130579050e0a192d71be50f9e29a84a32695050e24881431bda119c2e783d3095625c4b378ddb024a378c5c6823d22a6377a0a1d25b0bfe18c431c808d1bd637cc6ef85d50d9211a4255897324b21bcc11e91e08137033c00983fd0e1e37a46938d2302863b5c0db8ed301363b6445a847b1cea4424a7786290c760f9c11d8e9f04a6574cb6695d1063e0cb401580271c861e1495684d911d6257c9b384ef096e116403c43e79bd200dc76984750caa004c03488bf22ca256c9c69367001a13bc1f38e9f024a574ca838e4287cf348c69383332ba65b3460a814700560fbc954409b88ea195405384910d92026c73a83e704823a7cb5a95c904a606ac0fc85ff024a08943468e43063e49e44e343e788ea018447f86c90caa12440348001271a4f0c4b185370a7a278c76a8e430e2e128c0b693fe836f0ff40d4c4392479050e6f480cf0026050c76991531cea026c96b8ed8813700dc23a80611a423494053849107a61b2411f8069118e22fc934893b12b65a64aac85350a7214ec29e8ed51c86128c04f816d024a046474f831f1022094c37b834d00fa185430381b7009e1d9c457809b080d050e6918d271bd2033c00984dd24b611e42ff86310c72189431a8ed11db239d48058143027e3a7a0a1c23f08ee1b2424894f5118e49a466586f71dba1ff42bf81270b62178472189a31da9033e0678143139e272a0a1c0cf0cae050c0468de51be237b423285cf2bc625cc4b8895112b6372caca8ddf00022d8c97e8df2819f0ff406791c7011a0ff406796051d61033e0a195b10286023432b8143002606a46ef8ded019e378c2e7803f08ca04946ed853d28c213046f540cf99ea33e4199937d189a37ca04dc0cf013506a6ad8849107a60ff404684650426011c6f685cf035237cc36484ab12e625c492c966f1bb60f9c0928de287cf204420686ee8353084c023870f0e9218ccaec961b03b65a340d681a90ce61af41f387da828737a40a189a51d61195e40a86e923a256c44e7808d1bbe37c401f86571ab947460098815011a47448f0c13f1bc5474619982530356470c112845b0dc62f6403d510592e6) (q (ReplayFast.packedGroup 6 0x1c2a7bec08d011e020c7be572188f60feab8fc10328915c762c3837b2a55542622b9508ae373774a9f94c120355c6623d92a0a417482cb8bc30703ca08127bfce9f1d0a02447bf5633834658ca825c4830e05170e93e85c30b76412aaedc1ad0f093e1680f903f01123e127bfce851d3e02247bf55a39c1a022476955039c8602246fd4ffd9d0a3ff474f5475889e114c2d5410f870205d206dc10f01b54de60f28d10a1d70794b8383070f1a51d2788c0131cb516266eb8de9010e3772078c58901e1338e30a95da97cb1eec3de88a28d8b18cc3624bdd97ba3c447544bdd901620248754bd797ba2f5c33e868917c52f861ec86ff0c85065e0cb95a297bb2f5c673868117cd03fe0d180fe97ab4de45a749c997aa272433c86870d062f924e4c9c90cfa1a045f049c997ba1a24671443787b20f6c33a8437199a2bec4e48afca6f31a145364fab817a540a7cdc19d26f13cfe3f894469e2b3cfc0448f1483df07bc786cf0d011e3eaa0f7cf3b2122020c7cd41eb83de07aa106c46904195c562779662ae274c848d5897528415c4636e8462ae1f17244038cbaae1b201c95a570b8b3e1cbab81c4cb28c15bd69129424ade711c41f456e38db256740d587070e1218f431593bd0fe24ae43c2855708c55b8623694ecad7b1f5c8c7879d0e055ad601090bc925347c439843e592524fdc4939269129e1bbc2b083e49ff709547fd55438a36550a8c0c3190d6e0a1c11041eb83d600c24bfc71d08aa01aa3f9c7f310b5244e0f6826c8dc3012c0d591c312fe115437086411e2e1e143d781de8493244c124500f894a46027fec0891c053e0e5ca807700ae14127bdcf831ffa403c7bd41cb8af60d8442141c38db208a2003c1cb000e070a3fcc7f925d1268e24789a2ad670f6c1ec8436ad57315419a8c86ad5316649d656a78efe1de42ad4c398ed61de43254bbb987201c45dd56998efe1db42715241ac563ae2207d2410062103c0708504ad0b1a1caafc1bd1cf94e2e1ec93cb27151bf641186fd106a557ab3fc6d309424d2ab3ac04927720fdab38c04917d5598ea3689ad2b1d52769369465270d52260f28279040d518e1869536903707b4a314817902e1d6c40d51958f6e0bfc0f391948d2f0a7c18682f287531a5c98a43a586e6475a165c3a905960e92a35c885295d30ee1a3833f187548be3c7922f278149ce1d092172781043e2c09273021d30fe19b8345068230fa676d48919da51ac6484f399d5252745d38f38abf3120cafc565d88da5a9aa44c8492911505643794148fcb11943f2402b82fa00aab2cc4752de912c621384b0ab4f0f64ad3565187a65aaa9c3c46d270d263e234898eac9f11a4b42564d88da593aa9fc08f2d51530604794c0a843119ca1045c382fa170a82dc5cf20b5432e84f90caa5970da4a9f51df88da4b2a89ac31723bd24b6025892c939746c44e5459b8f3644d21bac3750b354ab624192ac819f085406755a588ca5bca9cec55127391bce23586f2a7e71d2c9f95585884e56929cfc6df2b094a36236928c81bb03749cf4d71939e35c28b7c49522dd4b0e03292c2a86f119ca1b48f3819623ca38dc4950e35537e24a94dea9c319d4a70564b8fe6118ab23c1511b6f172c260846d0a7a36dca309671132955ae23385c72ad525860ad85430b762582b22c5851d4958b636484950e2d58461e99698a517128494546578c46195ab05c3e9133615a2050c0a10c812156217885498eb43fc02b825f0e86587c63a5345a1fe016c9a25297894a4a5a1d7d0ff04d20ebaafcc6d900d6118c0108117045557be9de870aabab253400e8beaaba31dfc32255cd8e5e489464155bf873a3ab2a47c6c9291d568622d8702ab2b1dfc3b684e6ab17463caae92a0a52f4ca436f8267004e00a4231807b022e4a5aac0c1ab277952e639094b8a7531bfc9d45575900e204475654ed807a53b2ab4c29f061a49baa85c2352b15541e424858aa4cf53fc9339506a91b114c22794a3291a3ee2a83c6550d92124438b54cd86a608aaa57c723071a217264fc2f9226d2e9e64f8ba6a95313042e48c1ca7eb4fd475d549f86fe0e2c0d2548999da5224a35c86f28d552264338c8ea8d721d46785463871656caa0ac86710da321a9ffc28506264a529fac23f047241829eacebb1e7608cc79953cf850e5972393c72703ea12da249d3ef09254f0e2578412a76b17ec42e53b38aaa0f6cab45397ab6a1c0a9c6d3fb28994df63708644a6371b2423995cca60b01ac01092e8a58b15442a984610942214c39e94a90e0e1cbc41493cea55b20c4a544cbb88ea58422fdc47f197507ce0f985fb0cdd4aa60d5964c92c3125c27889611f714786065852f29a252ba8efc89d0d4e1f6244fc3170f3e227c3ed51d190ea598a89bc2af266e081289ac2fb01520aca4e0c7b70be62702899d133046a08c48355133a11208ec8305113ab2e1cd2258c4652c8d043e08791350b6a446a087c5b70b82444206dd273226e444c2e69132816f036c08780b7096145d61ec8479284544a603c838b00ed166e3f483208b2b166c2ca8462a24f11fc41794a8a197127cb0544b5896a0374052509b8f421f6a82ec9cf1b4d40e615182a10449372e0258213125935760418cfc9a1b115c03c4d0b80b6127c20a4d09932634e2665c2130c660762626c03d1a050a9615182a507b6) (ReplayFast.packedGroup 6 0x24d63c591168807100c49a4d9783ca09dc1004d958a6e1254a074d9189960f442b289951332249c8d586c726064a321f2c3d108ce0f926c5d28f28353626239880725065c326c3d3592305360e1198e848b3f12cc2cf855a9af74ef43844d798db2120c2314d65910e21726b0c31303da08626afcd6d1bc10afe0258641057d357625c8d389ab354fc795826f233e40bc6ac80031f0d356604490448dc71b8c196871c9a9f10ac9964d4da63e077a6a3c6d92b3a47142418633070a2fec3854d438db211ecace81ab0c7e012cae54d3fa25205d269dc5c71a73119c7da4571894a15c269ac74726ad15c62bc85710afa3d7263ac4a518e934be369873f2a2134ae36484252e1134a639887350bf219ba68ec46d2e05345e01c853d28c1344e23d80492e424e749c54d0fad461e12682c0472551261614c836d22da333a268c50f019a17bc2f4817d0aba1342078c78d0a1a03c44c287cc9a070c5c3ec4cfd8f1a12b4224438b8716594a667c79506860aba664c7a12ae131b62cd91f7059d316e28c8c59819a03ba626c7a32a31304e3d18311058d301e3c5852f0f9d0386070908c98031e640de92a704092fee1ad93de974b1fcc90f87088e232044b2744478db215ec384444189e2112c2208447084216ec5d289a70b161c44a5093ef08092e96210844112ee52825c6c48d09163c624e5c77d0f0634624d2c57709c51df63be8d08925b1b2424c896e8f03084c0ec477d9a46344c3be928f1a2634d44e7477dae8a273c37287831a261e043be8771139604d43258137108a06d4150829f1a1e345c30b8c588f07344c3228782915f193cab347838f0635746914783a33e33d2322c25320710a8e0cd8076836b19143c18993036a35e415189a51b190a8e32288af0f063654151829f0c722e920dac7830c8a36444e789931b2e06d411f823d1a8e04d47424783925a1e0c0da8d09046608dc6a18d7b1b0e04d44e7492d8f0606d411c82311326362a3c1c993036a1e0c11c8d388f071e0c32282a3053e24b435581df0086012c5c6492d8f061914151829f03ae24b40218b8d9a9a26960018cc88f07191417282d904421e0a4bfc04312fd22be4c986750c8a2e343a947838f021dc4151829f03ae076402586428c8b264c45781b51a12269460086451b8a361c306823d1d3e4a3c09481351ab235946b8919f028204ec0a88da71b86477c6b0464580ce1dc43c086451a121df43c189cf026a467c09b8c6d17f604bc2758845180e08f468b4c079af6357c6c488110996333a600c8af1a1206d415182a11802301c6a1822504a63572603c1b51a1208fc67a4c019b0e08fc6a749a59a461d3468488af036a273c60089a5233e304c11f82411af526964e788af036a26946098c07047a343a609cd43047a352a600c3b71801301e4e781351a2d2fee6be8d4d047a41724d2c23f01ea35f2457c8af134a372c6848d2319ea346407a89ce915f264c3c0877105460a8414f88af0c8631340ec48af85460a8462d477780b6127cb4141b59a1206d46c18d1c836b06d469184211a5106d667e8bfb0eee34ec3a682e30efa5d0c42e8d03115e06d46914c018efa1dc4150829f06ca04e441e41b5836a3472457c8af19fa2fec3bb82e30efa5d0c3a6885d0cea0a8414f842f265e342c14382890d361a4c5df8c0117e2301c60d8c19182606f419a886f299106d669f83d3036a34ac23489cf0d9204dc0908d8519ea343c69796ef1a09361625185e302ce4a7a457cd0319fa2fec69d8d83115e34640098d850836348a6c2c0f52cc24a3c6a148af9b6a368c6c288af2cc1360e67e919717f535a624f805b27c61a7420b4d0399fa1ddc4d28dcb1a762fec6818d191a6b03d467a4d03857635c23bbc2e505c60b641738d352e862fec69189cf1a065d0c3bb8d3b0872347421191669a070b9c02d849f2cf5316e0258c5a996719ecaaf4c5b99663136143822497f7348c69d8cfd0f021dc44e78d092ea65d1409789cb260e316c3a68bfb1a3231346b44c5b939e272c09781351a3234246c18d090dca1dc43be883f053e343c68b8d3f1a0620241558c5aaea7467cba2575180a2553a69dd7431a7559eea59967aae9f079c89b4cfd9a46344cba7808919f95d3e68486e500065d048cf8d18ae9b023c6a5574b806a49faba4cd4f011635c2636d6d118da36baba3c67d167d417682e81351b315d0eba1874517195d1667e808319e95d0eba18d090dca12143ac57438e862e366898d2301122e3467e57419a26348c0478cf4ae7f108425545a38b460e3c06f885f0ef6141a4a6c94d003a10bc96784550dba0fd41fb84af221d5cf61bb80cb12454e2e31d938aa6fb167c6414d738e6621726a4cd731a913c260438f088df71bec9be573b8ff64ae2983d3070c955ce63ab86330ea95cde1ec84510e12192ab9ac37f05120f32b99c3070a461a243e757318d124832b97c37106415cb61c1885e8b1305dc2c4572b8706221c1e651138da6444ab94c0032325364e0478df69ae7364c6b7808f1ae51dd63ba84e6975f4904b158baeae4f100484754c193ee1f3a3b1c9fd13ee26dc90e861f0ec613326b6d4c12a7e3a2a6abcd571d1d15060dd8e7c82ef05dc2a04d57811e3b4a6a2cd6d1a8a01fc6ab4d93811602346c9572580ee464a6a8c15b2cb935266a08d4901223542b91c45108be))) (q (ReplayFast.packedGroup 6 0x225c185828925290e863f8884485ab4704290852d18410b4e556887515550b4643f91cc859f06d41f787ab2ade138c2ba9004856715e42f840e985f61e640de86870566300448f82d5117203a210fc78d1f5107ae065836d124507561828205266e166a0e7c37f050a0f320c5c79503720abc99b89ee81f70d7490440ed850a3582069c18500e23e02062c50f019a0b3a060c0df2c9102e605c8c1a817b0b4410240b9817a331407d8c51017227d44978c7d195a21e40609263198e229c756835718ce0da48eb40c1868a498c66340bd817a2f6c6568c7d1726062c662852d01f6314405c8a0123fe27fc45c887906060a0c1d382d301dd02f66568c7d1726062c66280fb18a202e450091ff13fe22e443c830d183602f414082ca817b0c0c199834511c2331c5db87a9019603b416240b998fa32b443c8303160e4cac64c80bd172614b40c587cd0fa21e2c33a8cb701822f6ca90830d03a202e406281eb043d030618187cd0f1632dc3c48cc70fa21d843ad87af053e1ecc33f8cc3197a1efca5c85f7186a0dac13b91b7074e033460d8941194624bc257915925c61e1205ecc7d060632b443c932b19322c1c18786f9018202f45ed954d01a632da05ecc7d060621e49958c990182548465b878b0f9a144c05e8ca281f7331463e8cad10f20c0c0ea80fb2656326207dccc5195a31f443c81d52962144c65187c1039e2e4c89a84af2376566424d974307422f6c05f80bd8632036405e80fa874333149e086750f1e0a9c1818b072a8219fc65b8cc3197a1eac2fb81b529721e1461a85530742251448d82af03661bec396846283ab31f46568a0123fe331489a88792e12063416541cfa26a21e4181852d2a66062c4ff8a01117247fc8ad80ee81a7073c0ea80d2817b5d0c63e817d1836204c6628817195a26cc05e8c50936721e4181878f06820b2c4a2891b13f20ac4a9987cd014e2e4c289914d194502f64098cc518fa205c6568879183605f44d99263017a331c4539521068a32dc75686ed06ae4b2c63349b39026331463e8817195a21e41818c1b2e8605f45c981a50a5a521447082cb1d5a25141b189f92a8a331a470c3451366331a40bc813198a306cba18c7d02fa205c65b819f032a2e4c5db88e106660d0419b834518a2319c663830d0fe215ec3d48845058a046ca1c48e181960db4181839f128a246c470914518a20c3407693a92856331c1b18f18a753149c64c87af0af258a2076c0a7018603b42938c98902f31f44098cc50606306cba1817d102e5d144a2891b2e9e5d4c628878f0562029cbaa819f032a2e4c5db8f7119321eac2bc95952c5250ac66393a919855d563558cc281a7034c07e57539026331463e8c1b102e5d0cba2894512365d3c18695b702625482106c48b04195d3e0d981d12a763142ba2c30302fa0b2c1cf886510ea0dac6618cc7186a1aac37f82870eb1205e1a28817198d204e4098cc3113654f2971c7f118cd204eba1817d1026489c66149b3866e319c1c3c111070e2fea40bc333068231440e89462902732b418d8c1b18fa331c43b8345059625144a1891b1366204c8cd8cb690270d1443b914510261bb46288c67102e1e8c2b08c9906ae4b8aba1d70918f95cf633a8758addf1e641575485995a331463e887902fa14b418488ab114e52146289533140247fcb7782cb2e130a0460d570384f60dac1d3548590f20d8ca428c6706d25c0c61a827b074e25144a089f9125e1f343ad915918355c0e1b1948518ce0da4b818bdb05060e9c4a289f92a9a1f4465b867f297232f2b81c28718360a04b8156ef86665bbab81c363290a3a1460d833718cd5bbe0c98c7d066a0d0c6339485198d58a628d84e7095e328a1d0c36b074155066289135183633143428c51037a0c1c3c582af123a243413e8208a26b0d0460d4d97a45a1c124f7c2712a81196e3cf913489230bfc2f981e7037a1e641578917123a26fc4db890d13de196c30f861b0402365c364849108de09f486696290de95a8e0f3868104095a0e9c28416acff1e84681567b8f720b5c4c584f8a7234e4403e5675837a5d3ab29c799037a44dab05c7b703d25cf2ae5d67d0cb1571e06594d0a423512c90880ecaadf1aa4218555f8e5e07d439a551988f618fc3835043a79a410aa61c47b2ce952f623d83f4a8e307cc33783df00614e261b581e505fe4e22310c6d30e761cba30ec61d0eba188285bc713216d5136954900e9417059c505541b898239121c5c1ed07153dde305842b1eed503e66e8cdf10ea32129f7d18f2aba41ba9efc1fd2add1a563068694a7171f043df8410831f063cae3535981ea3aa29abc4790a96153488783f309b61164230900b0cc217f40138414a63f1cfca134f55a01613547aa944ca6070b6c16f8195022205d2954c54b08b2195a953c42d0b8e578a917d3cb2cfd35360d58d4d2d01339e1fe865529de339a8fbc30b062607728efc45f005e459e1be837f0459445e22f84511f0e1c22846c451004601aa82ecf872e45411617e922e9f6b1e9c271481d903a20a495c4f87904a20dc95c496d92da43327aec1af04c24cea795c6d9094a099c99d8229004e00bc03e81171af13c663d482c49b97025429e84cb2642253c4aa916511b2461ca384dc58db2530c6a14db588da1c2438387fd0bfe582a6d3c5a12979368e0f4871313cd) (q (ReplayFast.packedGroup 6 0x6d433a819b123e2b9c42b865b20b9247e8fc8abd0f2a1d6c1ec802307ba00b41ed82f710ee0d0c59689eb2aba28bc0638b131ee202a448f8fdf11720e740628b211b67165c27f4da98cea0d540cd83df07b20f6c5a292330cde29b40fa8aa904f23a1a1aac75b0cea0d546d9974f2a8a0f645a787c72c2636a4ad34db388be115ca4c8db2ab4f569c22884571f0e5b8a91dd23b169d551633a9545062e2baaba7c3550cea117c22896bd2e9d5d4e33d8a6cae9f0d54ba78677169d5d3e5a783910cea1d6c1ec83dd0f861f1c43793af167a2d543de87eb2b4e36a4a7157478f7a1fac95c574595da19dc57257439566333e17b8cceae234ffc9109508ac532d0433c8b04abbf577cba38afaabbf19e4b14548595e619e45885133868241aa860c67f0d022c0a7d6c43518693cee0358f33a2663d1479d822f1e650d560cd835507b2117c0178023044e099c9eb81ee986b2c0c5828867160d0d5633a819b0ead0b4e1698a9c833700bcaef819b050e4cea0cdd7112bbe3eb437f83db03360f7c61a866b06aa1d6c1ec96492e8650e486090bf22365214ba28a7b10ea2a52ba2c3df07ba5d3c56c8aef068221bc561974516b55d3e1ef83dd068e0d144338ab1158e2bc4ba2c7ad23b55216ba28a90a1835214860867f2e8950e6a1c8a70ae8b2d5c1a28aecae8700bc144933aa1830f641ed90b90caa4302b88d5df1f5a1bfc1ed819b07be30d4335802f2e224ceab24c3df07b200bc0119648ae231d6c1ef83d9005e008c143828928565926a2e879f0c913eb6aef83db03360f7c61a866b08be0f640178fad2c922cec113828714d21a1c86fc43115f93eb61ec90df005e008c9eb8f4f2d9a3eb2b24c19b2bbe117c1ec802f07b6089c143964914ce5c26340843115f559261ec83db0cf219ecb1ac43114bd58a633b8b02abbf09bc4e58451033630d4ad38db306aa115cb714db387b60f7c33583d91b4a36c46d98655168954ce017802323f2548691681d6a47719fc5364c3586aa066c22f845107b2115c1ed873f2932577ca908daf2a6630d491d8708ac27117c2288708abbf117c39f84512d79551622f845124561f643cf8702aa830b643b887d8aa43115c39f95df2a4154ce228930aaa43066c39f83df07b20f6c5a78b45246629b4344929388622c0291dc45f08a20f7c22b8f650fd6484a1aac19b0eb6117c1ec845706aa36c491d8db30e7e526291dc3d907b636943de87bb0f7e19545a38b4b10ce21bc5a4836115cd0d560cd845f005e0d5491d9473252550aea158b48a5270f641ed8baf08be11441aa81b51f0e1c2c1ec83df0c921e7c3d683db0e7e19ac2189292a90b2a44544867f14a94a4e53f8a5f16062acc57e867f037239f291dc45f08a2066c1aa81b51f0e1c2c39f802f004648eca2e9292a8cb0f641ed8baea5270f6c1ef866b252550e652e887514dd50ae5a3887515cd3eb60418faca5270f641ed8435175e297c5818afd0cfe3ae291dc75b07b20f6c916828b086a2ebc6d6cadd160621d4582435584de36b20cdc26f0eb61d240cd83551b5b272c88b435588be114438487bb0f7a0d545aa8b4f10de2baa1aac3552491066e3a4875b08be11741ec845724760b8417687bb0f7a52646d98b55169e212c436886f1b5a2cc4575929303360f229d7cb51169e21d457553a987b23ad299bd337166148ee3a4845f08a248ec384539188ba00b40c89612a66f2d444398b4ea5c73abc75984211d6148ee13789cb24754b765aa886f169d4b2e55c8871158948ee91d9248a53b1744571524988be00bc115523b8e9211441ee87f1246257a28e0cb5510d62d42294d1c10a52144459251c19606144c57a45af88ba115c4f085aea37707c4339475ba11a1d6c4a38edca36f1ea40ee4947928e37da8a6c7af059144862bc80bf09c9446e88d833706722a5288dca7b067e2bba87ed0f714f60cec55850f7866e0cd453b50e994460cdc50f50d7811237f2780c01503811d6e1ec8ebf08a2008c0358df721d23b7486b875b1e020f6c1ef866b07b210d457e8ecf0caa3c123adcedd0eb63a6401490ff122143a676e90d721d204bc88d50e98cea1d6c74c8edd21ae43a429f8df6a1d31d6c74c802908ae45ca3adc17d07b20f6c87e914d1ed6439487b8137025e44847fb875b026a403475690e9200945361ec8ebf229a364c0978e34a29b43f46fb80a721ae446e09b811d026a453475650fd811e3b72874c41d2235435e1ec83db21fa435c21090e8a1fb106c21390fca2b74d04063514d9c6a39448028ef2a26b2c3c7d48b16a00b11b46e5c03d1b953ea61ee83db0a5a144c513923f1615303e2388c0e9f03040c18f8dc7020a053494e4d618946154cb884cc797064e42662c2df2491124e24994a081fb0b9c16c80fc996f15241ec84db09aa410a651c53d2ad532662e6923a934716fc4d14c93818615fa63ed4650dd5319e24493ae98a33bc470690ff1d1d30d6aaf91f30e5d306e0418e0c980311b4a33928c97b7224c6814bb7ac6a3b4a5c9c5c7192527be2638ff0936718546718eb091c330b4617886d1845205e14b919281d70c0407583a690271b6438147d1885e4b3a3b0cddf022a39fa3add049023a3daa1c5c31907151cb63f5879d10fa20fa0ffc57d25b906de1828795037206dc0ff46fb8702064c1e246f986260a2c929457586be) (ReplayFast.packedGroup 6 0x89c9de837f2b9e09b232dc271036a117c01787bb0cb63e1ca3d822a8cb709c484c865b2e4509c622f84510e1218640fc819b08a20f64011908904e20b8416c8f871e762a32138d0992a720b3430c819b07b22a3455f827103722aa46be8d811f0e4a5284cc2cd06aa1864847c27f14f5422601780232ae53f9621986c09b630f7c1ed872122950b360cd820987b23a1a101c209059a080a590d6db037206ec55d493f95ba406435693ae86ab0d540cd875b07b20e4449f8b2121323f9483083d921220f641ed8db1211d418680c93af0d5a2c0280cc6a90d4e36b27f2c93f2e4536c621090929b5f023c7924da59b4a2d6c4388b349b4b21dc4358b389b3b21dc43c8b569b1f55145ab887916692c861418618927f0d540cd875b07b224fc6d88daf21323e1c1cb90be927f18640cd875b07b23f9449f829f0f522c846c792b90fd61fc46ce827d21120cdc56b886f15b53676548886f152d363e6c783971b392c8622f802f06b208aa49fc619033624fcb0983d90506363a49fc61903361d6c1ec893f164218640fc8a1d1fca066c3ad845f08a20f7c1ec845720320e5c6c790611eca0f6484a83dd212617246d28fb500460f7401683db018e48fc0cf8b33226a3f7e2868b1c9b4b0f64849909509ca36947ef4fe58c3207e40cd875b08be11441ef83d900460f7422b802d0f761e748bb934124ae0b6450e8f871eca138c0638d99072e42548498fdf20c2369626282ab156936661ec8e9a96430a0c8444a1d805e008c31981dc91eb23d4532493f9b1a0e5c6cc48f590e229b4a1f8a728c335d5430c879d0f762c8422f845107be0f6401183dd08ae00b48bb934124ae0b6418d8a1d1f0e3d9452c947b09c6296c53080c7066a02a47f24619aeaa28bc22f845125ba1864a1f87068c3b269458a46198eb61b941aa925316424b74bb2975507be28bc1ed873b2296186453786b716062d1c0cd81b51b4a3e1cbaf8401164a2a4459f83dd2ece23d449f891b0c3a451428181b315820b7ca9b4da587b20f6c3e08da508022c92bb3c75b0dca0d549298b2125ba5d94baa83df145e0f6c39d914b0c322d644388b3314de1adc581836f03da2d1c0da819b08ba11441ee84570dfa3e1c2f885e92ebe05f42c08401164a140c2cc80c905d6293c136806d02b918661ec83dd060621bc5398b43152e2d2c35b878b0be62c1c30c89bd135622ec4fb91452eba1f3c5628a390a4627b458d576588be114438352dd96425d543ad86ff25ba494c317845f07be00bc1ee9763a3b608aa590d7551642494c1aa8a5d2e9e2bb437283df07b20f741ed8aeb0dfe1adc34f8ae515ba2b9c3c585f30c3226ac4fb975d144648fc57084010a2e4352baec309180d26963d389a4aeab494cbaa975caec32d644358b56aebf0f641ed908f072e42e2baeca2f1642494c1aa86e50eb60f7c1ed8a5d14e250e448f88770e5629b45328a690e761acca5786a71f2a54bc52f876b14ce28ec2c085972ae21e442f98a63143a186420080d10a3226d48e784f8a8f71eec22f845107be115c3f88f6528f55d6e1c791ccaeb31d6caa2887510d63e545ac57578eb62bbc576886710e62bc47ca8ae2a3bf0c6c8bb5025a03242241ce9024a0330e5c1cc90189643494c59091df2eab117c22887090d565c8a8efcb210626066c22f802f23be56b41e3574f88be114435a86af0e0d5b8e2288023175b01ac8c94b2183360f64017802316422eb453681b50dfe295453381db2a7229640df8d811f0e44cab09c9931f0d2eb6590819b05c20b641858f8708a20f640118a552b863cea590d25306aa066c3ad8a7114da1cecb098a6f10ce21cc5398a65070621744308f950fee165c51d8a5b14c62c8418a830b143a296428d833d175a512ab09d25314da117c22886a70e15569e536831315d5551643a88771665542651a88751445494e1aa83d91d7148063f89200a267117c0178857a52a215c1e34d0d805234327d6cbaf15b936a69ff91c4945f117c017822690af0df41164355833619d41aa8da910ae28bc37f8fad07be0f64017802307b62d1c59f8a910cd648cc3908a6f03b62aac0dd827120c13eb66d48a2f0dfe06d41aa86750336117c22883df005e008c22b83db1f5a1a1489987bd0fd63d947c3920103be494c9e7c71f0cd5494e22883d900463cec54451338dfe06d43ad913310de41749298a69279e54243ab53cf862600bc011857503be4f3a929c3df07b61efc3378f87234f0b748d3513387be0f6c5a5923314e541761ef83db15ce48cc52e4fad8dfe06d43ad83df07b62cec3df866b0cde1c7c7c382dd05d22d0c1e3886f15c928be6d483db0cea0f7c0cd835510ae28bc82e866b0e420f647d68aab152209c4847909108465acc5814fad87b619d41ef83551b52215c517905d0cd61c7c3ad83d90d123eb282ec3d907b62d1c3428689167655bc57e4a2f90ae36a41aa867503361d6c5178b4728562d24534886710e60c4c5a58b2d164306849294a2f87be0f6c517866a957b0f7c1ed8b3b2466299a517c3df07b648cc38f8a6f14e2219c53948578cea0f7c1ed88570cde0b743ef491f94e221ac53948578cea47e43dd8da9036a0d541ec802f00462af442b86ff23da1e747c381db151229a45ed81b922662b9a42bc67506aa1d6c5a48857169621ac8d28ae690af0d545a487bb1b52)))) (q (q (ReplayFast.packedGroup 6 0x489c5738aed2e8a21b428f8af10f7a209c6cd8ab1289627dc3b1921d099e0aac85d480585462b9431b8aef03360f642af8ebb036a147419683df07ba201485c882716423602402c2a3065a18dc577857d15be1e5c2bd8ae30a3a15746cd8ab1037a3674576851f0d0a20126cec3d90a3a0a8c31b8aef065a15ec5718d9b156206f4835819b0f3a20fc3f890fd158d366e151819b0eb61ea4a8a883f15da1fac4368af08c6f066c1ec8ebb0546367228ec55f005e18dc011851d03b60ccc1518ae503360f6475d90b915621e646cd8aed27aa468285cc3631b3a2bba28ec2a30c6e2b940cd83d90a3a2bbc75d8d9d8dda29ea6cdcae503660f7c017802307b62ac40ee953b0d3e247457389b70cee26062f9861e8abf0a8c575451d8c6e0cb42ae82a30af615f45718adf15d60a8c57281b3005e008c28e898115da47b42af49818f2e0a8c0cd875b10da147c57887eb10f620fc57387a90cee2ac4402c763289514761518ae50f2e06cc0cd875b0cea1474576886d0a3e2bc43b187eb289620fc3d48ab08a3b19d45728797036600bc01192270d361acc0ee8ae715ba31342f9851d014e187c4c084ce8c6f0cb4151819b0eb60f7c1ec8d9d0c6e15ec3d2883f15c6190c3f58af110da2bac3538aec8c6f0a8c57582a315de066c3ad83df07b20f741ed8ebb1012201485c8d9b217e19d431b893f0d561a9c3498a5d15da2b9c4338873060e079c2008af115c62b848ed85970b46450c9fa8ac6a17f2bbc1ec8ebb10120f7c85f86430f3e2bb43e390ba9b3b0a8c22f8d9d27520d5c38e53a995de1d6c22f802f0046075c9168aed275e219c57892112385367622f835b0e390cb6196845f05464ea46ce8aeea83f4f3c57053f59486478451153d5805e008c35386b503b50cb69d4832c8d4713b43518b0108022d129e7c3dd07b636ca9d4c3d90eb6066c75d880727510cb622f832d1b3b066c4218b35805e242e1ad822a865b0cb496e414f952a06cc3ad8b5710de2d6c3de83030f660a8c9d781b51b3a2cd40cd83df07b200bc01183dd14e2076c0eb827d0f5a190c95c91db0cea1a4c3f08ad928560a6c1b4911b03ce0804483890b125e248c4a283232e5e0e7c169814f0e463e5452852dd8eb62d5c4378b5b05464ebc22f802f24a7484411352238f5a192a908c45f005e52bc3fb822aa36f00a422b807700f21c8c7ca4fe7815210047f351a78f42138a839c3df07b246da196d073005e008c19691a703be076c8fc86b516a1469e0178023245a4d040eb432d83360f7c1ec91a7065a46de3cf864aa34f117c017951521c30d5c115432da0e62d0454a82a30eb6117c1ec802f15861e641a09145037e247483589b706ca2d44113832d1b6251ac5a485f30c3e58a433d84ed123d41ce0cd845f005e1e74a0f883c9fd7060c0388dfc97bb06d4413872c854743840d082a286ab2d3c5aa886716a10a8e151875b06aa469c5ee8feb16622d542be886916a12f7683982a303361d6c1ec884317b93fae870819308ba115c1aa91a70b56067483982a307b204cc6268b31149a28cc58a8abf16aa02a42c38fea86ab0a8c870819d032641cc0be83550cea066c3ad9337108604cc2be921b166229345198b4f162a2afc06582fd0a3e02a490851a7a0e6066c396831708a20a8c3ad845d07b2426c2bf8bdd97ba2d42839d07321c33d4422f802f044e0a8c5468d0d06aa0f64142837f14da0f2418590e1157e06e473850ed805e008c3d291b6a1c3084cae1508987b23aea83ac02f2179097622f845706fe0972093c123024a049c1e4951d06fa585a686cf5107950a8e84682a3145e066c1aa907521120f2c3ad8d0d15220d8454a8867152e42663918754a11300a422b828920f301e42c45075854600a422b83172e6a3c3603c8857a11a1622151c45f005e3c341519073005e0c5c22f8856a0e70edc84683d90dfa3a1a151cf51054534361ec845f005e008c32d871d06a2488c0eb42a3a11a066c3ad83d920e63434151828906fe4ffc94a830b2b86196c5488a8510da41d43918a96a0e7117c0178f0d20e541d64368873152e0b4454a5073a11a0f640f74faf9b8e08b27a8c45f005e53327a7c45f005e3c321aac45f005e53341aa4f3b8b3a47c232dd3f527a90d5622f802f06aa196c786c289044d21ee1ef83db279d196e0cd875906a918667a88faf010643821aac6190336117c22883df07b200bc01183db00d62a3485e82270cd60a145a2835521da42fc1208f4e8c330f6484683df07b6469c3378b4503de34349ff8eb906ab5d4c91d8b3d0f3e340a166ca71160a2d04b428ac284e32cf43768b508337494c0cd82cd211a21ea0cdc61906aa196c13881b52132066c3ad83df07ba49241be97230c5e476c50e82a3079a0b841969230943b28747868b3910ce2cd2786c86d10e62d6a50ecb5716b221a459942a38052115c15149a186a208aa43dc3d91e19186684c819b08be00bc30c830b10ad186643d862f0c3207e450e83550cb60b343ad845f07be0f6401783dd0456476c74d89a1045e2a545488867152d26861ec8e7090f70d54b9146fd9bca023c75843558cb609c439d81b521320d5430c81f903361d6c22f845d08a20f7c1ec802f0052115c1ed87fd0dfe4224a9c8b211b0241c483c8f870dfa469c83986730b9a1b0420c84bd12f2268443d884b20ea) (q (ReplayFast.packedGroup 6 0xe449d7887507b60e3c0ca97591e7616742d194310e462b5c592942b19b20b4c618829b067207a40bc8a350602033446889332a62040c8db817282f31d6c1c893af1b1e066c2ce838f01aa46dc0bc4981871e55523b1c13f0eb60a8c58786a707c62caa351c13f245a1ad4300cb3d07c62c5228ec7af09d5133e6d28af115de21a4571432d8d462baa151cb5110ee2cc213ec6011b3d066ebb0887510de2d6a0a7c7a707b20f74271413f8546066c3ad845f07be0f6401783dd065a133c09f851d029e36744c0857b0c021ef43f587631666260c0da943f104e4ae4876821304f91d8e3ad819b05460cb4267813f0a3a053c6ce89810af618043f587bd0afa19d40d9855d07be0f74181887916622c3c0da878d104e4ae490390ed17ba1adc57c85230ec61f3a4c0c67503660f640178023275e363c75d8579130250e40ee82ff20321a4ca1581e7135621d458c8ac30f1a148c6888397140526ae5608b1716ae1e4c404913693034ebc33a83df07b61aac35b869f1b5a50ac4c089bd135622ec4fb8f1b1582333c5ab4f1b90ea2c645618523289526064c0887516322d042f9878d0c3d260659f8b570f2226026cec51d027e133c151819b0eb6117c1ef83d91b3a190c3b587a5275e3c6cbb094af23853c6e0cd83d90eb614746ce83df0c861e94267887525b936760a7813f005e008c0ef427da04a04847d7414f827e066c017802304fa053c0ed8d7f87be0f64ac4414f84fa04fc0178023029e1eb40ed427d83360f643ad851d065a133c3cc8ebb027e074496e88751afe2cfa0a7c67503360f643ad851d05460cb42678799275e3aec09f81b307be0f74a1c82ff1b361a4c0a7942b10ea1ffc0f397611522476c13e8ad70402241c49791589b3700bc01181da9b33497c3d8c3df07b21e7c35386428a3b04fc9a082d9805e008ca9081de827f0cb416c851d2a2a04fc609451d85b2133c19682a303361d6c22f802f0a3a21d44378799275e494c5ad47998eb615ec1b187b08a3b0b64267832d03361d6c3cc851d0af61ec63d4920f0c011e6622f802f21c114763ad819b07b23aec5ab88091b310b660cd83d90a3a0b643cc8ebb0f622d5c6bfc6ed15211ec616c851d0bfe1e64196875b099e363c2bc87b105460f7c1ee887510de2b0c5ad91db15b20cd41b283d920d606fc54a479985b2133c196875b0af61e646becb31130721e45a747998eb6133c16c832d0af618043de857d0a3a0f7c1ee81b5104e1e6443c8ac1130606fc54849838c020f648358399066a405456b897d8242371a3ccc1b50eb618043de87eb25721e1ca1f8ab9161e2ccc552879914ca06f4342827726f2149c2868a2b13c22c723ccc1b50f7a1fac95c878707be0f6c34f8b2d0cee0bdc3cc89f712324514542479987b61f3c2918f1b15f118063008b3910de2cca300c87910e22d62266ca6510f229ba16cc4cf065a066c3ad84cd0af61e7430082d90e5a1e6492a891f94ca21c45394799a3be29b2351cb5510e22cc216cc7bb065a0f7c1ee882705b245da300c4cd065a15ec28e85ff099e066c3ad83d90c022c846be46018f3a1eec1ef83d907ba209c95c872d0fe24b2c0de906b066a2b3c2afc87115b5133628e85ff099e1d6c2af8ac305ee1e643008b05099a29c416681bd0d0e2d4434d8b4903ce17cc30f89bd1176243c1578397040113363008b050f32133c196855d0eb61a8c2bc8b192a7a47049e78b27095a142c26689831176451454a46a388ba11442bf87a124aa2d42303c6b316a118064028b508abf1474267832d03361d6c22e845107b221dc30386011d7620242af857f15721a8c33a955c8abf0f6428e88050abe2acc0de8e708abf1d6c0cd83d91d76202428e84cf10d60cb434386a31d362b148db855e8d470f640de906b199e04e448e9015121a1a8a300c79110ee0f648e08abf16624f3c14c8343037a15e459190771afe41ac6678b15095a1ffc09c8917123a22f480a890d0c021a8e1ce82028c0f14743c884cf0eb621dc196855d07b20f6c30391c1157e2cc453693cf0af213b45918b15160212b428584cd130622eca208a3313d61a8c86a46078a3a1e44267875b10ee0cb42ae819b07b23aec3ff953d14b2299448f82990af220149e78a6114be298c28587b9095a13344be8983117a22ec3038cce8a3b133c19682a303361d6c1ef83d9004600b41ed8d810a3a366c8398b411576299c43b886b167a2cac5a1869f0d6a15e440293cf167627ac5888afb163e28b40638fe69b370f649d794391b362d0443a8b3e9b371aac0804d8187be0f642bd86372cd22f765958879167d18de1ef83dd0f7641cc5958871167a2f745a1451d899e0cb43ad851d168221d443b886b167a2cfc5958b430af24f3c402863715f520161ec83db0d6610c231bcb1f16220f642858eb28a3b133c19682a303361d6c22e845107be0f6432590730f564ebc2bf8ebb0a3a2d5cbb08809236e3a6c2afc1390282162228ec75b07b2066c08082a3099e418433a83df0c961eac43a8ac316322a542919214899f0a8c0cd875b07be0f6428e84cf0c9630e408090730f4a1eb43d58675127e2bb457793af15622b7c29188670d560bf4a258af114ba27f4a57890d29122a72267c51d065a1574151875b07be0f641ee83db15ca157c0da863715de15ec2be8ae315be1e5c4028a5d0d3e) (ReplayFast.packedGroup 6 0x5e4424886b099e066c8e0880515320dac5828b1907c62d020bcc17916b61d6c0f58d8f07222d5c181821f168219746d6875d87b20f6c21941e38eb64ebc1ef83db03c615cc339943928561adc0f48757050e0b4a32ecb57027e1d6c1ee83db0d060f8c58c827713ea28044df91cf059a3e54528838915b219746d98b268cbb1ecc28b80d129a219663ad83df07b6078c339942b03d2100416984f90b0254ba166d3af0e1e1c8c38f82d3285607a44f342778d061e2c1ed8c070f9e28dc28b9599164d087e13b875b072207ac0bc8b5b275e1a8ca158d8f16ae0c0c166821f287215cc6d6838d0e4652bc4308f950fee16042cb8a5115b22c9c1b6829b0a2e1004068967a84ef1d6c1c881eb02f22d6c9d786a32856363c5ab8303059a087ca1c85731b5a1a2409f802908ae0b4c13b82070cb21c3c7ca8a5100fa1eda32cc90f1402241c4df86590cba1d7420e87ce8f6f04fc1ed876380e23ec2351c69310f515ce9d781e703ca50ac6d882d2843f1d6c9d783df07b61a7ca15821f03d24844169421f96ae1d6c6d693af07be0f6c34f942b0cfa1aac10f8573163256643518517164d15ce33e852307b627842b9421f96ae1d6c6d693af07be0f6c34f942b0cfa1aac3d98a370a5e1a8c58c821f14021d8c2b9c573164d1d8e1ed85970b4647c452895c715b11a8e35583df07b20f743d591db0c922b640d981d12236280c56142cd83d61d6c1c893af07b20f6cab741eb82f207ac1b58b5083d705e45a8817916b60a8c5a48b41027e0f7c1ee82cd0d6a1acc5388b0507c62c643d091db03d62b62166c17916b60a8c5a491f9059a2c1427682ff95862d04017802314e2077465942cda3f22d0409f802f004610641f18b190f4249540ee82cc85471a6c43d42738d6655720f5ccc9146e0c040f59341158507ae33d81e7066a594a0c0c7a10d4647e20bcc75b07be0f6c43b8179030209cc6d282a30e5652bc1b58b2d0ed61fdc5959255159e29940f5833905fe079c33d86b315f21d8cb298ab90d470c4406193d5058d09ce0c08179027e2a6413986a3100a36c44a493cf071a1c8ca578f9510c21dac3f087f70b0255c492a87b7137a0db44848a611626289c5858acb05fe079c06685190ffd24261f18a67167628b458f8ad105fe079c066850f0fff100414d967a8f6f297c5798afb144a2bd45648afd05fe079c3c980cd0f7212b414d836928751a8e139875b027e0f7c1ed91c1162a2cf430093cf0e561e4c5808b23168a13b43dc84ad2ea617cc5369341157e0a640de8ccf122e247445e89b70ffe186a139c75b07220f7c1ee83db245a1e7c8fd957106d6470458a8a6d14662d149e791db0f260bfc3db81e716462b5425680cd0a1e0a6c1b4833912460b5c48b898b1ee213dc55f840120c247e20c0c1790eb604fc0c0890915321a8c13991c1100a0dac4a44273827e117c22b83db279e3cec7ca89810ed61f84ab8898504e647ec1b58732930b115cb5988050d42555a139c70f04e62c0452f8af315f62bd4564871f0f2612b414d89c115f909ce300871f130a0f8c5538a67167628b458f8ad104ee1edc3408272930b2a845308b13144e52145858acb04ee1edc139c0cd04e51a8e09f922d09da25244c0876b24aa49343518b0092932c1c5a183e3163524263ad887707b636941518aa50b462c74a9e875b0546369453281eb05fe079413b86750d361a9c3598b2d16562be420094cf138a243c103418182f21d6c43b81811b4a0a8c5528a492a7a299448481eb83d60dac595490984ee1d6c1518da507be0f7433a869b0d662cb457c87b70ec633243d08a2b23b6032c567827385364e220f5c5ff14ca00bc01191f910f6077455c8cb3165906060bc81eb2a7a05e454c81eb12920dac1a28805027e060433a869b04e62a9c53382ff03164d0455d42738f221bb413983e3121109ce52f8a9f04e62bf2484caa114c22c4c139c27305fe07940dd85f3121106060f5894902f20dac402813f07b627ac8fc955d030258ac1a28b0714be2a7c559887b05fe062c33d8afc83032c445258afb145a299c55d8181019614940dc8c6c86d748b4353964883d705e43ad83df07ba47045548a4d15324f3c1b58b1516461ee40688985167a48b43cf8a6d2ae2476c17f81e504ee28cc56a818105360ce40f591e4930b04fc1f18b0109da29b49a082ff03ca2afc0de8984929305e4402894913552a661ec83dd0af2469a4d5c13f07b658144d54a21954e0f8c55049bd94960f8c52349ab8052115c03e8a9f1fd629124a4c1790052115c03e8391033e252451e953d04f601c41468e00929320140be83df07ba2abc54f8a21147e4f3ca9e830106da2a8c62d8a5711720a0c4a4839f06860ce454c8a9b0f46476a468c3df07b62bf434f8a5e82f31d6c43a8391275e066c0bc8ad70fee52bc517417982f21d6c1c8887511a254243ad89ab0eb6066c1c89211275d26ae6c7819f149e0e44014845705a601f47f548d186721f9c14d83910eb621d46c7819b137a05e4527836d275e0c040c080cb13562344618c3210e3e1c8ca1581e905a50c860f1875b275e0f7c1ed8673285607a40f382d328720e34a9782870b0209b4036815d08060c824dec75b275e0f7c1ed87b70f7250ac592871f0ce6165c174886093571d6c43a8179149e0ce41b6893323ad05e63ad819b1b1e))) (q (q (ReplayFast.packedGroup 6 0x29c0748a5c833f05e40d180ef018a2bac1b58ae50f2203fc57882a315ce1174228857f0272048466487a104e6371c511925515ba2b1c17d8a5d0d020cf4b3a40c581fe05e40d18af101de2a649e78adf15c21e4c0cf8a23018a178c9a08ab105f602a426840c5833e2a64011802d22b62a6456f819f1446143c3c9817d0eb64d0455882fb018a02a446f8ff91232202c7b841a3834203bc07f845d07ba115c1ed81a305d60b8c1c1838106fa087c1d58b3915b6294c2d587a30a0e2b14594833d2c89068e0d180ef062e3d441e341a381fe3d3c5aa83ad01de0c5c83a870d1ac903be077875b0346068499b41a3836e3d3c077c75b034621cc0bc8ae3032a03ba0bdc9c328a503be0bc81a30eb621cc57181d51446093456387e705360c2407f8af1036e09bc3d9817d1486032c1b9817b01de446c19040ef86e6032c14d8309275e09bc3d98f37124a0b5c499890d117203bc52e82872236476416940ef8612081c3e380ee82f74ebc38787230e3e0b4ca15807102f5093607f817915e21d6c9d7817d0fee47c41c48f3b295e16042cb871f14860b4c570942b01960ddc0f482fe83ab1d6c0d1887302f2067c57141b78eb6068c439817d01fe05e40db93af15e22b8c0ea87f723e20e2479d94af0b02165c387871f14860b4c570942b06ee03440f4807102ba23dc48a824c85ff1ecc184851b01de23748e784f5124507563ad81a310e605e40db8ae301fe2bc49d787b302fa0f6c563829b03aa5d5c2d181990e461c7c5708a2305a650ac066851b06120dc40f482d7117203ba0eac179036e2b1c3ad81a310e62b8c0be8a43033e288c88d80cb06120dcc3f3875b10e605e457180ff15e24ebc3d981d51266283419182ff11ba27d41a883551b5a14bc077435586121d6c4398ae30f1204fc20c93cf2c9a2b8440c851b0dca5cf43e743518612550ca0f42ff81960dcc14d80ff02f22bc43ad93af12460c84391871f05a6582ca1541d586e60a6c07f817915e21d6c9d780cb18623cda0dbc75b034621cc22f802f045606dc0d087b30eb6287499b8ab90fee0e2414c82fd033a064c1a994af0e3e28ac5249711154a2cb40658a6500e20ddc0f48279049106de1be830b06a20f1a0d1c0ff02f2117c0178aed16b20e0c0d1830b036e26841e341b782f22bb40d1875b08ba114401484570342544c0c98b33266e2c5c2bf8a4f00ee0a242b08aab00e238320d1c17915da1d6c56081a304de06840ce9337146a0a241458a91155629bc1a381e5036d068e560817915da03fc5ac875b03424cdc0d1833310160cf49108ad714de1fdc6e394af02422aac13c8e8e834705e4576802908ae064c03b8f511ff903fe0bc875b1092068c50e835503aa219c57682ff03421d6c4338ac11a1a1e5414c87b504de0a241458a91155629bc1a3837903ca0be40dc81b7055e28d448b83151246032407f42ff834605e43ad81d510ce2bb44248355143a117c017830b03425cd4116827786160df41a883c883ab1d6c0d18849143a05e457781d508be00bc8b3942c843f117c22e82ed06fa5cea100c3d907ba27b20eac1a316ae05e4577875b10920d5450e83df07b62b0c17e81d51632087c189869f1692080433a86ab0d6e2d0461a827713ea26fc6d18aad0342073a100c75b034621241ed813f2d66080210fc1a30eb6212409f821f2d6630d41ed962a843f075458c81a315861d6c424835507b20f6c10f843314e22d0433a8b5705fa30d436082771b6227f4556890d2911087e0ea8b1903461d6c4248a1d07b20f743d5857909c507560d18b570eb621241aa813f07b20f6c0ea821f2ade1a4c100421f87be0f6c34f8a71158600bc0118b4103ba0f8c34281bd160a1a7473e41d58eb6068c4248355027e0f641ed81d5043e2d041f18b050d6e10c210fc1a30eb621241aa813f07b20f6cab786ab040358ac61a41d596922b0c3ad81a310920d541ec83db14e20754ab78c3503462d5c3c7973313fa243417e96a303722a520eacb4907b20f6c7f282fe834704fc3ad821f0346080454c8b152682133c561879b234a227c33a8b4107c6075458244cf8eb6068c1008a99162a1e4c10f813f234a227c33a86011602075627686a10eb62d443da87e3157e2cf45368b4505320be40de85f303ce07544f08b23095a22f448b89b5055e202430d41d5957e0754519420196a221a459841a3843e49141b581a31682087c18b813f160a0f8c84d8b1883470dac10f831710921d6c22f845707b621a41008b2b153220149a08b1115f6133c0d189eb2e6a278434d8aa70e722c7c59d87130a16100487d44cf86d62aec4028afb15322c44011802d145a031c29280a91c51080610f92450eb621a410f83170402133c2cd909b161d166e10f934115320c5c55a813f005e008c1ed953d1baa29840de8fa2899f2be454c8af284031d6c434821f062e1ed409f83dd07b60f8c57c91a50cea1a6c35a8afd14be079c9a08ab305320be40de820115ea140c4f096a901922894522859b06f645b2100c1bd05f2079c3ad8869027e0f8c57c87910fc612b432e88bb121e133c1578201144a0ccc13796328cbb17cc3da89c50ece368c14c829b153e2acc564828906a24a52267c2fb027e0f8c45d947714fd087e4248179027e1d6c2678a9915d62b7c0f5c36b100a2b940cdc3e315b905e609f875b0722) (ReplayFast.packedGroup 6 0x165e44491b68ae7147c7d4456188ce4a9a28ec3e119c513e6239970c89eb0d1461d44ed836a275a10fc427043d080601a82008337039c0cd44d180725bca267c8692e39114e3139342879b18e43af4197862a065a1e3c78d2e650eae0f69180839722640e5437788f6501a1aac79d17b50d462598da686470e0cb5043218efa3632062c7fd01890c7601093d6862f11b49664309893a35aa17fc0352d890bee29b943685c7023447942d988a64b1216bc7490c49025e01e809685a708ec87742cf807e529a166c46d28c10aee01a96e4856700d4b5c42a388d23e2214cc47328dd09de239928484e711bc9ee425988e65c1204ec429013909360be82ba843f1194b1042018482433a0f5c47313a9073e21396a4833700f4b4a40fb87a65a5a074c22f16c90356062825505220f641ed8743175e10d458240c581d203143ad80d501f64cdc0148457023203a40628d0c81f71d7407d418b8052115c08cc2891e1903ee06a8119169e03a407f80d502322d5409f83df07b61e2458080fb0fde2c8c28b818b14da0c1c34487cf13fa2434a448aa90e561b0cb15418b81d2031407f8b5502f21e24580818b04de07ac0cd40fb81d2031407f8b5502f21e24580818b04de07ac01484571466073c07d8a6c839f0f7c1ed81ce83d70f7c1ed83152b4e28cc0e7d45503ca079c554872b1689062e07480ff16aa0e0c062817907960f3419983150616569c5198abf0d1214bc9028a8c8233035407480c501fe1d6c22e83dd0052115c01683db03160c4c14586f9039e33141e68b59186a0e041be8a5300fa0464ae085071652145c7bd418b818a07ac0c541e387b658120c5c1e301aa03a406280ff0eb62d6461a8a730d120804562818b155e0a24b9a83cb062a0ccc51c852f240a2a5a0c5c0ff03c61d6c06a8c3514e608045628b590d120c1c3c481b501d203140f2824d062a087c1e4833303162a5a10fc3070f660f741c0837d043e294c2d78adb0f56450c58d8b292e660344a688a00849b29cc0f28a3904f25152100c0ff01aa2d643c481b501d2031422f845d061609dc3d697350ff6087c55792b9079a0794178826f1f36515451c41e3836a035407480c501fe04fc3ad81e316b225245a18c3514e61e241269735155e079412c8ac50f5e080410f8a39079a09bca2a425987b206f412c912114710966341920b2eb909365a18b590d0629cc0178023062a0c2c8fb8a39158a5d74b4281bd13fa1b044868db12e2e2aba0f1c0c503d5035606280ff027e035454c81e306d620144a481eba11a46dc2c441e381d20c5c06280ff08be00bc3ed876b16aa0e0cb95907d1ac906de5908a6714b206fc52a419b8052115c07dc1cf1e1903560cd80ff16aa03541ee83df0f42476c92440d58336035458080c501d20c5c07f8b552e561eec1c183c9027e09bc3be9117005e06dc839922d29ce0b643cf80fa836f180409f40d5827e0314074831701fe066c5aa972b04de1df41c187bb08be11741ee845707b606dc8d2923f0fb61a843b5972d10ba169c39980d504b106de07483172136031407f819b16aa0e0c1e481b706ba2afa0dbc19b08ba11442bf8b31054e008c01680c7162a06dc519419b81d20c5c062973508a2008c0148457030301ac83c40e981fe05e409f83df07ba2bc40c08ab103362bac1b582a303aa2b945738a2305f603a41f1867915be1e848ed9255158e297419e81e72ca503a60bc819b03c62b8c57581d51446060422e845115ba09cc2bf818901d1078e0cd817915d6068e54c8adf03d604fa0cdc75b02f20314576887315c6066c2f7419f82b638da0cdc1790eb62bb44398ae303022ac417e8795053203fc57880c50b02165c2ce8ae1148603440cf8ac70fce0cf40cd8a230a36068c6d681e3285e0acc56f41e38eb64ebc0bc8aed05fa1ecc07f8af10f7a04fc22e83dd130e26344c5891929a227fca9d8f7103c6512c3088adf059e2b920d1c17915da146c14c82fd033e2b1c06887b30eb6068c4c6898b29a227fc2b9944b0cea19f482e41a382f22bb428d80d10f661d6c9d780ff15e204fc27c8401083e2b9c8f0871f0cb1067e068817915da1ecc3ad93af01fe2bc41ef83dd0fee476c1c494af0e1e1c7c169942b06ee07a449282d71386262ca29942f15ca1eac56f419b82f203fc578875b15da21cc571859715c2167452180d10b02060455882fd0f664ebc14c83d922422b7ca1789fb130e263433a8cfd29a221ec329942a830305e43ad934115da1e244398ae302f21d6c07f8af107b20f6c0cd8adf030236b49e78ae1033e1dac3d6898115ca290c068843102f22bb4286875b275e03fc57886750d6e50e418387cf13f627d42c089bf059a216a0cfcaed1b5a4f3c570850d0f664ebc14f87bd07be0f7495c91db0fc22b1c14d96b30cea24fc35b869d15ca50e4a1585f3060e33f4a60418182f2066c0c08ade83370f641ee80c30af214720c0c17901fe2bc409f845f07be00bc1ee83e315ca1eb4bb140efa3f204fc1b586b30302066c57240c582f2068c0778aeb06d62b9409f80c523f20604359819b83362b7a062c17901de068c0628ae315d607540be8ab1033e03a20eac36b15ca04fc18e8cc915be0f8c56e86b30fbd03a65588aeb004600b451180e915be031c0dbc5610a4202a47fc40e986d62b941ec83dd0f4209cc275925515ba)) (q (ReplayFast.packedGroup 6 0x1a7622f83df04e207443d697368d1b3a140478de28b3b1674981468994f60d0c53b46879d522e9c5d18bfc8d0711440bc845f0e12008c03580d519aa000c844464d82f22d4210ac3df07b60852107c6af041d146659884a91601145e1ef83db2375142e3ae8adc85df021c70042158d4a19ba0f7caa904f62baa0bcc21503de05e41ef83db0d3e0354582868305de2c9c28c85170a1628dc5ab864d16310bbe1ee802905dd1a0e0f78b0507be0f6c34f8b4902f203541ee80290d06100459382ef85de3d02341cb0507b643e4b14867d23362d5a177c2df05de08822b9cae3154a3fac524452da26a14b42938521166514b65158573146909b6341826d163a14b45924683945628d42898a288d0311741ee845707b613fc28180df0b5519e617e908b296119761ee83db01be141a32ccb590b062cca1c5c7950f122b02136c51b0a2a2cca0f7c17907b60f6421881ef109205e406a826d05c21962136c17903de197406a826d07160f641ed924087170f7c1ed869f109207e44688add071607b410e865924ca06cc1868b0323a22aca1c5c84908be115c39c8a9f04f642da136c1b502f207bc32e81f901aa00a422b867911a22b74340870f0e261d4c54f86e503da1a0c1c5917100ee09b41c2959c8d072124512865924ca061c180830d16062acc3c4834312951a060f7865d01aa05e433c8add06de212406288652886285448c821d0cb206cc18697428cf30f64a4b83db2c560f641ed949521a5197606a817903de212418986588cb7577c55e8afd0d062d1a32cc3df07b61a7c22f802908ae087411081ed00f21ce48c991b10ea507be0f7865381aa5b8a0f7c0c502f20354011802908ae01e40f782150ca61964391875327ae0874b8d959d28064c5a32cc3d907b61962329c3d907b6194c32ccbaf160d194e22b802900ee01e40da87bd11120e2c103421582f25aca103c207030e062457142079446063451541ef88ae00a403c81ed062608820bcc0d52dc605e4924837d062606d406a802908ae01e403b81ed06a60f14987815f0ee6511a0bcc6ab0d6a1adc33a83df07b61a7c06a845f08a200bc011817910ca1d1c3a0820700d6194c5438a89152229ec3c583030f9628048ff81ef0cb208aa0f7c02308a201ac1ec802908ae01e453a81ef19aa185c10a465994fe03540148457070a244c00180770c32166c2008a828ca7117c1ec802f0cb6000c9bb462780062d1c5818b250802166a30fc4272139186e90b83a68c330f741ed8f568b370f641ed8eae842b09ecb819063010e3e2a103c215036605e43a386ab0d6a1adc33a83df07b61a7c0da80d508a20f64011802908ae01ac8c9800300f201dc75d881b0b362cec57d8a8715ca081c58f459b82f221942cd8a8915222a5453d85f30f120c0c8d1861e8b370f641ed86ed15de2d245828b27040f0a04b9340d5840e03542a0c45f005e51ca0bcc179018a2bba07fc0c501fe2d6a107c45f08a20f7c1ec820e840f0f6c103867507b21502107c79f0e12190a103c20704e2117c22882070e06422430c908d01aa186c10b820f08be1144103870304de0f6c3be875d0d761eecb02859b0052115c894930f1cce37cc0468ed88c33423406a861b041e117c22882070e060f7c1ec802907b619cc35290ff0c325814580461b840e117c22887031dfa09c61388a8c840f035422f845107be0f6422b83db040e21940bc80c501fe2bbc5ad828507061c2430d92330c861ccc3b5885c8c37117c1ec845704261a6461c8d72840f03541ec83db23362d3c10386b10c35081e5a8845f08a20f643848a8d020235fc0d98abf068e5322065c207241a032c5274207a41a2ccc51a8a4f030a47a206ac0d5018a081c3a6862587b20f6c21983d907b6186e5808607ac0a4b8a103c2070c030f641ed8baf2c69081e06a80c507b20f6c103874b0a832ebc949420787b2081c0d9810103770f641ed8baf086a2bec0dd8a7e840f117c228802f0046081c2a081db03ae1c246bf4541840e0354062874b0a8235fcae145a387b20f6c75d90f30b37420c6f945419b36081e06a80c507be0f641ed8e7d03ee081c3a2874b0cd60404b848b3a840f035406281f708be11441ec8b3d0e1204020fbc45f07be115c1ed867b0d0e07dc5ea8b450cde19ac0fa8735110e0a520fbc3df07b20f6c3a2866b21bd03561ef83db14e2081c5a085410b3607dc73e867b16922d44335874501a907de2cd8207168207dc5ab8a71037a545c561459b840e2d040fb8b5714e22a540dd86070a820f641ed8b0523ba39ca2a0cd9b040f07dc5ab845f08a20f7c1ec879f040e150432193ab2a6515060fb8b570d4e2d42103c1f716ae1e7c1ef83d9260e2d420fbc1f7040e0f64017802316a21d2c3a68d7f03ae04021b8c433160907de0bc8aef03ee0a245a841f782f22bbc07f8b5b07061ef41038a71060e1ecc13783df07b200bc0148aad01aa07941c4885d15b21dac14d837116a24c1c35181b32b8607dc5a489530cfe03244909706840f117c0178541040e035407f8b5b071208b2103ca710a822ab40f28b410d0a081a2a0ca710a82079c5a48db116a115065a08a710f861a142a0820790ca55344fe890d060e09bc1034541968229c41ef802f00460f6c0bc80ff15de2d6c144872b0d7a2a540ed854085af1a3416b42d380760b4a15dc2410575) (ReplayFast.packedGroup 6 0x8c01684b91866031a093c4b9017a1174011802d11320d840d0857b041e42340a38fed024d06e60fc802f0046075c1ef83d9036e1e9432586ff157e06e4546420f817a0d840d0857b211a052a0c0c527147214344f08b2882f70f7c1ed820f0cd503460c080d102f6219405e837106462aa21b8c45f005e56b49ff4323848628ba189c713168905ee0c080d105160c4c4328f512265034605e83df07ba0dc453987bd0fd60c8c0688a6514da06d438f817b0f0a29a44df87a50f3a1ea44fa8a6714de296433b851f289505ee38787eb0f7a0f7c1ee81b5287e1c7c3c28a5714d21e943ce81e914ce514c53740d1817a0dc4539838303022194a12858106461c3c3f587bd07be0f7405d91b31476298c0688a6d036a0a14a1f871f0f0a29bc52b8a690f4a50bc0f48a6702f626221b8ca6d0302219405e837114ca06848468589078b42340da813f017a00a422b807905120f2c6a48f8700050a1609f836b100a0a14533437190ca04fc4368a6f14da0dac1aa8a670d660a161f18a5e84ff0dc42c38a3a830302f43ad8181112e29b20c0c0bd0eb6225c1ef83dd0626060413f87bf0a2e097414283c5211a0ec6ba08820850b00a422b96e3032601da13fc75b030202f444b888308be00bc22b872f04fe0ec41428913232604745fd822c850b0eec05e845708be00bc014807702be4ef213fc75b0302215c18980bd08be00bc0148457225256b41e2420996562ccc55c878b0cf1060622880230052115c1e1828503010816684881c81ff0a0c0c6901e81db2cfc33f8b3a81ab424c858861720c903160388f9c817b189407680d50412167405e80c501fe29c413c9099155902f6104862501da0f641ed80bd0cea180421a8baf050609e456e8a9f113a36c48608afc817b03b405e820514d218946d88626840b0354b718457005201dc06a80ed0c4a08242ce80bd040a16c41ec86890c02000c3a083ff04fe29744458a7306e23adca01869d1d610dc62c085830cba298a13fca7110ca063413f837087ff189407688850d661a0452f859b0802298a1b8c18d14e20f6453786190f120c0c53187cb0a2627fc4d785dd0bb6023c4088de51cb20d7609a8e9a84ff160432e8a630b0629cc442931714de296c2898369067250a2102ca65114229741408a54817b0824312828304f2081405e827f1b622b9c4508b2c84ff2a944508a9c817b18941048279040a0d7413f828310ca0dc454e888b113a19345578aab060e1e24aa589f513fa493c48684cf147e02f42c085830cba2a8a05ec865017a54aa1b8c6251b622a221aecaad1b622d22102c20506e20822102c209050621942ce862501aa0d74444888b110a2b8c57683070f12552c4fe890d04f20a0c54e872310920f641ed8689040a10cc56e420583ce09e41ec83db095208147588ec11db617d41ff896d13990d7610482830c4a117422b835d15e20e2c29188a715c61acc3408add0b4a2b8428885831dc1148e1ec83db08660d7410482830c4a226c576878910ca552c4fe890d060e0e2c1ec859d03ce193c07683df0d822b7410281b30c961eac56f852307b20f6cb028eb287170f641ed84351f590d760f382090b3a189406a889d0c9a0d741c586530cfa204434186a10006568c09b86a31cba021470446a38122435a350c3d91d6a3ac409b869d8122396233ec59d041203541ec86888ca7189444e8865193e2b04183965a86bb1934312889d1142079c104827f10ca0354329835d0cf91a2675d8271800609c2341c59d041203541ec97290df9194e104827f0b3a189406a845107b2008c6bf86a900d6194c542467d90ca2cfc18387892cb51936312889d1142082413f88650b3a06cc326867d0d422a1a33ec625114208240d9827f0b3a035422883d9004601ac5428b2129f6194e53f91930952000c758464d841209fc07680d50bfe06dc1aeca8515222a5caa689f5249e133c51e835d0c991676104862501da0f641ed859d0e8e180421a8baf04fe29fa2cec0ed018a29c41b8c27f1529082606a83d907b6167410480c506e10826312820901aa16741ef83d907b61d1c39e84350cd62bf47448e930caa3a5a18dc31b1d11082606a8451004608240018bac8c9b0c2c37d42ef85de3952313c457005201e4329459d87b20f6c472431b88363a2a18ccaab15da3fac52742719db208860448e12841f117c011802908ae00b41ed955f28e21cba0bcca6d05062baa076ca2f06320dfc18980ed03661a74341864d018a21940f6817901aa09c4107831b1146167455f8b4f299219d4110459d866606841e2431b84e206cc062888d06362a341a38abe86370314432831b157e53245a7431b8dca031443283df07b219d48da8abf16622d3c58a82fd2a76479c995431981da06cc34e86830c9a03144328a2f02f20f7c1ec83db04e2083c452872b151a2bac55f8b4f168a0d14a6482198cea19f494940ed88a2008c03583db07be28bc0bc864d018a03b40f680d504320c6c452872b043a19d418c859d0d3a1a0c372886508be0f64014845704e25cdc35887ab232601dc00186191e66189c53b8a1f15021a2405490448b3b28bc0768a2f03da03542ce831b04311676351859d0d3a0d922cec1790c9a031445288ad01aa1144011802908ae01ac2ce97248d4728bc0f680d504311a7634181790d391a861ef83d92445)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fac383883c81ab02f406a83130152423c52e40d5817a02a412e879d07be0f741ec83210f0a1fc4924408b815202f404580d510ca07940da974704fa03fc92b820681ff02f443281e5015206d4ba3827d064a489c13a891f06d60c5418982e301fd0c5605e8b2b06260c52192d227005e008ca2e4315a02206f455c83632a290c4e13d828311ea295a13ac36b017a489c054802f004603bc55881d514ba2b940ee8207037a394a0f2c0a9017a0794ba3832c83cb0f6419089cf1ae2370c1ce929c81ab035410480bc81ab022c05e83df07ba0354150827481ab051c081875b01aa02a405e845d2c2e0794447887f15da2b5c5ac83690fd20c944988a15109e160432c820f8cba2c920f2c20f03c90ac61408a8c841f0f6419089cf2e910796054875b1f7e1174b0b808b01aa07940a38103017a0f7c1ee97470f0a1f845758ad516aa0da41928931142a213c2c085830cba2c8a0f2c0bd1666223c59840d5811602f40c2875b01aa35c4104820f03ca2a12104c45f1669079604581850eb603546b880bd2e8e08241ef83dd041e079453c82758fe235243c241e5952e0dbc0a580a7028e040c18180bd08ba0c7c3f4961703ca24c4a2490f724c6030c50f8a81287a4cac06689f51506493c32e8581109d07961818a1513ee4cac0f28adb06de213c2c085830cba2b320f2c943142a0da41d183a7066a1a0413a81e52a4909d656280c31635082605e875b0152082453d820f841e35bc7908e85103a0904810420faa7e3504791881d046e3562104c0bd07be0f744108d6f2a7e35020c2c7c3015202f413e828b2e8e21e413a40d5817a02a443280d5031a061452183872491035605e80a9040e06243e182fd24c62b8c55c818329622924500838723fe2b3c10789ba811702a405e87870f4e1e943ce87a90562081c06a82fd01162194416814b014e0c4c0c68b2b157208240df8a8486272b945588679037e29ea06ac0a915da0634599408b8eb60ac405e87a70f3a02a410382fd01aa1744856808b1ed9035605e87a90f4a02a41ec802f00462b8c5958399073a3a1441b81df01a90ac605e879d0f4e0ac4189831506bf14b417ed13513c20bf218ac0bd0f3a0ac418980a90eb609f418a8ae3166250fc552827b20390c563ad80bd0f521e94054802908ae21e45758ae5156250fc03c8a9d1bfa01c4521975b0e1e1c7c573867703d2512cb3e9452862702a43ad827d017a2bb45998983287e2aac13d901f05c7172480e42b1817a1ea43ce87a7004600b4416814b018e0b8c158913513c20bf4182cb330a122c9217ec51f1fbd0b8e05e8829105a1ea43d280a9005e008c55881df14ee0a045d38f2085630f6481680bd105a052c41487a90f3a1e94054802f00460ac45768b3f05c6077c548828120210ac605380bd105221943d28787015252c433c82fd13ee246415882e3150e0d0457242e38c2e413a145c0a9017a09f4ba381b5166109fe3c586770f9509d60da8aea84bb1eec3de827c841f0a0454241ff95c2160c57841e585022a0c2c18a96832f09fc5394193817a5674422418b8b12377c07a8e7e829f1e74ba34127817a034e1ec83dd1349032e0a780bc818b0f641ee861c815302f41ec802307ba00b41b080c5024e09bc054813f0efa032c2bd81cb041e42340c9942d24ee3ed406340cb8152032c062908d0b120f1459840a9819602f405483d907ba034a093c0cb018a02f41b080a907b20f741e580d39132049c58740cb818a02f41b080a901a6062c1e588970195064e1b0845f08ba11441ef845705da0df41c08f652c2d062e06980c50316064a069c0bd07b20f7409380bd0152065c069875a832f02a40cb80bc833b0e1c1154197912e2c520c4c0bf0311064e05e80a901970d845aa8883019506263d380d0818b031405e80a907b20f7458a81278f4e15f427140cb962a2d543f581fe818b02f444b875b032606740d08361015203143c387a70f4a1e745878a27162214b458b886d163650fc9108aa114c209e40f286850195031605e88970eb606d40d080a92e8e03140688b0f1636034e4369535162d03461ec83dd0afa13aa062c1b5017a5d1c44b84570052064c03b819d03420d8405483d900460f74016813310861bfcb33845d08ae16ac0178023018654e42ba8b0f148e2c6c54081db1542161c1458275018902a605e802f01a207e409380a9053e1ea41af921b2a720c2cba3926301a604bc0c981330312225c42186ff21e1062622e84570b562cc45aa8a33149a0c14290858706f637bc1718ed481a71144011806b005202a405e84570c4a15d483c40a9824e034405e845100460974069889706262afc03580bd112e02a45198197015228cc0ce81198052115c03b858881a7034c05e83610052115c0c48119079506262288023032601ac22b802900ee03440fc8023017a00bc0eb81b91bbe286c6ff40d38eb60974093802908ae2afc59880d3146606240548e271c360c540c98dd900ee0c8e0418df8862b389c70d85cd026e38aa069c0bd06c20c540ce873707920e0c069425d817a049c06880a706260972069c5af01a50c4e432889711262afc5988b4f0f36147c0dc867884bb008c01684b9018e067418a80bd06c20f24175832281a70e0c1bf82e908ae00a403b812707be0f6c5548a4d04ba2d5459881850ce60c4c82c80d28647) (q (ReplayFast.packedGroup 6 0x1eec17687c116b22c94053858317f604846bb40ed8f761f0417e83052269030e07680c30f821eec4f480ed08ba115c9488023005a032406380a9040e022c05e882f10660f646ba8da11ac637346e78dab034a04dc090846f029a354c6b382412331030e0548207017a022c40f882b10660f7c1ee8785139635c413784ed026e030a076c08b0afa02f2064c0bd0116207c415883301520f7c1ee829f0f0a0b8478c9263040e1eec3e0826d026635d2045c451004601ac04540a795822b5c17b8b59066a50d44a0924f2a4a547c2c08659041e293a045c08b017a0f7c1ed80a701fe07e406487a50f3a04643ad87450e9a03b208cc1f9015202f413e943f0519032607f80c9014e06d404580a9017a5d1c08c875b04fa0dac0a3814b0cea1d2434d884306660d8c054814f10e22b9c55881e705f2594a0a7c0a9017a1ff45788b4b09222b120a5c0a90eb61f5c13e414795ca21c45a14119817a07e41ef83d907b61d143a5874d111e190c076c66b023207dc07641198e9a07e4017802303b606ec73e40ff814e06d404580a9017a03fcba3854114ba247c08c40ff8192029c04580a9017a0f7c017802307b61e9c3d2879d0f5203fc5768adf15ca2974558851f0d3e29ec0ef8ae7037e5d145018e7d06661d343a4884281ff02f43ce80a7011603fc26681198eb61d3430040ff88be00bc05394730115032605e845f005e067406440f381522b8c13780bd01e603fc447925681ff02a45718b3305160d7ca9489ba81e71e943ce8b2b16660d7c5998685242a2a1206ac0a915c60bdc0da826f017a0f7c1ee974716720dbc06a87850fe22b3c19a839f128a246c07f80f30eb609f4913836b14ca2cac0de96ee81ff1bfc5429145165503ce0da974716720dbc13783df07b20f6c43287450e9a223c321866b16662cac1808b2c81ab2b8c13783df07b21efc3dd825d165a2ccc3ad83030e961d341d38643128a2cac4fc827e819302a457180a7011602f4014845700ee29240c1836d24921fc406a8573050e03243d4835926aa0e82064ca65150a06d41ef802f00460f7455c81d7037203246a287870f09035605e80a915c629241b68183034a06249318b0f15721e6c54280c985ee09bc1ef83d906820e7c4a2891b228a0abc59581b30f4a4c1a053c0a915d6022c06a826f1396032c3ad80a901920f7405e83df1f7e20847e187f115aa022c06a826f1396032c3ad80a907ba02f41ef8fbf10422cc40c680a71d3e0b2c4a08b55249e5494075c5bb1d41029e04580d504de272c065875b015203241ee80bd07be3efc4108fc30fe22cc40c681ed11561e7419a80a681ab2cc405e808b04de272c1ee80cb0eb60f7c0548fbf104203243f591b901d6035458a40eb817a022c13789cb2e8e1ea41ee80cb0eb60f7c0548fbf104203243f591b908ba008c22b802d01d6169c079814b13c2031a079c45d08ae169c05489e1034903ae22b83dd011609bc4e580cb0eb602f41ef80a91f7e208443e83db023206940799391262e0954657829503e2085428c84ff01d503ce1ec83dd07b603cc28384330a3203ae2948ed081ab02f4045826f13965d1c3d483dd01961d6c1ef80a91f7e208406487eb237221f4014838f01aa218c87f83d9004600b41ed85890322031c29684330a322edc86c40d5817a022c13789cb2e8e1ea41ee80cb0eb60f7c0548fbf104203243f591b901aa051c0b6858881ab008c016819102c223e2068c0a915d5032e05480bd065a053c07f40c9815202f47df881c811702a405e80d50eb6022c7df80c90dca0812064c0d50eb602a40458fbf0192079405e83df07ba0ec2061ce9f1d0a0f6404780891a963d14785881d0005029e55f9263018631345198b15014e148407540c9815203543ad808b1f7e02f422f83df07b200bc1ee82b10642208440e80c90f520b8a064c08b01aa0ac41ee80a90eb63efc05e83df07b20c844108e85151a0d0455f408b81aa1d6c04580bd08be0f7c01783db036a223c43f831501961a7c064819301a208aa104c18905fa52c43e6878d1569034605480bd08ba0f7422b838706b606942d58e850312450c1be834115822b1455a8a4101a22ada0c9c0a9017a11741ee845724920e1c0d285ab0312450c140837c819305f405480bd0f520d8c931830d28c6030c0d28f1903a20e1c05381ed041203243b9819284133a141048ad715a22b4c180c3030c3609fa104c33721d22a4454083010c363e5a0f6c36f06d22b6a064c17d050209ec5488a81143e29d4a1e81ed293e032417940cb817a022c054845f005e032c931819d0349032e05e83df07b200bc01181d7019606dc3d28360819702f410480ca86fb2a4454b8a81147a2a0c068c30301e1032e06a80cb01a200bc01181d70eb602f4447802908ae0df43f88bd92e490df604593910a5a39da068c08b004600b406880c686e30f7c1ec83618dfe192a068c02908ae0644b9240c3818603420cbc3a70506065a192d70315450c5605e845f005e242c05480d50eb60c543a3838a862b03543ad81e583ca02f422f802f05c70e8411541e5815229ec05e802f00461e943d4882d10522b9455881df0d0e3ce45d381bf046e3cba06ac0a9017a117c01780d503c909d622f802f017a02a40f2c27d01fe50fc11340ff9afa2baa06ac865015202f422f84510f3a0354913922d065a) (ReplayFast.packedGroup 6 0x50cc91480c50cea17a42c080c9005a00a409f83db137a1d8c0168029144204fa062c0c503f2031c3ae80290c4a02f43f59229036a5d1c01194330176196c2f4802d01160c0c2c0946501932bcc57a8b6b148903160638625005202f43f59229036a5d1c3ae90ed0d8227240628e7c818f189405e83df07b61c7caad82d0818b00a431280bd0fd648a40da97470f5206da061c02d005204fc0f18af2805f18940da80bd0f4a5d1c014836b160e189405e87a5005e1a4c35581b52e8e022c5ac8a7316961e3414181e72e6102a61f1879715922bd414d84ad18b2237447188bd121a180c3048202814f28941f18a2c811702a405e808b0f4e2b7c014813f0f4a2b941f1850a81170f641ed8433018602a43128029004604fc05e8add0116297435580a6811702a40618add018a2b9c31280290046068c57680bd03f20c1c360837103665a8c4878a01078e022a062c0a90c4a00a4011813f017a1a4c053c0a715c9030eb5980a9005e2b94014813f004602f456e80a787c6022e0698ade805f189405e83df17c100b60938022805302f40118895112200bc05387a90192031c014808b06062194061836f018a00b2064c64f07be0f6433a923b086e074432440c5928a27e4014808b060602f4011889510ca1f2c3c680c4818f00a405e8023112a0ac2061c023017a220444a8b54814f008c05e8881112a2d5405e8023112a00a415880a7018600a41b7808b060600bc01180bd112a21941ec83db15aa031c1d3894513f208649e040c783060e1c52640c3804602f444a8abe814f00a41b7808b005e193c01180bd112222544328abf06060f7c1ec8335137649cc4a28675086e246c3d28649036654ea045c023017a224444a8b4e805f008c05e8891112a2d3c0148023017a220444a886507be0f6c5a28b5502f60dbc33a802f157e4f044fa89f71402493c48c91ff0116029c15082e515aa19cc3f49546814f02f40118895157e1efc01483df07ba1e143d28b3d228a2a32045c029004602f4440889516aa0dbc43280a90fc21fc44268ad50e1e26ec28b8178805f02f40118895110205ec33a802916aa0dbc3df830310ca02a41ef83dd07b60a7c3d487850fc2207c01789f51402493c8ff884d005a1c3c8a581ee805f0f643e5878d233a2c52016c3a7030e498c5194029804602f444a80d0804702a405e802900461d6c016888f15da02a401480230eb602f4045881f10562b8c22e83df07ba115c0da887f0f0a1f049488ae103fe0322011c0a7015200a404580bd07be0f74432825d027e00b40da8827004609f457687eb2e8e50fc90387a70f522a745728adf06be2ac41f18add005e030c52e8685037a43aa061c0290152219409f80bd005a06d4011827d2e8e1e9c56f83df011609741ee88270fd6481c57283e315ba1ea45588aed06be50fc54e80a707b61a7c35b8ae72e8a07a4a2589f5137e514c387874e805f2b9457683df07b609bc13c8a5d0d3e1adc57387512e8a17cc0f4870f2b96512a011c02d10ca008a016c02901a1008e0548029017a489c52e81d51446008c05387b115ca022c017802d0afa03bc56f8ab103ba031c8fa40a78052022c05480bd08be11441ef8457105e20d43ad813f030a09745768f652a8206d43be974f02f100a6228802300d60f7c22f808b0152029c12e845708a202f4061839713963d940658333005e00a406a80ed01e209f4a1f8079045a0e1c6e38121063221e42b940f1811602f40178023244e1ec40ee8c4d0266357a076c3df08be022c05480a704ba115c22880bd01860e5c4e58f65066621941ee80f104ea43f43ce872d0f0a4b2c3f8834114f103561ef845f011602a4053825d08ae114405e80c3072e272c7b280cb066621940768d8101e2035413e8457005202f4a1f8079027e117c017822d07121d0cb6885a281ab0f7c22f808b0152029c12e845708a202f40618399072e272c7b280cb06660f743ce872d0f0a4b2c3f883350abe0352078d5150f3103b61ef845f011602a4053825d08ae114405e80c3072e272c7b280cb10ca00bc01180ed21da5d1c6cc827c81db029c06183971396150406540c3814e219409f80a904ba022c05e83df07ba15f40618207073a06340c192630efa2ae4524882701960e1c7428acf01e6150453240c3814e219409f80a904ba022c05e845f08a20f7c1ee845707b6030c41380cb1eca3aa40768e8501e2409c07f8f23235e404c30b8d8081ff4b6474f40f19d52022c05e8865027e00bc0118137026603d40788c4d244e1ec4396891f03ba4b2c31b81bd1e6103c67548865027e03d404580bd026e02a401780230f3209f43f5920717ba182c30b8f4911fe3cc2076c0a7015202f4189827b244e09f4a1f8aa510f22aaa061c08b0efa35c409b81392e9a3a7a053c08b017a0f7c1ee875b1056207c06187850afa029a064c5131b99030e04580bd1066272c13784ed2e823a7c09b89ce814f1d6c06180c9017a117422b87c105e20bb43dd87bd252203b40538ab9161e2ce458e8b3305ee52c407889f5149224bc1c38191159e05d419a971e814f02a43ad8fbf0f7a1eec3e080c30192022c2ae80bd031a029c181820913fe28044d791ff0bb6177c25480ff16520c9457a836f0756065a07fc18d2e06160c2c28aaf160e294c1d5838714e607b414183a6814f117422b92910f7a))) (q (ReplayFast.packedGroup 6 0x574cb668253004e0a4c03c8075076e565c0af936887b718c43a4826f13960f0c87a81971f7e4fea0b6c25f02da1d921ecc4211d190f262e08ee8878f554427f854b0afd0d7e4dc835f08890efe2779506832712940c983bf08710f1623384651d690efe8a891630c723d541fd420f8dbe083a1ddc2c917790ec625082290dbe06d21d5c0450db24b9423e863107f60c1c38583cf266104469eb80210db2044498243a7a51e380a1d1c2550dbe4b0a1d0d22f26150e7e2e780cc871700ec11782ab1e0208bc15592c687131eb4a5543878e9a4fe21c1c6df04aa4a2a1c0c1ab03110dfe80294ed0b9a3a141dd8e9886fb1b6418e95ee86f31b6418e8d7a86e309547fd8dc70e610dbe94c8e1486db27cc707436189420d821b5c55303fd0da620d8e0486c71d148aa43618aa61b740ff435f829a21242c84127894a1b4c39d9499024d0d6636c918a86931b4c99241818da61cec0c084a529310cde6fc80131c3d0c9e2408326865b0c1474c83991d090c9e022863125a90c969cf8de286170c2c1604015802a271a190c23d0e210c666fd81291c050c5670980131e050c0e250821506050c4e241814f26890c3625c84c525423762183c4832bd10c161ca95be86071284a4c917b03fd0c0611782ab10160d3a17ec8310e8e1c2217cc06527d50bde214932285e300e40f842ed847e052a07fc47925a618fc26a93fb0e16208c07f42e5a37e1622171c7bf0f761b02011c0231ac10ac6011904281c3008c07042af804635e2150c023201d0a7e011840e8517008cafc428580464dfa141c0230b2909fe0118c1484fb008c682427b8046195a13ac02326a109b6011872884bb008c269424980464f4a114c023256d086601193e0842b008c3f6420f8046508a104c0232799081e0119178840b008c8c142038046453a0ffc02308c502d601180b48063008c01841f7864e09941144147a0b6415a051c0a329c5049e011873b0da611fc807814725521db432f8f9f0bf903360fb80cd0b1246fc093411990a604620fbc0cd2e3507c62608ca10135071e7be8f2101123c1a066ce5b233e03320a5c46922b903360a581e71cb2119420d80cd090204f40a091af1c36395c72982ab038e399c11e86172cc245fc73481a72179071e24091af02824f5c010812b0db24c22088d3bd0ed61de497a40cd883601441e9848d00c63984066813b1c3600f4990894f0222399c0948e370a7a0c5c04a966f0d8e4b0c12a8e68822304ec70d8e6108360f4c24181291c6e0c5c0dd86c7209a57aa066c41b08ca395c0668e671022071c70d84cb26424014b89894f12aa07bc71b8e6312b6461c72985551f7215b48d7897f09de16c422781110b4d071e1e9841b1cae0334733846500c601040358455024607bc71b8e530a7a4a648e18e6904860bec07d820d1cc623344ae85b12919033620d84651a0e09bc24191b127ae394c01980210082386c26593210556255c4a78955012e241449d88cb12b623648c394871f7202c464c80cd002a39ac3a586d9267608acb75870904860c7c2ff87fd29460d240e3836d2329052e0a58dfc83df20440f6c23d1f95079e0a581e283cb14dc69c41e39bfa022472a41dd8bfe07561099680837b10844b041bb883659320dcd3a3016106de2a89230836b1fe4115414ba51e467c0a58e59031a000a0d6c5370b6a15a20a5d19f02961b940018e588297052c02293d71ccd052e0a5848323621b6418e93d71caa39a472d8e591ca64cec115804108ca106c1328e1b035a39940da8e61025605049748bfb1cae1dac3858709045e0aac0bd41b58046119499084cb29aa25548d58e6b230e25d43a3942126be128c731409b88ce026a0d6c03f27bd068e26085c70599067629b85b51a39065e3a39326832711e42b883f4800b266446b8004831b099c18e933a83131b646bd41858a6e16d4166418180461b4c241900f0e76129460a81472552197c82593272dea18820bdc6a905922fc20bcc0232ded05b63df93da829f43fc00e84a50e8631d40358455293104b609694a48297000c817414780461b4c252847f289a4cca09fc81108d21bd421e96b0825b11ec31f91090426430a093cf111cd10466250816a81ff076c0ec81ad0f5e1e12079c6d9045903c63d7830d058d03be0f8869923e503b60118d8681d716c43a5882f17ca1b94684847f0c7e18a431d8631201615fc26e84d507de4fec9dc9511059203bc2548c4f01da03ac75240ed99820d0c19e8c7918ca0efc3fb80ec81df2f9409683bf10a203b63ee88a281ab235cb1f40b38f5624e2057c427095500160598005015d034e18681d12b6d034643e91cc8197008c641964b10bd032623c84a3196d031e0a68a12818b1b7c8ba40c387a614dc89240bd86f2092205dc05b265e127c12188af082d02a611e8d82814f1e2418187cb142254b2045d4d31ccd00bea8a8131182500b60448e06805356d43a38c3880470f7c1ee83db017a008c014813f0c4a06d4045802d005e1eec402879d2b36489c1b591770f0a5d1c06182df05ea1f843f88949050a029c28187b50506061c05d8af515f6143c05440bb8052078c09f402f817a008c2bd875d005204fc01781e3160500be016875d011600a409f875b10de02ec4a48b1b030200ba05dc08b060600b43ae8625036a00a401180bd0fd602eca1f85972e8e) (q (ReplayFast.packedGroup 6 0x16247058437085a11ec24e86e51a121b4c460897318ce385c82683a08c9311ec23582851c1637ec2e385890c9232ec4cf88c9086f53d421b8e028c931ff498f46378e7e18dc321c5c71c1518de214846b011a37f41f086751c1610ec2608d171bf6046c2728c9486ef189c8c98627023207cc0418e112baa38147dd83768c4f58c40f944eb811e3a4a08cc1191bd90efe24e84eb077e105a2c8c4ef0b151436424947f0b1d04660f996310232464a1d0c47b0da61cfca4c816b1ff657a42868dc6823307cc2c88def1bae0e846f28965091a189c01f873f08ce0bdc8d58975282e04646fb43a1893a1b4c39f94990dca342423d83a08c3b14f42d1459183e618746f289650b12375c2c88627aac637c22c8cde5007e123423382f7235625d4a0b85911bed187630e85888c4710b46f5461d83e657546f8847b0b6a160439f86d30b2237dc6f587c72d7a17a466e41f38c4618740f9802306e3023c74441f38da61cfc3728d09004607cc76483710c4b023406641f38dee19d40f946238046379a30ec0230c3747246f346199a7e01da304c037098a0352074c0e92519180623686008c07021c06641a3884e068a300d28d133632d22d2c4cb180110ae21585a48beb14f42608d3a8bbf1cfc7fd91f102d510de1db84368b230f0c21bc73f2b0d081e1558206831b12242468fb68047164421b8023031a160a011c3fd0b22008c37b81f383e65b322c8c4370b12177c2c885f38b0e38222c8c4370b2216222efc3fd019a02442c882ee8bbb08ec2d245db92ea319a2e8d26118cd16be265803d059915ce29e8d38886f15cc21b45ab9a4e34540478cf88a33023c73645118a2237c221bc4372326121609a84830da60c74242933b0e4a047428c443780460ff421b42d98da6128416c81fe898753d48c492c883f707040e481fb126912ee26184bb12cd035615594f505a6035446145a58c225b622d1c467101653f4a0b42cf83fa08bc15582ce830b023c6f24023804616440c282e50045061639d8585030916768028df8830b008c96b818483cf53d48c481ac830b079c36980230e7609bc4e58371030a19d41b483779bae14fc70241e78da6008c39d826f13960dc40c28e08804706141fe83770b0616749eb813b028204a4022802303ce024474785cf1c3e38ec0dd8e868047160c7048e271da6008c758459d86ee160c0c283fd0b3a079c0488f2b1c0116761bb8583030a3cac70445839ada5c6c6af80911bd114b670f808f1bb10dde39d857306ed134e13389b92652371c95943778b0a464a103cf01016106160c291b100da4a648c941858e760ff41038087019a161410383fd010e03341bb811f0a5a081c041818525ae37920c2c377040e0ff404380cd0106046c6ef803f1bc6119420d8dd9024237b4265932112aa461c64c8df713e606146f743778a5a081c1fe8087019a020c39d86d30b0654441db8ded06ee376c2338de509a653b42cdc1311bb1160e2c1852d840e0ff404380cd0e7614b42c2c135090914b68ea82078e761b4c10385850b0e09bca8889cb06ee166c241813b26164c7c71381290c5e188c1818ed32bae14b4758459b8b0a165e03685888b0b081c39d85850b2b0954a3c4585840e01b409a9192840f081c2c28591ad6a4f5a2c2c5850b0f3a2c0428e5c8b0b081c39d8485823a0de2222d5a321450de62418378840f01b42c490a9090a081c96b8f4a840f081c08d8584840f12142228e9f0da6161473a8eb11da6389c11d847b1da2081cb2c8ed48b0b160c8544485890a37a22c1c3fd01dd12161f08485215111160368589215204841fe8444890b01b433a84850a7d0c061cb880b256a24f41804371894a52643b240ef8e7e09541b88ffb1b8e05ac88980ef20691216a2c8eb088b300dc01a8fdc888b11fc39f86d32bd2121412a84590c5e188c076931f1ff6111412a80ef9e7e03bc1474575a6ca24f4a7445738da6417a2b8c36124624c022afc1411e5513a63d595f109d103a68be80e8833f05640cf44598e761164a4d873b08fe1b4c114873313224ec22a9cdc11b7e1e122a0c1351d3d14b6265873b284e4c043fe85ff18010a862db8f6a80471cec36984a52932120c15084cb08da348c7218e5d012a4b0476a80230aa214a691883068a47172465d4519836a07fa28bd5b50a275a9c2ad876f0c9114460fe8dde85070a0c065438b91aa24041c5450da77607fa285c50b1d3d14262848ed68a170cb4b4e901a8a133a2c0fe8e748a0711e40258192881310642048ce489ff090411c8e8489db18fc23d84912211089e1db81ab04a655fc7eb8f8f044e137e108845b261d117e9bd94a522190a76345829d08bd135e26f84d689d71b4c39e872e814306ac37195c9014200c21a4c47f0e7a0d2226ec53d20d9134e1fe91c6899f135496944cd88ca119c7a6436b8dae0daa248d33f009618cc0d586d903b61adca8c4463aaa2334a0f5c53d03d5117e3e487c5206d11762e98c52836311fc369873f04aa57a499d931f224e1e940f981b10889115e23d882f0bce58345f293fd0e1111468808f590bf5111612a8ffb060624a221bc73f04aa42f47fd829303e60eb41e18caf0e6212843fb885e881f15249f495c5094636149a5825b2ce50f6e2f383da8803007483743ff847a0a8a1f1d14121850f7e70896c11de905b63a1816c87bb) (ReplayFast.packedGroup 6 0x33b408f83ba8c6f0edc40b41d3826a074c09a91930f7a1eec1db862999da35520e9d1930e0a18acacb8023076e46b440b81cd839a08448a395a903a60384b414627a50e076402392088aaf15742ab462388da32d2249c42109250bc621382f0876308641d840af88ca02ba0f8c42703e10c5e0328316877f463c1df462188ea4d9226ec47309b90bde23282f688c311fc69a40b38f8202ca0dac4610369029e43780a68bef15449cd45df88da36422eccbe51eb5170e3878ce68b3f11e465b457188de3dda18bc3d1062d157e01193488ab310bc9ab45298086353228cc4692c0d145e031892c888f12042234513a0721b8227ad6051d5d13ae0af858289cf186c76044cdab3a4804a2844b5819a40ca1a1c397068512ce20c933f175d02e605c84b3282a53ca259ccad1956219c6544485a3f2340c07e44378afe324ca9143bfa3f246840ec436596d2309460e402d805a0efc21b961d20810ca6412832906c90d1e66e834719bd103601e80391bb100b6016840d209110de2e285b7207d0efe2ec905b0b82414a1ddc58903e63bcc7588ff72dc240321d0d0db0b6e43721b0cd931db904666708cdf10d63212011c023236204621a4c01f2be90d1e4338ce082330464011933523250d0e6308c43067a323a19acc0317ee0cd46044303896a00c2065c38f01950b663e095e685430a84b558c6a85430a841a1833d18bd0a8661e83391881071e0e38f7d01223c22142c4eb1be10a0e7b082a11ec5092623584cc842b338466e886f190907ce4888df681fb03f45f684f5188a0cec63141ad84224e141014147828e06b462a8341190d06b61a383451881051e5fb8c270686302208cd299004503f61c88c3f17d903bea7b8588805b44e40a34023805a008c760811901de050408c828501df04642419373093a00b436980ef0e76198c3109225035a04ec95693010a324df4141862f0a52154496784e701fa36fc35689e8835b04640778993035906c697283ba81d31844074418d8c221802077c119031a00b407781b1026a17ca0d8c4b30232063409a909f00b606c42419373093a1b4c4c981f30a2e1c1c894807900ee186439082df01be5a0a0f9d09f0232120c9b983610aa20d220d8c119025206361d0802d01de046424285f281df046413789cb01de10dc1818181803a4f5a077c11904de272c241849d263e0854985937303e603bc8cf851281df046413789cb09064c2c98f87a5093a1b4c39f949925ce4dca016c18d023200b43728d0903020b640118e07077e1b4c39d9511025603ba016c2d9031a008c0d88e89049200b216cc119031a050408c818d050b1b4c897848326e615342419304849304642af818c835b0b64124418d8dca342408c8483004606b409d92ad031a0a1429485591d8a38947678e410b9a0c4c2adcbaf2c9a3aba2acc1190dca34240d6818d0a52120c36984a103fe15441b084b3026a4f5c00e830303c6427c1a4c7770692199cb0688370f090c0e24186d3094207fc39f931f106e0c0c333970b1f81155e2e795ea8a53120c36984a103fe154439d94990ae112ce08c8313808a4f5a0c6c1ad0dca342408c8023026a12cc0c680cd0626588a259c119035a04a49eb801d233e04d495684830da612749b984370a32145c383870b104a156c25984170e424cbc0f14519893a1b4c39d86632b9910de24e92ad0bbd06b63728d090232008c0d683a1031a07cc70383bf81123a220c6c483031a3b147038ec708ce018c04480870a6e16d474480cd0e7e467c0978eaf1b2238920f9c4830da612840ff83610e7e52640f9424989064dcc24e86d30cc60924310802717610b6624193730aae156424e86d30e76526429441ad874206b408c848503c70bbc04881e283e70b640f943a19e5604621bbd27d0b6a170a1a4c05b093a4cbc5ca87212c31092624e86630c42105c3fa859e83e71c1c909960c835b04642419373093a1b9468486d304de1cfca4c87072c1a1e9410a884105b201ac8cf801d035a120c0358033003a467c3728d09093a1b4ca4c82d90e0e4dccb0687a50ffa14d43879339023a17dc0f98c51010e39820f9c49d082a106436981e103e636d44ca8eb712d612241df41f388ce15a40f0c5cf2d1506b62ad851309665a1a093c46703590466093811900463b02093c1e12326558c09341e1824e099c901412784fe127439f8255195e19a4ad741198046046473981191bbe04640f98518823304643728d09004607846f38249024e4722124c02303c2379c1b881e1023206c63728d090361078608c86e51a12078424e86d30491078613f81e11be2188c0f086e51a120464697849d06920e846f2434983c20464a7b8dd7091a37c4232803f05ee46ac4ba91271bee12ac2e98dea83c3127408c86e51a121b4c0f082498e76198c124862083c3078413fd631232507860f094f71faa10b492e41e1ac62464cb18846b023212743728d090da61cfc697949903c209fc8e980831c0638141a494f51c2e23044b98c6683c334bc01b846b0a7e020c17b8e0303c22562124d22504910d261a4863b0c52402c40a418f9076063a124c6d30e76526423f81ff049226441a44119804604647398ddf0a32377c0f9d4f7049504660f9811906ee1c3c047808318a2016c70643778c4e464c08c808306ee189c08c846b03e618dc70286491c1e)))) (q (q (ReplayFast.packedGroup 6 0x1b4a0683de85870f7485a4283814607dc09a8dee83ef023c06980a30c56122c1ee90b3212e0bc485740a3814604840fb40a383ee11fc2c880a310ca008c14190d11d3e0e0416181f708fe18ac42580a30b223a7c1cb838119223a7c09b81331e6a3c74155830b18b90a0e0fb847f0c561644051884b10ca008c1418e9f046a1212161c861262e59dc42d921f05b60b0a141d0d103ef07dc2c281d283ef1644051828303ee18ac42583430b0a3d821a1ce9f0b6e543450c899726c90a0e0fb80a30c56034c09a88650506212c20f41f78c56164405180d3074207dc74f823527323b4a161c76b05860d0a0fbc84b10ca008c1ad86d903ee21846178231210256741a9862719c10d6e4258865004616dc326435386a60d6c648887719e10e8631585910146212c86d83a10cae3a7ca868621132e286232bc62b0b22212c06988650046193636c81f710c23384617862783420a04648441f80461b640fb8861083d187eaeb8543200d164605180d307ba3a2a18dd45f2cb90b56afb90ca8147034c432802301460b544309677243e54bc0b2913d28b610ccb028cbf198221d463c42d58c9a028c232862b1096034c32b85c1092a016c24f8079048607442558419172a104c1a8820483a3127c02d85c1092a212c4bc897129be278c4b5864f2206105c22585908147028c04785851bc9028e31580d310ca008c05181d108ca00fc16a847f0c4e187c43087f3243e54bc0b28703227a17fc18d86588c3f11fc01f84650b82212c67094dd0c3e319c4b9895107d217fc36c857b0e05187e20d861e8cb3564c6334657ac0a10cc66142d58146074401f846501a6219401182d50cae2184a978165227a0c6c633897317a6194a16ac5c101a6219401186572cee487ca978653052a48b416a46578cb618aa0e8c0d307ba3a1a078d52f265d028e01181d10146195c73688651cde377c2418ba501e1195e0e880d323620f746f0465390c2487ca978165077601ea051c1d10c56034c01181351bbe04d43728d09014637820e8c0d30ca6074432c83dd1cd912165d28c2e877f046c71d41d1877e034c315865303a20f7432b906683a3189c742862b01a62194011865b10c24c5cb3b885b243e54bc17481650ed61de4a5d870501fa44f433684851d26074421a8bd68cb717044258865083d0efe32983bf1ce2196623f812107010efe329802310ca034c315884b0b820f7484a83bf1d09195e24a82f120c9028e432947901465034a9787bf213e34dc6758d1e8ca704e4326c62b0b82212c43280230bd2192e2188ce10722487ca2d940e8c5718ac25946498b7a446231ed59f2312188a315c62b00461614101c08f1be9028ea3c825b04ae0edc14b8f472b524c3c02b93132b2e080c41280a28c57008c74b862787ba034a2e8c8612a5e55f2266c5ff060d034e2c280d2869f21c4434834e88633384b3b8c8481a7464c2c280d2883f17a467042e18a6e177a078c5c11d02212c6708c2f03423244170834519e1034e20f8de9083e03c40698de51bde00fc232847f12ca441463340d3883e219413789cb01a6377a20fc0f110ca09bc4e580d3083e10c473a8ed51c1204e40998e271d3e08ec238936f2d7512ce0118eda88633ac420fc41f214e19d47d2853e883f008c432826f1396034c07890a708fe107c8e9803908d610c417b8fd48863008c73e84291d02212c21d8cc2883f1fcc42d921f272d070e98b952f03850efe40585e919be487c67042e1985e0a5c1708c9085ef10a42e882f686cb00dc11d938e81e303c46f480f11daa3b4c0788eb110ca09bc4e580d31cea38241b28e9f0b6e047c721815b2cba04c471340f181e237946f6886504de272c0698ddf007e008c7b781f11bd50b861a0946318b903c643290c704de272c0698023010637fc70a8e051c1e383442583650c520edc0418e0d1c0a09bc4e580d31bfe008ca3c88172a5e30bc0988df905c2132c0df8cd101e231721b2c23b27310b562f4940e81a746c4069424985aa0d9210acc690676314a0e6c215039a21e44388cee839b0854648886d1919034e8c980d30492073441d81ab0db204849de43ad99f2020c68042498c66084ca22968d2dba189a0e6c3ad01a60efc0e6804704920edc2664249ac3648ac0118248882b10a46f843bf875a034c1df83b7243636a40ec43bf839a034c011829723da092690f8248875b034c31e959d0fe20d6c42042e18106383c7068df91c0a14dc3004291907618fc96984d524b64c4c374910d05c20b6478c944e8493036c2f4821481a752ec06941d38de62e441248f4a81a7034c23f959081a746c401180d313621c142ff863f09ce074c0f99131225a3f147b590e50caa01443798039083e4bca0e9c0d303a61c14011863d1a0659dc382863f086212cc65f8cc310ce33020e9d1b123260efc01182932a5e33b40e6c1f31db9034e8d895970e0a18fc069843b2715034e382862b2b2e034c0e98023052246a41d681cc8523464c382862b0c7e565c01180d3077a0eb49c2843b082a515c14846299d3e4f9470140d381a61eec3de86288c6f218442d82db0ed61f621ddc44f2b41034e8c987050c7a18acacb81d300460a5c108924d01a6073417583bb19da478c14943bb9d5a03f41c2829283a704e409a81d323261c1401181350c7a18fc09883b7175e46b44308637249a) (q (ReplayFast.packedGroup 6 0x4bb481e429184de1e0c148431380460a5a08cc2e1109600b4175847b10ca008c08c8ba503050b8601682eb013e21940118313243e1924011919f1ed209bc3c180a307220b82189c09f004600b417591190b7a074a175c86501b6008c0e6884b052d046601680230231073604f84b28147219405181cc85c3008c6e4883b1d3e20d41709085047623841aa8c0885c311ec31f84cf26c10466382863b08f621945d281191a060d1a161cbd72229060e4328cf110ee21cc64882eb19dd027e04f81830af60b0a0c1c02d0046219404f921f03061704670884b233e080a0d0c559116a127c9c6409f805a11ec04f86311025027e0c185c110ca008c04f884b052e06842f7813705850686011829710ca17bc0118297065a0b840d08312865b008c16182968627464c1428865004633b4430952f0ca60ba49979315058e170c32a8c8910ea33a2163c3711bcd027e0c185c110ca008c04f82c7079617bc08c42c78b82060c4328023062604dc2f482c68627008c101409f805a027c14dc3130b05027e04f90d10585080e1018e96813f00b44328023052e046442483b5013e0d1a0e9c86519be0a5c08c886705d633720c1c5c1005a2194011829b03a608542f78ce11096060a0e9c29b0b82219401181d3109617bc14b41d38536074a175d67f1a0618ecaf2429b805a4b5c14d884b0b82008c14b82eb0af60a6c425802310ca17042f4829685d700b423d886500462e9416182e1034233b2170c02d08f62194011955d231e5af43ef87d727de0eec1f982df05ba1dbc00e84390a0212dc20b429790ca3384b3b921f052d0b1e43281192cee46941a3411990ca0462161c8650bd10a6e0168023233e0f74147411982320a5e31b940e851f37d40418e14842b1fcc90f8a0883a700b40118183a33e03c60e98df4814747b414b409f9a0648ac31d8704805b055c016812b21a20de2016c09f01462194011802d0bda055c0788ed5090621940c1812302523a941cc8c85042a337c4058eea842b308c90d82150fe2484caf44183a7b2120c75b8ef9165e3bac24596010bbe38b20abc09f1daa027c6f7808d01e3028c731809f8146219404f80f102ae060c147814107962194196847f10ca008c5d28edb10963242147c1830146160a0e3c49f0409060e04f80f10146219401185c50966212c2f7818282af03c404f8157014621942f6886500463a7c1cc85c5038e12ca0abc0a310ca17b407885c5013e008c0ab828f0536212c16380a302ae160a14dc5c50046447c8558d5b0a6e008c09d8ff5099a1802147c5c510ca4244871839d038f212c2184157814621942f680f10b8a027c0118157030721942188ce10722487ca97940f1b2e0a3a0abc84b1db503c6051809f205621940119047109603c40c1847f02ad060e2de903c81e3008c823884b10ca00b42f680f1086233842e8850a81e340fc29b88650bda00b40119047092a212c0788483174a2cdc24193d70082177c7ed40f18046411c0788013232e12d2078c1771e4d027e04f809101e2120c2e080a310ca008c06681831096071c24f915f03ef1fcc42d87f503fd071e0c1884b014603c404f826f0b82219401181c70bda05040fb83971efd07de13783cb09062e9464841c7890621941614183814603c404f826f0b8221940119031030605041e59029072e17bc64241838912008c82a91b1202e00fc0f8905081e3027c0518023012212242e080cd01e236bc0478f2d01a602bc79440f184de071a04fc0a3013e03c40fb81830536170443281410bde0b8214dc023204611fc4328ba50535060e43280231e863c84425818283ef0bac94780a3013e0bac0fb83298026465c6f342eb81e211fc2e080a310ca008c5d281e91096457a14dc5c11096111c67041838bde1704432818283ef008c6fa40f1813e17040518865004617b40fb82eb01e20a6c1948e9685c30f2c1968c848537008c14d902281e3170443280f10652170459784891bea120c9eb80411de20b8471940f18b82219406696f9109603c467042eb8b8221941758ebd0653212c0c1cce1086221841c7818317710bae43290311e4a212c163c48305872e9467041f78b8221940f4884b0c9507a673480871c29027e051809f03ee07a214dc4890b82033406980af203907de01181d3011a12242e080cd01a602bc72f40d3893e016c42584890b82034a0f4c0a3033f023472c40d392e20744a6f896b0486193c89e9491082d027e04f80a301a6212c23f85c110ca055e0118ba522bd027e2e080a310ca008c2f681f7109633842188861262e59dc42d921f2a5e0bac1748367071e31a4a07877b0ef2337c61b8bb9053618dc19c809f227a033428386730736055c0aa8cd319b654c43dc81e92c6d027e2e0884b19c20e3c5dc87f50f7a019c4e781c72bb2027c0cf8283811a37f204fc7790ed60b6c7d99617013e0b1c19441f78146008c0e9c08d1cd1034e011808d1d05028e0518ed503a6028c06981371bdd034e05180d3011e0f7474841d38146034c4328283023a074c0fb90dd223a3d8c01c811f1d4a202c1ee90a5046a01a4462918702363fcc26580db0ad907de141811d014607dc6f7428381463b5405180d300460a0c16185851bdd0b0e0478ea51d6e0b0c1a9834307ba42ca1a9c3dd20010d0e40585cd2c2a32ec11d91871cf625dc25e84291d22) (ReplayFast.packedGroup 6 0x13fc74391931d1e14dc40885b5298e26744ca899f24d2256c4648e8d2c9e01a474b80011b7a3a241ec935281c303847454199898a0792070c4891d0a464c74782850a6e16d4a6380e1132a1064211896b2a0a0b1a080c03d012a2d8c78789f081c32044093400b8202002c070869d03310386070813706850666080800b1d6104060709729000604040cc821b027a37e42588e0a84e338e4b2a8e8083330224080c0030be6038400181372325038600580e11d7609c4070c00b068e3ad41a3827300161a740808273043616d41a380e1001604d45d08e9b023a38fc26e899d24d24a6c98d8ebc820309cc1a3800b0d3a086c1398347001656940708ba11d7e39c4119819902010a7e20c94208333047471f80651a32346c29b85b509120a7c75e86c905a63abc24f805b265e2e54894916f04c205340b1884924de4a043ea8eb3263222940cc87fd0dea504c4e68b4d146225ac28d958e85a70f4c503820c820308740808e7105a63ae21a3c27300060d1c1a980911f090d4e1a3800304e6086c0708089025e3dd42588fc6868f09cc10d81cf000602247054273801609cc758429f823a04d426942738006111400185f304e6086c00180e10a6e3b442d9897f063e04bc08e8e27293a540a14cc29913364c82139c0031c1203840058347053e3a7c0058353025239d410d853700c6125c13984970a6e3b6c7688e430dbe198c24e84c10b66056c397850d27890d4e73a82330866581460b429f843639d414f8ed0868f142410e81012da22f7a14fc4c1278a266c14f40e1801603840c280e10436000c04780891e2a073c789434381c2002c04797291bc9038600597291d61002e8cf80e100160c260478df2852f1da43ba42159c2218346ff400ba33e160c005836083272534184400b81c211a410d8193011e464c6f585bb042a379c1e9842109e252844b8895b12d64d4c027800b052e14dc2a18ded067704846ed42158b76023c2448b95265e016c0af82431bb601942a18215085e36f468595050406193c4d489e32c590856047821d0a220a14535842d041a4ca4101419381c211a410d804b032618e404791931bd608542dd8de707a6108427894a112e2256c4b59353009e002c14b85371bda179c231906e852f1224106835f040507d62dd85b51dbd064e07084690436064c21c808f2326379c1428deb19ca5a3c2788203193a12949d68f8283270384234821b0912023c8c98285172a37ac216814d02be16eca508ddb12f225c42a189e312d6163427780bb2536080a093d4211f42049a070ced9233e064c0fa82970096038410d42979bd2086c17081f5067604e474f8edd0bce0a5c0d58d231a4e04cc7138237006a543c46188d7118e49a423b804b00b64a6c0188edb01261b24a478531097204840588e43067a5aba19dc1f504360cec1a18e9f232637a4769853700c208dc175835300123b442d9843d2d260d1a1a9cde929b20d1e94d8eda868737a46938d231da608e48c9805b1da2596471380a18096028219dc21b032607d402580e19d8210e40a18ed109e2038464e43398832101a14bc0811c1107d60c982e1052e07d410e850917850a5e0c98509043a0a5c5e1432da1020aac7f840e18a0a06ac07043138ede5742175c47708e63d82170d19f0b050b4e30687d2853f14dc23985b31022158a0c9d19f032507d611b85408327064c0fa9193042b10bc9f182151a1507d60c9842f04360a5c2c191932e820d842d5932f172a4f8c6858dbd048607d4132815f02c656cc327850125021f543bd931910c6179c0cc88a50c3e1ff41698f5f1ed23c7c7b084950d920194239829f25110b4e73a8edb006e535a0c9c21b0b060b4c31c91932e8216ac0258de91d8211dc11c83d305c23b4c23c925b0326389c76d86c905fe5aea170cde9047211dc0308ed10a6e59642d982e11c4e2654a6396ca85a7160c10d836123260a5c6f48ec11cea00dc16996c708ee018417082e9917e543a170ced10b6614dc278848f12d658442c596411db50b4e7688ec109e2123c6f484771cea0a5c71396591da60b4c09c8e9f05560ba4a7a82e1117d0ba626d955105922fd2169c5e7006e17fc31a81391d3e0b2415580d505a653d45fb800f239622fa170cde908ee018483781210042390c2a1936f2c2238242538eda8587039c768429f95fe28c42978b4c852f08cc11c8f3484373a4476a808904363b548cf81d2852313042e394832b09086e75b80031c1d085602581ab053d074e0478dee802b0054b6b41cda0763ada0c1c4dd276e15aa08cc0b1274615aa06bc49d01ae08a206dc47506c9028e04f802d10ca008c05182150232036ca0581cd1096060c41d8e9f19c216f48508fef072e324490d849118ba0aac83f4183909618c450495e50dae1b5426d84d50aa616f467040db90ca036c0118865005a028c10a81cd1096338208cc02d25ae028e04f802d10ca008c05182eb0232212c14b85bd0306487c411883503a608742848be883a7133ca8c86d50aa5060e0118865052e00b423d818310c21fcc42d86370fea0ba416d87030afe18fc98a83ef04360b0a08cc2eb0046028c04f8649004644ac855802d03a620ec74f8397190a0d5466e87c72231028e04f82eb05c2212c08c83130b8a16f4016883b1d3e20d40118865243e028c1aa88e1052254e462e833b18de))) (q (ReplayFast.packedGroup 6 0x8561b78255217a37fc10a81a7051a00dc11f81f922c201a21fcc5891bae12340c983df9be237ac9cf8ddb0732166a171c1e5051e18a40c982e30106384c7088e0b048210b409f42e39bae37c46f5848d085a026c4b9925925320a5e6f98ddf1be2204411e869483cb008c1474071a33e01c20ccce371cbe328c70d407180e2272c0418cfb19fe06642c483b7066615740f28dfb07f20a5c70983df05c637fa1efc6c9011a119c01b823f24fe01a4403880d100222fc0f983df2cdd0fe61fc8070882f00dc11f8f9105d90fe60418e1103ca37ec0cc848b099a37e41cc8e0a87af158470543758b9e0fe2012c025082d0ab62da927a80e3272c0cc83330916157467b8cf31bae37ac0f28ddb0a52376404a84c5194626744ca8999230e278c8b288d712ee51b4938856100e237c414b82e31be6377cb3790cd00760dd41eb83d50fd202c449982ad12cd14a60cc84cd826216221efc3d707aa13320f2c199023e16220ccc5330b1218a40f28529010637ec6fc803529b2384c0cc8e0b19464b5c1ef918712ee15820ccc0830c5237e401a94d91c26122c0cc452983ca18a42a98df308f64b5c29441e58c5214cc24581e5010637e401a94d90a82384a2c8d2d71c21150604181990b22383a0ccc0831bf24b5c70881991c150796314853308ce37640f28df3102237ac2e384c50a8215b20f2c1e51bde164624d85638aaa0aa20f2c5331bb237ac2da848b098a07942168559a5ae37c2299c5890a6618a4408811b0aa60184041824129b237ecb2780092cbd154e6ed8deb0b8e13742a0c99d230e49a44bb83210ac2377c8a98df08a67046c28d86290916119c23d96710a52020c6fd8e0b1c2214f42e3842d0ac234e44b984b911824b4c297d4f51bfd14a624584671bd637c46ed85c7085a158429e861d12e637dc4cb874b0ad21ff4ac845238936082228dce13010637ca286ca0f079d0fb624f805b27c6105c21794570c8e1c9c3bf96a703fe02941f6803089bf574c08b82a8850f13649ce41ad8db2012c31f91c52a320a1c94340a1835655fcae480a129ce00940d642978e9210bc23d88b517d659c43188297003a40d49e193a4899b1d3445e8ae912820b2a221d16b00b10b563a482d4825b04b4221445384a65b34227c02700e90f3e24485b52b1d0b8e1e6845508a618e4109842f05c616b42278ca70f02239c1e784130f5e24e20c9c4cd093a10bc9c58192899b1d0c250842f0fa2198c9c584fd09f62534397922510b2450488786be894f4e7c31441938e8610bc42a8192800b001412c41fb894e133428d810303f63aec8d881350a2107ee25384df099a146c081848b08ce157437286c90a463a6c408850d1ce208f419089cd13a2274cb378903230e00640048a8b152613740978843111e171c711874d151e0aac0fd8eb88a4704d4266451b823a38fa266d28f09990a7e2da8b95029a51b4b3188ed09de25dc14f93e28a23120c088450d825e46bc0d5897f08aa0c7c97492790ed6273429985288a174f5c020814489bf129c9478ebd00463aec26684df1c7e14f409a8e9b10224a647fd8e71063e04bc11e8e23055649b449b834c89bf129c947811d099b381425ac0871cb1129e6f284b5099a3a6c73890a7006e137c75e94d91d76119ca7a808d1cb2129c2828eb889bf46fc85344cd896a02340418e591ce238142668ebb09be14163a483dc89bf133475d91bf1d7a3ae4b668253232e574c0138647191619447578435175e4c5c75b8ebf09a71954ade44cda37e3af401b8467047e01a42458467118225cc75985c701360dc48cb84f4896b12d46f2808d010639648838e04897b1d2410986c5189a332a25ac9cb2b6237940d5957f0106396468d8e05076e094c7eb8f8f09be470a259c84b22dd129e46089730ac23aca17ec6d905f9125e23684830db20c1c38485ff0ffa520c1f544859022118e2368617278a111c4ab844b2c75111e23694672789111620e92ba887b08d411b8f66886308fcb3782e8883f148405844079016148a09fc8110b8e04fa1ddc48d00e6233c25543b582b602547de89ad2729038624480e0874308d411c8ea8873716ec1504399885a0d821c8c42709822e4a1c7c75900461d5a1adc35b270d04fe234813f087a112ca7e84aa86e3121cb9f436788de52fc94642b3900e567c15988c508963f4a1aac35513de44421b2c60b0d920f921b0c5c7098a15ca1afc8c90a2d0c0e20994f106050d6e29580ac86ab0d5426284cb21b10d567f784c11fd1060e40883d30a7a0be4493895d132a060a0ccc42d0b8e06621a9c5b503c90d1e01e81f085a716d429b841b0b5d086e210844107a62e3a070c48d1f9d002e070800b1d290386070919f00160b4c005821b05de3a2a1a1c94f27890b4e0018e86843703848cf821b0016038474582d31d0e09cc29b85b50b5e04bc70f42d3826e3a3a070c0e10b0509ce74384271d190386070813905a609cc234821b01c2002c8c98b951d1e3a340a6815f0a6e38ec098852d18fa51a2169c21b04e60384005813909120b1c74781f51d1a0f6429b81310a5a131469c427380163a2a070c00b04365ca42c18e8b01c23a1c6f09193024211a427f8e3b04e60b1c5ca814d233204cc29642738a8613fc030847908d20f4c94b82030d92584417f89cd0a5a5bf44c740e19bc2038474584691d0a) (q (ReplayFast.packedGroup 6 0x9448e141918bc6152423c849b0b3e0824158857f09f604e441f85a7295a05a40c880d113d1007e21784790936167c10483f51f32007c2fb910e84ff1ff43a6825b8786179c45488ad262e545415040eb8b6220bc3a580eb264e2f949fd83b884371d2c22b41098db25bac96f400d801a3a1c8cf800d0436464c2c196ad001a086c748848904fe3a248c984a504b638ec29e932904ce009c03d934f029a0c7c08488ed12ee0a7a13fc00d04fe086a12dd193094a3dcc2c1421b801a3a1c8cf800d1d2e122c74384671bc201848c9825b1d2a0a5c71d853d0b06086ca598e8901f625cc14fce8d07b2026a10dce971bc2464c74a82971c7614f42c1806108ce3a442da821b0a5a051c74483d32c220e6410689951cda106421185651d2612e42d6421b9d223a5c74a8061043616d4364848b08ce2e540a69275132a137496842979bc23a5c2c1811b023e14b4742803529b1096e0068e872326378474b848b08ce272c2c1825b03f638ec14b852d28060074251847b091634544e582a927960fdc20c83611d190a5ea598e892806013c013801d094611ec1b58d150db2350c1548e6d0aa24f2ca619721026210649558e850bfa53d432792f1117d096e0068e872326378474b848b1d22096c71d829700c2086a14bc5b50b0615749978b95029a058c14b852d2e2a0fb214bd67100e1096e2c18de100c2057c5ca821b9d12086c74641fb8946158a0a3c489053d04b602286d9055e4b9497340f38552045c1a8939301e501c65ca932f093e016c15482612d4e0d449df400d83f601c4006928f001a46fc14b800d025a004c078412d852e00344e58147023e096c15d812d1e060db4b608ef886db34f41b682271d010db601b823f2a1e2314460918712e613e4a1082531e0a108c5ae8efe825b5b041db855d025a3b9a15dc00d13960aecb6083d32c020db47248d331dee0e641138e7a873300dc218436d80c2086c2da83d31dca3914b37820d117e265467284f91dd232c473b8037047e543a15dc00d2d820edc006855d05763b84096c12d04a63f3422992d71eba19448d0947d275a0ba621c85e9170d0aee030821b0b6a157412991ad25ae19444308ce508723ba42f4948084b70f4c2338df51bb6096c6f9966f12e237ac2e3837084b7376c67c847b03ce37bcae2816f04b604c41cc863107c5079e03282ba828f0a5c006836d07ae01841e9800d04a6441cae29601028e3aac737803703ce3aa4a49823f05d1079e00682532b8a3a942da848708f64b5cb668ea7087200842118d5d07e9051e12995c5220e0f4c2338147064220441de8e8103ce3be21dec06129b20bec01b8e7a828f094cae2855d08a60f74ae996cd02c6059419893690e9606bc3b991eb218e0ef414695692606051a1ebcdf51bc6376c032853d090e0f4c12995c51bde16d417d8df325ae0f746f8874b0846168c6fb436d801a0c960af825300f601d422d93d0864301847818ef704363b9215dc21b1bd50a5e00691bf1bce0034afe8ecd052e3904312800d13960aec1908ecb0d920edc68f82531f9a0a4c1928e7323863e3c108845b24de01ea192c467006e08fc20b927f1d92201c3a68ece86430aec29e82532ba6114c32895c5063e053476795fb1d8e5ba408442bb9d3a441c15d8e731d9600dca6c42bb84a60f7497e95c50e9639cc76380db1d9d0a5e6f38297023e189214bcecd1bce3a7414b8ecb049a536406680350236389214bcde7011a033410ac15f08a500368cf800d052e186c10a85cd0b6a07cc15d80830706383a15dc3831bdd08562c480230e1e119c15d80831bf6384c29e83210c520edc83480230106384c3878214857716246ed82bb076e41a424383de8577008c6f98dd708ce4f9426e918712ee14a214bc00d052e162404182bb0b9a16d41b681f28577008c0418e130b121c3c23383251c1e046c4f98df903e6129c190844b05750c9601180831c261c3c2338537094e0c86a63899f11920dbc29742979bce162414b85cd0b6a07cc4f98dee852f375c2468589052e1d0c0118df30aba09549cf93e510220c846f7816113e6210c5dd43219bae119c2498dea852f37c4211929908ce008c255897324b20a5c192400d86420f5c147800d09ce020c6fd8e130c860f4cb3789710106119c1b88e0a801b0f5cafe84e7010637ec96b8e110c8614f467d8cff07a6018423386550846137c9fb8d3912e625c436786d1097223044cb88e912b64b4c65d954f080a37fc3c9800d095a53d44b3948b25f224cc1d243d79bea379c6ed83d71be614cc23383d32cde25c429443d79bea57f42998de71bae119c266855886430c842c4811b051e020c6fc803507ae384ca6c811f0c510f5e041846707f223044b983d70b21137e21195e287f3047c0d6852f1c050c861fc95fd1bea375c6f3858909be0c84299c5c71bd50c8623384cd1be20c844b9852986e237aa190cdf324b2047c8a993e50642377a26fc58902c2375c23392d71be213342d885cd03e606b43a583c305264fe40d2824f28f90fe6afe828f09ce0fe403080831c1e086c70543f9851e375c6f7806300a20fe46f544cdaea2108c9f843f988ce108422080c28733122c6ed8deb1bb20e646f842e3893e137c2dc407183f6465c03841e59bde02347314071a33e01c44e582e30b120edc147819303ca119c1fc80831c26) (ReplayFast.packedGroup 6 0x273445f82ed29ea3a9a0ebc469082e3bd20e4c3d304a65714090846908f2454c0fa81c91cf609c47378133117e075c70e41f584a60edc7e682930d561adc1fb801d004245248b941c9847e00dc36481c91c7a392493f87fd101239443a6825b0b7639120e4c23f0d920f4c23481c92ca20bfc4e688bf131e53d42ff925b1c41072611f803700c21b2423484791d4a53d409988bf118649fc716961111ae1ff44048095055614d477d80b10bce48620c9c6c901d6094cae2812108d257f46ed8def00ca59442a1897101f625744ed81931be2108c32a910a832704846ed806501d60f4c36495fd08d2094cae28def0a8625bc478965112e2234c4e68cf9031e377c0998dd90326378c5ae8deb1bee108428c4193812a00ec155823d272a02c44c7814d097217fc200807481d711a468f8de71d9a1b240758ec9031e105c739418f844e441a075c1211c82094cae28ec70a8611a48a981331ce6389411f9199180a053418f807b00ea116c89d400f8b120a3cafe89cb01d6146c22f821b0c3607cc09c81210db24b5c23c81330c52052c235808319fe33ec7088dfb1bf237fca7a84230caa00d404a82ab0476231c45f88c3118224144f1893b12b6235c4b9954f26ce02c463384df2c12003c02984ad13b20d3c0e4898b0e2a181430786d112d1052e31483d31bae376c6f88dd91bbe018c0289751012a00ec155895d11aa23a445880b113e2069c25c8def036a4ef42f1857e81ff020c70940eb939603ac09c828f2bfa186c1d6862901fe012c11184090296375c70882412621052e20486c908d2020c6f89751099a499c4ae85b1052d03fe364846901fe375c70884171bfd03fe36480831bbe37c411e814b24865d42075c121051e139c09c86c902660f4c8a9846908f218a40758dd71bfe37ec6fc8f8d006e53d417f8095055649fc4618e0f0ffa235c2a485e3072503ae314813322a6020c6ef8dd9047a0aac6f5808308420a8c1cc8df70bc60f0c3a68bef05922fe206bc0d7233e1c3c6f68083210e314206bd19f1de23b146f6846b010602347068e6101ae3bbc243825308a60f7496b95c5029a057c3a58eed1dd6391c77990c70846150c425958d18cd035e7628ded1de2035c776808d1cc2020c706846b04a65714775968f1dbd035e6f68ec522a639e401b823f010638340468e6104a65714775846b1dbe07d41b88973118201a2008d19f002102de94780199cc2021c7064011801a272c00894f70b120d8400c8dd7032612743878e0b06de384421680231c2611ac23c8dff047e04cc6fc80b71c1e01cea50897311824a8a00cc3610106064c6f88deb2532008c6f98ddf0c1a10b40118df3091a127423c86df01ae08a48ba8df70a6a153c6f785d30a32376c4bc897102b622dc4b5858f1092127412a86df01ae1ce46fb864f2df500464e5800d06c2004400c80eb031e0a0c03940eba32e006414e84791a0203ac02591510c7e133c07f93632dfe0b1438581df1046576a075c0191c1601cc96b8e11085a11ac6ff92db1c1e52844b988c129ea5b4a00cc2450032465c709401980e60a7400c80eb232e3852075d1971bf2382c708842d08d603ac70794a112e62304b6981d784824a8a075c1d7107237fa00cc073053a465c6fc8e0b0a72094470785bb027238543648dff047e00dc70182011c2e09fc93f4011939600341b0806d002216240418018803f03ac2dd83c8803337cc6f5829d1bea00646f8842d25b637bc10d85bb1bee007caf1843f1bde37d46fb8dd90676041e04a815b020e26b47de401f92e225ac7de833a803337ac6ec8cf908f214e447e8631116a1d241ed8ddf1bc6136c9fd87031bee0aac164857708b90046036800d06c2162404189cb0712048400f8def1bb6056c2a18df11bea33e4234806308f237ac2dd842d003208342ff860d0022377c1dd8c0b04860a321c4cdeb1396007c6f78df5053a37641c4833a873337d42348def294225cc92c85bb1bbe378c11e82a32c9e09fc6fb43898a72377c2178389073204e46f14399812a00ec15589f111d6235c058852501550e262a185bb08d2018ca50820d12e22bdc4b585e71f7a37da00fcdeb0bc6152424d8df519f21b9423c801f0322167c0eb8df10afe377c21681391056378c1ff8df6853b04cc122d1970b1104366eb83291be901ce8cb8dd6803311a4246806319ee33cc6f88deb1bb637d46f785bb02b6150c36494a1041a25cc4bc89710032004400b83d524b223a445b88cb12d601cc08695790b1e163412382450fce1c4c279829c86db07d4775436186c2465c7064361810637b2171cb6d18cd09d616484db0711076606994a0816f152411440b388fe127c02d854909f60dac0ff86d50e4e4d8c8a3913d106a166413a8437016e135c05994f903b2013215dc43b057509ee24f805b04f613ecb4d93e28577432c68593e305be0b749a342a18bce0f0c3a6805b2966432cb0187d526310a7e0b78451081d084668591911f31063e84f849f040a063c17140a580b61354052850100620fc49f140ff8096084407f42758a9213ec2cc8275106a15fa14bd259048614c4146c4d50a25075e2a4849b0266178c94881d684a3126c217938b003d075e8a885390096152423c849b1b72075c2a484790936167c158802589f600942fb41d78356451ca2b81d7051a184c1124209a50e))))) (q (q (q (ReplayFast.packedGroup 6 0x7d69b4833122e656d4adc41d99bd6008c6fa848b0be9075e24582f11c1507461e185e50e964fe47df95a8839337b46f190051bb106f66f38e9d0bba14fa069c53f1be100a60698029037a04ac71d41bd8052034c00681bd1caa04f470f87e51d1906f60698137005300341f0827300510106b378995270d00a6006802900060bbc06981bd001a00a400182ef1d1e11940208e1f06fe5932020c00d0052000c177812f01a500a600683e104e6072470f80411d22003406991b11cda00fc747802925ee39520e4d3d901a50106069800d07c201041778135025e3a1470f82731d1e00340699005037b047471d404181a600341f081bd1c7609cc02041bd8946155415740419d1e034c00693d7003a01049e3966d1c3d034e2c1800d2e5200341f08273004606f48c981791d223a5c006846503923a64633897101a63a24746800d08ca087c2208e1f2ca20efa0e4c1bd232605e423f882f0bce07247448e91001a0f8474684330b7613c41e38c9a839306f48c981791d22048471d85431bc22e540a681211c76003474695770266387a0dece8f00463a5c245800d1bc20bc474641b7826a067e24f819d85162e52014c135025e04740148fd9033a4002014ce852362120c23283e11b963f8c36c8379063a4c149de81270e16202c0148e9883030604a01409990061b3c474896b08924e542c68987013213da0c9c047238a514415c827c82cb0aec21d817501be4f8a096c1d118cd042e9978f47056a52e468586a90eed02963a4956080a7558c066401189060dac18381b7055d003e8cb80cc801b003c006919f1d0d00360078e87001a3a3c23c85830022014c05e8e911bc20294744846b1d1a0f64a5080b3a54a25c2052c0532c620042029c00f0b060044743800d1d1e272c74b805302163a5496980a50166064c744410b801e3a5c0088de1001a3a3c0858e91025a0594744412d801e00347478e871bc2004474b810b1d221b94029804b08d611e41e687530bc23a34005841903b1042e2c1812d027213fa029c00f1d2e042c0298e89001e003474780111d2a05e40c9ce9102cb003c74685bb08820f641e9848b0b0637842358061001a3a3c9fb8543024238ea029c00f001a3a3c6f0846b0022160c0858e9502f23a447438d1513964cbc5ca81a1024204cc0a6816300a63a3471d852d08325bc2085c00f001a3a3c7438de100223a5c736823f025a3a44235858302163a241e980611d1a0f642dd94a1041a25cc2a188c11c7653d408f8e84825b122c2c1846b1b0a57140998849048614b486689e52545042e736823f0dca016c24f932f172a52cc090814d02c63a4471d91991c3e492c92d831323222ffa075c6f12b06342a06bc04502821b64096820525ca3e7c0da40bd8a9257141368d84816715242f18a0a814b14e484f863f25a64fec2af4053893e53c405282108023464c007c011251e003c702800d1d6a004409b84b4802300340078eb51396379400880831c0a46fc75780531d5e3ae475e80831c0a023472c846b2d823adcb478eb280a7020c702808d1cb2346c3b28ebd010638140468e5900a6141475d4053811a39640418e052d823adc02981211c7d014e36483d308d659e44b881931d650046007800d1d6a272c00894f7001e48da008cde5002248dc029819e80e71ddc21d864701664f8a029d4b30575004602980111d75015613d8fa680a73af491b849f00b609343648e59054252dca598ebf1c7e3adc2a1801f8b8212ca008c74925b61b640ab84611d7d003e8cf800d0022035c00791bf0b1246fc011851b0c36007c04181331bf2007c04180c51c1e4a646ff8e0b084208fc2348072803f375c0628def1bd606f419d400f801a004406b800f003e03340788013065d007e008800d01ae003c075801f1bea3b34781829f1df2014c77f81a9084638cc235812107ba574c727874b063e150c04a810b05c63c12029cef907b61d2404f8f04803f003400880eb01ae003cafe82532b8a07240eb846b03ea06a400f844b0d8e470c02984411dca0f74ae996cd0e964c5c323843919ca3b8c2698ee880a7094cae281211dee39247168e7b08a60534502823b02723a9200fc9cb0022003406b81f503520484029805508d601841e98ce5003e4fdc2a18e4b2d1e391202ac1f508d63bf4b478ee480a701841e982532b8a01b477b8e491dea34cc6988d2d1c5a114cae996cd0caa00d404a814d02c6059418f81a7035e599417988ef11d60bd44f188b30e2a1c5c0298055017907d623582532b8a048423c92d722a607d47268ef71cfe3aa4a7a88bf2ca2110477241d784a657146f98def07ba574cb6692d70e964c5c3238df11bee108c32a884b087232f20e4c2532b8a04847638ecb1c82114c1ee92d70a8605343a581a91d9e583c712884b2d7e1baa075c0d7001e272c07541938b760dc2075c4692bfa094c07581931bea34f40c78e81047e072477f842303ae4a8c0d48e3283af571477c8469118225cca508ee683933a0411f81211c9e094cae28ef90a8611a423c81f51d5653d445f88c12ca225cc36381c91c664664602814d063e44ec03a41c9a47a496c20c86b10d523b9c14a851907863c120c9c0eb2bfa1b240c981c903ae04e412995c508d2441c73e8e7b2d1e39da0ebc2532b8a048409c821b0402075a10dc469082e392a100c4692ca2) (q (ReplayFast.packedGroup 6 0x394a07fd28f070603fc0f441059c6e021c6fd40ff86ea11941e8848b0d9212ac6c589731022265c17c941b0ad903b605780970a1502be04b8029001a02bc2c4800d0852106401483e100da03b48e38df129ca0432076c029001f023400740af815e03b46f68de31be637740828ddf0392093494c8df481db04542eb40af8b12128cb66802722e5025e04b8121015d034e6f780f51ded02e62588dea815f025c09b8029001a0f840578227040218a2057c0af0052003405c80f512ca03d46ed8def0a8601941e880d3253237d410685bb1bd5034e07a8def1bbe37ac8c291ab12ea1194a5040b9815e025c014800d017225940068029012e02bc05c841b01a63b2c8cb80fe81a7003401483e104023e9400640b9817237cc6ed847f01a637dc071c82f0e965642069c0231bea37bc244846507c2055c2e08749095637c44b9897112a225acb2b8fbd1bbe441c6eb40b988ca04cc05c9107283a420c076847f0db2560438585ff09a2020c48891ab0bb6383a05cc46507c20f4405c8201232e094c73f8e4d1dee38c4af9823b29ea150c8cc88bf180a0534aee831f00ea1b1c89d40b98a7e177412540af812e02e409080ae8173025c09b809700520034113802301c618a2057c097026e003401480b9012e03d44b281051bbe441c6eb80d31bce04cc2068dd91bb6025494c8b8d00a237ac232932d129e25548d5895b11b225d4a0280ae81a703d44b281051bbe4a646fa9107026637642068ddb093637ac04a80f508ca131c996821f12ae253c4aa8df724d2459446c83c31f0202c48f782a701a603f43058c4a820b08f4b3091851bea255c1c1926918f637da05cc097026e02e2080c41905ae1472071c47f296644046c295c5094605bc1c6836b1eb24ed205cc0970052003405c81331c62038c73f91070a35038e6f9846529ea230c8d595851dc902e604b85e30a9200a4006846507c2008c23f92db02f21b64076828f0266103407191c52b3a4bbc1c095810512371cb1580d3086a1c2c2ff84e703e60fa432a80b912ae22dca7040e3812e05e4071824b1bbd038e0068029012e4b6c0bc8549040a04040998023051e03b407182ab029604140f9823b043e37aa0a5c00d0836139a082c023051e1b6423f8465037a5b648bf814b034e1d240c441018bfe184481a962b01a5038e1918dd8812f00a4006821101c63a8c04b8ea50b6a04041d38d51025e388204bc0e30422025c080c11d1c79025e014821101c63a8c04b8ea9001a14f41d3846507a204bc71084cb020239bc4bf9299063e3aac93688f10a2d040629e83d1088e4f14aba894f070659bc75540e38422025c014800d020a04740718eeb1c8e3bbc2a1848908ca0f449478e0d025e056c715803d0202025497d8eed0d923bc41d1956300a23b12071c25510220f44947812f01c610a420d81dd1bf639247258e4100c60becab18e4e83bb106c214846504e209ec7198e2f2ac63892071c12f01c6077470c82991c910776408846504f638cc94c81ef1c390416108811d0052084404b800d04da04142138ede820b025c0068029042209b477781051de20e0c94c8ef31cf220240f64105812e0034014821104da3bbc723812f1c56025401e848b08ca0774776869116c608f44a791ab1cf245944ba91af12fe12ac18f8dc70b6204140a6947483bb04bc71583e103ba1ff44048ef3078617941c3874d1dbe139445684c70d7232520eec12f1c5600f423281dd047a39e402182131f924a1a0eec6c92cc25a7c0ee8e7884db4a3c12a826d084e106c214881108ca04bc1398e2904f6393c72595631c8109ee265853d088e15ac4ca916524e20c7c7fd897f1d0109ce2138e4504e31b2423283d10a7a59bc4e68995246a1bba136c0e308ca04bc12d848d04da17342558973132e254426e93211c3109b61368dcb1c9e0e0c728426d9c660e0c71a40e39022038a12dc59d1bf5038e245812f08ca038c2fa82911c3109561f090e71c9a40146dd4211812e00a4006821b044e084412a826d04b637bc0e7cdf3039e37aa136c32500510956113846502365b0412a8df31bb220441488dea84ab0f8407a90e72105089e9ac8de284230034014809704360f841e88211044e0954214825b1be6376c8e38def1be2019417d95631be9096e07a80fe84ab0f448418df31bb637bc03282fb03de37d494c8760844f00340148097043608441e882271be6376c6f7806505f646fc6fa4227801a00a404b821b042203d411391bf1e05089e006802901ea1c3c8cb83211d95086e6f680f51ddd0846b6082108393420c6f98ddb1022072410d8df5253207b43b0421ba106375c246853d00ca37cc36481ef07ca0d943b085ff057a034a108c3e10422439c07a89648423420c6ed8dd71bd612342fa40978052025c00683e103b304748d88510834b39048028e2481c739148028e28812f00a4006809712ca003401480e3012e08547d240e3801a00a404b821112c9025e0ec809701c6086c6f68def0a6e16d42d7811b1bb1038e10a81d8812f0764011846502360584b60828f0c52086c6f68dd92642132ca6a91ab1bee25d41e185e5034a038c04b82ab1bbe529406985611bd5086e0418e0d0046086a0ecc2111bda07646ed421187c208441008c1a8423008c108821b8106075c147421187c2080697e95d32d9a0f7422980270e92) (ReplayFast.packedGroup 6 0x26470a808901c207a204cc0330132008c036805b01d204ec09a8e331cd202440a08b9518a2053409485cf2cba393a074c49f033a0262019c09900660504007826f01d2078c24f80330132120c36c82050256153498240e9806604dc04c4033813200cc07480912b4606dc73040e981fe00cc04c80e90276022404881351cc6386c6fe8129028e38da074c0ff006609bc04c8465011246c40cf81e31ffa383c6ff812f0b6a00fc6fc84cb060203a424b8e170e8e3842088c50d284103fe019826f01fe078c02d80ff0066044404895cf1cbe109c0864111a7b2026207fc099296600cc24580892b4604bc052ce0b068e37e204ec09d1c5500ce0198099001e04ec01480e10916120c1f085eb09ca025c05284270a3a073476f8e290e9214dc2658b0d0bbd02960198099001e04ec07080290dca34241f08129021a029407f8104814b4f5c00e81290046127c9978b952252059430c82570e92037c89f841307520c1a019c02901324f5c019801d001e04a409d80e109061b9468483e1014a041400c80ff0a7a068c72f40a589360b64011862d172a05bc89482dd0766029421d8777096e4f8c2d081fe821b398470d8e3706ea5932077c5d506ea3b7a04cc05304de160c029826f0046080c04c813900a609bc04c919302f2023c6f78b9502be376c2a1932f0486127c2d5846507c21a3403980eb1bbe364c01f82f702ae212c2e0812d050a35a420c84ef1a16193c38d40eb8bce20bc0b18def0dca3424011820504c22e0c2a68117250250644538311073637aa04cc09900a609bc0479193296637bc6f68b9502be376c0a381310a59017e36c802700be08ac9ba933a8133014c13783fd011e464c3468b95296633dc6798ded029a057c6f78ddb2c02259403285b5091611941e8942106a6049c2fa93f712e625c426484bf013102be36c80732b720484ac0408d89060df2039d59d238a08141c2933c80ab56748e2928728a23d741c2869680a703840078029001a01540398589015e0234a7b80531ccd02be2c4802301d637d46f7846507c24cbc0578243128e055c0968749082903ae2c4802308ca0f8404681e501e24cbc12180af1cd6055c09687492c4902be01193f301d63742039c58900da53dc086405581c2003c014800d139602bc2c4805529ee1624036810d0bae014e08a842700a6590a02ac3e10b12008c84f805500e503067348e372cde399a057c0e1001a03044e5800d0052003c07080af01de056c08893810b11056e6f681151ddd04462c4806d172a04340a681151cce3b946db8e4c815f02bc060c42712ca023472f40af8046126c1f080af0b12427c02d816f2252448cae7810b07660134052843b060502be05783750b12008c24d83e1213e016c9978b9502de44a4891810b07660adc052843b0eee104c8c8945709f60304b4c8c11194a31241c881bf1ced038600781350107003c0068029010604e408f80e1012e04c420681111dd63b7c2588e2a8223034cb0081a281c3047cb0283b708ca5b04070802302210386841816b1bd5034e7618e2903763912041c00f0052272c00681350105025e156836c8107025c21383e112ca147407a808321ce0b5470540978272056c10d84650316034c04b9083039d025e1db94b70262025c07a80e0831752cc8418deb023e05ae10d85c72106375c24680631be60f446ed853d041a37d40b59299031505ae01f81f082b704e408f815b00460edc23283e102d60446088828e82d7008c16a82ba82b7008ca59828f076e1194088c13101c2020c0eb8e0c81c337b46ed94ed1bb101ae21383e107a2439cb218e451dbe38a40358e76812f393477796e11c6101ae265966f0685003e014800d012e003c070806b0256056a035c15b090246bc066808702d60f8494781111c0e37fc035808b06d208f40109661217a07a20adc0cd011a16246f38013237e03c2070c029012e003c0ad80e082d7395c0468087074e378a0adc12b0489038604b8029048a362c0068029012e003c1228481235e04f41f0928f02220414035808b004242f40f480e101ff021c05b40e19ca608f4b3084271cbd02de6fc87e51c15014e1268e5e801f025c014800f00a602da04ed5851dbd014e0078053012e00a4006809d251e048c011808b08ca05ac0438e031bf220441488e0a813b056c94781e901c2048c04e81e1090646c407f8dfd1cc6386c72980630a6e177c0c687491cc906f63a485de831338cc0098e2482b7048c94781e902b6027604e808a82d7119472b8e1b10220a4472f409d8d9205ac0438e031bf2204404e83671c2217fc30b81d51bfd05ae72b8e1b10220d9c2ff86170c16394c0ea8e6482b7120c36c93b3019a0e7c07fc08701fe02746fc414b862a3b2a07fcdf91c221d2401e84cb092d003e04b800f005102be730808d1bd9014e04b8029001a02bc007928f020a006428581e10116052c214841b1b16204426e8271132a07a48b28ffb00a603fc076414ba51e041429e806507a2362c10681ef09ba07a44ca92991ff645947298dff01ff0c7ca7540ed9c22558c703405380a63992007c589237e003c19480f0815f025c014800d07c202bc94780ed01fe052c0458105003207a413888111b15052e2508ffb1b8e05ac3a1861481ff4a3c1e8808b020a019400c853d01fe155c10681e91b164a640f78dff010e))) (q (ReplayFast.packedGroup 6 0x1d4a77935d179101d6007800d0056023c6ef826f003201c46f28021035214b46f182ab1be207f4211821d08f610e41f98bc509b60b22010c02b001e0034047826f2326006404880cd004601c40bc8def1bca37ac2788097088216ec210940b0a5a18c46ef847b2bfa1b641ac81971bc6364c155809f109601dc38c824304f2020c00e8021024201d411693ad1b8e065466b408387ee41bc7e884db2aa20b245e340778b76277c4f189a712f2162c21f94a080e3003c006802b011e377c00c8023012e09bc8c98091019a37b40388df1043a19540fe80771bc63d743388bc117c60a04a6d8bcc80ef003c006802b011e37c40fe80190046025c32a822f00ee53bc5e04077801e0034117802b011e37c40fe842304de379423d80190046025c8c98091019a57f4884852d00760aac03b801d280637bca10897312e224044ad96df038101de007800d03fa108c1379193011e37941fd838b097225741a9954f2812074a038c00f001a00ac0478547001e00340478de50c6237ac007800d011e1b646f6826f1bca11ec00c80232326024406695fd061a026c2e38973132e01c408d852d06a655ac1f381d280e337b42b98dda805700640078eaf233e0064007802b1bcd01ae36c832680670d6405740198066467c00c800f00a700341378ba080670064014c00f04c6003200cc029001e3aec8cf8018805300648cf8019001e00340db869c80333424007800d061200a4011805b093e427c007800d04de0aa401992db034215342a593b906b200642c1808f03a61a3403b80eb0eae027c6fb40338052008c02d849f001e003413780330b0601dca59815f00e1006602d849f0031010636c847b04561c2c01094b52e4100ce24f82a9085e4f8c1a88b948057023c0064029801e0614006401981e644f2007c029011200a40708603001e00640a08052803300a40368033003200ac2138033011600a2015c029011200a40438033001e00ac09d8e1b264225548c38129033100ce014808901c100ae014806d01061622014c02b006600a413780030082383409b81e2808300a413780330006078c0158135006600a413780031f76380c7058033005209bc0018e13046e04fa015c033011a00a60078041028200ac035804113960384007802907c20ddc04c8dfd1c1a383c09d8df925ee0b4c21480ec813353dc25290ff22ae053c066813b00ae2ebc21a812902ea043c16d961f01ee1d142f68c73030e2e22015c041005200ac9478e1480d7003c014804101c204ec0a08099251e381c7068df908360e7c03540998132003c0148041028204ec07094f71bfa38347dd8df90b9e01aeb26806a8133003c02081410276038401580991c663bc409483fd073e06ec72740999d9a3854b21805b02524f1c09d81411c9e053471995ff1de10106070802900560b94078402b80660104137800303c600ac09b8041011200cc020826f0006122c70680991bf6046c05240998066010413780031c1a0264015848b08ca0f44032853d2d2604d47014099808200cc13780030441022e0438e5e80d70ccc18c40418056003c094802b001e050409d80e109161c3c01983d1008201b4043808b003204140608e1b0d9214f418b89950952188a020c02b0052003c0a0813b01c2122c387846507a202643648041002601ac1bb809d019a39040c496391d8d02762458b95093e016c30c80df01764f8c4f184192b55010604c802b001e050409d80e107a200640828dfd1bf2173c020406b8132003c015813b01c201ac08280b71bf901ae0158029001e050409d89cb0e1e00cc1f0809d00d602e4b02409d8052038400986c90056003c0a0813b1396122c387846507c2043407784ab12e625448c2809d01723b147208317031102e69978b95213e042c12b93a0813b39e471c83171c3902660158029001e050409d80e10e1e00cc7338e13029638c47778e4d0b9e0c6a015c03301065ca4015826f00a5020e0198083011b09bcb944033804600cc0468097013a0264778409d804600cc04680971d9a106c04e80cd073e0244007813b1c6604a4b268e4e813b008c019808d012e3b3420d8465026a04bc7558e331b9604747274097840609bc07080f0811b023404b812b011a025c019802b010609bc0479193023605e46ec80b91bdd025e0468033012e02660a0800f012204dc0664097811a008c01995fd07c200ac041826f011e464c1638179238e376c6f780650a8637ac23283d10b7611049fb408d806602640468097019a0244094800e812f023408e8098811b02642418033011a033404380910052003c09d80970026106c19b8e0d020a0e7cb264097804600ccafe83e11d8a3904712839f00ca14f40de855a811b02648d8846501c204d4097808901d2106c046809704b6380a046d1b11d4639e4715822f05560b3c776808d06f218bc0bd4097813246c409a812f01d2106c01180332bfa119407f8097095625cc4a8809d004600ccafe8465095625cc4a880d3264207c401f8e1c81ff060404c40e980663b147208e9d1ce638940d2853d007e0aac2658095095206e43114099804600ccafe802b010602640478ded1bd607c408d840c805703342c1858900560cba04cc0990106023c6f68deb0066008cafe81f10262103204cc023006657f41f0800f011e471c6f68ddb0bea37aa019c0230066) (q (ReplayFast.packedGroup 6 0x41c4ca810b22ca126c938934b063e15449e5804083531b6426284750c1253d42ff88c50e165bac8c387fd016e17242b6401988f611d424c8143011e00640ca86550db2051c4ae8963209a230445b80b72b3e1f1c970419994360444046883923f9038e07181898266020a071d193033206a4076818902ee03d433a808b0a7e038cb0240f5822203d404541a9831247f40cc92d7031209bc4e58199143605dc86281a9047e06de23b810b26de06ea0d4c16504a206a411f847702424a8c06088c3012a235c0de82ab036e149405841a98242139c11f84772546230c46b88bf12b63ee40608095037a0aac0db850f0161069620e853e8333464c0dc81892d8606a40d28189033205da0dec139028d06660cc80e388fe4b6c071810b016e16f41da81bb824203020ccc47f011e10e466681950caa258c45b80e3016e1f1c347819925c230640fc91f927cd06a60d481b9a3fa06220d4c1a5031206a4b6141b7806e5b520d4c8390221069650d81888347256c0ca418d8556230c46b951a830f062c0c6919f0345039e0738e711c3a00f47388e1d1cf6061c71c41a3825605f40b1813d0282068a0acc1590115068e04f80ed0a22022c088815982b203020bac17501d9039e0738e1c82b355948de819a81a7056406941a1887605f407c808d01da022c07384c70a3a18445c284e91715067619e9526833310940ca8963116e43220cac42529fd06360c5817d0b11005611e8014831702240c4c083026e01da0c3c4c7012a4e0c9b889f08017002c21e418580160d520c0c00b05d5050e005814282f7002c196417580160b0a0b5c00b0a110596005845882c7002c2c3415b801657820abc00b1a41053e0058d228297002c693414780163a7a09fc00b1ed104b60058f66824f002c793411780163c7a088c00b1db1043e0059090821b002c7b1410b80163b52082c00b21a503fe00590da81ef002c86e40f3801640aa078c00b1fd103be0058ff081db002c71340eb80163f82074c00b21c503860058eda81bf002c80d40d58016400a069c00b2011033600590068183002c72140bd80163ffa05dc00b20f502e60058f52816f002c76e40b380163b42057c00b1a4902ae0059070814b002c831409f801639d204ec00b2101026e0058f348133002c7a5409780163cf2048c00b1c11023e0058ec0811b002c76b408b80163ac2044c00b1da5021e0058e8a8107002c72e4077801637a203ac00b1ec100c611592ff006101c68de951a802f0aac00b401581ce0052029c4c52e0900ae155853d0053025408c40218902083a00fc4bb142d00760d583b080331314a7a88c311ae22fc4ad88c7120a0aac11d803701aa081c058867b2cd5005e04a841f0155003e3fe93aa801b05c4132913c8017003c0068017011e1a746f2801d002e003c006800b1d5e1a741378ba100323af425296ad1d6e099c03d814d00423aca00cc00f002e00340478de50d3a006400ec1371d69006600c800f002e00340058eaf011e379434e811d1c7e019424383d308d214f4b49835c8017003c00b800b001a023c34e81371bc9002e007801700a6003c00b8eb5001616d475b85cf29663962005c017001e00341378ba1002e003c75a801d2c62006400780171d7a1b2475b85370912127c02d800d04de1b945ca932f22de0534121884b00161d4c6b484ef079e04444d4841913c6532c685401da966005c007869d0019005e007800d011e003c006826f002e467c6f39193003a37bc00f8deb0b7600642348371084202ca00fd19f003a37bc00b8de707a600642348df50d92007c6ed96b712e200a4a508dea8053467c00b85471bcd007e007800d233e007c6f6801701220484066401fa33e003c006826f2326005c00f8df5094a00746f78de704ce01ec0a68deb004310842788110803f467c00e8def0b6a005c6f3800f001a0064234801f0042378a00fd19f001e003400b8091019a007c08f8dda803f467c00b8de7003a079c6f7401d802e467c6f3848719ea003c006826f0b56464c04880cd0032500cae284a3003a013c121801f1bda11e46c29101017a21242778df5219a27742cf895f06720fd200fd19f0a66005c007800d01220334137919f232657146f3801f1bc6099c00c800f001a11a46fa8021a63649a44bc8528803f005c007800d01220334137919f2326571408f8ddb00ca14f400f82671be9007e00b919f1bce0f4c00c85470419005e00b919f0051005eb188021233e37bc5ca800f001a09bc2c1815f1bb6150c24f805b00321b946fa86c9002e1d4c00f800a802f00848cf8def172a003c006826f0b06057c6ed854300ca12249978243029a0064234842f1a16193cab3969113b6005c47493948043003c00680912966467c6ee40198032003c006808f1be6467c75d40198042467c01091b1001e003413780710056087400c8091019a04d45d784351ce23a6c75c822f03fa2efa038c019001e003404880cd026e0082015c019001e003404880cd004204d409783ab026a46c4007800d04de2e8475a83c51ce23a6c11786d927ae0c742c2801d04561d1ca01831f1d7e15d475b4021801e00340478de500424cfc00c8439001e003404784911bc90086007800d003202440668071027200ac007800d04de0064038808f1bca00840d4852d1bbe37c40fe8023012e195410e8de30556) (ReplayFast.packedGroup 6 0x11b424c86c9278a00944aa80c1230e0964094814680c7003c041405f80320f84007809f00ee020c4d981a10022591c01cc123018100960a896e72c4d006602e8076802301b40c38088801f01ac00c808102fa01b40358067001e0094031805f0022022c08584c10a6e16cc01c8047059a49ac28e40818022017c031806b02fa01b40338025001e567408585b301020cac04580b181da354406040818b6614dc045803909820b3420c84bd136501ae040805f00ee46c40318011021616cc02f806b01164f640768d51016101ae0978087013e04d40a3822f01da0aac022c0450db201ac0b5821d0361020602f808107c201dc1378135033102060be806d00ba009404c406380c601b40be818b00ce464a031c08902660224040806302fa01b40c58067001e017c080847101da4cb44a7916526b606ea040c0110215018e0be806d0316019c0bb405f831e017c088817d00ce062c008810b0b6611b426083d100c61b246ca88110329017e02e818e806303d403b401180620654018812f010205f401880670316068c0c180b101da0f842ae84e50296053c137806d0e1e040c80284190a3a581402f8d470936027c00882af082608bc3a38593295202da0d1c031026a00c404083e1030606660ec8086830704440c18080832b04d40a341838062060c0c8c12f01d9060e0be803100ce062c01e80a1016304740604081806201768cf808a806301dc040817d00da01dc012800f1396060c0c78031232618cc33a853f0426332c3a484190c0e239c36286bf206a50446e9841326820c4433296c8806301b48c9817d00da00944d9818300ee003c05884c1298a253c8b2818f0062567418f81b9026249c4076403182fa01b401289b3030601dc4e5800f01621304a62894f12b614fc0ca818f12aa461c8b2855d08761c3c0a3923909ce126ca7886d92b3a47141c28191008e046c060853d080e00c405b805d03a106468e286d9028e10ec4d984e502924ecc64a82890e0231c41a28c96831f05f40368077004a03d48c9418382fa01b40bbc02501150586239818280a711cc02940d79326035a093c23d0909049624792be821314f4a4e406b80d60eaa071c46d0889036e322818e8147160405140c3835e4daa058c08b1366464c29f9083016204cc04440b188e203b40448d4f25b6253c0d1808e81431b24260846d07a21264031853d062e025406d892711b626541ad405183b64c740ef4025a326003c8a9800f035a014413789cb00ee003c06190c504de272c24c8063004a028423a80ed021600d4a3494d9132a051c8b2935b0371009613789cb0932018c01280a182361b2423a814b011e0304050853d028e536407180092791009613789cb03561b2423a804b0932018c387814b011e03b401a94d9028e06e401292b10416093c1a483570449009629e80950dc613142ae8109004a115438e80b1063e49c493c88ed11a6265422680ad0aca145458440258936302c78b93150049042637181ab2afe126caca82bf0cda13ec208968307de0ad2061d0c50186022409991fd037a09040db40c38e1e02248a885490bc6023c24d9291032101460079153001e06b403b800f2d860ff421c814300960494862847500a2126403186c901860422092d0c5011211dc1fe8051101e17fc69582410379042623a819512c6278c4ae92590caa0ff413784990e1e1b24933955301c6091c38a853b028e0edc1118c7719721d3c432884f24a20b2a071c4750d9209045da40db88e6145a058c04b09fa13ec3208208809b11d4261401b8c761384b8c400f801e4634093400f801e464a00cc081010d003e00d807700320664007804d01ea04c4046874908ea00dc0a3806f118623148d59187011613041f585ff0e0a046c3fe8093aa020302026c131028e08ec215808a801f01dc0cc826f1396006c00c80e3012604c423a8037028e536403788c5230e052c088847b009a1b6408585370b66036c2b4800f016d024e13789cb012602c40478109011a052c7bc410987a600dc088823f024a11d4060853d06be01a2058c09309ce051c23a808d25ae014424c806302221b240c1809b82360302049c08f032a2574460806f0262051a037c47529e9013623d82870936148c9dc81091a25006e50d809a803300640bb81268033464c03b91fd04de272c03b81650032038c50d81990126058496b804d235a1b643a484c50cea052c045811f07a214fc0d280c109ea14f404a95f7270a006c05680b10a5618f200dc0950a7a018c46988d922ca51b4018806f034e006a058c4c5015a02c429581bf0c01041e8c4810682c31d242628475028e182411d82ab0bfe4b5c2728bf32e021c12049c09301ea431423a823f2b3e230c46288c911ae461c0b081a90373047c06041a9898a14f404a85170aca02b42958a7c82c3567c45f847500c610bc0479611023e14f40604093898a11d40a3804104760aac46388c32cb224ec46b951b01620304049811102161554408816116e20d320ccc0e30111041e2b6843f0acd00668c980e304de272c03b8a1b03325b0c07680890032041c1db89b30116047cb7080c0820f1314272847502ca051c020860904760aac46388c3120a235c103868517e600bc6104019803203b2020d4f5028d006623d8475098a00640a586d90352051c08f904d018202dc29e85c90aca)))) (q (q (ReplayFast.packedGroup 6 0x8e4acf88bf08ea018429e9611000d0026000813500ee000405980090262371423a80ed011600d4262959d023e0c7c06092710212025447588d7235602b4295932c8013021c23a8001066605f4059813102ca027c0768231098a567cb2c88bf118623148b288d7230e06e429e8095180a51b42b580ad06e60e94072840302b9001e5ca808e800302cc0038003000203fc6ab919f00e900060a38001002e00248cf813e8013051c0008017001200348cf8096801b051c006847310224c6c4e9918700ee03b408e84c5012500368cf812c801304bc09680190012046c08b4009825e025c0a3931b139a019429e9611001a02e2000c0e1010e00040a383a1022203b436488112e9500060438475028e018408886c926362734a6c800100124e9c085811b296603040bf8161011d00360978075028e025c98d89d3230e046c08b84dd0b66003200bc00301fe03a404c810f1d76047498d8473102203544e689d300ca14f48c396110ad204142d994b301ed001e0598007236201dc6ab8147002e021c0a5814f01da08d4b2c810b007a051c043823501da053c0a591b1011657b420c860713664f8c685932f09f613f4330959d1706033c9754017828e021c00b808f2a1613b40454017829e052c01e8047054a427c02d91c5032618cc8c88776800f03840598007013e022400b8147003601dc043808f01da047411784c500760aac060951b11b2255407180450115006e0978076802f067c03b400da9660432003c0b3000e027c6ab8037028e08ec006806f1186235c00b80ed098a0aacb2c951b021607ec0604017829e052c03788c5230e231c45b84750db211ec00d801d0c625c6425c84d9009a042c251811b0562030429a8407002e02da00ec08f02d6050c884808d0bfe1b9a00bc6312e321d1c25c930d14110036303800d013a029405d950b015500366ab823b003a022a003c09f0db2051c059823b001a11ec00380170112030407693b32cb2042a00bc037028e0224076806f098a0632003d67102d6026c24f82a90a6a11ec02d80b30112001ca01810a800f01bc4629187117e45944638905006e08ec2d9804d197612e495085ff000e06740e2400d828e02cc379800d0082230c46288d7230e005ca5b80c0802f022c01b808901da005c9c3400d8136127c02d80b3001a05ac10e89b30876342ca7880b529ba01e45b08bd128ae1484b4c8bce801b051c379808b29ea23148c3823b00b602240a7853d080e1304aa480b7247215ac81d87470bca10643fe8c8b001a4f8c13084fd0bb100f6969863f009637140d58051008e064c02b80548057017c0434029828e02a411b80a4804b17141ce8bb2804308e41594005800a02ca007c39510220d2a002c00501c2008c007401d898248e2007c1110042003c0c8800f00420094015801d013e04dc044803f028e2044239847d094200ec26282ab043208a406085350051007601f847d003900ae007802b0042022c01e809f0466018c09b8147011220442608462807b003c015802100c604bc09b8089028e204411b808b0982010c23780ed007a15c4046811d018214f480280950832181c2d2811922d217fc15381de80c7008401fc135001d00ae010919f001e00840439299025e04d40a38137023a00fc2398811013e018c07880d5007613140154063830a049a01fc0ff01de05ec04e80cd030a00fc0389564804b00948cf8020804b0084007802500c6022c08580890b6604bc0584063801e04740104025804204dc007402180424314096402180da464c03180250042003c03b805f018a02241c180b7100e172403580ed02360304b879153133e027c46480372a1d01ae26281072b3d018e0369193001e009403b806300d6022403f808d2532017c05b80c1013e201cb87860d250501fe1c1802480d711dc08d89f300be022407680b7098a0aca031c021018a009608890a900ee01ac0108063021616cc29b800f0e86454c04f80250b2a051a031c10b00d601dc046805f00fe02dc6c4860d00c501fe3a296cf001d01ae0448077001e01ac09980ec80d7003c23b810b024203049b7805f847e018a012c06f2312531a010c06d232601dc07a800f801e020a00ac54f03fd003e0128023010a009402f85970042017c2cb813d001e017c2cb811109020f8409580ed235e0564073400f80be165c09e8597011605d407c805f090201b40a0814700d604ac0888173001e042c2df8b5f02b603b42bc88ef11d652ac48288d7235e17fc00a809e80d7008402fc08700fe017c0448005098201dc070806b0142044409d8080814313042e583e101f213940ba85eb172d01ae260811100d602060a3812700c501ae09d84c10b960f8407c84e502ea2e5c1c185f080cf115436e86db25560fea02fc05f0115018e94c809e80bf01fc8cf8076804b001407040198aba11d40c0812c801f05440694005800a003c0b14005800a01fc0314011898a03c2002c0110032126403b805f098211b403185cb000a019c241812301820094b2386c725de1472033c00500c6172c23684c10932044436480250071001603184c10aba0f8400784e501da03e40ba8b67236213042e58b97007a044405080c10252051c4088005173a0d040e58b7c80bf01dc00896890111004602f8019001e01dc00884c10106172c04f803f00ce04443a4849680cf) (q (ReplayFast.packedGroup 6 0x924099914c805703641878cc68043008400f84a302ce5ab400081372d8200a412e8027028e15240b485e5253e25f400080b301fa0cd4068857d05a230b428f8c1e8043128c0b396ad000215240b485e50b520f040104029ad5a04e4000402780521a1a010c16f198d007e012801f0042009c25784e30266211a013c01f004a52ccacc81670bca16a4251877100b10086012801f02ce17942d484a30096008494f915110a252cc25780dd1eb20b9c02b8d0e803f00940b385e52d5a009c02585a9094600042a4915108f2007c27d82a50561009e0b385e50b525ab400085fb0116036c00140258bca059c9f68021ad5a000200fd40112f5006642e8171003100769a6822d24de113a005c00b0105006e26380b280330e3403d40178016051c0088005001a050400b400d82fa160c002800d00060172006c17d0016051c00880190282160a005c01d01160044002800b013e006c043968900ee007c088800d022a53dc303401f8036021c005809f25fa001200dc00502fa0074045826f0006002c04f91b10035007600e814b029e0044005809f000a007c281801f29ee001200fc00b013e004423c8005003a46bc006401d82fa0b82005c01102fa0014005801f0006022c0108087072a02cc0a5814f03660ccc09e812b02ea03e4076827501820aac00e8b6f16ee234c1e588a1113a45945ba8b7902b6147c0648b72804305f42c1801f800a4a3c00b401d82ea5bb4076400b800a05f4011801d0a9e007c0e3800a803f00740be812b0b05007600c80c100460384059800503660ccc0bc810b0b7e125400e808f134613c420c86072c7a48f4076401d818200140bc810b02aa02cc2df814b02fa127c102801d043a05ac00f835127c610ec06b8582803f15bc5d5401d800a127c102817902161b64043814b029e05f44c88c292666065c6b480b70bde0f2c1a880248033008c002817d232e002a002c0050121004e6408b7f0a4e31fa000c0050001004600280910022022c0098003251e00c40418017a37e0032009c0050025001e0a680068023001400881110027008c00040118022042c044801301da467c03b8017028e0904b2c80b2802f001400980ed011200448cf8077006a11cc08585370296024400b80c1003222fc0348239047e021c04f805f232e036c0054019800a018404891650dd649b40a6831f172a23ec047961101c1005e00280890022004c8cf807700c211cc076810b0a6e02441958017011e0064acf88bf2c2203849948027269d006600280910472054c1298086802f00140488b95232e13aa009c005011200440008013000a58c40484013821602cc0478005004604442d985370122005c4ca801300ee04eca63814680270014048802302221c3c05781572536027c01b823f00c211cc0098068802f099c36f848f09e216cc252853712b625ac092858b029a212403e8739009e102a009c48f09e211cc2d98537117e23144b59559230e04942c586cb0d9a4b2427c856906f6007ca214011800a0004008919f016602240768077002e004c05b4017898a008c0888473100e1724010802b00d5004e00280910296053c0098267002d004e13484a304be1d141b194f7075e01ec94585f9052a4e8410b866e802300140a58091029e0124008801304d200642c1825f0e8a0d8ca7b83af251617e414a80670d3219ba00dc26f0b05006613484a302ce17941358442802f57142c14013800a024423e813b252d00460598023011202dc2e4801300ee04bc2f88005012204bc0418089022202dc403928f0276021c1e583050021004e002809104ce004c002809104ce022405b8023022211cc25193e900be4a64041809f006e01a4462918703d658bc0604013ab8a35b2004c009177900464218c86801f1b248814009ae024d74385400181220224000928f000202cc004800b232e0002006c24d01c1002e0708013011d0026004800b2d8201dc07681110296042c06d9659047e027a005c00b2d820edc12983dd25fa465c2298f5d1f9a19443a493ad28fa54f4174400b842a0524004c11b0012006403b80e100c2094cae29601232e04440a5808f2c22036c45f957b013d0026004847b0092094c1ee919708a64b5cae2874b08724eb4ac585e9297a02fc5c34009826200c488383dd2ba65b342298749004e057c0fa4001811202cc00080090016000c17080f909ca03cc00885cb02ea2e645cb800d0eaa228444a8889113617ac33a8b7d173a2e7c5cd8581014d002600780df001600246af919f01d6043c00b81290179003e14d953f0106002c0078008802f066c9d1956c801f004427285cb01f205d45cb85f1001a0bf42418076801b26cc21d8b848017002409d85828013021c00680090106051c07081110b964c6c4e9918700a603b2004c1471ada003404185cb0016051c2e580090222274c8c384dd0071002e096813f00164c6c36489d304ee4abc8c3810d001e137418f95bb022d0036006808680230614008400d801a020c0a381750b0603e41ca85cb002e46c48cf80ed013e13942198607098a08bc60640179326051c24f909f055e05142aa85eb17022da49738113079620a45bd833f175100369ec85828013044498d80e0800300040048d57026a01d2004c001001204d403b40098012000405981310222021c07080ed0472596408581670372) (ReplayFast.packedGroup 4 0x36c01e80332e7200b2004c011002e020c09c8147001a01dc004808b08e2007c0438231002e020c01b8011024204cc03480c101da230c15588d70036546a004c01f010e005c04180010216008c070814f029600440028009281618c407680b300421d1c05b884b0b7a1b641ac814705560e5c009801d2cee491c62b401d8002311c98b952f10c20b6c00e401383660024008801701060004059801f281600843a3810b016e18c40438359028e0e5c017914d06160b041648fab116a0b7c3b7808f0a0e13c400940218c620004085847f102620bc05b857b0145007e00b8083000a1414004c017010600240a3800b82720042004c00b002211fc00f823b066606cc010802502661d2c076821d02d60aac36c8008804b008400580010216008c070808d000a007c11d838f016e212c36c91970186023c0e186710caa30aa010c00b002211fc04680050366008405b80b30f8e1b641ee96bd043a05ac5f34021801600440028333036604cc07682ab0db20f74993821d02d64d745e5401f80ee00360068087251e001200cc01701050036008826f026e00340414001800a52ccb5680010042440400f96ad094605bc95e801880435ab46c28000803f053c00f81670bca16a4b5684a3004a00040598549026e05a4b60802904ba009c01095150056))) (q (q (ReplayFast.packedGroup 3 0x4c997808f01f625749b680b28027094c002400f800a005c041800f07863e4a007c00d00ee002400b808301ea11e4002814f0002003c252816d29ee455c12f8269019634a2007c0b7001a01dc0048017010603d423c800508ee0184000810b01c21b2424a884b0026023c24f932f296e07dc12180c116a624ac0074013816e0384000810b0d92005c041800d00ee11dc1e9812101825adc005c9cd0a8a06f2000c0010031002600c80110026179c23f882f0242002c0a38009013e053c0a5800d00ee001436c80db007a06ac0398461010e022c0da849f046a2ebc60740138012027c011814f029600440028001016e) (ReplayFast.packedGroup 2 0x11dc00b80830002042c36481210182003c07682ff23320f4c003400f8022005c0c4400b80120444008800504a600640028121265e0014060808f001646fc070400b8002042c2a1800d00ee11dc030800f016e5844005400f801e0014000800d0e9a1d1403b801702160234070806108ee020c09080c10a86)) (q (ReplayFast.packedGroup 1 0x4440858087000611dc11c808b08f2001c07084a5001e03b436f8013002a0302009c5432332031c60240078022002c0048005001a01dc04381110472) (ReplayFast.packedGroup 0 0x800b00120034002801100ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41914 : (runProg 6 (evenMask 217) (s41914,get4 s41914 0) p41914).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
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
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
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
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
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
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [41, 47] [4] 0 0 (by decide))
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
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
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
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h4 h8 h56 h68 h78 h85 h86 h104 h108
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s41914 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3166,Z7338,(R u1 Z3 1)⟩,⟨Z1011,Z3864,Z1011,Z1011⟩,⟨Z1773,(R Z5444 u86 86),Z1773,Z1773⟩,⟨Z2542,(R (R Z6736 u4 4) u68 68),Z2542,Z2542⟩⟩,⟨⟨(R u8 Z356 8),Z3293,(R Z7540 u104 104),(R u8 Z356 8)⟩,⟨(R u8 Z1215 8),(R Z4336 u86 86),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u101 Z1940 101),Z5729,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2657,(R (R Z6804 u4 4) u68 68),Z2657,Z2657⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z3489,Z7784,(R (R Z617 u68 68) u108 108)⟩,⟨(R u27 Z1400 27),(R Z4576 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2219 u108 108),(R (R Z5960 u4 4) u68 68),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2793,(R (R Z6880 u4 4) u68 68),Z2793,Z2793⟩⟩,⟨⟨Z783,Z3712,Z783,Z783⟩,⟨(R u91 Z1585 91),Z5005,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2382,Z6364,Z2382,Z2382⟩,⟨(R u121 Z2943 121),(R Z7074 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3188,Z7431,(R u65 Z22 65)⟩,⟨(R Z1040 u68 68),Z4068,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1823,(R Z5478 u86 86),Z1823,Z1823⟩,⟨Z2567,(R (R Z6753 u4 4) u68 68),Z2567,Z2567⟩⟩,⟨⟨(R u65 Z441 65),Z3310,(R (R Z7660 u104 104) u108 108),(R u65 Z441 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4388,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z1998 101),Z5766,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2681,(R (R (R Z6832 u4 4) u68 68) u108 108),Z2681,Z2681⟩⟩,⟨⟨(R u78 Z701 78),Z3570,(R Z7807 u104 104),(R u78 Z701 78)⟩,⟨(R Z1469 u21 21),Z4632,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2236,(R (R (R Z5997 u4 4) u68 68) u104 104),Z2236,Z2236⟩,⟨Z2839,Z6934,Z2839,Z2839⟩⟩,⟨⟨(R u78 Z819 78),Z3750,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1628,Z5029,Z1628,Z1628⟩,⟨Z2421,(R Z6508 u108 108),Z2421,Z2421⟩,⟨(R u121 Z2975 121),Z7119,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3207,(R Z7463 u104 104),(R u65 Z66 65)⟩,⟨Z1115,Z4204,Z1115,Z1115⟩,⟨(R u37 Z1876 37),Z5601,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2587,(R (R Z6770 u4 4) u68 68),Z2587,Z2587⟩⟩,⟨⟨Z501,Z3373,Z7695,Z501⟩,⟨Z1354,Z4460,Z1354,Z1354⟩,⟨Z2128,(R Z5784 u56 56),Z2128,Z2128⟩,⟨Z2697,(R (R (R Z6848 u4 4) u68 68) u104 104),Z2697,Z2697⟩⟩,⟨⟨(R u78 Z717 78),Z3614,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1511,Z4688,Z1511,Z1511⟩,⟨(R u37 Z2290 37),Z6044,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z2890,Z6979,Z2890,Z2890⟩⟩,⟨⟨Z904,Z3786,Z904,Z904⟩,⟨Z1651,(R Z5322 u86 86),Z1651,Z1651⟩,⟨Z2443,(R (R Z6604 u104 104) u108 108),Z2443,Z2443⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7149 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3262,Z7502,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1186 85),Z4280,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1901 101),(R Z5659 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2623,(R (R Z6787 u4 4) u68 68),Z2623,Z2623⟩⟩,⟨⟨(R u91 Z558 91),Z3434,(R Z7745 u104 104),(R u91 Z558 91)⟩,⟨(R u91 Z1382 91),Z4524,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2163,(R Z5849 u56 56),Z2163,Z2163⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R (R Z6864 u4 4) u68 68) u108 108),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z754,Z3647,Z754,Z754⟩,⟨(R u78 Z1542 78),Z4942,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2341,(R Z6202 u104 104),Z2341,Z2341⟩,⟨(R u57 Z2918 57),(R Z7010 u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z935 u86 86),Z3823,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1712,Z5405,Z1712,Z1712⟩,⟨Z2464,(R (R Z6719 u4 4) u68 68),Z2464,Z2464⟩,⟨Z3105,(R Z7230 u104 104),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3173,(R Z7372 u104 104),(R u1 Z7 1)⟩,⟨(R Z1015 u4 4),Z3874,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1788,(R Z5457 u86 86),Z1788,Z1788⟩,⟨Z2551,(R (R (R Z6740 u4 4) u68 68) u104 104),Z2551,Z2551⟩⟩,⟨⟨(R u8 Z363 8),Z3298,Z7633,(R u8 Z363 8)⟩,⟨Z1236,(R Z4352 u86 86),Z1236,Z1236⟩,⟨(R u37 Z1960 37),(R Z5743 u56 56),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2667,(R (R Z6820 u4 4) u68 68),Z2667,Z2667⟩⟩,⟨⟨(R Z642 u14 14),Z3509,Z7789,(R Z642 u14 14)⟩,⟨(R u27 Z1404 27),Z4591,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2224,(R (R Z5970 u4 4) u68 68),Z2224,Z2224⟩,⟨(R Z2803 u86 86),Z6889,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u8 Z795 8),Z3721,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u91 Z1592 91),Z5014,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2401,Z6378,Z2401,Z2401⟩,⟨(R u57 Z2947 57),Z7080,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3195,Z7442,(R u65 Z27 65)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),Z4092,(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨Z1830,(R (R Z5495 u56 56) u86 86),Z1830,Z1830⟩,⟨Z2573,(R (R (R Z6757 u4 4) u68 68) u108 108),Z2573,Z2573⟩⟩,⟨⟨Z475,Z3314,(R Z7664 u104 104),Z475⟩,⟨Z1321,(R Z4408 u56 56),Z1321,Z1321⟩,⟨(R u8 Z2029 8),Z5771,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2685,(R (R Z6836 u4 4) u68 68),Z2685,Z2685⟩⟩,⟨⟨(R u78 Z705 78),Z3577,(R Z7812 u104 104),(R u78 Z705 78)⟩,⟨Z1477,Z4648,Z1477,Z1477⟩,⟨Z2240,(R (R (R Z6002 u4 4) u68 68) u108 108),Z2240,Z2240⟩,⟨Z2847,(R Z6939 u108 108),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z859 65),Z3755,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1632,Z5040,Z1632,Z1632⟩,⟨Z2431,(R Z6542 u108 108),Z2431,Z2431⟩,⟨(R u121 Z2979 121),Z7126,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3211,(R Z7467 u104 104),(R u65 Z70 65)⟩,⟨(R Z1169 u21 21),Z4228,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1881 37),Z5610,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2591,(R (R Z6774 u4 4) u68 68),Z2591,Z2591⟩⟩,⟨⟨Z512,Z3380,Z7700,Z512⟩,⟨Z1358,Z4476,Z1358,Z1358⟩,⟨Z2134,Z5789,Z2134,Z2134⟩,⟨(R u37 Z2703 37),(R (R Z6852 u4 4) u68 68),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u78 Z722 78),Z3618,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R Z1523 u14 14),Z4704,(R Z1523 u14 14),(R Z1523 u14 14)⟩,⟨(R u101 Z2304 101),Z6056,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2898,Z6988,Z2898,Z2898⟩⟩,⟨⟨Z908,Z3795,Z908,Z908⟩,⟨Z1655,Z5347,Z1655,Z1655⟩,⟨Z2447,(R Z6624 u104 104),Z2447,Z2447⟩,⟨Z3072,(R Z7153 u108 108),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R Z272 u14 14),Z3267,Z7509,(R Z272 u14 14)⟩,⟨Z1193,Z4296,Z1193,Z1193⟩,⟨(R u37 Z1908 37),(R Z5689 u56 56),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2639,(R (R Z6791 u4 4) u68 68),Z2639,Z2639⟩⟩,⟨⟨(R Z586 u4 4),Z3443,(R Z7753 u108 108),(R Z586 u4 4)⟩,⟨(R u91 Z1387 91),(R Z4539 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2167 u108 108),(R Z5864 u56 56),(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨Z2760,(R (R (R Z6868 u4 4) u68 68) u108 108),Z2760,Z2760⟩⟩,⟨⟨Z760,Z3665,Z760,Z760⟩,⟨(R u27 Z1554 27),(R Z4959 u86 86),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2353 u14 14),Z6286,(R Z2353 u14 14),(R Z2353 u14 14)⟩,⟨(R u121 Z2930 121),(R Z7014 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u27 Z954 27),Z3833,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1735,(R Z5414 u56 56),Z1735,Z1735⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R (R Z6723 u4 4) u68 68) u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨(R u57 Z3118 57),(R Z7249 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3178,Z7399,(R u1 Z11 1)⟩,⟨Z1026,Z3880,Z1026,Z1026⟩,⟨Z1812,(R Z5466 u86 86),Z1812,Z1812⟩,⟨Z2557,(R (R Z6744 u4 4) u68 68),Z2557,Z2557⟩⟩,⟨⟨(R u8 Z373 8),Z3302,(R Z7644 u104 104),(R u8 Z373 8)⟩,⟨(R (R Z1250 u72 72) u86 86),(R Z4360 u86 86),(R (R Z1250 u72 72) u86 86),(R (R Z1250 u72 72) u86 86)⟩,⟨(R u37 Z1970 37),(R Z5749 u56 56),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2673 u56 56),(R (R Z6824 u4 4) u68 68),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨(R u78 Z647 78),Z3536,(R (R Z7797 u104 104) u108 108),(R u78 Z647 78)⟩,⟨(R u91 Z1424 91),Z4600,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2228,(R (R Z5976 u4 4) u68 68),Z2228,Z2228⟩,⟨Z2817,(R Z6893 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u78 Z804 78),Z3727,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1606,Z5018,Z1606,Z1606⟩,⟨Z2407,(R Z6462 u104 104),Z2407,Z2407⟩,⟨(R u57 Z2951 57),(R Z7087 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3199,Z7451,(R (R u65 Z34 65) u69 69)⟩,⟨Z1107,(R Z4107 u56 56),Z1107,Z1107⟩,⟨(R (R Z1865 u104 104) u108 108),Z5529,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2579,(R (R Z6761 u4 4) u68 68),Z2579,Z2579⟩⟩,⟨⟨(R Z484 u14 14),Z3319,(R Z7670 u108 108),(R Z484 u14 14)⟩,⟨Z1330,Z4428,Z1330,Z1330⟩,⟨(R u121 Z2100 121),(R Z5775 u56 56),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2689,(R (R (R Z6840 u4 4) u68 68) u104 104),Z2689,Z2689⟩⟩,⟨⟨(R u78 Z709 78),Z3591,(R Z7817 u104 104),(R u78 Z709 78)⟩,⟨Z1496,(R Z4660 u56 56),Z1496,Z1496⟩,⟨Z2245,(R (R Z6011 u4 4) u68 68),Z2245,Z2245⟩,⟨Z2854,Z6948,Z2854,Z2854⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z3763,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1642,(R Z5219 u86 86),Z1642,Z1642⟩,⟨Z2435,Z6556,Z2435,Z2435⟩,⟨Z2998,(R Z7137 u104 104),Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3240,(R Z7472 u108 108),(R u1 Z101 1)⟩,⟨(R u85 Z1176 85),Z4248,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1890 101),Z5616,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2595,(R (R Z6778 u4 4) u68 68),Z2595,Z2595⟩⟩,⟨⟨(R u27 Z531 27),Z3410,Z7728,(R u27 Z531 27)⟩,⟨(R u27 Z1371 27),Z4492,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2140,(R Z5813 u56 56),Z2140,Z2140⟩,⟨(R u37 Z2714 37),(R (R (R (R Z6856 u4 4) u68 68) u104 104) u108 108),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z726,Z3633,Z726,Z726⟩,⟨Z1527,(R Z4716 u56 56),Z1527,Z1527⟩,⟨(R u101 Z2313 101),(R Z6072 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z2907,Z6998,Z2907,Z2907⟩⟩,⟨⟨Z924,Z3813,Z924,Z924⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5375,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2451,Z6684,Z2451,Z2451⟩,⟨Z3077,Z7167,Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3274,(R Z7523 u104 104),(R u8 Z308 8)⟩,⟨Z1202,Z4308,Z1202,Z1202⟩,⟨(R u37 Z1912 37),Z5708,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2645,(R (R Z6796 u4 4) u68 68),Z2645,Z2645⟩⟩,⟨⟨(R Z591 u4 4),Z3449,(R Z7771 u104 104),(R Z591 u4 4)⟩,⟨(R u91 Z1392 91),Z4552,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2175,(R Z5871 u56 56),Z2175,Z2175⟩,⟨(R Z2775 u56 56),(R (R Z6872 u4 4) u68 68),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨Z770,Z3689,Z770,Z770⟩,⟨(R u27 Z1564 27),Z4981,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u78 Z2362 78),(R Z6318 u104 104),(R u78 Z2362 78),(R u78 Z2362 78)⟩,⟨(R u121 Z2934 121),Z7041,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z971 91),Z3841,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1753,(R Z5433 u86 86),Z1753,Z1753⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z6727 u4 4) u68 68),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨(R u121 Z3138 121),(R Z7266 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3183,Z7424,(R u1 Z17 1)⟩,⟨(R Z1036 u68 68),Z3888,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1818,(R Z5470 u86 86),Z1818,Z1818⟩,⟨Z2562,(R (R Z6748 u4 4) u68 68),Z2562,Z2562⟩⟩,⟨⟨(R u1 Z417 1),Z3306,Z7648,(R u1 Z417 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4372,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z1974 37),Z5760,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2677,(R (R Z6828 u4 4) u68 68),Z2677,Z2677⟩⟩,⟨⟨(R Z670 u69 69),Z3564,(R (R Z7801 u104 104) u108 108),(R Z670 u69 69)⟩,⟨(R u91 Z1428 91),Z4616,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2232,(R (R Z5990 u4 4) u68 68),Z2232,Z2232⟩,⟨(R Z2830 u56 56),Z6899,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z810,Z3745,Z810,Z810⟩,⟨Z1622,(R Z5025 u56 56),Z1622,Z1622⟩,⟨Z2415,Z6494,Z2415,Z2415⟩,⟨(R u57 Z2955 57),Z7107,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3203,Z7457,(R u1 Z42 1)⟩,⟨Z1111,Z4120,Z1111,Z1111⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),(R Z5582 u56 56),(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨Z2583,(R (R Z6765 u4 4) u68 68),Z2583,Z2583⟩⟩,⟨⟨Z495,Z3337,Z7688,Z495⟩,⟨Z1347,Z4444,Z1347,Z1347⟩,⟨Z2117,(R Z5779 u56 56),Z2117,Z2117⟩,⟨Z2693,(R (R Z6844 u4 4) u68 68),Z2693,Z2693⟩⟩,⟨⟨(R u78 Z713 78),Z3602,Z7836,(R u78 Z713 78)⟩,⟨Z1504,Z4672,Z1504,Z1504⟩,⟨(R u37 Z2281 37),(R (R Z6018 u4 4) u68 68),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z2858,Z6971,Z2858,Z2858⟩⟩,⟨⟨Z894,Z3778,Z894,Z894⟩,⟨Z1647,(R Z5294 u56 56),Z1647,Z1647⟩,⟨Z2439,Z6580,Z2439,Z2439⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7142,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3251,Z7481,(R u65 Z126 65)⟩,⟨Z1181,Z4264,Z1181,Z1181⟩,⟨(R u101 Z1895 101),(R Z5639 u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2616,(R (R Z6783 u4 4) u68 68),Z2616,Z2616⟩⟩,⟨⟨(R u91 Z548 91),Z3417,(R (R Z7741 u104 104) u108 108),(R u91 Z548 91)⟩,⟨(R u91 Z1378 91),Z4508,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2152,Z5829,Z2152,Z2152⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R (R Z6860 u4 4) u68 68) u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z733,Z3641,Z733,Z733⟩,⟨Z1533,Z4728,Z1533,Z1533⟩,⟨(R u101 Z2322 101),(R Z6138 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z2911 u104 104),Z7006,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R Z931 u86 86),Z3818,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5379,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2455,(R (R Z6714 u4 4) u68 68),Z2455,Z2455⟩,⟨Z3100,Z7176,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3283,Z7529,(R (R Z349 u69 69) u72 72)⟩,⟨(R u8 Z1207 8),(R Z4324 u86 86),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u101 Z1936 101),(R Z5713 u56 56),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2650,(R (R Z6800 u4 4) u68 68),Z2650,Z2650⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z3465,(R Z7778 u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u27 Z1396 27),Z4564,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2195,(R (R Z5956 u4 4) u68 68),Z2195,Z2195⟩,⟨(R Z2779 u56 56),(R (R Z6876 u4 4) u68 68),(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨Z775,Z3694,Z775,Z775⟩,⟨(R u27 Z1571 27),Z4988,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u78 Z2368 78),Z6354,(R u78 Z2368 78),(R u78 Z2368 78)⟩,⟨(R u121 Z2939 121),(R Z7060 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z989,Z3860,Z989,Z989⟩,⟨Z1762,(R (R Z5439 u56 56) u86 86),Z1762,Z1762⟩,⟨(R u121 Z2525 121),(R (R Z6731 u4 4) u68 68),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u121 Z3150 121),(R Z7272 u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3168,(R Z7354 u104 104),(R u1 Z4 1)⟩,⟨(R Z1012 u4 4),Z3866,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨Z1782,(R Z5447 u86 86),Z1782,Z1782⟩,⟨Z2544,(R (R Z6737 u4 4) u68 68),Z2544,Z2544⟩⟩,⟨⟨(R u8 Z357 8),Z3294,(R Z7542 u104 104),(R u8 Z357 8)⟩,⟨(R u8 Z1218 8),(R Z4340 u86 86),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u101 Z1941 101),Z5730,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2661,(R (R Z6805 u4 4) u68 68),Z2661,Z2661⟩⟩,⟨⟨Z618,Z3491,Z7785,Z618⟩,⟨(R u27 Z1401 27),Z4580,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2220 u108 108),(R (R Z5962 u4 4) u68 68),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2800,(R (R Z6881 u4 4) u68 68),Z2800,Z2800⟩⟩,⟨⟨(R u8 Z785 8),Z3715,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u91 Z1586 91),Z5010,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2388,Z6365,Z2388,Z2388⟩,⟨(R u121 Z2944 121),(R Z7075 u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3192,Z7432,(R u65 Z23 65)⟩,⟨(R Z1041 u68 68),Z4080,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1824,(R (R Z5490 u56 56) u86 86),Z1824,Z1824⟩,⟨Z2568,(R (R Z6754 u4 4) u68 68),Z2568,Z2568⟩⟩,⟨⟨(R u65 Z447 65),Z3311,(R Z7661 u104 104),(R u65 Z447 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4392,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z1999 101),Z5767,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2682,(R (R Z6833 u4 4) u68 68),Z2682,Z2682⟩⟩,⟨⟨(R u78 Z702 78),Z3572,(R Z7809 u104 104),(R u78 Z702 78)⟩,⟨Z1470,(R Z4636 u56 56),Z1470,Z1470⟩,⟨Z2237,(R (R (R Z5998 u4 4) u68 68) u104 104),Z2237,Z2237⟩,⟨Z2841,Z6935,Z2841,Z2841⟩⟩,⟨⟨Z822,Z3752,Z822,Z822⟩,⟨Z1629,Z5033,Z1629,Z1629⟩,⟨Z2427,Z6534,Z2427,Z2427⟩,⟨(R u121 Z2976 121),(R Z7121 u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3208,(R Z7464 u104 104),(R u65 Z67 65)⟩,⟨Z1148,Z4212,Z1148,Z1148⟩,⟨(R u37 Z1878 37),(R Z5604 u56 56),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2588,(R (R (R Z6771 u4 4) u68 68) u104 104),Z2588,Z2588⟩⟩,⟨⟨(R u78 Z504 78),Z3375,Z7696,(R u78 Z504 78)⟩,⟨Z1355,Z4464,Z1355,Z1355⟩,⟨Z2129,(R Z5785 u56 56),Z2129,Z2129⟩,⟨Z2698,(R (R (R Z6849 u4 4) u68 68) u108 108),Z2698,Z2698⟩⟩,⟨⟨(R u78 Z719 78),Z3615,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1513,Z4692,Z1513,Z1513⟩,⟨(R u37 Z2291 37),Z6046,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2892,Z6980,Z2892,Z2892⟩⟩,⟨⟨Z905,Z3789,Z905,Z905⟩,⟨Z1652,(R (R Z5323 u56 56) u86 86),Z1652,Z1652⟩,⟨Z2444,(R Z6606 u104 104),Z2444,Z2444⟩,⟨Z3052,(R Z7150 u104 104),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3263,(R Z7504 u104 104),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1187 85),Z4284,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5661,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2626,(R (R Z6788 u4 4) u68 68),Z2626,Z2626⟩⟩,⟨⟨Z565,Z3436,(R Z7746 u104 104),Z565⟩,⟨(R u91 Z1383 91),Z4528,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2164 u108 108),Z5854,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R (R Z6865 u4 4) u68 68) u108 108),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z755,Z3649,Z755,Z755⟩,⟨(R u78 Z1545 78),(R Z4953 u86 86),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2350,(R Z6208 u108 108),Z2350,Z2350⟩,⟨(R u57 Z2926 57),(R Z7011 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z936,Z3824,Z936,Z936⟩,⟨Z1726,(R Z5408 u56 56),Z1726,Z1726⟩,⟨Z2465,(R (R Z6720 u4 4) u68 68),Z2465,Z2465⟩,⟨(R u57 Z3106 57),Z7233,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3174,(R Z7375 u104 104),(R u1 Z8 1)⟩,⟨Z1016,Z3875,Z1016,Z1016⟩,⟨Z1791,(R Z5462 u86 86),Z1791,Z1791⟩,⟨Z2553,(R (R (R Z6741 u4 4) u68 68) u108 108),Z2553,Z2553⟩⟩,⟨⟨(R u8 Z367 8),Z3299,(R Z7636 u108 108),(R u8 Z367 8)⟩,⟨Z1245,(R (R Z4355 u56 56) u86 86),Z1245,Z1245⟩,⟨(R u37 Z1961 37),Z5745,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2668 u56 56),(R (R (R Z6821 u4 4) u68 68) u104 104),(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨(R Z643 u14 14),Z3510,Z7791,(R Z643 u14 14)⟩,⟨(R u91 Z1421 91),Z4592,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2225,(R (R Z5971 u4 4) u68 68),Z2225,Z2225⟩,⟨(R Z2804 u86 86),Z6890,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z796,Z3722,Z796,Z796⟩,⟨(R u91 Z1596 91),Z5015,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2403,Z6390,Z2403,Z2403⟩,⟨(R u57 Z2948 57),Z7083,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3196,(R Z7445 u104 104),(R u65 Z31 65)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),Z4096,(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86)⟩,⟨Z1832,(R Z5502 u86 86),Z1832,Z1832⟩,⟨Z2574,(R (R Z6758 u4 4) u68 68),Z2574,Z2574⟩⟩,⟨⟨(R Z480 u14 14),Z3315,(R Z7665 u104 104),(R Z480 u14 14)⟩,⟨Z1324,Z4412,Z1324,Z1324⟩,⟨(R Z2032 u56 56),Z5772,(R Z2032 u56 56),(R Z2032 u56 56)⟩,⟨Z2686,(R (R Z6837 u4 4) u68 68),Z2686,Z2686⟩⟩,⟨⟨(R u78 Z706 78),Z3578,(R Z7813 u104 104),(R u78 Z706 78)⟩,⟨(R u85 Z1481 85),Z4652,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2241,(R (R Z6006 u4 4) u68 68),Z2241,Z2241⟩,⟨Z2850,Z6943,Z2850,Z2850⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z3756,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1635,Z5201,Z1635,Z1635⟩,⟨Z2432,(R Z6544 u108 108),Z2432,Z2432⟩,⟨(R u121 Z2980 121),(R Z7129 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3219,(R Z7468 u108 108),(R u65 Z71 65)⟩,⟨Z1173,Z4232,Z1173,Z1173⟩,⟨(R u37 Z1885 37),Z5611,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2592,(R (R Z6775 u4 4) u68 68),Z2592,Z2592⟩⟩,⟨⟨(R u27 Z518 27),Z3382,Z7702,(R u27 Z518 27)⟩,⟨(R u27 Z1363 27),Z4480,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2135,Z5793,Z2135,Z2135⟩,⟨(R u37 Z2706 37),(R (R Z6853 u4 4) u68 68),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u78 Z723 78),Z3619,(R u78 Z723 78),(R u78 Z723 78)⟩,⟨(R Z1524 u14 14),Z4708,(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨(R u101 Z2307 101),Z6058,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2900,(R Z6993 u104 104),Z2900,Z2900⟩⟩,⟨⟨Z909,Z3799,Z909,Z909⟩,⟨Z1656,(R Z5348 u56 56),Z1656,Z1656⟩,⟨Z2448,(R Z6628 u104 104),Z2448,Z2448⟩,⟨Z3074,(R Z7156 u108 108),Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u86 86),Z3268,Z7512,(R (R (R Z296 u69 69) u72 72) u86 86)⟩,⟨Z1194,(R Z4299 u56 56),Z1194,Z1194⟩,⟨(R u37 Z1909 37),Z5691,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2641,(R (R Z6792 u4 4) u68 68),Z2641,Z2641⟩⟩,⟨⟨(R Z587 u4 4),Z3445,Z7756,(R Z587 u4 4)⟩,⟨(R u91 Z1388 91),(R Z4540 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2168,(R Z5865 u56 56),Z2168,Z2168⟩,⟨Z2762,(R (R Z6869 u4 4) u68 68),Z2762,Z2762⟩⟩,⟨⟨Z761,Z3666,Z761,Z761⟩,⟨(R u27 Z1558 27),(R Z4963 u86 86),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2354 u14 14),Z6288,(R Z2354 u14 14),(R Z2354 u14 14)⟩,⟨(R u121 Z2931 121),(R Z7015 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z964 91),Z3835,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1737,(R Z5421 u86 86),Z1737,Z1737⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R (R Z6724 u4 4) u68 68) u108 108),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨(R u121 Z3132 121),Z7252,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3180,Z7400,(R u1 Z12 1)⟩,⟨Z1028,Z3881,Z1028,Z1028⟩,⟨Z1813,(R Z5467 u86 86),Z1813,Z1813⟩,⟨Z2558,(R (R Z6745 u4 4) u68 68),Z2558,Z2558⟩⟩,⟨⟨Z406,Z3303,(R Z7645 u108 108),Z406⟩,⟨(R (R Z1251 u72 72) u86 86),(R Z4363 u86 86),(R (R Z1251 u72 72) u86 86),(R (R Z1251 u72 72) u86 86)⟩,⟨(R u37 Z1971 37),Z5754,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2674,(R (R Z6825 u4 4) u68 68),Z2674,Z2674⟩⟩,⟨⟨(R u78 Z654 78),Z3539,(R (R Z7798 u104 104) u108 108),(R u78 Z654 78)⟩,⟨(R u91 Z1425 91),Z4604,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2229,(R (R Z5982 u4 4) u68 68),Z2229,Z2229⟩,⟨Z2824,(R Z6894 u108 108),Z2824,Z2824⟩⟩,⟨⟨(R u78 Z806 78),Z3739,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1616,Z5020,Z1616,Z1616⟩,⟨Z2409,(R Z6464 u104 104),Z2409,Z2409⟩,⟨(R u57 Z2952 57),(R Z7088 u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨Z35,Z3200,(R Z7453 u104 104),Z35⟩,⟨Z1108,(R Z4108 u56 56),Z1108,Z1108⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),Z5545,(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨Z2580,(R (R Z6762 u4 4) u68 68),Z2580,Z2580⟩⟩,⟨⟨(R Z485 u14 14),Z3321,Z7673,(R Z485 u14 14)⟩,⟨Z1331,Z4432,Z1331,Z1331⟩,⟨(R u121 Z2102 121),Z5776,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2690,(R (R (R Z6841 u4 4) u68 68) u108 108),Z2690,Z2690⟩⟩,⟨⟨(R u78 Z710 78),Z3593,(R Z7818 u108 108),(R u78 Z710 78)⟩,⟨Z1500,Z4664,Z1500,Z1500⟩,⟨Z2249,(R (R Z6012 u4 4) u68 68),Z2249,Z2249⟩,⟨Z2855,Z6949,Z2855,Z2855⟩⟩,⟨⟨Z883,Z3767,Z883,Z883⟩,⟨Z1643,Z5261,Z1643,Z1643⟩,⟨Z2436,Z6564,Z2436,Z2436⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7138 u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3245,Z7474,(R u1 Z103 1)⟩,⟨(R u85 Z1177 85),Z4252,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1891 101),(R Z5634 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2598,(R (R Z6779 u4 4) u68 68),Z2598,Z2598⟩⟩,⟨⟨(R u91 Z541 91),Z3412,(R Z7733 u104 104),(R u91 Z541 91)⟩,⟨(R u27 Z1372 27),Z4496,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2143,(R Z5819 u56 56),Z2143,Z2143⟩,⟨(R u101 Z2729 101),(R (R (R Z6857 u4 4) u68 68) u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z727,Z3635,Z727,Z727⟩,⟨(R u78 Z1529 78),(R Z4719 u56 56),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u101 Z2316 101),(R Z6076 u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z2908 u104 104),(R Z7001 u104 104),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z925,Z3814,Z925,Z925⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5376,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2452,Z6694,Z2452,Z2452⟩,⟨Z3089,Z7168,Z3089,Z3089⟩⟩⟩,⟨⟨⟨Z326,Z3276,Z7525,Z326⟩,⟨Z1203,Z4312,Z1203,Z1203⟩,⟨(R u37 Z1913 37),Z5710,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2646,(R (R Z6797 u4 4) u68 68),Z2646,Z2646⟩⟩,⟨⟨Z592,Z3460,(R Z7773 u104 104),Z592⟩,⟨(R u91 Z1393 91),Z4556,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2177,(R (R Z5953 u4 4) u68 68),Z2177,Z2177⟩,⟨(R Z2776 u56 56),(R (R Z6873 u4 4) u68 68),(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨Z772,Z3690,Z772,Z772⟩,⟨(R u27 Z1565 27),Z4982,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u78 Z2365 78),(R Z6320 u104 104),(R u78 Z2365 78),(R u78 Z2365 78)⟩,⟨(R u121 Z2935 121),(R Z7045 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z977 91),Z3854,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1759,(R Z5434 u86 86),Z1759,Z1759⟩,⟨(R u57 Z2490 57),(R (R Z6728 u4 4) u68 68),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u121 Z3142 121),(R Z7267 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3184,(R Z7426 u104 104),(R u1 Z18 1)⟩,⟨Z1037,Z3891,Z1037,Z1037⟩,⟨Z1819,(R Z5472 u86 86),Z1819,Z1819⟩,⟨Z2563,(R (R Z6749 u4 4) u68 68),Z2563,Z2563⟩⟩,⟨⟨Z429,Z3307,(R Z7652 u104 104),Z429⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4376,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z1995 101),Z5761,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2678,(R (R Z6829 u4 4) u68 68),Z2678,Z2678⟩⟩,⟨⟨(R u78 Z698 78),Z3566,(R (R Z7802 u104 104) u108 108),(R u78 Z698 78)⟩,⟨(R u91 Z1429 91),Z4620,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2233,(R (R Z5992 u4 4) u68 68),Z2233,Z2233⟩,⟨(R Z2831 u56 56),Z6905,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z813,Z3746,Z813,Z813⟩,⟨Z1625,Z5026,Z1625,Z1625⟩,⟨Z2416,Z6495,Z2416,Z2416⟩,⟨(R u57 Z2956 57),Z7108,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3204,Z7458,(R u1 Z43 1)⟩,⟨Z1112,Z4192,Z1112,Z1112⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),Z5587,(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩,⟨Z2584,(R (R Z6767 u4 4) u68 68),Z2584,Z2584⟩⟩,⟨⟨(R u78 Z496 78),Z3339,(R Z7690 u108 108),(R u78 Z496 78)⟩,⟨Z1348,Z4448,Z1348,Z1348⟩,⟨Z2118,Z5780,Z2118,Z2118⟩,⟨Z2694,(R (R Z6845 u4 4) u68 68),Z2694,Z2694⟩⟩,⟨⟨(R u78 Z714 78),Z3603,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1505,Z4676,Z1505,Z1505⟩,⟨(R u37 Z2284 37),(R (R Z6022 u4 4) u68 68),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z2886,Z6972,Z2886,Z2886⟩⟩,⟨⟨Z896,Z3780,Z896,Z896⟩,⟨Z1648,(R Z5308 u56 56),Z1648,Z1648⟩,⟨Z2440,Z6590,Z2440,Z2440⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7145 u104 104) u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3258,Z7482,(R u65 Z127 65)⟩,⟨Z1182,Z4268,Z1182,Z1182⟩,⟨(R u101 Z1896 101),Z5641,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2618,(R (R Z6784 u4 4) u68 68),Z2618,Z2618⟩⟩,⟨⟨(R u91 Z550 91),Z3420,(R Z7742 u104 104),(R u91 Z550 91)⟩,⟨(R u91 Z1379 91),Z4512,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2160,(R Z5843 u56 56),Z2160,Z2160⟩,⟨(R u101 Z2738 101),(R (R (R Z6861 u4 4) u68 68) u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z739,Z3642,Z739,Z739⟩,⟨(R u78 Z1536 78),Z4732,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2325,(R Z6140 u104 104),Z2325,Z2325⟩,⟨(R u57 Z2915 57),Z7007,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z932 u86 86),Z3820,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5381,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2458,(R (R Z6715 u4 4) u68 68),Z2458,Z2458⟩,⟨(R Z3101 u108 108),(R Z7194 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),(R Z3288 u56 56),(R Z7531 u104 104),(R (R Z350 u69 69) u72 72)⟩,⟨(R u8 Z1209 8),(R Z4328 u86 86),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u101 Z1937 101),Z5714,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2651,(R (R Z6801 u4 4) u68 68),Z2651,Z2651⟩⟩,⟨⟨(R Z614 u108 108),Z3469,(R Z7780 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1397 27),Z4568,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2207,(R (R Z5957 u4 4) u68 68),Z2207,Z2207⟩,⟨Z2780,(R (R Z6877 u4 4) u68 68),Z2780,Z2780⟩⟩,⟨⟨Z776,Z3696,Z776,Z776⟩,⟨(R u27 Z1572 27),Z4995,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u78 Z2371 78),Z6358,(R u78 Z2371 78),(R u78 Z2371 78)⟩,⟨(R u121 Z2940 121),(R Z7061 u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z993,Z3861,Z993,Z993⟩,⟨Z1763,(R Z5440 u86 86),Z1763,Z1763⟩,⟨(R u121 Z2529 121),(R (R Z6732 u4 4) u68 68),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3155,(R Z7299 u104 104),Z3155,Z3155⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3169,(R Z7362 u104 104),(R u1 Z5 1)⟩,⟨(R Z1013 u4 4),Z3868,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨Z1786,(R Z5452 u86 86),Z1786,Z1786⟩,⟨Z2545,(R (R Z6738 u4 4) u68 68),Z2545,Z2545⟩⟩,⟨⟨(R u8 Z361 8),Z3295,(R Z7544 u104 104),(R u8 Z361 8)⟩,⟨Z1232,(R Z4344 u86 86),Z1232,Z1232⟩,⟨Z1958,(R Z5734 u56 56),Z1958,Z1958⟩,⟨Z2662,(R (R Z6818 u4 4) u68 68),Z2662,Z2662⟩⟩,⟨⟨(R Z639 u14 14),Z3495,Z7786,(R Z639 u14 14)⟩,⟨(R u27 Z1402 27),Z4584,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2221 u108 108),(R (R Z5966 u4 4) u68 68),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R Z2801 u86 86),(R (R Z6883 u4 4) u68 68),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u8 Z786 8),Z3716,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u91 Z1590 91),Z5012,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2389,Z6366,Z2389,Z2389⟩,⟨(R u121 Z2945 121),Z7076,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3193,Z7434,(R u65 Z25 65)⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),Z4084,(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,⟨Z1826,(R Z5491 u86 86),Z1826,Z1826⟩,⟨Z2570,(R (R Z6755 u4 4) u68 68),Z2570,Z2570⟩⟩,⟨⟨Z455,Z3312,(R Z7662 u104 104),Z455⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4396,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2000 101),Z5768,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2683,(R (R Z6834 u4 4) u68 68),Z2683,Z2683⟩⟩,⟨⟨(R u78 Z703 78),Z3574,(R Z7810 u104 104),(R u78 Z703 78)⟩,⟨(R Z1473 u21 21),Z4640,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2238,(R (R (R Z5999 u4 4) u68 68) u104 104),Z2238,Z2238⟩,⟨Z2842,Z6936,Z2842,Z2842⟩⟩,⟨⟨(R Z828 u72 72),Z3753,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1630,(R Z5038 u56 56),Z1630,Z1630⟩,⟨Z2429,Z6536,Z2429,Z2429⟩,⟨(R u121 Z2977 121),Z7122,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3209,(R Z7465 u104 104),(R u65 Z68 65)⟩,⟨Z1167,Z4216,Z1167,Z1167⟩,⟨(R u37 Z1879 37),Z5606,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2589,(R (R (R Z6772 u4 4) u68 68) u108 108),Z2589,Z2589⟩⟩,⟨⟨Z505,Z3376,(R Z7697 u104 104),Z505⟩,⟨Z1356,Z4468,Z1356,Z1356⟩,⟨Z2130,Z5787,Z2130,Z2130⟩,⟨Z2699,(R (R Z6850 u4 4) u68 68),Z2699,Z2699⟩⟩,⟨⟨(R u78 Z720 78),Z3616,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1515,(R Z4696 u56 56),Z1515,Z1515⟩,⟨(R u37 Z2294 37),Z6048,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z2894,Z6982,Z2894,Z2894⟩⟩,⟨⟨Z906,Z3792,Z906,Z906⟩,⟨Z1653,Z5342,Z1653,Z1653⟩,⟨Z2445,(R Z6614 u104 104),Z2445,Z2445⟩,⟨Z3066,(R Z7151 u104 104),Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3264,(R Z7505 u108 108),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1188 85),Z4288,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1906 37),(R Z5668 u56 56),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2630,(R (R Z6789 u4 4) u68 68),Z2630,Z2630⟩⟩,⟨⟨Z569,Z3437,(R Z7747 u104 104),Z569⟩,⟨(R u91 Z1384 91),Z4532,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2165 u108 108),(R Z5858 u56 56),(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨Z2753,(R (R (R Z6866 u4 4) u68 68) u108 108),Z2753,Z2753⟩⟩,⟨⟨Z758,Z3661,Z758,Z758⟩,⟨(R Z1548 u86 86),(R Z4954 u86 86),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R Z2351 u14 14),(R Z6262 u104 104),(R Z2351 u14 14),(R Z2351 u14 14)⟩,⟨(R u57 Z2928 57),(R Z7012 u104 104),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u27 Z941 27),Z3825,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1733,Z5409,Z1733,Z1733⟩,⟨Z2471,(R (R Z6721 u4 4) u68 68),Z2471,Z2471⟩,⟨(R u57 Z3111 57),Z7238,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3175,(R Z7376 u104 104),(R u1 Z9 1)⟩,⟨Z1019,Z3876,Z1019,Z1019⟩,⟨Z1799,(R Z5464 u86 86),Z1799,Z1799⟩,⟨Z2554,(R (R Z6742 u4 4) u68 68),Z2554,Z2554⟩⟩,⟨⟨(R u8 Z368 8),Z3300,Z7640,(R u8 Z368 8)⟩,⟨(R (R Z1248 u72 72) u86 86),(R (R Z4356 u56 56) u86 86),(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨(R u37 Z1962 37),(R Z5747 u56 56),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2670 u56 56),(R (R (R Z6822 u4 4) u68 68) u108 108),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z644,Z3512,Z7794,Z644⟩,⟨(R u91 Z1422 91),Z4593,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2226,(R (R Z5972 u4 4) u68 68),Z2226,Z2226⟩,⟨(R Z2805 u86 86),Z6891,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u8 Z797 8),Z3724,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u91 Z1597 91),Z5016,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2404,Z6454,Z2404,Z2404⟩,⟨(R u57 Z2949 57),Z7084,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3197,(R Z7446 u108 108),(R u65 Z32 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4100,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1835,(R (R Z5503 u56 56) u86 86),Z1835,Z1835⟩,⟨Z2577,(R (R Z6759 u4 4) u68 68),Z2577,Z2577⟩⟩,⟨⟨(R Z481 u14 14),Z3316,(R Z7667 u108 108),(R Z481 u14 14)⟩,⟨Z1327,Z4416,Z1327,Z1327⟩,⟨(R u57 Z2067 57),Z5773,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2687,(R (R Z6838 u4 4) u68 68),Z2687,Z2687⟩⟩,⟨⟨(R u78 Z707 78),Z3579,(R Z7814 u104 104),(R u78 Z707 78)⟩,⟨(R u85 Z1482 85),Z4656,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2242,(R (R Z6009 u4 4) u68 68),Z2242,Z2242⟩,⟨Z2852,Z6944,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z866 65),Z3757,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1640,(R Z5209 u86 86),Z1640,Z1640⟩,⟨Z2433,Z6552,Z2433,Z2433⟩,⟨(R u121 Z2981 121),Z7133,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3233,(R Z7469 u108 108),(R Z87 u68 68)⟩,⟨(R Z1174 u21 21),(R Z4240 u56 56),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u37 Z1888 37),Z5612,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2593,(R (R Z6776 u4 4) u68 68),Z2593,Z2593⟩⟩,⟨⟨(R u27 Z522 27),Z3384,Z7703,(R u27 Z522 27)⟩,⟨(R u27 Z1364 27),Z4484,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2138,Z5799,Z2138,Z2138⟩,⟨(R u37 Z2708 37),(R (R Z6854 u4 4) u68 68),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z724,Z3620,Z724,Z724⟩,⟨(R Z1525 u14 14),(R Z4711 u56 56),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R u101 Z2310 101),Z6062,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z2903,Z6995,Z2903,Z2903⟩⟩,⟨⟨Z913,Z3810,Z913,Z913⟩,⟨Z1657,Z5368,Z1657,Z1657⟩,⟨Z2449,(R Z6636 u108 108),Z2449,Z2449⟩,⟨Z3075,Z7159,Z3075,Z3075⟩⟩⟩,⟨⟨⟨Z300,Z3270,Z7513,Z300⟩,⟨Z1199,(R Z4300 u56 56),Z1199,Z1199⟩,⟨(R u37 Z1910 37),(R Z5694 u56 56),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2642,(R (R Z6794 u4 4) u68 68),Z2642,Z2642⟩⟩,⟨⟨Z588,Z3446,Z7763,Z588⟩,⟨(R u91 Z1389 91),Z4544,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2169 u108 108),(R Z5869 u56 56),(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨Z2771,(R (R Z6870 u4 4) u68 68),Z2771,Z2771⟩⟩,⟨⟨Z765,Z3668,Z765,Z765⟩,⟨(R u27 Z1559 27),(R Z4964 u86 86),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2355 u14 14),Z6296,(R Z2355 u14 14),(R Z2355 u14 14)⟩,⟨(R u121 Z2932 121),(R Z7016 u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z967 91),Z3837,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1751,(R Z5431 u86 86),Z1751,Z1751⟩,⟨(R Z2485 u104 104),(R (R Z6725 u4 4) u68 68),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨(R u121 Z3136 121),(R Z7257 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3181,Z7401,(R u1 Z15 1)⟩,⟨Z1030,Z3882,Z1030,Z1030⟩,⟨Z1814,(R Z5468 u86 86),Z1814,Z1814⟩,⟨Z2559,(R (R Z6746 u4 4) u68 68),Z2559,Z2559⟩⟩,⟨⟨(R u1 Z411 1),Z3304,Z7646,(R u1 Z411 1)⟩,⟨(R Z1252 u72 72),(R Z4364 u86 86),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u37 Z1972 37),(R Z5757 u56 56),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2675,(R (R Z6826 u4 4) u68 68),Z2675,Z2675⟩⟩,⟨⟨Z656,Z3540,(R (R Z7799 u104 104) u108 108),Z656⟩,⟨(R u91 Z1426 91),(R Z4608 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2230,(R (R Z5984 u4 4) u68 68),Z2230,Z2230⟩,⟨(R Z2827 u56 56),Z6895,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u78 Z807 78),Z3742,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1620,Z5021,Z1620,Z1620⟩,⟨Z2411,Z6478,Z2411,Z2411⟩,⟨(R u57 Z2953 57),Z7091,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3201,(R Z7454 u108 108),(R u1 Z40 1)⟩,⟨Z1109,Z4112,Z1109,Z1109⟩,⟨(R (R Z1867 u68 68) u104 104),Z5550,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2581,(R (R Z6763 u4 4) u68 68),Z2581,Z2581⟩⟩,⟨⟨(R u78 Z486 78),Z3323,Z7680,(R u78 Z486 78)⟩,⟨Z1344,Z4436,Z1344,Z1344⟩,⟨(R u121 Z2106 121),Z5777,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2691,(R (R Z6842 u4 4) u68 68),Z2691,Z2691⟩⟩,⟨⟨(R u78 Z711 78),Z3595,(R Z7822 u108 108),(R u78 Z711 78)⟩,⟨Z1501,Z4668,Z1501,Z1501⟩,⟨Z2276,(R (R Z6014 u4 4) u68 68),Z2276,Z2276⟩,⟨Z2856,(R Z6951 u104 104),Z2856,Z2856⟩⟩,⟨⟨Z888,Z3775,Z888,Z888⟩,⟨Z1644,Z5266,Z1644,Z1644⟩,⟨Z2437,(R Z6570 u104 104),Z2437,Z2437⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7139,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3246,Z7477,(R u1 Z104 1)⟩,⟨(R u85 Z1178 85),(R Z4256 u86 86),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1892 101),Z5636,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2600,(R (R Z6781 u4 4) u68 68),Z2600,Z2600⟩⟩,⟨⟨(R u91 Z544 91),Z3413,(R Z7734 u108 108),(R u91 Z544 91)⟩,⟨(R u27 Z1374 27),(R Z4500 u56 56),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2148,Z5820,Z2148,Z2148⟩,⟨(R u101 Z2732 101),(R (R (R Z6858 u4 4) u68 68) u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z728,Z3637,Z728,Z728⟩,⟨Z1530,(R Z4720 u56 56),Z1530,Z1530⟩,⟨(R u101 Z2317 101),Z6100,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z2909 u104 104),Z7003,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z929,Z3816,Z929,Z929⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5377,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2453,Z6696,Z2453,Z2453⟩,⟨Z3096,Z7169,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3277,Z7526,(R (R Z347 u69 69) u72 72)⟩,⟨(R u8 Z1204 8),(R Z4316 u86 86),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u37 Z1914 37),Z5711,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2647,(R (R (R Z6798 u4 4) u68 68) u104 104),Z2647,Z2647⟩⟩,⟨⟨Z603,Z3463,(R Z7774 u104 104),Z603⟩,⟨Z1394,Z4560,Z1394,Z1394⟩,⟨Z2193,(R (R Z5954 u4 4) u68 68),Z2193,Z2193⟩,⟨(R Z2777 u56 56),(R (R Z6874 u4 4) u68 68),(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨Z773,Z3691,Z773,Z773⟩,⟨(R u27 Z1566 27),Z4984,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2366,(R Z6324 u108 108),Z2366,Z2366⟩,⟨(R u121 Z2937 121),Z7047,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z980 91),Z3858,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1760,(R Z5435 u86 86),Z1760,Z1760⟩,⟨Z2511,(R (R Z6729 u4 4) u68 68),Z2511,Z2511⟩,⟨(R u121 Z3143 121),(R Z7270 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3186,(R Z7427 u108 108),(R u65 Z19 65)⟩,⟨(R Z1038 u68 68),Z4060,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1820,(R Z5474 u86 86),Z1820,Z1820⟩,⟨Z2564,(R (R Z6750 u4 4) u68 68),Z2564,Z2564⟩⟩,⟨⟨(R u65 Z434 65),Z3308,(R Z7653 u108 108),(R u65 Z434 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4380,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z1996 101),(R Z5764 u56 56),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2679,(R (R Z6830 u4 4) u68 68),Z2679,Z2679⟩⟩,⟨⟨(R u78 Z699 78),Z3568,(R Z7803 u104 104),(R u78 Z699 78)⟩,⟨(R u91 Z1430 91),Z4624,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2234,(R (R Z5994 u4 4) u68 68),Z2234,Z2234⟩,⟨Z2833,(R Z6909 u104 104),Z2833,Z2833⟩⟩,⟨⟨(R u78 Z815 78),Z3747,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1626,Z5027,Z1626,Z1626⟩,⟨Z2418,Z6496,Z2418,Z2418⟩,⟨(R u121 Z2973 121),Z7113,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3205,(R (R Z7461 u104 104) u108 108),(R u1 Z44 1)⟩,⟨Z1113,(R Z4196 u86 86),Z1113,Z1113⟩,⟨(R u37 Z1873 37),Z5591,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2585,(R (R Z6768 u4 4) u68 68),Z2585,Z2585⟩⟩,⟨⟨(R u78 Z497 78),Z3341,Z7691,(R u78 Z497 78)⟩,⟨Z1350,Z4452,Z1350,Z1350⟩,⟨Z2121,Z5782,Z2121,Z2121⟩,⟨Z2695,(R (R Z6846 u4 4) u68 68),Z2695,Z2695⟩⟩,⟨⟨(R u78 Z715 78),Z3604,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1507,(R Z4680 u56 56),Z1507,Z1507⟩,⟨(R u37 Z2285 37),(R (R Z6024 u4 4) u68 68),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2887,(R Z6974 u104 104),Z2887,Z2887⟩⟩,⟨⟨Z898,Z3783,Z898,Z898⟩,⟨Z1649,(R Z5314 u86 86),Z1649,Z1649⟩,⟨Z2441,Z6592,Z2441,Z2441⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7146 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3259,Z7488,(R u65 Z129 65)⟩,⟨Z1183,Z4272,Z1183,Z1183⟩,⟨(R u101 Z1898 101),(R Z5649 u56 56),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2619,(R (R (R Z6785 u4 4) u68 68) u104 104),Z2619,Z2619⟩⟩,⟨⟨(R u91 Z554 91),Z3432,(R Z7743 u104 104),(R u91 Z554 91)⟩,⟨(R u91 Z1380 91),Z4516,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2161,(R Z5847 u56 56),Z2161,Z2161⟩,⟨(R u101 Z2740 101),(R (R (R Z6862 u4 4) u68 68) u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z749,Z3644,Z749,Z749⟩,⟨(R u78 Z1538 78),(R Z4922 u86 86),(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2329,Z6168,Z2329,Z2329⟩,⟨(R u57 Z2916 57),Z7008,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z933,Z3821,Z933,Z933⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5403,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2460,(R (R Z6716 u4 4) u68 68),Z2460,Z2460⟩,⟨(R Z3102 u108 108),(R Z7207 u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3291,Z7536,(R Z352 u69 69)⟩,⟨Z1212,(R Z4331 u86 86),Z1212,Z1212⟩,⟨(R u101 Z1938 101),Z5716,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2655,(R (R Z6802 u4 4) u68 68),Z2655,Z2655⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z3472,(R Z7781 u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u27 Z1398 27),Z4572,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2214,(R (R Z5958 u4 4) u68 68),Z2214,Z2214⟩,⟨Z2781,(R (R Z6878 u4 4) u68 68),Z2781,Z2781⟩⟩,⟨⟨Z777,Z3707,Z777,Z777⟩,⟨(R u91 Z1580 91),Z5003,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u78 Z2374 78),Z6362,(R u78 Z2374 78),(R u78 Z2374 78)⟩,⟨(R u121 Z2941 121),Z7070,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z1002,Z3862,Z1002,Z1002⟩,⟨Z1765,(R Z5441 u86 86),Z1765,Z1765⟩,⟨Z2537,(R (R Z6733 u4 4) u68 68),Z2537,Z2537⟩,⟨Z3158,(R Z7300 u108 108),Z3158,Z3158⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3172,(R Z7371 u104 104),(R u1 Z6 1)⟩,⟨(R Z1014 u4 4),Z3873,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1787,(R Z5454 u86 86),Z1787,Z1787⟩,⟨Z2548,(R (R Z6739 u4 4) u68 68),Z2548,Z2548⟩⟩,⟨⟨(R u8 Z362 8),Z3297,Z7562,(R u8 Z362 8)⟩,⟨Z1234,(R Z4348 u86 86),Z1234,Z1234⟩,⟨(R u37 Z1959 37),Z5736,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2663,(R (R Z6819 u4 4) u68 68),Z2663,Z2663⟩⟩,⟨⟨(R Z640 u14 14),Z3508,Z7788,(R Z640 u14 14)⟩,⟨(R u27 Z1403 27),Z4588,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2222,(R (R Z5969 u4 4) u68 68),Z2222,Z2222⟩,⟨(R Z2802 u86 86),Z6886,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u8 Z794 8),Z3718,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u91 Z1591 91),Z5013,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2392,(R Z6370 u104 104),Z2392,Z2392⟩,⟨Z2946,Z7079,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3194,Z7435,(R u65 Z26 65)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),Z4088,(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86)⟩,⟨Z1829,(R Z5492 u86 86),Z1829,Z1829⟩,⟨Z2571,(R (R (R Z6756 u4 4) u68 68) u104 104),Z2571,Z2571⟩⟩,⟨⟨Z459,Z3313,(R Z7663 u104 104),Z459⟩,⟨Z1307,Z4400,Z1307,Z1307⟩,⟨(R u8 Z2020 8),(R Z5770 u56 56),(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨Z2684,(R (R Z6835 u4 4) u68 68),Z2684,Z2684⟩⟩,⟨⟨(R u78 Z704 78),Z3575,(R Z7811 u104 104),(R u78 Z704 78)⟩,⟨(R u85 Z1475 85),Z4644,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2239,(R (R (R Z6000 u4 4) u68 68) u104 104),Z2239,Z2239⟩,⟨Z2845,(R Z6938 u104 104),Z2845,Z2845⟩⟩,⟨⟨Z830,Z3754,Z830,Z830⟩,⟨Z1631,Z5039,Z1631,Z1631⟩,⟨Z2430,(R Z6538 u104 104),Z2430,Z2430⟩,⟨(R u121 Z2978 121),Z7124,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3210,(R Z7466 u104 104),(R u65 Z69 65)⟩,⟨Z1168,Z4220,Z1168,Z1168⟩,⟨(R u37 Z1880 37),Z5607,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2590,(R (R Z6773 u4 4) u68 68),Z2590,Z2590⟩⟩,⟨⟨Z509,Z3378,Z7699,Z509⟩,⟨Z1357,Z4472,Z1357,Z1357⟩,⟨Z2132,Z5788,Z2132,Z2132⟩,⟨Z2700,(R (R Z6851 u4 4) u68 68),Z2700,Z2700⟩⟩,⟨⟨(R u78 Z721 78),Z3617,(R u78 Z721 78),(R u78 Z721 78)⟩,⟨Z1518,Z4700,Z1518,Z1518⟩,⟨Z2299,Z6054,Z2299,Z2299⟩,⟨Z2896,Z6983,Z2896,Z2896⟩⟩,⟨⟨Z907,Z3793,Z907,Z907⟩,⟨Z1654,Z5344,Z1654,Z1654⟩,⟨Z2446,(R Z6618 u104 104),Z2446,Z2446⟩,⟨Z3069,(R Z7152 u108 108),Z3069,Z3069⟩⟩⟩,⟨⟨⟨Z247,Z3265,Z7506,Z247⟩,⟨(R u85 Z1190 85),Z4292,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u37 Z1907 37),Z5671,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2632,(R (R Z6790 u4 4) u68 68),Z2632,Z2632⟩⟩,⟨⟨Z578,Z3441,(R Z7751 u108 108),Z578⟩,⟨(R u91 Z1385 91),Z4536,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2166 u108 108),(R Z5863 u56 56),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2758,(R (R (R Z6867 u4 4) u68 68) u108 108),Z2758,Z2758⟩⟩,⟨⟨Z759,Z3663,Z759,Z759⟩,⟨Z1553,(R Z4957 u86 86),Z1553,Z1553⟩,⟨(R Z2352 u14 14),(R Z6268 u108 108),(R Z2352 u14 14),(R Z2352 u14 14)⟩,⟨(R u57 Z2929 57),(R Z7013 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u27 Z945 27),Z3830,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1734,(R Z5412 u56 56),Z1734,Z1734⟩,⟨Z2477,(R (R Z6722 u4 4) u68 68),Z2477,Z2477⟩,⟨(R u57 Z3112 57),Z7248,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3176,(R Z7378 u108 108),(R u1 Z10 1)⟩,⟨Z1022,Z3879,Z1022,Z1022⟩,⟨Z1811,(R Z5465 u86 86),Z1811,Z1811⟩,⟨Z2556,(R (R Z6743 u4 4) u68 68),Z2556,Z2556⟩⟩,⟨⟨(R u8 Z369 8),Z3301,Z7643,(R u8 Z369 8)⟩,⟨(R Z1249 u86 86),(R Z4359 u86 86),(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R u37 Z1969 37),(R Z5748 u56 56),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2672 u56 56),(R (R Z6823 u4 4) u68 68),(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨(R u78 Z645 78),Z3515,Z7795,(R u78 Z645 78)⟩,⟨(R u91 Z1423 91),Z4596,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2227,(R (R Z5974 u4 4) u68 68),Z2227,Z2227⟩,⟨Z2806,Z6892,Z2806,Z2806⟩⟩,⟨⟨(R Z800 u14 14),Z3726,(R Z800 u14 14),(R Z800 u14 14)⟩,⟨(R u91 Z1598 91),(R Z5017 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2406,Z6456,Z2406,Z2406⟩,⟨(R u57 Z2950 57),Z7085,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3198,Z7450,(R u65 Z33 65)⟩,⟨Z1106,Z4104,Z1106,Z1106⟩,⟨Z1847,(R (R Z5505 u56 56) u86 86),Z1847,Z1847⟩,⟨Z2578,(R (R Z6760 u4 4) u68 68),Z2578,Z2578⟩⟩,⟨⟨(R Z482 u14 14),Z3317,(R Z7668 u108 108),(R Z482 u14 14)⟩,⟨Z1329,Z4420,Z1329,Z1329⟩,⟨(R u121 Z2093 121),Z5774,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2688,(R (R Z6839 u4 4) u68 68),Z2688,Z2688⟩⟩,⟨⟨(R u78 Z708 78),Z3589,(R Z7815 u104 104),(R u78 Z708 78)⟩,⟨(R u85 Z1493 85),(R Z4657 u56 56),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2243,(R (R Z6010 u4 4) u68 68),Z2243,Z2243⟩,⟨Z2853,Z6947,Z2853,Z2853⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z3762,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1641,(R Z5213 u86 86),Z1641,Z1641⟩,⟨Z2434,Z6554,Z2434,Z2434⟩,⟨(R u121 Z2982 121),Z7134,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨Z88,Z3234,(R Z7471 u108 108),Z88⟩,⟨(R u85 Z1175 85),Z4244,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1889 101),(R Z5613 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2594,(R (R Z6777 u4 4) u68 68),Z2594,Z2594⟩⟩,⟨⟨(R u27 Z528 27),Z3390,Z7704,(R u27 Z528 27)⟩,⟨(R u27 Z1365 27),Z4488,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2139,Z5805,Z2139,Z2139⟩,⟨(R u37 Z2712 37),(R (R Z6855 u4 4) u68 68),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z725,Z3632,Z725,Z725⟩,⟨(R Z1526 u14 14),(R Z4712 u56 56),(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R u101 Z2311 101),(R Z6070 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z2906 u104 104),Z6997,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z918,Z3811,Z918,Z918⟩,⟨Z1658,Z5373,Z1658,Z1658⟩,⟨Z2450,(R Z6644 u108 108),Z2450,Z2450⟩,⟨Z3076,Z7165,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u8 Z305 8),Z3271,Z7519,(R u8 Z305 8)⟩,⟨Z1201,Z4304,Z1201,Z1201⟩,⟨(R u37 Z1911 37),(R Z5704 u56 56),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2644,(R (R Z6795 u4 4) u68 68),Z2644,Z2644⟩⟩,⟨⟨(R Z590 u4 4),Z3447,(R Z7770 u104 104),(R Z590 u4 4)⟩,⟨(R u91 Z1390 91),Z4548,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2170,(R Z5870 u56 56),Z2170,Z2170⟩,⟨(R Z2774 u56 56),(R (R Z6871 u4 4) u68 68),(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨Z768,Z3670,Z768,Z768⟩,⟨(R u27 Z1560 27),Z4980,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u78 Z2359 78),Z6304,(R u78 Z2359 78),(R u78 Z2359 78)⟩,⟨(R u121 Z2933 121),Z7029,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z970 91),Z3840,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1752,(R Z5432 u86 86),Z1752,Z1752⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z6726 u4 4) u68 68),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨(R u121 Z3137 121),(R (R Z7265 u104 104) u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3182,Z7409,(R u1 Z16 1)⟩,⟨Z1033,Z3883,Z1033,Z1033⟩,⟨Z1817,(R (R Z5469 u56 56) u86 86),Z1817,Z1817⟩,⟨Z2560,(R (R Z6747 u4 4) u68 68),Z2560,Z2560⟩⟩,⟨⟨(R u1 Z415 1),Z3305,Z7647,(R u1 Z415 1)⟩,⟨(R (R Z1253 u72 72) u86 86),(R Z4368 u86 86),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u37 Z1973 37),Z5759,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2676,(R (R Z6827 u4 4) u68 68),Z2676,Z2676⟩⟩,⟨⟨Z660,Z3563,(R (R Z7800 u104 104) u108 108),Z660⟩,⟨(R u91 Z1427 91),Z4612,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2231,(R (R Z5986 u4 4) u68 68),Z2231,Z2231⟩,⟨(R Z2829 u56 56),Z6898,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z809,Z3743,Z809,Z809⟩,⟨Z1621,Z5022,Z1621,Z1621⟩,⟨Z2414,Z6482,Z2414,Z2414⟩,⟨(R u57 Z2954 57),Z7092,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3202,Z7455,(R u1 Z41 1)⟩,⟨Z1110,Z4116,Z1110,Z1110⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z5568 u56 56),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2582,(R (R Z6764 u4 4) u68 68),Z2582,Z2582⟩⟩,⟨⟨(R u78 Z492 78),Z3326,Z7683,(R u78 Z492 78)⟩,⟨Z1345,Z4440,Z1345,Z1345⟩,⟨Z2112,Z5778,Z2112,Z2112⟩,⟨Z2692,(R (R Z6843 u4 4) u68 68),Z2692,Z2692⟩⟩,⟨⟨(R u78 Z712 78),Z3598,(R Z7826 u108 108),(R u78 Z712 78)⟩,⟨Z1502,Z4669,Z1502,Z1502⟩,⟨(R u37 Z2278 37),(R (R Z6016 u4 4) u68 68),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2857,Z6956,Z2857,Z2857⟩⟩,⟨⟨Z892,Z3776,Z892,Z892⟩,⟨Z1646,Z5276,Z1646,Z1646⟩,⟨Z2438,Z6578,Z2438,Z2438⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7140,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3247,Z7478,(R u65 Z125 65)⟩,⟨Z1180,Z4260,Z1180,Z1180⟩,⟨(R u101 Z1894 101),Z5637,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2606,(R (R Z6782 u4 4) u68 68),Z2606,Z2606⟩⟩,⟨⟨(R u91 Z546 91),Z3415,Z7740,(R u91 Z546 91)⟩,⟨(R u27 Z1377 27),Z4504,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2150,Z5822,Z2150,Z2150⟩,⟨(R u101 Z2734 101),(R (R (R Z6859 u4 4) u68 68) u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z731,Z3639,Z731,Z731⟩,⟨(R u78 Z1532 78),Z4724,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u101 Z2320 101),Z6116,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z2910 u104 104),Z7004,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R Z930 u86 86),Z3817,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5378 u56 56),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2454,(R (R Z6713 u4 4) u68 68),Z2454,Z2454⟩,⟨(R Z3099 u108 108),Z7172,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3280,Z7528,(R (R Z348 u69 69) u72 72)⟩,⟨Z1206,(R Z4320 u86 86),Z1206,Z1206⟩,⟨(R u37 Z1915 37),Z5712,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2649,(R (R (R Z6799 u4 4) u68 68) u108 108),Z2649,Z2649⟩⟩,⟨⟨(R Z612 u68 68),Z3464,(R Z7775 u104 104),(R Z612 u68 68)⟩,⟨(R u27 Z1395 27),Z4563,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2194,(R (R Z5955 u4 4) u68 68),Z2194,Z2194⟩,⟨Z2778,(R (R Z6875 u4 4) u68 68),Z2778,Z2778⟩⟩,⟨⟨Z774,Z3692,Z774,Z774⟩,⟨(R u27 Z1570 27),(R Z4987 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2367,Z6332,Z2367,Z2367⟩,⟨(R u121 Z2938 121),Z7049,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z985,Z3859,Z985,Z985⟩,⟨Z1761,(R Z5436 u86 86),Z1761,Z1761⟩,⟨(R u121 Z2516 121),(R (R Z6730 u4 4) u68 68),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u121 Z3144 121),(R Z7271 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3187,Z7428,(R u65 Z21 65)⟩,⟨(R Z1039 u68 68),(R Z4064 u86 86),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1821,(R (R Z5477 u56 56) u86 86),Z1821,Z1821⟩,⟨Z2565,(R (R Z6752 u4 4) u68 68),Z2565,Z2565⟩⟩,⟨⟨(R u65 Z437 65),Z3309,Z7656,(R u65 Z437 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4384,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z1997 101),Z5765,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2680,(R (R (R Z6831 u4 4) u68 68) u104 104),Z2680,Z2680⟩⟩,⟨⟨(R u78 Z700 78),Z3569,(R Z7806 u104 104),(R u78 Z700 78)⟩,⟨Z1447,Z4628,Z1447,Z1447⟩,⟨Z2235,(R (R Z5996 u4 4) u68 68),Z2235,Z2235⟩,⟨Z2837,(R Z6924 u104 104),Z2837,Z2837⟩⟩,⟨⟨(R u78 Z816 78),Z3749,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1627,Z5028,Z1627,Z1627⟩,⟨Z2420,Z6500,Z2420,Z2420⟩,⟨(R u121 Z2974 121),Z7115,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3206,(R Z7462 u104 104),(R u1 Z45 1)⟩,⟨Z1114,Z4200,Z1114,Z1114⟩,⟨(R u37 Z1875 37),Z5596,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2586,(R (R Z6769 u4 4) u68 68),Z2586,Z2586⟩⟩,⟨⟨(R u78 Z498 78),Z3372,Z7693,(R u78 Z498 78)⟩,⟨Z1351,(R Z4456 u56 56),Z1351,Z1351⟩,⟨Z2122,(R Z5783 u56 56),Z2122,Z2122⟩,⟨Z2696,(R (R Z6847 u4 4) u68 68),Z2696,Z2696⟩⟩,⟨⟨(R u78 Z716 78),Z3613,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1509,Z4684,Z1509,Z1509⟩,⟨(R u37 Z2287 37),(R (R Z6026 u4 4) u68 68),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z2889,Z6976,Z2889,Z2889⟩⟩,⟨⟨Z901,Z3784,Z901,Z901⟩,⟨Z1650,(R Z5317 u86 86),Z1650,Z1650⟩,⟨Z2442,(R (R Z6602 u104 104) u108 108),Z2442,Z2442⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7147 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3260,Z7501,(R u65 Z130 65)⟩,⟨Z1184,Z4276,Z1184,Z1184⟩,⟨(R u101 Z1899 101),Z5656,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2621,(R (R (R Z6786 u4 4) u68 68) u108 108),Z2621,Z2621⟩⟩,⟨⟨(R u91 Z557 91),Z3433,(R Z7744 u104 104),(R u91 Z557 91)⟩,⟨(R u91 Z1381 91),Z4520,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2162,(R Z5848 u56 56),Z2162,Z2162⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R (R Z6863 u4 4) u68 68) u108 108),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z752,Z3645,Z752,Z752⟩,⟨Z1539,Z4930,Z1539,Z1539⟩,⟨Z2332,Z6178,Z2332,Z2332⟩,⟨(R u57 Z2917 57),(R (R Z7009 u104 104) u108 108),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z934 u86 86),Z3822,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5404 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2461,(R (R Z6717 u4 4) u68 68),Z2461,Z2461⟩,⟨(R Z3103 u108 108),Z7228,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨(R u8 Z355 8),Z3292,(R (R Z7539 u104 104) u108 108),(R u8 Z355 8)⟩,⟨(R u8 Z1213 8),(R Z4332 u86 86),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u101 Z1939 101),Z5717,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2656,(R (R Z6803 u4 4) u68 68),Z2656,Z2656⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z3475,Z7782,(R (R Z616 u68 68) u108 108)⟩,⟨(R u27 Z1399 27),(R Z4575 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2217 u108 108),(R (R Z5959 u4 4) u68 68),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2790,(R (R Z6879 u4 4) u68 68),Z2790,Z2790⟩⟩,⟨⟨(R u8 Z782 8),Z3708,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u91 Z1584 91),Z5004,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2376,Z6363,Z2376,Z2376⟩,⟨(R u121 Z2942 121),Z7071,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z1010 u4 4),Z3863,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1771,(R Z5443 u86 86),Z1771,Z1771⟩,⟨Z2541,(R (R Z6734 u4 4) u68 68),Z2541,Z2541⟩,⟨Z3160,(R Z7335 u104 104),Z3160,Z3160⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41914 ok41914)
