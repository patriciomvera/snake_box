import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s25355 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539303) (lf 57349) (lf 57349)) (node (lf 11142328850567662002214) (lf 1080973873275011116) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14295916691) (lf 1261594) (lf 14295916691) (lf 14295916691)) (lf 2056419)) (node (node (lf 122891) (lf 954870333587488792) (lf 122891) (lf 122891)) (node (lf 1515671) (lf 122054918258696) (lf 1515671) (lf 1515671)) (node (lf 69825498701915) (lf 1933420) (lf 69825498701915) (lf 69825498701915)) (lf 141304224768237)) (node (node (lf 10268876937) (lf 1035935129564659776) (lf 10268876937) (lf 10268876937)) (node (lf 8523341871) (lf 8191147079233580695564) (lf 8523341871) (lf 8523341871)) (node (lf 13208364209916567371814) (lf 120959567364166) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 141304224751841)) (node (node (lf 6912598055) (lf 1026915282704957484) (lf 6912598055) (lf 6912598055)) (node (lf 4899528713) (lf 8560172033800502018062) (lf 4899528713) (lf 4899528713)) (lf 2056427) (lf 3359031))) (node (node (node (lf 1089541) (lf 3391859) (lf 1089541) (lf 1089541)) (node (lf 131403384938639) (lf 8412616116499787612212) (lf 131403384938639) (lf 131403384938639)) (node (lf 9003002017000365523092) (lf 8560181047596826542106) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16712114405)) (node (node (lf 927837190414786694) (lf 900827139132686376) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12416622761) (lf 8117459179931387346952) (lf 12416622761) (lf 12416622761)) (node (lf 8265145767599913156766) (lf 8191246178216592326704) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9445872513900345000124)) (node (node (lf 12684845197) (lf 1008922877850550356) (lf 12684845197) (lf 12684845197)) (node (lf 96718788228421268288241712) (lf 9445624755439914237964) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 57731273498665) (lf 129757136912476) (lf 57731273498665) (lf 57731273498665)) (lf 3252619)) (node (node (lf 10920940896786848227366) (lf 900825488254632000) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 876623) (lf 8707854072781503954958) (lf 876623) (lf 876623)) (lf 8855504637150434525356) (lf 3522881))) (node (node (node (lf 2617368583) (lf 3359103) (lf 2617368583) (lf 2617368583)) (node (lf 106114751783081) (lf 9150620998433449492552) (lf 106114751783081) (lf 106114751783081)) (node (lf 6376104027) (lf 107763951239216) (lf 6376104027) (lf 6376104027)) (lf 1693423836756508728)) (node (node (lf 14161191059) (lf 1116999921515298860) (lf 14161191059) (lf 14161191059)) (node (lf 1548349) (lf 6493893502061884063756) (lf 1548349) (lf 1548349)) (node (lf 6913040483) (lf 8781532987974186729532) (lf 6913040483) (lf 6913040483)) (lf 140204578693311)) (node (node (lf 12819095707) (lf 1135030264486920288) (lf 12819095707) (lf 12819095707)) (node (lf 581699) (lf 81373390077966) (lf 581699) (lf 581699)) (node (lf 132506789404841) (lf 8781713149551467921500) (lf 132506789404841) (lf 132506789404841)) (lf 3211535)) (node (node (lf 11745468579) (lf 131956831551590) (lf 11745468579) (lf 11745468579)) (node (lf 13758931085) (lf 130851816718356) (lf 13758931085) (lf 13758931085)) (lf 140203907735727) (lf 3178833))) (node (node (node (lf 9740205152083657170950) (lf 109964250185800) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 8855301943827497287824) (lf 78074452492296) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1810525) (lf 1605700) (lf 1810525) (lf 1810525)) (lf 16980599019)) (node (node (lf 5838725143) (lf 1008913530995081268) (lf 5838725143) (lf 5838725143)) (node (lf 16980091067) (lf 84671790792716) (lf 16980091067) (lf 16980091067)) (node (lf 134706081112293) (lf 8781541999571487998020) (lf 134706081112293) (lf 134706081112293)) (lf 70926889394241)) (node (node (lf 1253521) (lf 756688309945958424) (lf 1253521) (lf 1253521)) (node (lf 8412670172895966150788) (lf 122055320911886) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9150666052578913616040) (lf 3408169)) (node (node (lf 11879686285) (lf 8412616109902717845544) (lf 11879686285) (lf 11879686285)) (node (lf 14966972615) (lf 122055723565076) (lf 14966972615) (lf 14966972615)) (lf 141303419347121) (lf 3342685)))) (node (node (node (node (lf 548871) (lf 3178861) (lf 548871) (lf 548871)) (node (lf 12819243183) (lf 1080989266438029356) (lf 12819243183) (lf 12819243183)) (node (lf 8043744303020015894674) (lf 129752707727386) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2007157)) (node (node (lf 1206988890263601156) (lf 1116999920173121560) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 104465954029718) (lf 140746616209416) (lf 104465954029718) (lf 104465954029718)) (node (lf 69825364451359) (lf 129757136912476) (lf 69825364451359) (lf 69825364451359)) (lf 139105067180221)) (node (node (lf 10404368998033136959498) (lf 1135014321366990912) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953575583) (lf 8117414146134136815628) (lf 12953575583) (lf 12953575583)) (node (lf 131407277777095) (lf 130855172161606) (lf 131407277777095) (lf 131407277777095)) (lf 141303956250849)) (node (node (lf 11745419427) (lf 900815592649981998) (lf 11745419427) (lf 11745419427)) (node (lf 57729259970569) (lf 8117459183229922230286) (lf 57729259970569) (lf 57729259970569)) (lf 1639378441399517284) (lf 3506487))) (node (node (node (lf 1409392645) (lf 3375481) (lf 1409392645) (lf 1409392645)) (node (lf 26941189365801) (lf 1135039059975962682) (lf 26941189365801) (lf 26941189365801)) (node (lf 52232641372183) (lf 122056126218266) (lf 52232641372183) (lf 52232641372183)) (lf 16980549845)) (node (node (lf 9731956877) (lf 131952670171176) (lf 9731956877) (lf 9731956877)) (node (lf 16711688377) (lf 122054918258696) (lf 16711688377) (lf 16711688377)) (node (lf 9371950412022486253726) (lf 129754184122416) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 2089087)) (node (node (lf 1548429) (lf 1117009268907638868) (lf 1548429) (lf 1548429)) (node (lf 106115691421873) (lf 129751768203276) (lf 106115691421873) (lf 106115691421873)) (node (lf 66527500738633) (lf 129757271130206) (lf 66527500738633) (lf 66527500738633)) (lf 3383707)) (node (node (lf 97318121824393) (lf 1135012668878323776) (lf 97318121824393) (lf 97318121824393)) (node (lf 1679555) (lf 84672327663636) (lf 1679555) (lf 1679555)) (lf 1957999) (lf 3227973))) (node (node (node (lf 11208302727) (lf 3473791) (lf 11208302727) (lf 11208302727)) (node (lf 106114751766697) (lf 1144046260170244168) (lf 106114751766697) (lf 106114751766697)) (node (lf 6376087579) (lf 122057602613296) (lf 6376087579) (lf 6376087579)) (lf 1153058410180968632)) (node (node (lf 46732801155093) (lf 900827139535339566) (lf 46732801155093) (lf 46732801155093)) (node (lf 33539064504365) (lf 8190993956846249820172) (lf 33539064504365) (lf 33539064504365)) (node (lf 15369789603) (lf 8781541995173441486908) (lf 15369789603) (lf 15369789603)) (lf 1153061709118423230)) (node (node (lf 12819095695) (lf 1117018065000661092) (lf 12819095695) (lf 12819095695)) (node (lf 1859779) (lf 8707529813608332689422) (lf 1859779) (lf 1859779)) (lf 132506789388489) (lf 3326223)) (node (node (lf 102266259734690) (lf 139654084034686) (lf 102266259734690) (lf 102266259734690)) (node (lf 1062970472097415308) (lf 8707655917696434176020) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 8855513644349823500462) (lf 3293521))) (node (node (node (lf 110511187370117) (lf 125357412974692) (lf 110511187370117) (lf 110511187370117)) (node (lf 1387172460663054356) (lf 81372987424776) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 12839492374438441861204) (lf 130855037943876) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 17114816731)) (node (node (lf 14429642899) (lf 1144021519816441908) (lf 14429642899) (lf 14429642899)) (node (lf 12685058221) (lf 103363488743436) (lf 12685058221) (lf 12685058221)) (node (lf 9003074085041039229124) (lf 127556503011396) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 14167680482238421270592)) (node (node (lf 1843345) (lf 131951999713310) (lf 1843345) (lf 1843345)) (node (lf 98531217785703672605851654) (lf 140747018862606) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8255283307) (lf 3440941)) (node (node (lf 15906218125) (lf 1080987067146305576) (lf 15906218125) (lf 15906218125)) (node (lf 14966972559) (lf 140747421515796) (lf 14966972559) (lf 14966972559)) (lf 1085498367919587504) (lf 3490145)))) (node (node (node (node (lf 1335429) (lf 3342701) (lf 1335429) (lf 1335429)) (node (lf 105015240155279) (lf 1135039059036438572) (lf 105015240155279) (lf 105015240155279)) (node (lf 121510330785989) (lf 7231970438291049119770) (lf 121510330785989) (lf 121510330785989)) (lf 8121131061)) (node (node (lf 918828891648401540) (lf 954870333990141982) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8120639541) (lf 8781496930589865377800) (lf 8120639541) (lf 8120639541)) (node (lf 140202833862871) (lf 130856782774366) (lf 140202833862871) (lf 140202833862871)) (lf 141304224719037)) (node (node (lf 120409073901723) (lf 1008916280780783688) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325179) (lf 8707745985290935238668) (lf 17114325179) (lf 17114325179)) (node (lf 1071984270166999238) (lf 8707854103567829532742) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 9482770506747171700960)) (node (node (lf 15503515783) (lf 900818891184865332) (lf 15503515783) (lf 15503515783)) (node (lf 110514274869385) (lf 9445624756539425865742) (lf 110514274869385) (lf 110514274869385)) (lf 139104396091627) (lf 3440955))) (node (node (node (lf 10000343173) (lf 3473785) (lf 10000343173) (lf 10000343173)) (node (lf 11215908654132681343016) (lf 9298167925027583557696) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 122609976631495) (lf 140747824168986) (lf 122609976631495) (lf 122609976631495)) (lf 16443416757)) (node (node (lf 11879456911) (lf 878300894926897196) (lf 11879456911) (lf 11879456911)) (node (lf 9150449853405299277976) (lf 140746616209416) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8657838175) (lf 8560289146082511536176) (lf 8657838175) (lf 8657838175)) (lf 14093889002893577273406)) (node (node (lf 990895282450497676) (lf 1026938375871692886) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 12953559217) (lf 8560280119092047478796) (lf 12953559217) (lf 12953559217)) (node (lf 13282128667113555558440) (lf 130857453863016) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3326217)) (node (node (lf 128105521225897) (lf 131954818285640) (lf 128105521225897) (lf 128105521225897)) (node (lf 1794255) (lf 103364025614356) (lf 1794255) (lf 1794255)) (lf 13503516619794991923246) (lf 3162439))) (node (node (node (lf 13355835527) (lf 107212988088350) (lf 13355835527) (lf 13355835527)) (node (lf 132504104607917) (lf 9372081019704308629600) (lf 132504104607917) (lf 132504104607917)) (node (lf 16846135515) (lf 108864268189756) (lf 16846135515) (lf 16846135515)) (lf 2056315)) (node (node (lf 14295441557) (lf 1035935128356700206) (lf 14295441557) (lf 14295441557)) (node (lf 68723839311917) (lf 81373255860236) (lf 68723839311917) (lf 68723839311917)) (node (lf 59930162520133) (lf 129754989428796) (lf 59930162520133) (lf 59930162520133)) (lf 70927023841401)) (node (node (lf 1302681) (lf 1117019164512288870) (lf 1302681) (lf 1302681)) (node (lf 11953868501719538221060) (lf 84671925010446) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 136905372803273) (lf 3424537)) (node (node (lf 128655344124066) (lf 1080958478769815576) (lf 128655344124066) (lf 128655344124066)) (node (lf 909391) (lf 8191237155624174780436) (lf 909391) (lf 909391)) (lf 132507192107241) (lf 3473751))) (node (node (node (lf 110512261243017) (lf 16107724944) (lf 110512261243017) (lf 110512261243017)) (node (lf 1098981675520925844) (lf 84671522357256) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1567320846489067604) (lf 122059079008326) (lf 1567320846489067604) (lf 1567320846489067604)) (lf 2072701)) (node (node (lf 31337759285257) (lf 1035935129162006586) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564735) (lf 120955675049996) (lf 1564735) (lf 1564735)) (node (lf 1099008066820260036) (lf 8191345268403510935620) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 141304359002305)) (node (node (lf 15101075601) (lf 963862688898400296) (lf 15101075601) (lf 15101075601)) (node (lf 8486430125394151096454) (lf 8117360104038119899150) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040960235) (lf 3178801)) (node (node (lf 1062952877965025420) (lf 9150611973642008690728) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 184724396556360) (lf 8707863083279293595668) (lf 184724396556360) (lf 184724396556360)) (lf 1007733) (lf 3391845)))) (node (node (node (node (lf 1335443) (lf 3309935) (lf 1335443) (lf 1335443)) (node (lf 16040452263) (lf 1080966177230372916) (lf 16040452263) (lf 16040452263)) (node (lf 1098999269653364932) (lf 107762474844186) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 7852564565)) (node (node (lf 9961593105864873598986) (lf 131954482855966) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3825541145) (lf 8560172030501967134728) (lf 3825541145) (lf 3825541145)) (node (lf 122610245099679) (lf 103365904662576) (lf 122610245099679) (lf 122610245099679)) (lf 139104664527037)) (node (node (lf 1548443) (lf 1117002671837872200) (lf 1548443) (lf 1548443)) (node (lf 1581121) (lf 8191246158425383026700) (lf 1581121) (lf 1581121)) (node (lf 1071983720075411622) (lf 8781650087062056714310) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 9482770504547611443392)) (node (node (lf 57727112241161) (lf 864793392700719162) (lf 57727112241161) (lf 57727112241161)) (node (lf 110514207752328) (lf 129751902421006) (lf 110514207752328) (lf 110514207752328)) (lf 139104396091565) (lf 3375425))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 1369129474381414440) (lf 1144046259633373248) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 118211594469526) (lf 8707908122574102265882) (lf 118211594469526) (lf 118211594469526)) (lf 1693423836756607080)) (node (node (lf 11879456905) (lf 954870334929666092) (lf 11879456905) (lf 11879456905)) (node (lf 12685107355) (lf 8781650052977196253192) (lf 12685107355) (lf 12685107355)) (node (lf 15101321437) (lf 107764756545596) (lf 15101321437) (lf 15101321437)) (lf 141304358887647)) (node (node (lf 52228882882575) (lf 1026943873429831776) (lf 52228882882575) (lf 52228882882575)) (node (lf 17248559289) (lf 8781650055176219508748) (lf 17248559289) (lf 17248559289)) (node (lf 136904835916005) (lf 140753461313646) (lf 136904835916005) (lf 136904835916005)) (lf 3260685)) (node (node (lf 1044936280432255142) (lf 131956428898400) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1925339) (lf 120956211920916) (lf 1925339) (lf 1925339)) (lf 132507192090799) (lf 3162443))) (node (node (node (lf 40134926082057) (lf 107214464483380) (lf 40134926082057) (lf 40134926082057)) (node (lf 7084346957107568115856) (lf 1144052859924365436) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14967070875) (lf 127555966140476) (lf 14967070875) (lf 14967070875)) (lf 8523833435)) (node (node (lf 1237015) (lf 878304193998700596) (lf 1237015) (lf 1237015)) (node (lf 139101174472891) (lf 8559955859918876213260) (lf 139101174472891) (lf 139101174472891)) (node (lf 13134604255219359170628) (lf 108864805060676) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 70927023808577)) (node (node (lf 10671562897) (lf 139654084452478) (lf 10671562897) (lf 10671562897)) (node (lf 8412670172896167502018) (lf 107761669537806) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 9150666052579048063144) (lf 3195163)) (node (node (lf 59926672416781) (lf 1080958479843557416) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302181903) (lf 8117459186528457113620) (lf 5302181903) (lf 5302181903)) (lf 132507192074417) (lf 3195229))) (node (node (node (lf 7379454317793297612932) (lf 878297595049787416) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 319511) (lf 107761266884616) (lf 319511) (lf 319511)) (node (lf 15101305045) (lf 140750776959046) (lf 15101305045) (lf 15101305045)) (lf 70926889361469)) (node (node (lf 1261038683667218440) (lf 900827140743299136) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 8523358271) (lf 130851279847436) (lf 8523358271) (lf 8523358271)) (node (lf 57731273482311) (lf 8781695121958818873412) (lf 57731273482311) (lf 57731273482311)) (lf 141304358904033)) (node (node (lf 1859747) (lf 810742500590780460) (lf 1859747) (lf 1859747)) (node (lf 4899528773) (lf 7231970431693979353102) (lf 4899528773) (lf 4899528773)) (lf 16040943843) (lf 3375413)) (node (node (lf 34637904994319) (lf 1080962878158569516) (lf 34637904994319) (lf 34637904994319)) (node (lf 22549364808) (lf 96767358402586) (lf 22549364808) (lf 22549364808)) (lf 1666398940121808978) (lf 3408231))))) (node (node (node (node (node (lf 155653) (lf 3309929) (lf 155653) (lf 155653)) (node (lf 91277957943850287122137102) (lf 8412670155297269645356) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14698602707) (lf 120956614574106) (lf 14698602707) (lf 14698602707)) (lf 2056403)) (node (node (lf 221195) (lf 1008913529116033048) (lf 221195) (lf 221195)) (node (lf 1564839) (lf 127552476479496) (lf 1564839) (lf 1564839)) (node (lf 69825498701911) (lf 1949806) (lf 69825498701911) (lf 69825498701911)) (lf 141304224768221)) (node (node (lf 101715094446217) (lf 131954280783936) (lf 101715094446217) (lf 101715094446217)) (node (lf 8523341855) (lf 7231970430594467725324) (lf 8523341855) (lf 8523341855)) (node (lf 13208337187768711561254) (lf 122059079008326) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 141304224751809)) (node (node (lf 11342766243) (lf 1035922481959714860) (lf 11342766243) (lf 11342766243)) (node (lf 57729259986953) (lf 8707745986390446866446) (lf 57729259986953) (lf 57729259986953)) (lf 1941613) (lf 3408183))) (node (node (node (lf 872488965) (lf 3473779) (lf 872488965) (lf 872488965)) (node (lf 131404458745999) (lf 9298185932829023305780) (lf 131404458745999) (lf 131404458745999)) (node (lf 1098999269653250196) (lf 8781541976481743814682) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 16712114389)) (node (node (lf 927837191354318991) (lf 954870334661230632) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416622745) (lf 8191246156226359771144) (lf 12416622745) (lf 12416622745)) (node (lf 9371954918371161194654) (lf 120958090969136) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9445872513899808129212)) (node (node (lf 1220749) (lf 1026937276360065108) (lf 1220749) (lf 1220749)) (node (lf 11806492703664705601592) (lf 120955675049996) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 66527500755017) (lf 130856648556636) (lf 66527500755017) (lf 66527500755017)) (lf 3318163)) (node (node (lf 10920940896786378440712) (lf 1008911879311720512) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 876635) (lf 8781641049076476379150) (lf 876635) (lf 876635)) (lf 9298240007368015970476) (lf 3547567))) (node (node (node (lf 4764852231) (lf 3383707) (lf 4764852231) (lf 4764852231)) (node (lf 97318524493969) (lf 9371981927318366765128) (lf 97318524493969) (lf 97318524493969)) (node (lf 6241869851) (lf 108863462883376) (lf 6241869851) (lf 6241869851)) (lf 141303956283625)) (node (node (lf 14161240211) (lf 1135014320024813612) (lf 14161240211) (lf 14161240211)) (node (lf 35738222026805) (lf 7231763265011608305676) (lf 35738222026805) (lf 35738222026805)) (node (lf 7181492323) (lf 9445615774628938547260) (lf 7181492323) (lf 7181492323)) (lf 140203773386943)) (node (node (lf 14966579355) (lf 1144037463741677664) (lf 14966579355) (lf 14966579355)) (node (lf 1614019) (lf 6936642382528994508814) (lf 1614019) (lf 1614019)) (node (lf 136904835915977) (lf 8781713150650979549278) (lf 136904835915977) (lf 136904835915977)) (lf 3244303)) (node (node (lf 12550791341) (lf 1117019161089736806) (lf 12550791341) (lf 12550791341)) (node (lf 15906611405) (lf 140747421515796) (lf 15906611405) (lf 15906611405)) (lf 140203773452463) (lf 3211601))) (node (node (node (lf 9740205152083657170948) (lf 116561319952468) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 8855301943827363070096) (lf 8117206978352254140424) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 68725987057755) (lf 120959433146436) (lf 68725987057755) (lf 68725987057755)) (lf 16980599003)) (node (node (lf 10671562903) (lf 1026927929504596020) (lf 10671562903) (lf 10671562903)) (node (lf 139101174472885) (lf 8191048000041778364428) (lf 139101174472885) (lf 139101174472885)) (node (lf 130307766132933) (lf 9445624786226239815748) (lf 130307766132933) (lf 130307766132933)) (lf 70926620958785)) (node (node (lf 1581209) (lf 774702708455473176) (lf 1581209) (lf 1581209)) (node (lf 1630279) (lf 127552879132686) (lf 1630279) (lf 1630279)) (lf 1925227) (lf 3424553)) (node (node (lf 15906250925) (lf 8486403086197690269736) (lf 15906250925) (lf 15906250925)) (node (lf 16040714439) (lf 127553281785876) (lf 16040714439) (lf 16040714439)) (lf 141303419314353) (lf 3162463)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195245) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879702671) (lf 9150611975841031946284) (lf 11879702671) (lf 11879702671)) (node (lf 1744981) (lf 130852219371546) (lf 1744981) (lf 1744981)) (lf 8389599349)) (node (node (lf 147337511018506) (lf 1135014318682636312) (lf 147337511018506) (lf 147337511018506)) (node (lf 4362543157) (lf 8191147077034557440008) (lf 4362543157) (lf 4362543157)) (node (lf 69825364418591) (lf 130856648556636) (lf 69825364418591) (lf 69825364418591)) (lf 139105067049149)) (node (node (lf 10404369013426501148682) (lf 1144021520621748288) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 17114341567) (lf 7305793435686459179020) (lf 17114341567) (lf 17114341567)) (node (lf 128108608413863) (lf 140750776959046) (lf 128108608413863) (lf 128108608413863)) (lf 141303956250817)) (node (node (lf 15503515811) (lf 131953073455150) (lf 15503515811) (lf 15503515811)) (node (lf 7047028745) (lf 8191246159524894654478) (lf 7047028745) (lf 7047028745)) (lf 1639370194860933164) (lf 3522871))) (node (node (node (lf 4630618117) (lf 3408249) (lf 4630618117) (lf 4630618117)) (node (lf 35737416622125) (lf 8412616123096857378880) (lf 35737416622125) (lf 35737416622125)) (node (lf 1540282755446358038) (lf 127553684439066) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 16980549813)) (node (node (lf 97316511015053) (lf 131954482937896) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416524441) (lf 127552476479496) (lf 12416524441) (lf 12416524441)) (node (lf 1843297) (lf 130853695766576) (lf 1843297) (lf 1843297)) (lf 70927023726687)) (node (node (lf 1810573) (lf 1135023667417153620) (lf 1810573) (lf 1810573)) (node (lf 12953575613) (lf 130851279847436) (lf 12953575613) (lf 12953575613)) (node (lf 66527500738601) (lf 130856782774366) (lf 66527500738601) (lf 66527500738601)) (lf 3178761)) (node (node (lf 128104984289447) (lf 1144019868133081152) (lf 128104984289447) (lf 128104984289447)) (node (lf 1794253) (lf 84672327663636) (lf 1794253) (lf 1794253)) (lf 61030076833839) (lf 3260741))) (node (node (node (lf 13355786375) (lf 3539327) (lf 13355786375) (lf 13355786375)) (node (lf 97318390276241) (lf 1117024664016584800) (lf 97318390276241) (lf 97318390276241)) (node (lf 6107586587) (lf 129754184122416) (lf 6107586587) (lf 6107586587)) (lf 140754200461496)) (node (node (lf 10182981044251920580612) (lf 954870335063883822) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 68723570860085) (lf 8559928838321111941132) (lf 68723570860085) (lf 68723570860085)) (node (lf 15504007331) (lf 120958896275516) (lf 15504007331) (lf 15504007331)) (lf 1153061708313116862)) (node (node (lf 14966579343) (lf 1135032463510175844) (lf 14966579343) (lf 14966579343)) (node (lf 1613893) (lf 8781316789903305113614) (lf 1613893) (lf 1613893)) (lf 132506789388457) (lf 3227925)) (node (node (lf 128654538801314) (lf 1144050654458658936) (lf 128654538801314) (lf 128654538801314)) (node (lf 1695823) (lf 103364025614356) (lf 1695823) (lf 1695823)) (lf 9372026984762365821102) (lf 3342673))) (node (node (node (lf 110512261111941) (lf 126456924602470) (lf 110512261111941) (lf 110512261111941)) (node (lf 134702859493557) (lf 8191020976244990836744) (lf 134702859493557) (lf 134702859493557)) (node (lf 1567305453124927572) (lf 140750642741316) (lf 1567305453124927572) (lf 1567305453124927572)) (lf 17114816699)) (node (node (lf 14429708439) (lf 878307492936286266) (lf 14429708439) (lf 14429708439)) (node (lf 16980091061) (lf 107761535320076) (lf 16980091061) (lf 16980091061)) (node (lf 1099008067021611234) (lf 129755526299716) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 141304359002361)) (node (node (lf 1843393) (lf 774711504548495400) (lf 1843393) (lf 1843393)) (node (lf 127008023060679) (lf 6936768483318561112078) (lf 127008023060679) (lf 127008023060679)) (lf 7449960547) (lf 3359023)) (node (node (lf 130304812916909) (lf 9298167911833444024360) (lf 130304812916909) (lf 130304812916909)) (node (lf 16040714383) (lf 8560280123490093989908) (lf 16040714383) (lf 16040714383)) (lf 1153054011731837104) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3162479) (lf 1597573) (lf 1597573)) (node (lf 131404458762415) (lf 8412616113201252728878) (lf 131404458762415) (lf 131404458762415)) (node (lf 117112149942421) (lf 103364428267546) (lf 117112149942421) (lf 117112149942421)) (lf 8389566565)) (node (node (lf 1171471) (lf 963877533244899358) (lf 1171471) (lf 1171471)) (node (lf 4362543145) (lf 7305793433487435923464) (lf 4362543145) (lf 4362543145)) (node (lf 123710025162911) (lf 130857453863016) (lf 123710025162911) (lf 123710025162911)) (lf 141304224653533)) (node (node (lf 981886983952621714) (lf 1026930679290298440) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819226783) (lf 8781532961585907662860) (lf 12819226783) (lf 12819226783)) (node (lf 1071984270166999206) (lf 8781641079862801956934) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 9482770506747171700928)) (node (node (lf 8486285992611741450374) (lf 131953476108340) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128106595147913) (lf 120955809267726) (lf 128106595147913) (lf 128106595147913)) (lf 139104396091621) (lf 3522875))) (node (node (node (lf 13221568645) (lf 3506553) (lf 13221568645) (lf 13221568645)) (node (lf 1369121227842879528) (lf 9298185939426093072448) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 122609976533143) (lf 8560280126788628873242) (lf 122609976533143) (lf 122609976533143)) (lf 9298276040562678857908)) (node (node (lf 9731940489) (lf 878304193461829676) (lf 9731940489) (lf 9731940489)) (node (lf 1531963) (lf 8191345235418162102280) (lf 1531963) (lf 1531963)) (node (lf 8657838173) (lf 8707863098672456384560) (lf 8657838173) (lf 8657838173)) (lf 14093889002892771967038)) (node (node (lf 1302559) (lf 131955758227542) (lf 1302559) (lf 1302559)) (node (lf 141300197728433) (lf 8707854071681992327180) (lf 141300197728433) (lf 141300197728433)) (node (lf 13282196222757367775272) (lf 140753058660456) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3178765)) (node (node (lf 128104984289417) (lf 1144024266179592264) (lf 128104984289417) (lf 128104984289417)) (node (lf 1925327) (lf 107762072190996) (lf 1925327) (lf 1925327)) (lf 13503584176538449985582) (lf 3211591))) (node (node (node (lf 13355901063) (lf 107213659177000) (lf 13355901063) (lf 13355901063)) (node (lf 132503030833297) (lf 9150621013826612281444) (lf 132503030833297) (lf 132503030833297)) (node (lf 14832853147) (lf 1540156) (lf 14832853147) (lf 14832853147)) (lf 8523849851)) (node (node (lf 117110136316053) (lf 131954482987054) (lf 117110136316053) (lf 117110136316053)) (node (lf 68723570810925) (lf 6493920523659648335884) (lf 68723570810925) (lf 68723570810925)) (node (lf 59930430971973) (lf 130854501072956) (lf 59930430971973) (lf 59930430971973)) (lf 70927023841377)) (node (node (lf 1302673) (lf 1135033563021803622) (lf 1302673) (lf 1302673)) (node (lf 11953940559313576148996) (lf 8559982882616152113166) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 136905372803241) (lf 3490073)) (node (node (lf 1417261) (lf 8412490003615593103390) (lf 1417261) (lf 1417261)) (node (lf 647183) (lf 8707745989688981749780) (lf 647183) (lf 647183)) (lf 141303419363565) (lf 3490135))) (node (node (node (lf 6198790635083801870468) (lf 136352529252472) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 134152768102548) (lf 8191047997842755108872) (lf 134152768102548) (lf 134152768102548)) (node (lf 14832853205) (lf 127556637229126) (lf 14832853205) (lf 14832853205)) (lf 70926889607277)) (node (node (lf 10330428896601853558792) (lf 131954483085370) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362592315) (lf 122055186694156) (lf 4362592315) (lf 4362592315)) (node (lf 1099008067021611204) (lf 8707854102468317904964) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 141304358969585)) (node (node (lf 1008911880251703440) (lf 1008898685172187176) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 8486466154191170060422) (lf 8191147080333092323342) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15906726115) (lf 3211569)) (node (node (lf 1433647) (lf 9150620980841263448104) (lf 1433647) (lf 1433647)) (node (lf 184724396556360) (lf 8781650059574266019860) (lf 184724396556360) (lf 184724396556360)) (lf 958563) (lf 3457381)))) (node (node (node (node (lf 1597587) (lf 3342703) (lf 1597587) (lf 1597587)) (node (lf 12819226767) (lf 8265006135112823734324) (lf 12819226767) (lf 12819226767)) (node (lf 990909030104334484) (lf 8191237158922709663770) (lf 990909030104334484) (lf 990909030104334484)) (lf 7852564533)) (node (node (lf 96217938927759) (lf 1135014319085289502) (lf 96217938927759) (lf 96217938927759)) (node (lf 8120639529) (lf 8781532959386884407304) (lf 8120639529) (lf 8120639529)) (node (lf 140202699612319) (lf 107763951239216) (lf 140202699612319) (lf 140202699612319)) (lf 139104664395965)) (node (node (lf 1810587) (lf 1135017070347386952) (lf 1810587) (lf 1810587)) (node (lf 35738356260913) (lf 8560181039900245147660) (lf 35738356260913) (lf 35738356260913)) (node (lf 1908841) (lf 8781695123058330501190) (lf 1908841) (lf 1908841)) (lf 9482761497348356702400)) (node (node (lf 31339370061833) (lf 900822189719748666) (lf 31339370061833) (lf 31339370061833)) (node (lf 1044945627757707400) (lf 130851414065166) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 132507057627309) (lf 3408193))) (node (node (node (lf 1006706695) (lf 3375485) (lf 1006706695) (lf 1006706695)) (node (lf 97318524526761) (lf 8486529204579442917448) (lf 97318524526761) (lf 97318524526761)) (node (lf 122060220711062) (lf 8781695098869074690074) (lf 122060220711062) (lf 122060220711062)) (lf 13872528070710125199416)) (node (node (lf 792713258540826760) (lf 963877534184423468) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12819325083) (lf 9445732839631948070920) (lf 12819325083) (lf 12819325083)) (node (lf 17248821471) (lf 8117450201319434911804) (lf 17248821471) (lf 17248821471)) (lf 141304358887615)) (node (node (lf 10551960982613777367054) (lf 1035951072684589152) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 17248559281) (lf 9445732841830971326476) (lf 17248559281) (lf 17248559281)) (node (lf 128108608659625) (lf 8560289170271767347292) (lf 128108608659625) (lf 128108608659625)) (lf 3293453)) (node (node (lf 1044931881915957384) (lf 1117015862554853472) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1053962173398220994) (lf 122055723565076) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 140203907735783) (lf 3195211))) (node (node (node (lf 9740061028098481635332) (lf 107214867136570) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8855301943827497320616) (lf 76974940848136) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14698569883) (lf 129754989428796) (lf 14698569883) (lf 14698569883)) (lf 8523833403)) (node (node (lf 2080579607) (lf 878307492533633076) (lf 2080579607) (lf 2080579607)) (node (lf 103916399665325) (lf 8781316788803793485836) (lf 103916399665325) (lf 103916399665325)) (node (lf 130307766132963) (lf 8117459212916736180292) (lf 130307766132963) (lf 130307766132963)) (lf 70927023611969)) (node (node (lf 12953313433) (lf 1135043458626453624) (lf 12953313433) (lf 12953313433)) (node (lf 7822338331541218279556) (lf 108861181181966) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 8855486620552901755048) (lf 3244315)) (node (node (lf 59927477723149) (lf 8264925063722461151272) (lf 59927477723149) (lf 59927477723149)) (node (lf 7449862223) (lf 8781541973183208931348) (lf 7449862223) (lf 7449862223)) (lf 141303419363505) (lf 3244381))) (node (node (node (lf 7379454317793767399558) (lf 878304192119652376) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1396149973103722518) (lf 108860778528776) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 16980353237) (lf 1802332) (lf 16980353237) (lf 16980353237)) (lf 68726792364093)) (node (node (lf 1261038683667202056) (lf 954870336271843392) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 4228341791) (lf 140746884644876) (lf 4228341791) (lf 4228341791)) (node (lf 61029942616135) (lf 9445777908613570691140) (lf 61029942616135) (lf 61029942616135)) (lf 141304358904001)) (node (node (lf 1368103) (lf 837764098355052588) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 103363622961166) (lf 57729259987013) (lf 57729259987013)) (lf 16846282987) (lf 3391797)) (node (node (lf 61026184060943) (lf 8412580083304722071596) (lf 61026184060943) (lf 61026184060943)) (node (lf 5839167571) (lf 103364428267546) (lf 5839167571) (lf 5839167571)) (lf 2056437) (lf 3424615))))) (node (node (node (node (node (lf 90119) (lf 3441003) (lf 90119) (lf 90119)) (node (lf 11142328850567594819598) (lf 1080980470344876076) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14430134419) (lf 122056126218266) (lf 14430134419) (lf 14430134419)) (lf 1859795)) (node (node (lf 1155085) (lf 1026927927625547800) (lf 1155085) (lf 1155085)) (node (lf 1564823) (lf 129751499767816) (lf 1564823) (lf 1564823)) (node (lf 53332690001951) (lf 2097280) (lf 53332690001951) (lf 53332690001951)) (lf 141304224768189)) (node (node (lf 12416393353) (lf 131954483134528) (lf 12416393353) (lf 12416393353)) (node (lf 12953575611) (lf 7305757406889440149516) (lf 12953575611) (lf 12953575611)) (node (lf 131407277777123) (lf 127556637229126) (lf 131407277777123) (lf 131407277777123)) (lf 141304224686305)) (node (node (lf 11745435815) (lf 131952939237420) (lf 11745435815) (lf 11745435815)) (node (lf 7047028805) (lf 9445615749340171108366) (lf 7047028805) (lf 7047028805)) (lf 68726792478821) (lf 3424567))) (node (node (node (lf 1409359877) (lf 3539315) (lf 1409359877) (lf 1409359877)) (node (lf 8781505959783715618958) (lf 1135039059573309492) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1761367) (lf 9445624763136495632410) (lf 1761367) (lf 1761367)) (lf 16712114357)) (node (node (lf 927837191354310790) (lf 1008913530189774888) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 16711622837) (lf 8781541966586139164680) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918371161129118) (lf 122057602613296) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9335178535360133824700)) (node (node (lf 1548437) (lf 1035944475614822484) (lf 1548437) (lf 1548437)) (node (lf 11806492703664705601584) (lf 122055186694156) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 66527500754985) (lf 140752253354076) (lf 66527500754985) (lf 66527500754985)) (lf 3514795)) (node (node (lf 89464347826477860678582280) (lf 131954281414720) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12175328519692063621130) (lf 8560289127390813863950) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 9298226494919463764140) (lf 3178821))) (node (node (node (lf 9597689991) (lf 3408255) (lf 9597689991) (lf 9597689991)) (node (lf 132503030849705) (lf 1117024662405972040) (lf 132503030849705) (lf 132503030849705)) (node (lf 6376087635) (lf 1441840) (lf 6376087635) (lf 6376087635)) (lf 141303956185273)) (node (node (lf 945840594210685075) (lf 1144021519279570988) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 35738222026797) (lf 78074720927756) (lf 35738222026797) (lf 35738222026797)) (node (lf 15504023779) (lf 108864268189756) (lf 15504023779) (lf 15504023779)) (lf 1153061709118554334)) (node (node (lf 10671546511) (lf 1035953271707844708) (lf 10671546511) (lf 10671546511)) (node (lf 1630403) (lf 7305577264003856629774) (lf 1630403) (lf 1630403)) (node (lf 136904835915945) (lf 9445804944504986124382) (lf 136904835915945) (lf 136904835915945)) (lf 3260687)) (node (node (lf 15772016813) (lf 136355549151352) (lf 15772016813) (lf 15772016813)) (node (lf 14832738445) (lf 7231916391796985692180) (lf 14832738445) (lf 14832738445)) (lf 9372026984762366017742) (lf 3244369))) (node (node (node (lf 92919001325703) (lf 117660831580246) (lf 92919001325703) (lf 92919001325703)) (node (lf 1387172460931514421) (lf 8559928836122088685576) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 68725718605909) (lf 122058944790596) (lf 68725718605909) (lf 68725718605909)) (lf 16980598971)) (node (node (lf 14429659287) (lf 131954483036212) (lf 14429659287) (lf 14429659287)) (node (lf 12953559213) (lf 8559982881516640485388) (lf 12953559213) (lf 12953559213)) (node (lf 134705812644037) (lf 120959433146436) (lf 134705812644037) (lf 134705812644037)) (lf 14167680482238421467232)) (node (node (lf 1843353) (lf 131951597060120) (lf 1843353) (lf 1843353)) (node (lf 56630687899719) (lf 129751902421006) (lf 56630687899719) (lf 56630687899719)) (lf 7449976939) (lf 3457321)) (node (node (lf 12684992653) (lf 1080973873006575656) (lf 12684992653) (lf 12684992653)) (node (lf 13893165199) (lf 129752305074196) (lf 13893165199) (lf 13893165199)) (lf 1153054011731837160) (lf 3277151)))) (node (node (node (node (lf 1106053) (lf 3244397) (lf 1106053) (lf 1106053)) (node (lf 16040468655) (lf 9298185928430976794668) (lf 16040468655) (lf 16040468655)) (node (lf 51132995625029) (lf 7231916395095520575514) (lf 51132995625029) (lf 51132995625029)) (lf 8121131109)) (node (node (lf 1206988890263601156) (lf 878296495940796446) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 3825639465) (lf 7231970428395444469768) (lf 3825639465) (lf 3825639465)) (node (lf 105785658228184424664186958) (lf 127558247841886) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304224719085)) (node (node (lf 10404369013426299748362) (lf 954873085252239432) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 12819325103) (lf 107761535320076) (lf 12819325103) (lf 12819325103)) (node (lf 131407143526599) (lf 8191345269503022563398) (lf 131407143526599) (lf 131407143526599)) (lf 141303956119745)) (node (node (lf 11745419399) (lf 837768496401563700) (lf 11745419399) (lf 11745419399)) (node (lf 12101532526851584983048) (lf 8560181040999756775438) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 1639378441399517228) (lf 3359035))) (node (node (node (lf 4630683653) (lf 3424633) (lf 4630683653) (lf 4630683653)) (node (lf 35737416622121) (lf 1080973874617188416) (lf 35737416622121) (lf 35737416622121)) (node (lf 1540278906820018198) (lf 129752707727386) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 16443547861)) (node (node (lf 9731956873) (lf 1116999921246863400) (lf 9731956873) (lf 9731956873)) (node (lf 16711622825) (lf 129751499767816) (lf 16711622825) (lf 16711622825)) (node (lf 6510338141) (lf 140749300564016) (lf 6510338141) (lf 6510338141)) (lf 14093889002893577404510)) (node (node (lf 1810621) (lf 1144030866671910996) (lf 1810621) (lf 1810621)) (node (lf 12953575601) (lf 140746884644876) (lf 12953575601) (lf 12953575601)) (node (lf 57731139051561) (lf 140752387571806) (lf 57731139051561) (lf 57731139051561)) (lf 3211529)) (node (node (lf 128104447402121) (lf 1026930675867746376) (lf 128104447402121) (lf 128104447402121)) (node (lf 1925325) (lf 8707556838504631844884) (lf 1925325) (lf 1925325)) (lf 69826438291503) (lf 3293509))) (node (node (node (lf 10134610055) (lf 3309953) (lf 10134610055) (lf 10134610055)) (node (lf 132503030833321) (lf 1135039062526099552) (lf 132503030833321) (lf 132503030833321)) (node (lf 14967087323) (lf 130853695766576) (lf 14967087323) (lf 14967087323)) (lf 136905574121656)) (node (node (lf 10182981059645083369476) (lf 1008913530592428078) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35738221977645) (lf 8781289767206029213708) (lf 35738221977645) (lf 35738221977645)) (node (lf 8634112179769926238370) (lf 122058407919676) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 1148555359906676926)) (node (node (lf 14966841503) (lf 1144039662764933220) (lf 14966841503) (lf 14966841503)) (node (lf 55531042054213) (lf 84671925010446) (lf 55531042054213) (lf 55531042054213)) (lf 136904835899593) (lf 3277077)) (node (node (lf 128655344124076) (lf 8264898033328603856920) (lf 128655344124076) (lf 128655344124076)) (node (lf 647239) (lf 7305793440084505690132) (lf 647239) (lf 647239)) (lf 9372026984762097385646) (lf 3359063))) (node (node (node (lf 110511187435657) (lf 16107307019) (lf 110511187435657) (lf 110511187435657)) (node (lf 103366442524820) (lf 84671522357256) (lf 103366442524820) (lf 103366442524820)) (node (lf 1567320846489067610) (lf 1622086) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 16846119099)) (node (node (lf 7895918115861830975622) (lf 900827140340645946) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16980091053) (lf 108861046964236) (lf 16980091053) (lf 16980091053)) (node (lf 1062977070778040516) (lf 130855037943876) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 141304359002353)) (node (node (lf 12953264273) (lf 783718703803252776) (lf 12953264273) (lf 12953264273)) (node (lf 8486466157489772093634) (lf 7231916388498450808846) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 8255299691) (lf 3440943)) (node (node (lf 130304007577741) (lf 8486529186987256873000) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071978770998018190) (lf 8781641052375011262484) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 1153054011731804336) (lf 3539297)))) (node (node (node (node (lf 1335431) (lf 3211631) (lf 1335431) (lf 1335431)) (node (lf 131403519221903) (lf 9371846805035894243374) (lf 131403519221903) (lf 131403519221903)) (node (lf 134705007206597) (lf 8560136011600552755226) (lf 134705007206597) (lf 134705007206597)) (lf 8389566549)) (node (node (lf 9961593097067773902854) (lf 1008913529518686238) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 4362543129) (lf 107761266884616) (lf 4362543129) (lf 4362543129)) (node (lf 140202833862815) (lf 140753058660456) (lf 140202833862815) (lf 140202833862815)) (lf 141304224653501)) (node (node (lf 1269909) (lf 1035937878545055816) (lf 1269909) (lf 1269909)) (node (lf 17114325167) (lf 108861046964236) (lf 17114325167) (lf 17114325167)) (node (lf 1044962122311188646) (lf 9445723866517553774662) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 9482770506747171569856)) (node (node (lf 1384489) (lf 1135006071808557108) (lf 1384489) (lf 1384489)) (node (lf 128106595131529) (lf 122055320911886) (lf 128106595131529) (lf 128106595131529)) (lf 132507057823917) (lf 3309885))) (node (node (node (lf 13221601413) (lf 3539321) (lf 13221601413) (lf 13221601413)) (node (lf 1369129474381430828) (lf 1117024661869101120) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 122060220809414) (lf 8560289133987883630618) (lf 122060220809414) (lf 122060220809414)) (lf 2039929)) (node (node (lf 97316510998665) (lf 878307491996762156) (lf 97316510998665) (lf 97316510998665)) (node (lf 1414197357364871227) (lf 8707854069482969071624) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 1585337444088922204) (lf 8781650074967428808752) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 14093884496544365527102)) (node (node (lf 17044242358287) (lf 1135024766928781398) (lf 17044242358287) (lf 17044242358287)) (node (lf 17248559293) (lf 8781641047976964751372) (lf 17248559293) (lf 17248559293)) (node (lf 13282196222757233557544) (lf 130857722298476) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3195149)) (node (node (lf 128105521160329) (lf 131955623592020) (lf 128105521160329) (lf 128105521160329)) (node (lf 1794243) (lf 108861583835156) (lf 1794243) (lf 1794243)) (lf 13503584176538181550126) (lf 3227975))) (node (node (node (lf 13356032135) (lf 107213927612460) (lf 13356032135) (lf 13356032135)) (node (lf 106114751733905) (lf 1135043461646352504) (lf 106114751733905) (lf 106114751733905)) (node (lf 14967070931) (lf 120958896275516) (lf 14967070931) (lf 14967070931)) (lf 8389615707)) (node (node (lf 14295670933) (lf 1116999921649516590) (lf 14295670933) (lf 14295670933)) (node (lf 11658900736126696718380) (lf 81373255860236) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 64328745918533) (lf 140750105870396) (lf 64328745918533) (lf 64328745918533)) (lf 70927023841345)) (node (node (lf 1581215) (lf 136355549569144) (lf 1581215) (lf 1581215)) (node (lf 11953940565910645915652) (lf 96766553096206) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 132506789159081) (lf 3522841)) (node (node (lf 33538393350157) (lf 1080958479172468766) (lf 33538393350157) (lf 33538393350157)) (node (lf 6375989319) (lf 9445615752638705991700) (lf 6375989319) (lf 6375989319)) (lf 132507192107185) (lf 3539287))) (node (node (node (lf 7379382255801213173892) (lf 138551552508028) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 134153036538004) (lf 96766150443016) (lf 134153036538004) (lf 134153036538004)) (node (lf 16980353243) (lf 129755660517446) (lf 16980353243) (lf 16980353243)) (lf 70926889492573)) (node (node (lf 1261021641035644936) (lf 1135014320964337722) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4362592303) (lf 127552744914956) (lf 4362592303) (lf 4362592303)) (node (lf 1892455) (lf 8707863109667572662340) (lf 1892455) (lf 1892455)) (lf 141304358969569)) (node (node (lf 1335331) (lf 131952670801960) (lf 1335331) (lf 1335331)) (node (lf 8486466157489704943750) (lf 8560081961807954444302) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16846266603) (lf 3309873)) (node (node (lf 26941189316623) (lf 1135039058768003112) (lf 26941189316623) (lf 26941189316623)) (node (lf 22549217352) (lf 9445777882225291624468) (lf 22549217352) (lf 22549217352)) (lf 958547) (lf 3539301)))) (node (node (node (node (lf 1597603) (lf 3482023) (lf 1597603) (lf 1597603)) (node (lf 16040583343) (lf 8412580087702768582708) (lf 16040583343) (lf 16040583343)) (node (lf 1098999269653364884) (lf 8707745992987516633114) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 7852433461)) (node (node (lf 783713206245908614) (lf 1144021518340046878) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8120639513) (lf 9445615746041636225032) (lf 8120639513) (lf 8120639513)) (node (lf 140202699579551) (lf 8191237171017337569328) (lf 140202699579551) (lf 140202699579551)) (lf 139104127525053)) (node (node (lf 10403094669) (lf 1144024269602144328) (lf 10403094669) (lf 10403094669)) (node (lf 70922862567473) (lf 8707754992490189996044) (lf 70922862567473) (lf 70922862567473)) (node (lf 66527500755045) (lf 122060555403356) (lf 66527500755045) (lf 66527500755045)) (lf 3195139)) (node (node (lf 57727649128457) (lf 131953878761530) (lf 57727649128457) (lf 57727649128457)) (node (lf 127556839309448) (lf 140747018862606) (lf 127556839309448) (lf 127556839309448)) (lf 9298240007368016167116) (lf 3440961))) (node (node (node (lf 4764803079) (lf 3391869) (lf 4764803079) (lf 4764803079)) (node (lf 106114751783085) (lf 1080989268317077576) (lf 106114751783085) (lf 106114751783085)) (node (lf 999917328870719638) (lf 9445804907121590779930) (lf 999917328870719638) (lf 999917328870719638)) (lf 1693423836756607032)) (node (node (lf 1812111379) (lf 1035935128222482476) (lf 1812111379) (lf 1812111379)) (node (lf 16845856923) (lf 9445777875628221857800) (lf 16845856923) (lf 16845856923)) (node (lf 17248821469) (lf 8191237177614407335996) (lf 17248821469) (lf 17248821469)) (lf 141304358756543)) (node (node (lf 10671579287) (lf 131956429316192) (lf 10671579287) (lf 10671579287)) (node (lf 9445602264933595545776) (lf 8781695091172493295628) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 136905372803303) (lf 8781650099156684619868) (lf 136905372803303) (lf 136905372803303)) (lf 3326221)) (node (node (lf 1044936279962468488) (lf 1144037460319125600) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14832738501) (lf 127553281785876) (lf 14832738501) (lf 14832738501)) (lf 132507192058031) (lf 3260747))) (node (node (node (lf 9740205143286557491204) (lf 107215269789760) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8855234388183685070992) (lf 76974940848136) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16846119067) (lf 130854501072956) (lf 16846119067) (lf 16846119067)) (lf 8255266875)) (node (node (lf 5838675991) (lf 900827139937992756) (lf 5838675991) (lf 5838675991)) (node (lf 12685107381) (lf 84671790792716) (lf 12685107381) (lf 12685107381)) (node (lf 128108474425541) (lf 8191246189211708604484) (lf 128108474425541) (lf 128108474425541)) (lf 70926889590881)) (node (node (lf 12953313425) (lf 1144050657881211000) (lf 12953313425) (lf 12953313425)) (node (lf 8412634141899923931268) (lf 1163278) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9150634525732254580904) (lf 3440927)) (node (node (lf 1351139265865973805) (lf 8264952085320225423400) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 6375989263) (lf 9445624759837960749076) (lf 6375989263) (lf 6375989263)) (lf 141303419347177) (lf 3277149))) (node (node (node (lf 7379454317793767399556) (lf 878307490654584856) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1564857) (lf 1114120) (lf 1564857) (lf 1564857)) (node (lf 9298167940976811344076) (lf 1818718) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 114852675792889672658419772)) (node (node (lf 84122774184073) (lf 1008913531800387648) (lf 84122774184073) (lf 84122774184073)) (node (lf 8523341883) (lf 6936768482219049484300) (lf 8523341883) (lf 8523341883)) (node (lf 57731273252903) (lf 8781713136357328388164) (lf 57731273252903) (lf 57731273252903)) (lf 141304358772929)) (node (node (lf 3154452519) (lf 900814493138354220) (lf 3154452519) (lf 3154452519)) (node (lf 40136939708425) (lf 8117414147233648443406) (lf 40136939708425) (lf 40136939708425)) (lf 1958123) (lf 3473717)) (node (node (lf 61026049777679) (lf 1080969475228434476) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430150867) (lf 107762474844186) (lf 14430150867) (lf 14430150867)) (lf 2007267) (lf 3457383))))) (node (node (node (node (node (lf 155655) (lf 3539307) (lf 155655) (lf 155655)) (node (lf 11879702695) (lf 1080987067414741036) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 127553684439066) (lf 14698569875) (lf 14698569875)) (lf 137455329886418)) (node (node (lf 147335430619140) (lf 131954482806808) (lf 147335430619140) (lf 147335430619140)) (node (lf 1368215) (lf 130851011411976) (lf 1368215) (lf 1368215)) (node (lf 69825498701855) (lf 122060555403356) (lf 69825498701855) (lf 69825498701855)) (lf 139105067180253)) (node (node (lf 828746454143238280) (lf 1116999922857476160) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575599) (lf 103363488743436) (lf 12953575599) (lf 12953575599)) (node (lf 128108608643271) (lf 129755660517446) (lf 128108608643271) (lf 128108608643271)) (lf 141304224686273)) (node (node (lf 15503532199) (lf 1116987275252531244) (lf 15503532199) (lf 15503532199)) (node (lf 4899512329) (lf 108861181181966) (lf 4899512329) (lf 4899512329)) (lf 68726792429613) (lf 3473719))) (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (node (lf 1450033) (lf 1080969476167958586) (lf 1450033) (lf 1450033)) (node (lf 52232641470535) (lf 120956614574106) (lf 52232641470535) (lf 52232641470535)) (lf 16980549861)) (node (node (lf 79724190736521) (lf 1026927928699289640) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953526441) (lf 120955406614536) (lf 12953526441) (lf 12953526441)) (node (lf 9371954918370892693662) (lf 127555160834096) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 9445872510601273245884)) (node (node (lf 1810581) (lf 131955624009812) (lf 1810581) (lf 1810581)) (node (lf 11806492703664705568816) (lf 127552744914956) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 57731273269289) (lf 127558247841886) (lf 57731273269289) (lf 57731273269289)) (lf 3547567)) (node (node (lf 10920940896786848227336) (lf 1116998270368809024) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 1695949) (lf 8781650056275731136526) (lf 1695949) (lf 1695949)) (lf 9298240007367613317292) (lf 3195205))) (node (node (node (lf 10134560903) (lf 3441023) (lf 10134560903) (lf 10134560903)) (node (lf 132504104607919) (lf 1135039060915486792) (lf 132504104607919) (lf 132504104607919)) (node (lf 8255168603) (lf 120958090969136) (lf 8255168603) (lf 8255168603)) (lf 140754200461544)) (node (node (lf 1220629) (lf 878307492130979886) (lf 1220629) (lf 1220629)) (node (lf 68723839311931) (lf 8117206980551277395980) (lf 68723839311931) (lf 68723839311931)) (node (lf 15772459235) (lf 8117459208518689669180) (lf 15772459235) (lf 15772459235)) (lf 1153061709118554302)) (node (node (lf 14966579351) (lf 131956697751652) (lf 14966579351) (lf 14966579351)) (node (lf 1728707) (lf 81373390077966) (lf 1728707) (lf 1728707)) (lf 136905372803301) (lf 3293455)) (node (node (lf 12550774947) (lf 138554572406908) (lf 12550774947) (lf 12550774947)) (node (lf 15906480269) (lf 96766955749396) (lf 15906480269) (lf 15906480269)) (lf 9372026984762366017710) (lf 3260753))) (node (node (node (lf 92919001325701) (lf 123158389719136) (lf 92919001325701) (lf 92919001325701)) (node (lf 11363716799950966136852) (lf 81372987424776) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 68725987057749) (lf 129755526299716) (lf 68725987057749) (lf 68725987057749)) (lf 17114816747)) (node (node (lf 10671546515) (lf 1135014320561684532) (lf 10671546515) (lf 10671546515)) (node (lf 139101174472877) (lf 96766418878476) (lf 139101174472877) (lf 139101174472877)) (node (lf 134706081079493) (lf 122058944790596) (lf 134706081079493) (lf 134706081079493)) (lf 14167680482238421467200)) (node (node (lf 1581201) (lf 774706006990356510) (lf 1581201) (lf 1581201)) (node (lf 98530627489893313900199942) (lf 130851414065166) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7315742819) (lf 3522857)) (node (node (lf 15906349229) (lf 9150485872852442087464) (lf 15906349229) (lf 15906349229)) (node (lf 16040845519) (lf 130851816718356) (lf 16040845519) (lf 16040845519)) (lf 9445818464107210014896) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3309933) (lf 1204357) (lf 1204357)) (node (lf 97318524477583) (lf 1117024660526923820) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132995510293) (lf 96767358402586) (lf 51132995510293) (lf 51132995510293)) (lf 8121131093)) (node (node (lf 11611021453) (lf 900827138461597726) (lf 11611021453) (lf 11611021453)) (node (lf 3825639449) (lf 103363220307976) (lf 3825639449) (lf 3825639449)) (node (lf 105785658228184424664121374) (lf 129757271130206) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304224719069)) (node (node (lf 12550660251) (lf 963880284506996808) (lf 12550660251) (lf 12550660251)) (node (lf 12819325087) (lf 8191237151226128269324) (lf 12819325087) (lf 12819325087)) (node (lf 131407143297191) (lf 8560280150977884684358) (lf 131407143297191) (lf 131407143297191)) (lf 141303419248833)) (node (node (lf 15503581351) (lf 864790094165835828) (lf 15503581351) (lf 15503581351)) (node (lf 128106595147973) (lf 8781541969884674048014) (lf 128106595147973) (lf 128106595147973)) (lf 1639378441399468076) (lf 3391803))) (node (node (node (lf 9463472261) (lf 3449251) (lf 9463472261) (lf 9463472261)) (node (lf 35737416605737) (lf 1080987068756918336) (lf 35737416605737) (lf 35737416605737)) (node (lf 1540282755446259734) (lf 130852219371546) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 16443547829)) (node (node (lf 97316511015049) (lf 1135014319756378152) (lf 97316511015049) (lf 97316511015049)) (node (lf 16711622809) (lf 130851011411976) (lf 16711622809) (lf 16711622809)) (node (lf 70925010329693) (lf 8191345257408394657840) (lf 70925010329693) (lf 70925010329693)) (lf 14093889002893577404478)) (node (node (lf 14832607381) (lf 1008923977362178134) (lf 14832607381) (lf 14832607381)) (node (lf 17248559295) (lf 8191345237617185357836) (lf 17248559295) (lf 17248559295)) (node (lf 66527500509225) (lf 129757942218856) (lf 66527500509225) (lf 66527500509225)) (lf 3227913)) (node (node (lf 101716705222793) (lf 1035937875122503752) (lf 101716705222793) (lf 101716705222793)) (node (lf 1695939) (lf 96766955749396) (lf 1695939) (lf 1695939)) (lf 13503584176538450182222) (lf 3342661))) (node (node (node (lf 11208351879) (lf 107212585435160) (lf 11208351879) (lf 11208351879)) (node (lf 106114751766673) (lf 1144046261780856928) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832853203) (lf 107764756545596) (lf 14832853203) (lf 14832853203)) (lf 140754200363192)) (node (node (lf 12147957909) (lf 1026927929101942830) (lf 12147957909) (lf 12147957909)) (node (lf 68723839311925) (lf 9445372553860781031436) (lf 68723839311925) (lf 68723839311925)) (node (lf 1876069) (lf 127555966140476) (lf 1876069) (lf 1876069)) (lf 2105473)) (node (node (lf 122606218043535) (lf 131956831969382) (lf 122606218043535) (lf 122606218043535)) (node (lf 55531042021381) (lf 6493947546356924235790) (lf 55531042021381) (lf 55531042021381)) (lf 136904835899561) (lf 3375385)) (node (node (lf 128655344107682) (lf 8412490000317058220056) (lf 128655344107682) (lf 128655344107682)) (node (lf 778319) (lf 107762072190996) (lf 778319) (lf 778319)) (lf 9372022478413690945710) (lf 3424599))) (node (node (node (lf 110512261177481) (lf 16107307075) (lf 110512261177481) (lf 110512261177481)) (node (lf 134153036562613) (lf 7305604282303086018568) (lf 134153036562613) (lf 134153036562613)) (node (lf 1567320846287716436) (lf 120959567364166) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 9372081034554964132026)) (node (node (lf 1253401) (lf 1008913531397734458) (lf 1253401) (lf 1253401)) (node (lf 9298023808194401697964) (lf 1146892) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1099005867797004484) (lf 140750642741316) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 141304359002337)) (node (node (lf 15101075609) (lf 900812294115098664) (lf 15101075609) (lf 15101075609)) (node (lf 7896134315035445444742) (lf 96766553096206) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 13355992209000642732130) (lf 3457327)) (node (node (lf 130304812884109) (lf 1080989266169593896) (lf 130304812884109) (lf 130304812884109)) (node (lf 6510207049) (lf 8560289130689348747284) (lf 6510207049) (lf 6510207049)) (lf 1153054011597586608) (lf 3375461)))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (node (lf 11745419407) (lf 1080980470479093806) (lf 11745419407) (lf 11745419407)) (node (lf 121510330671253) (lf 7305793443383040573466) (lf 121510330671253) (lf 121510330671253)) (lf 8389566517)) (node (node (lf 9961593105863866925062) (lf 1026927928028200990) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8120705081) (lf 8191237149027105013768) (lf 8120705081) (lf 8120705081)) (node (lf 140202699612375) (lf 140753461313646) (lf 140202699612375) (lf 140202699612375)) (lf 139104664527069)) (node (node (lf 1269901) (lf 131954818703432) (lf 1269901) (lf 1269901)) (node (lf 17114325151) (lf 8117459182130410602508) (lf 17114325151) (lf 17114325151)) (node (lf 1071984270166769830) (lf 8560289158177139441734) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 9482770506746634698944)) (node (node (lf 26940786663433) (lf 1144013271063314484) (lf 26940786663433) (lf 26940786663433)) (node (lf 127556839325892) (lf 127552879132686) (lf 127556839325892) (lf 127556839325892)) (lf 139104396091597) (lf 3350935))) (node (node (node (lf 13221666949) (lf 3187075) (lf 13221666949) (lf 13221666949)) (node (lf 1369129474381430824) (lf 1135039060378615872) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 122060220809366) (lf 8781650062872800903194) (lf 122060220809366) (lf 122060220809366)) (lf 70926621024313)) (node (node (lf 11879456909) (lf 900827139401121836) (lf 11879456909) (lf 11879456909)) (node (lf 12819341499) (lf 9445723832432693313544) (lf 12819341499) (lf 12819341499)) (node (lf 141302345490653) (lf 7305793462074738245692) (lf 141302345490653) (lf 141302345490653)) (lf 141304358985951)) (node (node (lf 52228882915343) (lf 1144031966183538774) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953526449) (lf 8560289126291302236172) (lf 12953526449) (lf 12953526449)) (node (lf 132506789404901) (lf 140753327095916) (lf 132506789404901) (lf 132506789404901)) (lf 3244301)) (node (node (lf 828759099802173576) (lf 131955757809750) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1925315) (lf 1212436) (lf 1925315) (lf 1925315)) (lf 140203907735787) (lf 3490121))) (node (node (node (lf 1122313) (lf 107214061830190) (lf 1122313) (lf 1122313)) (node (lf 132504104607913) (lf 1144050660901109880) (lf 132504104607913) (lf 132504104607913)) (node (lf 16846151899) (lf 122058407919676) (lf 16846151899) (lf 16846151899)) (lf 8389615675)) (node (node (lf 7822230218758660702340) (lf 1135014320159031342) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953559227) (lf 8191020978444014092300) (lf 12953559227) (lf 12953559227)) (node (lf 13134604257418583777378) (lf 8560280145480326545468) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 70927023808609)) (node (node (lf 1843359) (lf 138554572824700) (lf 1843359) (lf 1843359)) (node (lf 125908377215173) (lf 103363622961166) (lf 125908377215173) (lf 125908377215173)) (lf 136904835670185) (lf 3162395)) (node (node (lf 59927477755949) (lf 8264916056523206393896) (lf 59927477755949) (lf 59927477755949)) (node (lf 7449731143) (lf 108861583835156) (lf 7449731143) (lf 7449731143)) (lf 141303419363561) (lf 3178845))) (node (node (node (lf 7379454313395251101828) (lf 139651064135806) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 466967) (lf 103363220307976) (lf 466967) (lf 466967)) (node (lf 139103322218709) (lf 130855172161606) (lf 139103322218709) (lf 139103322218709)) (lf 70926889492541)) (node (node (lf 1261038683667218452) (lf 1144021520219095098) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4362592287) (lf 129751768203276) (lf 4362592287) (lf 4362592287)) (node (lf 61029942616163) (lf 8781650085962545086532) (lf 61029942616163) (lf 61029942616163)) (lf 141304358969537)) (node (node (lf 1368227) (lf 1144006673993547816) (lf 1368227) (lf 1368227)) (node (lf 1646665) (lf 8707655914397899292686) (lf 1646665) (lf 1646665)) (lf 1941739) (lf 3326257)) (node (node (lf 61026184060967) (lf 8412526040109193527340) (lf 61026184060967) (lf 61026184060967)) (node (lf 22549364814) (lf 9445804903823055896596) (lf 22549364814) (lf 22549364814)) (lf 1007715) (lf 3359079)))) (node (node (node (node (lf 873787397950718084) (lf 3359091) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 16040452239) (lf 1080969475765305396) (lf 16040452239) (lf 16040452239)) (node (lf 1098995421161226388) (lf 108861986488346) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16980582645)) (node (node (lf 927828394321764486) (lf 878307491728326696) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12953526453) (lf 108860778528776) (lf 12953526453) (lf 12953526453)) (node (lf 9371954918371161194702) (lf 108863462883376) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9445872513900345131228)) (node (node (lf 14832328853) (lf 963886881576763476) (lf 14832328853) (lf 14832328853)) (node (lf 11806208975238779568176) (lf 8781541968785162420236) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 57731273498697) (lf 127558113624156) (lf 57731273498697) (lf 57731273498697)) (lf 3227907)) (node (node (lf 57728185999369) (lf 1135009370343440442) (lf 57728185999369) (lf 57728185999369)) (node (lf 745551) (lf 8560280120191559106574) (lf 745551) (lf 745551)) (lf 9298240007368016167084) (lf 3473729))) (node (node (node (lf 1543626759) (lf 3416479) (lf 1543626759) (lf 1543626759)) (node (lf 97318524526737) (lf 9150611991234194735176) (lf 97318524526737) (lf 97318524526737)) (node (lf 1794139) (lf 103365904662576) (lf 1794139) (lf 1794139)) (lf 1693419988130267192)) (node (node (lf 10134659219) (lf 131952938606636) (lf 10134659219) (lf 10134659219)) (node (lf 1126004373065261210) (lf 78074720927756) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 140752589668572) (lf 8707746011679214305340) (lf 140752589668572) (lf 140752589668572)) (lf 140204578824415)) (node (node (lf 10671579279) (lf 1117015865977405536) (lf 10671579279) (lf 10671579279)) (node (lf 565315) (lf 9445777877827245113356) (lf 565315) (lf 565315)) (node (lf 132506789404873) (lf 8707908158857985982556) (lf 132506789404873) (lf 132506789404873)) (lf 3162383)) (node (node (lf 1044936280432255112) (lf 131956697333860) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 15906480325) (lf 129752305074196) (lf 15906480325) (lf 15906480325)) (lf 140203907735759) (lf 3293515))) (node (node (node (lf 9740205152082650513412) (lf 109960827043851) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8855301943827497320592) (lf 78074452492296) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 9224371956933029675162) (lf 108864805060676) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17114833147)) (node (node (lf 2080563219) (lf 954870335466537012) (lf 2080563219) (lf 2080563219)) (node (lf 139100906021037) (lf 6493947545257412608012) (lf 139100906021037) (lf 139100906021037)) (node (lf 130307497681093) (lf 8560181070686570725444) (lf 130307497681093) (lf 130307497681093)) (lf 70926889590849)) (node (node (lf 15100797073) (lf 1144052856904466556) (lf 15100797073) (lf 15100797073)) (node (lf 8412670170696942895236) (lf 120955809267726) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9150666052579047833768) (lf 3375401)) (node (node (lf 12685025453) (lf 8265006128515753967656) (lf 12685025453) (lf 12685025453)) (node (lf 7449731087) (lf 120956211920916) (lf 7449731087) (lf 7449731087)) (lf 132507057856689) (lf 3293533))) (node (node (node (lf 106507) (lf 900827138058944536) (lf 106507) (lf 106507)) (node (lf 1515687) (lf 120955406614536) (lf 1515687) (lf 1515687)) (node (lf 1826911) (lf 1900648) (lf 1826911) (lf 1826911)) (lf 114852675792889672658288700)) (node (node (lf 10268893321) (lf 1026927930309902400) (lf 10268893321) (lf 10268893321)) (node (lf 4228243487) (lf 96766418878476) (lf 4228243487) (lf 4228243487)) (node (lf 13208364209916567371846) (lf 9445804930211334963268) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 141304224751857)) (node (node (lf 6912548903) (lf 954857688666898476) (lf 6912548903) (lf 6912548903)) (node (lf 7047028807) (lf 107761669537806) (lf 7047028807) (lf 7047028807)) (lf 1925347) (lf 3506485)) (node (node (lf 61027123585039) (lf 8412616112101741101100) (lf 61027123585039) (lf 61027123585039)) (node (lf 14698586323) (lf 108861986488346) (lf 14698586323) (lf 14698586323)) (lf 2007251) (lf 3506535))))))
set_option maxRecDepth 524288 in
private def p25355 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17e46bf8782809f013c11080a09d8f113c3034ec59abe3a4a761c1b505111e2e13d87a30f1539f638b8e7d0e311d6641c87589d0b15fc7424ec18c861c6a75fc72d0e6b20e439a4ebd868e0eea661ccbb0cea330a75dc1f114213ae647e890b0dae241a3eec7dd102e1eaa75bc6690d913ad633d858c9cb3008c72c4eb3881e2f9a6d5cdab04693ac610d82889d5f011401880728eeb1f9c0f9877504693ab618782be9357087c6ae49a78c0215ec28a85ce934726ac4d186d7134d3aae2c086069d530f3463647fb905e1fea753c57d03991dde3cb87769d4b0ff43034821904217e2751c2b31d1b087c2be8e8c9d430d0c1ca8e389d3f3a5c3034e9d8056134c3904e9b88d639d63ec87c29017202c41c87c280c71c5c73a85ca80c3018c00080608af3105420885789d330a9c0dc474b904e1d2a3abc757106e1e923e7c82f0f9d3a5e1a4857f07753a5602280a701413a4e10f8e6c9d23011401780a700ed3a3e1dd85798af615e43034e8d83a200540524e8b9c9a0a24322871a9d130f441e78d189d0f0acc0e74e8582f20742729c4bb1ca53a0e36184a49d0317f430086a49cff1ae42e54e7d8c3e1a9273dc3490c0d39e6257846c9cef040403a4e7583e639ce18c82349ce300547304b1d83ae075458e473d8f2e1cf2737c57d03e207323ecc8390fb139b62be85ca9cd71e1413d4e698ff620bc4234e678afa0eea25bc44d0d7212dc2524e6587a62e1a731c045015a027a730c57d03a1397e01180889cbb0e1c54f4e5b8742392a298c53106a5396604387330e6a20dc41c87570e5a0424003805e9caf02c472ac21501411d7637082348277008c02f410b8bb6172a06fc10b021a037c3ae813a9ca71ae42524691806601e2342c6850d22181a728c04b07220dc2725ce4b0111393e33d81db0b1a35ac04547df894e1f7a726c32f06720a22725cd6b0b1939260ec8dae9c8f0f3c1e88d2a9b5f008c0ce8dae9c8b14241c783709c871c6c2e087149c83087c0504e3f8fce1dd2705c02b1c1538f61bc8d0a83070d146b0828906e20dcc0c183e1003e101421b4e3b836a040c03c4e39806e0ef420b835a9b430f0c6d04e37828a0524144480f82fe351a253c7e7101d128e25383b1094538d607484369c670c446f24e31819e38be15182709c5b04b4092841c8e7f1cfc41b872a9c571e9c3e14e2987e6389e39e87970f953896044873700be1cbe413872e9bfb0aa4327c5510c9d21066fe88409c471d04710c8391015387e1578d8c9c3b154c70c4e1b9086210270cc2ad0c91385e2248137021138563d780888f4f20e43d34e13821238466b787329c17382c0434e0f8aae36fa706c3fd0871382e1a887af8e7a1e5c3d747438f6a209c3a142678192099a3c6c8430f1938262a08e07830e1452702c4db0c0d380e2a786489c030c542e44dc3854e0c2c12b833c8f9b37f43e64d7b834209ec6bd875e8ebb09ec6e1875c9bff197c362478184f618fc3c08dfd908620a26f9c29b1be51d9640e87649bf716643514df98f3a20b6417882c9bef189c3504df58e4a20ca6f9c1a51be318fc6f7c765103a20c23bdc77b105537b612985ee8f43180434f47278e4e1e823a8c82f0ea11f463e887fd903a1ff26f5c6211bce09fc3244de98c4a0a94324481f8e9e03da394c729103e17e26f3c4c50a291dee41f877a9bcb19ac3644de38e521e0413d4763905e1d8a3fbc8430fed378607b827b1af61d3a6efc62f04e51d4e3cc831e8e4b1c943a94ddd8cd6181a6edc657056937663fb88430e9d375e42187cc8e9b197c36346a7902e1d32351c6a70bf61a8a6eac0e51ba70ff421b4dd18c4236ea6e7c6270d4a18042754dcd8c521a926e5c2f5064e372613d8d7b0f31371e0c584cb0a2513ce2fd8603083913b627685fd09e5295e349871b08fa295615686230c9928d651a8a550daa295a401c30b0d9114c63d685310e471c8c401480d901a1ea641387a89b8b0aa43274d5b806a356a6e1c82f0f090dc61a283709b8300d41e080909b7f0ab432745b78b6e0eec20184970cd2108e21b82850d91106e20d85ff084536f62fd860308312126424876f903a1dba0dfc1870a2d06ee0dd827f037d36ee156864c9b730abc3274db7855e19326dac4c50a2536ce31086469b6310dc30186c89b5f02246d6c2331b571cd441c87729b1f027c050807700ea03ac18982ab1ac10e0e1c18d8e9b5308342e4472181121cdc39087a906a5369e39c8da5902e1f726d1c3ff0c0d36862bb83ba9b3f15c41dd4d9d82f2181a6cdc1e90b41366622a86069b2f010c6cac1fb1b15364e2bb81e90b45364622c83ba811301fc0444d8f807a017a6c6c61f0c95362e04080969b13082c0504d87802a00446c2c1b300ed360e03b80751b030aac0dc4d7f907e20823d8c8370f6135f613d87791af7210c3c04d7986fa342a6bbc043012d358e18b865f1ac535d63998d73906e1cfa6b8c0ff051135be41b87569adb1d6441c87409ad7203c3f3873a9ad3119c30a867e8fd31fac3f44d6785e60b1415a4d6587f610aa6b1c4950dde1b226b0c1870511357e188866b057d35761f580a49ab70f041ae4d598556039421c8d4d020e0f84025807106e1355e17b83269aab170c6a9c18f0a3135460c385129a9f023c0f84d4d81ca10da6a5c1b103560a226a4c28b05860c826a3c4c10a01) (q (ReplayFast.packedGroup 6 0x3eb62b2858a9f4b01147d24ec3835a3b0a7a3c0af04163d1a7d5c62709d53ea62268da09f4f0f6c3c34edf813e3b7c0504eb1842e3ac276fc3131dbd3e960578d888e5b1cb47d1c7351dc903060608fa188621022773cdc706e90f5e1eb8ee69f3f378c3af81a49ec30d147b04f9d80aa0a226bac0951aea021a6c8c5711b213e6e01d805c9f333dec0434f978afa36427cac1cb039e061418682249c2f0f8c70b4f9389c6356a7c8c0a912dd3e3e3d78ef69f1b142c1b94f8b82f213327b1c6251ec5023609b808c9f130efc2718e3480fb02e403e4f8787ba04dc04c483f8cca3ab2361c6c3107d3e166f1874f01f13e0e0a583e91cc53e0605683eb009e38dc7314f7f815a0114720c3eb1c81395e1f58e569efb02247bdc7af06a53de62ba8f778ae6181a7b4c3c31ed13dd605e88209ee71a4c2d14f7186d207cc27a85c89edf0504303857507753db626783529ed70d0c1df83ba9ed316842d286930bd93d9e2898605086d3d960f185a09dc315c41f185d11dc13d361ee8f4c9ec70a943254f618ae23b1a7afc45108a60afa7aece5f1d7e04ea7adc57703c6072a7acc13f01493d5e22d86069eab02c47468215009e05240a28e371a960cdc1304f538ff21fc426b4f518786167475ec6970d0e050475e86069e9f103c4214f4d826e025278ec57703c63c727a5c3c7005e02cc7a4c1e901213d1e0f181b30bbe09727a2c73501113c6e0198f1a9e8702b40228151029205147a0cd8f00e53cfe34686069e7b0f0c79dc6930b391b0e2ea83e30ae202e402583bf00660e4478d835b00ee0dbc08280ff1baa060c36182130b9520fe05c804b068a0efc01983911e3638d41ad80770202137c27181a90a2620fa79cc40f06a13cde05b81ed1b813cd639980889e671c6c38c865f0d993cc6050815301493cbe188866b0d9938162708e048f7b135c3f987bc9e5b0e9c1d985a09e571ff438e4f29813e01341444f278ae217542d04f0987be3c22792c5710ba216826b8c1051ae13c8e39e8086907f20fc1b94f21861a0afa78fc3bf09ce169431483609e3b0efc2ef84e30b413c6e1c8804b00e93c1e2eb88250d723c1a78cc66d1d593c5e05e81089e2b19d42c7436d8a120db26c8c3e71b213c4e1ad8f118c5a13aa787c4cf08160d82786c6750b191d6e05e844301021c7c0f98d8b0e821d640058eeb02ea3a1a38fc1cb039a05d4159871f0eb60432785c0b703c23702784c03b1b293c1e1dc85c49e0b1e8c1c7800d06bd3c0e05c81b304c11e6e191878f0f353c0619d85db04c13bfe01480889dfb00440e54efb88b2209277cc1390f153bde20783549deb188429c84c509d53bce35c87169de303fc6c74eef903216c2776c03300960e4403b4eeb88863ba605e810c9dcf13ec1b447938f260ad23c2c32d0f093b960118086882f0ef401b841706c13b8e1f18ee18a121722768c44901193b3610382889d9700ec04a4e9d83b2397a749c3e306dd3a36058821507d6028a744c03b1b153a0e1d981ca9cd70f9402880a49ca702240008d8a9c8b07ec6bb4e3b826e208400380949c7315940fd85b29c2f14241b84e0b80a21e8a6c7c1a9035e0a226acc3e500a2027a6a4c3bd1c69295e1f58e8c81bf020c06f484d8786295a298c33f0a6116fe0228d8e8b6f16fc2db484380fe382a41fc3fd1ab11c860158720811b00a4046483d879a3b4241cc3cd1d9920de1e68eca905f0cfc74e4827806238ea412c3e71ca5208e1f38e829043020c70b4351867e0d421aac33f06a90d4e19f8352821b020c086436986820da2084c083021102660408098812b020404a436786820d9a40ec2f31a91021e03f8086811701fc045481387d63a4a3f5c3cd1d111e8e1f18e44896f0f9c25b47938f461e4a3b3c7a30ecd1d563d187548f2f20bc73547498f2e1d223dcc8390f71002e41c800a8fa71fac3e947b78fd61eda3f9c81d0fe5201e41f8820900b20fc41e47f1907e1fc23c7c83f0f1d1dae421876a8fcf1f9c42647958fce1e5238fc8270e3d1ed641387b48f0f20dc3c347e3906e204a3dfc8370fc517e641285f88f7b208c2fc456f900e15ba3ddc8050add0e963de83a48f731eec1d247898f7e0e923c3c7b9074909ee3c4827a8e3b1e1c13d400b8e3a002a38fc71f001535de1ec80811aed38d6019835c9bfb1c2c6fe4e13880a38d2701c2ad1c0537ae29c8dea9b871bec6e14375868a0dd21b6c34506d910261a3840886b70d0c1ad4373868a0dca1b7c34506dd13361a484cc86b30d0c1ac436186860d821afc34306bd0d761a1835c809f0fac0274dd1868638e22a7c54f1ba1356e1a18d5a902f02c402883e51b111f9640b87e4811b01fc05e8e1301193b1e1f183ba82831144763413d835e06a40a0813d05113b7e107828890331f9c40c4edd89ba13943034edb8d5616ca72ac3eb1ca93b560f985b08f0b0cdc76a4097808602041a0872d0e821ecc02e805f012a025c1b380dd05fe05f43c24ed98cca073a76ac0471da93b5e196821304c13b4603f8ed09dab01241444ed38aca16ca3c2c13b00ba0a646bd476d84f61e14417876d04012036406858a9d9f0de40158ecf07e93b460118ed08e631e5c3984ed19d963b3e3e18735010d3b361bf83f49d970e041fa407d836601ee03d800d00f93b262be820d039535fe33d846c8f0700f409d422184f6) (ReplayFast.packedGroup 6 0x264a4cbc029010e1cd43e187331ade35cc39d84a71e8a2dac5a78b7316ee076c05e8f17021a0f3c2c782cb07ee121c4cb4f4587a635dc6c583f500720ddc1b88c9e9943357c80c8714991b0cec2ed871a9837018c23a84730d9e174c56f862f0c421c6c0b381551327264c4b289b512d2271414780c901b6404a5f7c385172d2f4e269838506a52e362e9900696eb279c80c817296a7032480945c382aa279c7218e6e80c70ec41da83ab0772114c096812b1d8a3fe4646820d20ee2f4c0e781d308ea049c09581f300c62afc2298add089a2bcc83480bd15a1018e56f81f300c6113c2288453089a170c7da8fbc8b872dd41e9808b0e6635cc6c580391aee133c2268c2106ee0e142e18b53183a32825bac4cf089e1144229844d02823ed426d8fbd1e8a2dd2031cadf00c641e4267844f08a23ed45f78b8118420ddc1c3837914ca2e3402585c297df3d145ac406395be2fbc60d83dd0ba607cc22983b90762022c39d87330e6a38fc6b987c31aee362c01c806296a7114c83c8b528b870ec4832837080c7018c1fa85c306ee0dc45ff4c1b899e113c2288453089a05047da84db18363d1461a4bef95be07cc60e8bef005207cc60e85d3089a0ee41d880890e761ccc39a8e3f1ae61f0c0f98d7707a6362c01c806307ea170c1bb837118e12fbe267844f08a211340a08fb509b62f445f78f45870a308260ecf8720d21d040018f4497a704b47fc8c8d041a0ee4095906297072e0c5e980bd183930860158f988e8f11343a34b5396a635dc6104ff988a6114409684751abe0afc80c87170e2a09f42eb864c9d8b087c7988ff9002a072c7308ec50ba607c261fc1db187d42066258c5b83aa316a572cb0115ed039e073801e95b318c41394acb95ca2b2c05e8ad8a0ff120c6b2507d87a60262549c38506fe0e2c549507b87a60fd2837ce2b07e940ce1fa802d20653ef65e28c0d017a41ba580c1d903ae2ba256fc3b90756174c2ce4ad38c223ef2560cadf15822b4c05e8b0095972b945659069166d41e626d81409967113c2288fb497e300ac5e4ce1506a12d261e78b608ee700ec02f474797e21dcc7c387410e8e1d6471f8f75046a2f223b9cb770ee62d225f8ccb317e21dce3b98234a0c705040bc9062a0ef05e40a0507580a60dc23b9c7730e6a3bfa839c38b20e300ec8044b8397063072390c33f0e412c068348b0099eb0f341fa4b8399ea41a45c1506f993a41a45b6506d9ae635da835c4d3147941a67c388219ada2082833c5c30b7a1c42832c50d0281418e0f881cea0c32e646948be5011a30b2751c38506fe3362646ce850281301e2298c07089a323421f83b1024e04ac5de8af5005202f404387331ade3c5c7ba810d02663a8c5b1505f8aca0f443c3410b8d72042a82ec1d90b19416e09984a0a0b3110c0845057a06e369c235505588820f3c3dc50539c4e40c2828c3d31d95413e02183689f7700bc7dd504d8d56123a825c20b0662097a824c04306cd411e22c81430941411601983910b7d410e6b88f40a0833bac06682cb08dd40fe33d846ea07b110c78b503b86a21f7423550399c4e0fda7a0c0b91e8140de0148086a06b00f41b350339c560d42818c02b010d40be03a807701c6363a7ddc3c71f753a561f58e94a05b1b2c362827d205717ec32545a78c1a18e22cfc59f075a169a814c18f0a251fb63aa87ec8313007c0c48288a04f036c07c46618cc2198c1dd502586021aba111c2230292028a811c3930096385a810c37907e5407e1a183bd077529562a78a5506bd407638c87170c3e36ea80dc6110c7d406618282bea02f01441f280a0a02b1bb418a85c10e99404e30780f71bea18f2808c6d5201f0be419144238bf617fc2488422a01b0bdc1914e3185d638c2520c0c901ed279e0878eac93c729044f389e30a3a2782520ca410a56149451d4a419482148451f500b85ee37e636f82970c7a37e4191500987a60fd43e58d8aa00f15c42d14e79888239e2802c44d07ce0eea801c001010d40061e883f49fff1f2c6bb4ffd895a0fc27fcc20b0afa0fac72b8e8d0776005409f8ff89ff700f47fb83d69ff33c647304ff78f6a20da7fac4b307e13fce2b186710b453fc623185889fdf1e1c404858c9fdb1d943be476183421d8426b4f558bb23d523f8c3b90b411d863f887609fd71cc41f943a5874a36942344f778b4e16843308f769fd3138c7924fe788fa15d62ba8573082a10443034fe58676098a7f1c4a70b151f2e3a487ca8e631cc43e5438387060da23dac7b50f893f8671380869fbf008c2c58d6b9ad602227eece2701113f6e22187b8870714841c14fd99ae61dc27ebc3450992131400f837306e20f847094e8f868a3a3a7eac50b05113f4e1f083709ddf15c42e547899dde1e227e8c665057d3d261e38f489f9b02ac0f08fcc9f9f3b7c0a7c14f013d3f36105809101420eb400a81ca9f971314303458188ae16027e4c45708aa3ed27e3c78b10693f0e0218fc29f8b0f7c04a4fc387b202527e0c37700f53e261ca8f889d1f0f8c7474fbf83f602622dfc3e500960dc42df836e9b2b0f7c6ca4fbd852218ea188c66b06221b1a79cc02d1e713eee05a8fb983da02427dbc45d08b63ed626f84e70c0d16062c083ba9f6707840484fb187223742081c045015e3b7c6c781029f5f0f0c2d0410382063aba21dc0eb0875))) (q (q (ReplayFast.packedGroup 6 0x35a834c0510f9241a440c83a30b5d428e0258076a14310941ba509f808a054404e4e759cea11b2055c1e1015542761fa909b9f461f0a84cc0151b8e0dc284bc04b06e103be07784ab02e542561e9803b07ea424e398805e82770fd4398813aa1230e0441b87310f05423e1d38090a11b01140d781a91c6e0272845c1fb1b5a022a844c0511c2d421e05f80fd01ad42166d3808aa10740e481b506987ca1f243e088190f7e123c2468133084a02941ba81f309ea16d2833c16902ae35620afc0a502be0282832c4ad079e0fda831c335066217b267bc3d1079e33da3f8c3ab0fe14186019835ea0b719ec2b28e4a9feb0f4479c8e2b1fe91e2e17d878aa09305fc281c4c10a050e0e01387c30f821f143d387b10e5e0e0c1a9501987a20fda15cc2b903993ef61ec8fbc8f7b15942b687bc9ff315c41e190051d6e0eea7e6c8470d613dc61c2906f17a53bf60218d730f623dc46c540ab8156082c77e8091001a004474180a09dfb082c1d383ad1dfa3f327f5c4411afd3f4e013838706a13f1e1ca8e349f7b1ec46b9804320920254212905a9f3b00f41b44f9983b20222791c1d91cb51f860758436881311b479187e08187116421880c308113e360548f4582963562780c6950b3d29061478a4081f703846b240f581f609dc07a46ad8ca61ab2763c2910c7932860118ca09d8b01547c6405380a63e72760c625054a09ba739c3c106b538ee01480871c4e33d2714c38700760f4c39987371ae61cbc6c5809500be08c406d82ff02fa0a646f04361806a0d82650c03b07a601767f5805c991b1f2c1fb4c1b9be20682603c5290c7d2eb67f6826897071f1c1f94b759c52021a572cae519d52dce1a28ec696cb14ac0cb8780844313041104b5380a20f941b7436d87c60db2572c38715592b7e072843895b30e1c1f94acb86ee0fd24cbc2f31f8d264e1ec9048930f0f4c1f94983826e3b2a4bfc3bd06b125ee307863c92f3125418b86ca92d72d645b184d316c9259e21c8fd3086d087610e8ae492c7341c1bc8cea8f3f1a3c760476f87020e1c66c47479abe172a2e1c76f0f3d11d60698ad880d30d94682406388ea04ac096806900c611442298c8d1942058c38d8e430ba639ba239ce2b07e508c61c3802700b906f60158088820f0f4c6c54069825a01a4031812b055e19342eb907708a60ee41d881070a7217242e2820d1abe073c0a084db03e1041e1dc81410a0a3e2a034c063055e114c22683b907560ed41d8868f0c46190c3108adf025a049c0958ec500d206f421f8b731c76041c10ec1d9210106f6031868f02c6058432182af07720ec410685db1e021c5c2e481870d7635c40de4107a0c2041c5e78c1916fe02346734219879e0fd2083c08b0e6e1ea4399802b17a60864615406988a2114c1dc83ab06b20d840088069020e0a1415f8e61039e08340f842199a4e2ddc5cb406380c617f41d883b507560ee42298451025a04ac7628475089e113460d8997044e25ac3a381d9043239bc6af82bf16ea32842e78285050602ec3218515086e012c4c9836e843311cc096845308a2087415f896b132e1d1c0ec808b0e7638fc1138c1b00c618241d883b507560ee40958ec508ea07c410c8643180d086610c81f3044e1b3c2e18e4320ce0c640b38e4d130608c44b3897b12c6261c06c817f05320bec7e3863c88e704b42298451043a0afc0f9896b132e1d1c0ec808b0e7638fc1138c1b00c604ac23a847307720eac0f881cf00220d843108e731c851d1e4b58997044e306c03183b1076a0eac1dc845308a204b4093812b1d8a11d42398acb03e6087415f8b5303e242040e7801106c218bc3108e430632059c3a3897f12c625e40648bac96a704b42298acb043a08640f9896b132e089c60d806307620ed41d583b9024e04ac762847508e611343678b8320621cec71f8f450bae190c38d8e8b0632059c19c80d903e24204136897f12c6261c118897905322d4a7a2c12d07620ed41d583b908a604ac7628997044e306c4b59081180d2b2e4b58997044e306c03185fd07620ed41d583b908a61144096812b1d8a11d4227844d1cde357c15f8b751942173c14282830176190c28a843700960dbc84089938722301a4b5cc1b02562ca44cb82271836018c1d883b507560ee42298451025a049c0958ec508ea11cc22689931c7607c4580896b1cde072c65080110c420d824b5c1f30432087456582bf039e00441b086211c86419c0b383391306261c0dc852512d5264e11386cf0bae190c38d85c302ce0ce413689929c772c345628b27164a2b841c283d316ee2b063e083f4932f306c03183b1076a0eac1dc8453025a049c0958ec508ea11cc226843f132e2b043218b73067608342ed87171abe073473081d300220d846038b2915a204ac229844d157e2b745758af315ea2ddc01687a517a5301e0938453089a022c39987351ade1f0c71d83d3180e0fd41c28c1919ce3dd45e74e3b972e2d241fa838516fd2dde6b78d7307ba38ea5b9cb6f15fe2dcc61f908096e732945e3808d181d2dae39a8b4f8f860fd2560c9971836018c2298451025a049c095847508e618cc6468ca11cde390c19c826c932f113422983b1076a0eac1dc8451025a049c0958ec508ea018c3108c8d1836328473781f31582390c0b390670b8618bc2678473087e1b3c5d789970b82) (ReplayFast.packedGroup 6 0x461e221840f08d546065779187190229f47c1812b022e46046518ca5067e3ebc3e08c0f22be32aa8c0c1171f060cfc8c4812923023ebc3e08c0122be320a8c4c12b18f5461e74a8a7ca2b335c48ac518589da26fa55cc3d1079e44f47c68ab8a307075c33d858ea303301419f8c910aca457c4048eb518ad45fe054821f222d45f602280ad07ca0dc46ac850b0292051489fcec3227d45ee25983f88fab1f543aa90da9bb3376486d5179807a45be013916f00bd359606e8d64a2df40d41b4823101ba45ba3a6c6f10e9911ce2398f38a2ef202c2c74307860e0cf28bac1d70cf63fba8b9c30b0d9545c61ce8370a2df35943e8880ea2bf020c8af516d8d561ba28b5c50906e945a60eb867b22cf15942c64f5389823d4c28047fd8ffa20c2897c083225d45961ce89b0a2c7201c3fc880ea2c31fdc414863ea2bf110c82f4feb88823faa308c2cf0c2137be6f7863aa2bb3ce463d515b9bde068a8accec300e5455e0168f70a2ab0a84174826c936716b44d949db872e26c207ec22f0456276a071c0e3051102fe07e80bf01d93f561c988271faa0dc275ac1d71d69454e33b858ca2a30de458a4fef8aca3fba859d05f0f8116ce2b287c3102a40642d986a9216544b6041912ca29f0e1c53e514d870a440e1bc8d04a18b0f1488147718fc61dc20a7c04521890136026814ea2970d141cd8860a2930eac1dc85a29dbf02c40288d59028a3b7a8a3c3fd083108460588211029202728a2c06b00f529ce221844114e51d5e79c87572079450e1e883cf1a79450605890170422083c0358393227f35c403d513d87a20f345524abb895a12cc55d513b86620cec66a513982023aba89bc3cd079e2a8a3d7c7af1e71443e0158f659fba0fd26b0c5771ec9039e03580af202e08441f2910f020501ae0579017042235641f28045035e039c035837106de03ac6b040e7835e06cc05790170422083c6ac83e5068a269c02285bf22260dd46e380e6a26b0e5c03b513383d642f27b7c3c31edd44261d39108a2630f441f8512f879e44b622487869f9f0fa402280af1f9d44ae2bb820b039944a61bc83f4a24f0e141fa512586f233d2891c5630f0d3d5e22e8f56a243011488fc0ad1b2d41de22890771e43073c79081caa23b0eac1dc85a4a2371f0c8325119a072021a88bc3e90296028a88ac5fb0c0213ba794ce371e51444e07582889db70f6c76d40e7808a363c03580e6a223189c277510f81fa3aba886c6ab1391438e87187c0a2170d4c715ce2b1f5d431605780a09de302e4778508d815a423282dc1db20b519f6309867c9ca70f4c729408d88920232809c29d2025402e305900a9ff70e2c7fd4f0787ce3c1a727c07f1c9d18461488610a17312ec85c5087805a021a603c60d180d413e0ed808a987f076461f4c5b83b2316a031c4bd00c53d3e19f8f4e9def00b477b50498062421a80dc2f921893e2e1ec904e8cb70bf432d4efb8a424122739c2912035088e1f582229c63050c77d480f8a42203a406c80d06a515fe01a8e7286c30f041b044758afe3e2a151c2a308e938363158e3081cb03947064e038c42380a884c3b30b45441e715907aa20344041fa4207840e08246b850bd878642f2882c0b90662098a881c45316e544067158352a1ff0f841a28fa8a1fb074c26785a4a1f70e141a98e2b200143e61e1869d21ef15dc2d150f5870a4002879c5650b6143c683783508573083415c4e019c021712262c4c50a7635427c7c02b1f1e40da877c4b307ed210e19f88429c3f0e4471a47018e02387a118c03d04613e761e683811f393bc687780751de201da877c049008e35c46c7807a8393077c15b8209039139de22090569b2f00c473b474380860f643a18d968f5f1ebc77f50ed855e192a6c2c033072a36127fec3e107753ebe1e78ffc907715dc7d7467f8e5220ec33f482f83b220ba875c3bb1cf70d1c73d50e9873e0fca873c6230c8d43962be85d91b51438e1a0844107aa1e1a870c5c90b8e0c5c2bd8495892a1b225c1c46b079e36945c150df81623d1286ec57703953c66019839106b504460888f18a1b73ce407b50d987fa10d27d3c4411f4d2b4e1bf83d6934f01140578e548b9b269c15f45c78b9a0ecc2e346118c221dec5694feb895a417c3eb8feaa1af121407d4e2f8c62034c717467d85a2161c33e50d58c1a14ac869c29b0c75434614e897a9f8b0bf47e250cf81ba03da866c059034936fe2a98dbe8c23184413250cb8c5609ba6c6c70305523632763c6111d8d432630f8646a18f0c5436550c58daa430e32986b09e83051c0a68f409bf3182c6fc410988860424708808a8cb7196c358472d804600ec396805e9bbf0a846ef50c1899e30827e2c65b090e1ac23cbc6251f89010601f80410f2d09c615282709f8b0a943264201852605f40d0875f0ed6378c1008135007e3f1277ec3d91df942fe2f086950b4542f634e85a295bf0d141a38adea177219c00f4db78c4636da0c7c18f044942e635e814d09491d0e3a183d6a16f3ef43e050b5863a19e43744e95843e3a52859c4ab09493ffe7ff8838a16308cc1498234997f32fc0ea8b10a15f075404550ad80ea1554039413b87a600ec0ce838b02751a6e34d8606958335cc560498387ba260a7eccfd9046542ae1db85cea1531a0c3035093807a0e048498836a14f0a8c13650a587fa)) (q (ReplayFast.packedGroup 6 0x34026bccd7906ee072489889a721123972898cd791fc6453c88fc1c91f064504879911f225b0de4684511f8aca00ac19f83791a02046c0fb8c1ea1e70de468150e5870e2aba72ec3791cb942ce1c38aa89fc707240e981db1fc60d2c40b876f8ede29f26bcc1c91eaa35e2852c5d9016226c26bccd791905428e40b81c89af335e46a1507189620fc2824c1d31fe3395c00a8ec89fc706cc0588fe318a5315e0588c571fc70cc410582589af331ec0ed812d18a52ac62698c94953f35e4558437b9fc63fc41bd8a9e9fe32aac7f1c38906fa34125e4cbc90b1d3a162698c929b6314241b690750b8a38046d84e1787ba1e1a1d2c3db07491aee6998ab12046342a23ac50d08e9081e0ef8ec88393385c1c28c7f1c2e0de40e4880718d9072664181c903be15941038e850056314c35d8c8483933a1470b82070b063fc40e485e5070a2a0c05c89849d9b1cec2b28fe283933fc47428e1706ee081c01580890392320c642873b18a6159425391529d0b385c1c28e851d9a31fa257c04b06e50e9633a856500fe0cfc25784411f4e0e94404834d1f193b367f88e1703a60ddc0e4c33114fa02e40d9807b1b0e096407f810503923b327f8c3871c2d3f7628384749f1b15942c44f7d89a631fa769c07f1d5742cc8004e8583b6314a70bcb5d1ad700ac7f0907a97a71cd40434b63874611a2550c1df04b129962b286ba92d7040403e46bb8cee392a2afc02b1549081e2af82071541157e1038a650d76176c1038583005601fc1a5833f12d60d4c3d687a50f52129c3e28bd303b62d9c5ab855f025a2d7a552c3d31ec91aee1038a650d7602e4103833b0b0600ac1a5896b06a61eb43d484a70e461f145e981d304c6097c5b18195041a2d9c89884ab15492f4e01585830696081c4b58f7c979300ac6b54aa58aca14d42c486350ce21c6a35dc6bb040e299601583d31ee231fa35dc2070b0600ac1a586bb12d60d4c3d487c50f12160c1a5820712d613b435d85db073a28f235dc385070e29922afc56522623fc482f420786761aec05c85e30366098c0e98f03036602e4106855f06ee081c03d455f805610a464142138bc60f8c284855f20ea084c6a546bb8d7629f22afc5e30abd2a8e1bc8b8694df0e4c85146bb870e178c19d8b5d0d76397c39a87c320f51aee0e9802b20e207cc12d81952129157e1f185091c2e157c83a80550c8a0a24109c2130d76171a403c3e30a1243923c4d00116cd1d7639a90308b6700ac23e840b179112060e88e851d55037e06f8c4488530f447b243ef9c26429421b431b8a7a1c5205fc0bf086a17fc1fe9049024a09ba0fbc7891e69037e214802b067e201c28d80df06ee0e1c1bc831b190207647cc81f70e6a1f0c6368a6f00a20f941b883ef09ea320c2408c7c86370de41c383770a363dfc7c640df900e10a418d80df03b2320218dc02b190207647cc8f6515721cec39a8c6d079e3c8c71f87c300a2142463e83f90b7e052c78381f30eba32120fbc02b1f321cd4399807f067e0fa47c1814b155e07dc73583d120be07cc21f85b281bf00ac04980891eca2fc455c873b0e661cd41cf83d1079e38fc6b787c31a6a342469583f91e4601447c184670b7e2abc69181f3025a08d4858823319a6046c163831b032e037c6174aa1870a31fa537d0191905201e2148c8100563e6439b87a917a631fa3c1c40f088240fa32ac6751c9515b61be878289ab0a7431f44478ada111c3c344818aca01fc044873b0e661cd440c905f0f8616bc24083f68897189c27841f780563e6439a87c30e762064253873303b201fc19f913d154a0fdc2b2905f1f5a12ac2c6865509aa13442318aa108962a8c24084451da616bc40381f70ff2140a225c43f0aca0fa40a585b3094a07dc35485af0a06046c3fc8a6f0896201a6d6cdad1f313e061e890f29a870f448874ab99fba33d23dec02b1ee115ae2b587bc92c70f3c6a1485f9c4e449a3ebc3e51cc51e261ed912c8b7f0fa40a580a488532bbc21483870b7e00bc53e45bf870e0de442f8f8106ee02a41a5833f022e04ac4b185bf153e29c455c8aaf155201441f2901706e2020c224856503e613d43c445bf808a447c2df833f1a0634046848c1f17ae12b48af87d7230d258e1bb8ae50b7e258a7c0c379070a0e1c1bb8f8d005e3e027c6caab21122a7a7c0c0a9008a01d40828f8090bf3e0c7c68a9e8fbf1f7c2c7442995de46046228c81067e045c214915d10be3ebc09487c30f823884641856522be3ad4609485f99024574214811700ae0cfc8b7917f10be40028bfcd2b1f1a34228b7cc8122ba10a408b8057067e20dc8b7885f8f921f0440c915f10be30a28aec42919020cfc8ae83cf07ea46243e0515d885204ac64080571a4640043e487c11032347442fc3d101520d2c19f83e902963e3488b839903e6217c4d88ed320be17ac354843f09761292214cc81004e02a42d4915d22fe0f3c7d78f710f861e9c1a984d10852087c80b8c6ca2ff16a48b78c7d1f1a31b28aec12b22fe0f3c1fa87c302462ee43d3915ca2ff45fc0958c86a31304ac08b91890aca44b460151898256322a809cf390fba461a6ecc0db202510a67d787c10f620f3c81a8faf0f8a1cbc3e087b10f861e9c01390931f3a08c4214819b032e3764280516f807a009c1e688370f861f043e287a70f621cbc7e9916f06a5) (ReplayFast.packedGroup 6 0xe5c66e809d211a2f345858ab1026604fc7688c16829f07dc05789a706c6082c0c9908d072e01ec0a7869b0bca2ada0c9c0af208a00cc1a180450422269c105809d211a051409f80731ae205dc00f8193018a181428843d799ea1ed41eb465586fe31b2107cd71041e427a0fbc0ab015e01146c28aaf161a350c05780451b0a06cc55781f71af236a20fbc0af036635e40228d43155e02bc6c28d1b18b22abc05780451b0a45047c1856519de299432a8cbd196e32ec1a0811b03ee30426d4c1db189d35e61988aa0956f01141088d71041e2ada6a1c0af008a36145578f4719d5346e5758c9580522eca649c1a9035e00bc0228211015e4234794823b211d2abe0558aaf15dd31ce1bc83851a35316610581be98af082c7ad4bf786920ea41db85a3222216825dec385164d2c6e1bc838516352aee1e883cf16712a861058aa0955f01ac6408aaf06963d1c40b8396956f0114057809d02b60982558c1d3008a02bc03b80111f4a082c7414aaf84160ecc34dc045015e02740f1912b21ba0c3c008902e8d171a2c34d4a9183be072a541d039011128fe2078bd68eaf044c098467f881e3482077cf390f563694353840f0eae02f48c3813301de032a131ca3f0cfe098c5de907b0f861cd48434a3f8cfe2e5a0c6c3cd204106260c4818d051119fe51f83b31ad63d3c5c983c30bbe19fa51fc263176d26ee860859e836300ac0d8456b8c3210342b547899db23c822afc29900763a2404a817d1375098e3c482630abd28f655d8ab309622ada51dc1e30b4528ae0d985df03d64412510c1eb0b3e1a647bb4789972e098c3c44a138eaa03da4ffc6791cf11e2601580890e6a1f0c3c48cf5170d1e2601580890e6a1f0c403878893b70f445d3424d849a09140e549bb81b60bfc6f0480d82ee0742131cc7f076620340d985df03a600c405c810104c520365ae80c714fa1f460158087005638a23c2c67908e11dae2678d608cff43046b045c387260dba131c0730f0a098a0d8c1b11ac114c6340860689ef1a741e185a4888b177c79643d59ae63a221d9c06b19010e961ef8449026e4132194cf8b13263f0c6bb81811a8e1f4486b420984120ca412c43378afa36a2199c6b9064b083473641b183621f0a12ec3d31ee107262f181c884b7082c73542039c361ac20e4c33304b506c63d38f6c83571aa44d186d90db626ea035c1c900d63b7c0e481ab00d6269c015807f067e3f8c88f8ed31e8a15947d38f348357072405883a5202e3974035c06b039202c40d58045074a02740a281b104220d2c6c7814f867602c4022809d027e053c1d990170422269c12c81df226a00440e88ead0c02080c2888192840735c41cb807a80d7080c0e480b1035601141d2809d027e04cc0d889a71f0601ac0158ab1088a0d4c6a28c3d0f4a42342248d6f22723c5c5fb4203839202c40d58045074a02740a281b10422269c2c181d31b1e097412c833b0bc906fe19d85e31e0506c60e480b103560e94022809d0362055478141b1839206ac05881b3074a011404e8145027e053c1d99139042206c40bb81930a7e054403e41b185120cdc0d9825903be35c4144915900fa00442a881d105623ab42fd8274835707240d58e57002a3a3409f80b1042a06c419d85db04be0854730881303be19ac75641b1839201ac0d59049214a02c410a901706960e6c2d480930b0613b455889ff142628f4113824d04a227840d88a2a835706ac1a581c901620e9480b839b09ee01ac04982270b0613b47428c9714260cec51582f5036227840df8a3b0302080c3b58799064e0c941458297058228847608a3e83630bd40be82930406170c19341ab839202c41d2806b09ee325c19d85e304c206ac0d88e37013a00e40ca83d50056389454344f787aa350a223cf33203a36ec2fd86cc888b1594558880c87ab01ac0e480b103a6076c22283a5202e276c0e480b1222e405c0158c771922324c1ea8f70888b072405883a5202e445c3f5806b03a6076c4ed834b073615942c1802b00fe0cfc2768a8309a60d4c62b8a3d0f5a1e942f284a70e463e9c223878706763e342228259032a14c429a84f70c1619fa541cc59150631cc64a833521ca424a4edd13b04be09642f181951512424463c497d828a3d9a1d2c20b039101ae1d286cf0392160c1a58edf13b601ac4d385e521460e5c2768e85147901ae0e480b1074a3b7c035897d13b600ac5578215202e445c89b8f6492fb00ac1a58057221e35e41ce8e5b011225f4128873513421f0c37083f880d707241d28edf13b61b3c2c181d303b62a4402b89a70bca01aa548c6cf21e63fc405885e520962a42879cedf0d9e02c41a58d791fe21792872c19504b13b7e0588377070a0e1c8818aab07ca45140828edea0d719dc8b349db8696072405883a50d9e160c2d485e51af200ac214806b86960724058825d20d601ac4ed506b8b060d2c2768a83073a41aa6bcc05722c9306e14d8c1a98af31c45408c570f5f065484843a58f5e35e40e48ed3074a3d160e48f451cba269c8964f4586ee450484490e49da73b4c72e8f8321e53b4e0588f45228242ca12ec1d30162082c12e47af839202c485281b32272269c6bc8ed30f5e2f0401585650ca942960e4834b21460e647698d43214a320a769cd79039202c419f90491906082c88b8c7d08823b4a898caa706fa)))) (q (q (ReplayFast.packedGroup 6 0xec1e983f520121cc484a87c102fa0a646b98be9012a1d7c70ac2ff01b6378a549c3870e610d560158e1506a919be3378e7a86f72a4c1bd473187a61cc28aec3a9076e1692887c387221d4566416863ca2a7121c18190c2a1570ebc85550a7808a0272796c29b17d13c5e1148c1a9083210432d4edf874e0eac2524df199aa12c46664cf39e5a3b7a386ccfb0e1a2cfa60dc17d183502fe0be80bf0536183c6f84cc3891603ea529c3a706e127ce257836f07c6371a4f8c9f1198633424f8c6790cee33ca4f6cf1712a9278e4f189ed0a3e14b429489f293db27b4291852713e127b64f6852f14a53f3e00e81d09e2f14ac45540cf819e429a742c4ad1d0932fe65f81d703b22c0a396c18501363f3a1eec02707ba1cb47a780870e6e1cbc3998d7300463c5a872c37f10721ed44c94f7588921f1a715ce2b1e713db67b690e48fab15f47d2440d80860dfc7ba8ad280bb0f34013837d007a063402e87c30f821f143d387b10e5e0d4481a805f081a037414c87d508553dee0138f7b1cbd453e1e987a50f5235cc3d887c507e73f0c4c9848507e5451671985c69d4f083475351418cce1b1289ec40f20ad14c62ee8530a27306141124d9f87d6367a7bccecd011514c62988f790d1a13842cf45318b42168c27084db0a6144de3368f208927311c84f8a7e8877124c21d46058c0a180422f512b8bf61804278437b86f633a288fc52d18fd445e141827d036d1fc67e487f09d9f0f3476750eb9f861f2c0c645918d0e164434b90eaa22315c41f38f6a9d5b15f47565105877e3c62731c13f1cc5440e01b8de0982f417c60b4f758f6a41ea6b6cf751ada260a77ec3b91df943ce1e98ecf80fe3b3a865c1d10032044a6edc52b0c212fa60be82290341296615090ca946706145194a3985f6376a51acbe9146a296451c4afd99a22c047f68afca1cb012c1c880331e3601dc6ea84c5095d38460198e10a0eb0f1c83a45bf80a216fa768c3bf1da142960198391009601e284fc19d18fd2fa63548be894631b645184a95814e427a2f2c5e515292fde1a18bf68413077c1044e3987be38e27a2c61d1e89030622a80c0992b00ac64a43d9815a44e215cc57d057108061168200812f0f6404b471f81061c7a0c1c053030539660418e58a0d30f6c834438387120e0a851c6670775096e09f825aa11f18b420e4d8581723612194cd730f620ca2846c48519993f560258fd4a10f15941ed85b082170f9c085508183c615dc1e18f72957300ac1bc8ab8956f136c55b4f9b806a3782398c3f50e623e6a109c38f042541e61c5907a81470fac051507583d215dc04883bb002204440e7505d8f121692826c7a3001a378202ec3cd07020172275c60509d5388e7d68e231c89412e2e28e011d6d05d60ba8788a093159482e502f8c0a17f420e40a39c8215f410f8015002e0eec05181111cc13efe1ef8fbe9ba741d46e942b983be0ae2810c6750cf63352077c02d01dd3ff60ec8c749fef0a8471b4b6d981a327409b8b6c9fe3170418a86c68f43189c3d084f09fdb30fc8404fd99fb233aa7f1cf7d19012fa651a8a5917d13f3e189822494b31b6452c4be98da228da52cc6df14b128ce189911294631b4436b8a3094473494677840f17d1090612082a7060d1ede3db8832943b287451982cd1445287616882d314392bd67e78af49fb307646204fcf89a62bda7e5cfd91b153ee609b903d1ada3f0a78bc55f1f35384670f839100963f5c28a47c780523c5c708808688d712b4220846b1b4a1f1c8324fa7899e0d827d2c3e70b9e172435c85ee9f1b037c05d4f7787fa0dba7b7c459068a3ff22bac575203d3db61f08f6780960dc426280769de71754199c3e706652e3625d8ef288af115422b83b907ce1ae42e98b8d0b4217143468fca8af315e475645159c3e3c4478c44cb8316132c28a470d809a098a325c2a90c421c3432546118dbe18427a3c2651fda068a7a2c28f019209a27a1c4c122c53cd662081d5189d3cce2588ede9e5b12c42568d24937b06ac4de4edf9a5a12cc68e45738ae6133276cc21f1dc13b4e01e83cd070e0e0c8934ed19f6a387a756c343077a4012742cd950f960fe2741c0a10626027a202c3c30d262e32074c40501d2031273fc6230c9539e67fb8f9c904b04cc4124e7780a20f941b84e6d87a63a22714c3e71cfd38961c390010f963c224d0c571078640124cdc04d01bd26464cd8991058626826f0c3bf09c60e3c1ae4da98a5a2a926bcc38b07e9350e2568e7680cf40240008aa480cb019c032801e93530efc271859c933300940ce9092931f263c4cc82cb1351286616782c7143132f60f481ce99270e8c2374c5980460e2c7b24c178f8240620a7c3bf071e053a608c3c31ec12dd60148b74956f13847b74ab187162c9a2f2c3870bc92abe1c58d1e952b2a541c28aaa800b0014004905e94cb1a144d3c71b0e2e191435e82888d37076c83545e5871633a21f4c67b22ce129c3e488368423008c214420fa2be1f020fbc4e120f106be2bb8f6a83270fa47d4414f89c60d62081c3c71f71039e0268a7c817f0a6c0d0404d809a269c64140af83c644aa026c14f009a00c40738045015e084489c8d8f035e3d0c05f404d815e0fa40268fcf04fa040a0a7c045015e08440a7802f1926083c039414f9f0607dc5578045015e053c40b820b0326) (q (ReplayFast.packedGroup 6 0x42540cb819b004e41bc1a8835300860f4c41b8e7920121f043e2880f03f235cc3d8872f22f2200477c8eca8e1b0f7c3538cad04762eb455c8e451ae61f0489446a78476040c05b8afa8477122411d90f3175912261a28d0a84770d1463c8489195a2eb40158103068a2e7405680df153e160c54483cd0476074c3ef87ad22ba133c8804489820602c45b4423b9da606f43908bf109121ccc39a8619032e1ec43e18f9c82072eb45118cad0752004c7d98afb02063cb45118cad06860d1411d86a7009a1c345b4907b0f821ec463c8ad3192d08ee0818a23195a0ecc35383af076e17541a483430026005c1a291351c0e08ea081ca9d0a36288c6568f2d04c6004c555810316592aae5118cad0752004c7d98a23195a0d0c5554a9d944632b400b83af1b1108ee2e4823b17ed288e1a18a9d0256048c5114a9d953a2cb2612c40f20652ae61a183451642338c095811702463454612812917ba00b466a4a9d86860d1455c8f0d153e338c1c08a9c9e1b2ae41a183450732218255cc3451a163cb44308f0d175a3fcc0388853157208bc0b1885c9fe7004c00b90ad10e13cb61a183451c7a33ba786c343068a3b5c4308ea3229a33ea76bc34506860e5a6f7c343068a0dee1bd914a8d4f0d0c1a28a9f229500b601686a69b5b189c2744a238836288a5d6c34319dd288e5118862955733bc1d98b2c8b87012c2e148d580660eac22a8e35211e0d6a229c45318211fb62268343082a104474f40f5896a1fb407a45cd841a17323c2c4b30f0901060208e4490573b5c3e14703879e41c2189c70306251f7e66a81d519591dfe7f983bf06b919f62bf8d5b0816133c3ef846e8adb07642b681fb000236b21c4c025081e0e2481d45f7871e0db2183ce210fb212cc33a8b631e190aae2cc86ff0d45038e15580e285c714ac796429f85c61c1c14f8247060d161e2c386130a564354418882b0fe6201426b85f70cf9001600291668e4b1994352461b84fa09fc140904284f3235c36f88d4834f37bc0d34269994e2e5c0268aaa81e70a3c30d852d04d22eb43bf82790e4a03ca8d8c60f0c7d46be06d82f71bc5433e30586dd0c79290606e8a409e2340bc7884b6b8b3207c2187c47b1b99043e087830f1fa10c9e3718ec710661c9414882f701b60c9c81345f596d6022a215c0dd219e1d3c3aa8dd7106a10ac2fa863ca35b09ec3e9842e8cb3016432c4f478c363d1a8d5c0191cc146a606d878a9beb39cc6fa80f6a34f15241cb4e9f8b023a7a8d2c3bf06b53e7e17a817d05263e7a8d1c6750966468a548c5710ba217124c0cf7d130115ee259857b1e2917362be8e611522357c2e640e3830a038a541c3d31505468e7919038a30346048244fd7877a3c6420884151c3e012c1c8803308a23f5c30351878b761c5288ec3cf096240e681c8f98a00f174480351118816461a3c3c2091de100266b985650f0e00246ca50e98aee079c85e4cb39966447255bc1e70aee368455b84f6899b0ef422784511dba0d6420a83b10772050428384cd002a0dc2820c5d5200d2ade22783b1156d3fce7e491109dfb1a043468e7a8f5b1a2434c8e7a8b131eac6d287ad094e19ec23783a30b111f860bb821721b91e760f4857707d6087c86e81cd002a007405281110ded1a9e05e8443081e3ce43d287ab1ade1a9c6d29040893312643f04799871e10444bf4641830216b46a341a182fa08b40d043278f3a378c3cc8829064e0674320479d832e06643ce83269bf30bd46fc45b58d563b6c2da83a309ea123421284ae88d31eac3d48da50f8a43a42344ed78fb21ee47f9846c970712b42208b82831b0f9c3d28efd031920462ec81b301723b5c023473d83b23eb440488111ae61cf46ca80011f3146862569082a33f012c1c98078a33b0ef470843d786fe0f5a7b6c0331ed9466e10f85bea0df0f4c1c3906e892f100c24b845ea3331e242d15045815a41128cbcfc30f9620e237bc577078e0eea363c6f70d8d3ef641089828a1f06741c59094831b0de43d287a91f7a1f14255818c80ab01542878370a32b3a6c1f8482f870a20ba7ced0011ea63e72231c46320913dce2678f3c8fc717747b9473f80761dcc39f8d948eef07ec4048811094e00143f187770f9238e411a86db203144ce2b885d52265385e0408e16a3270bdc6be86168f9b183c66187cd0c790c4e154864881c70c4c07146178c2e0b3c13251918c4643b207cc0dd01f103ce02c80f284e31894138518f8c4a0a941394bad8c362eb40d1518d87fa259a7e8c2e11fa1462e1c59000a27f0f448774fa7836629ba024c40b1f4d011e8c58049008e44fa8c5c07500ee06b46b8518987a60f445665187899e0d5223bc477083139f635c8e7ca2e301441f291709f9b0f940288b530a7e0dd27e5c52118fd2b4e0218ad29d7f133c7ef448980461224044465982fe3d1a2b6c1fb07be3f2a244cebf0ad902661c39094808335cc3e09000800b0f4440487e310221ddc6b981fb1c72365404c823521620be40028489008219647e6518187a235cc0fd8e391b2a026411a90b10ca60be4002848900823f328bfc1f11e411e763ce882d0c8145be36c8872a2c70f3c7b2499f8a4625224cac9950586267a405c4b3191915ee40583f6893b127418b80eb0d92180c21e43ad8f4600341c7836d075a15ec1ad835d07fa3b725f4c387004e) (ReplayFast.packedGroup 6 0x2544569895b052e0a9403488ad085a22d418a85c10d9625e423f8491113624d417b836501c246b20d0c1030632099c07c895f116212544a88ad312b60a5c1528069115a10b445a852f1f6609e411681a111860e1c0d285030b521272281c767106a1d7c3fb85010be618fa0d0c52f052e068429782970ebe1d9c3c688350c7e0d241a385f10c12359c6ee88f4893b16547ec85ea892b14dc55c442d916205fc0be89511a2a09e2034c10311620d241a2854b1c122544034818104f217047f982450b2a179a034c95b020622d44588349068a38244a8854b085a148c1a28adf00d110b64ad8103116a22c41a483451c122544291854b111610b449591b1106a1254034c069126912561a28491093a38cc44d91a911e910b62a58349068618b427742a584ce040c18c88b106860d148d3426781f2099c170895684cf03e44ab80f912be0a2c4a9894b1f660d241a382a50aa61544457891b069a24ac3118ddd04ce23d2152c0f912be0a2c4a982a51236383c4a58fcb115d0a964a58fb306ee0d3449586231c3a3c32145c53d157109ee2a890e684cf4644445829500b22eb4290817f05863d1a110c62304cd03e60818349068a1b8457d80f904422fdc8948d551fe20b8449d85fb0cd624e470e88ef114a1d4c163829302fe14842a88911236a464444180591e8e2384133c2a501aa09ca110c0f915f63ecc5f8826704f641c468a854720760c542e08ff112f21b2c2fd86510cd611fc8768e1d0442225c17b842d11462494440828b123d10b61a688a7128a2214498828b852605fc06e836523590886450890d122621fc48788ed122a0a4c0bf861501ba0fec179822084f7099c0818fb306920d143868927128e45e481d8d550c2a245c499894f1c1e0fec4cf84c11ec6239414587790efa1ca43f9867309ad099e081831906920d1c1a28e030c4237ac87682e10e1a249c4558887129e40ec6ee8615052605fc49988f307f6037417982c71bc609ec3bc87d304ce10b44728365192e37a207ccafb02063ecc07c850317e2200424a870d20e20b842a344959f660edc1d78345207625e424a85fb0ca243b446688991bd60b842e448cd875e3b5c838854321c122662d48899122e22844868913121e16ec30a83fb1e86245244cd1790b7623341a688cf114e25144428931045a149c44c48cd9196228c49288811556247c116889980b203747cf48019f66380c7078547092a17ec70e8e192366245a2a3c91d129a0d34496450382061b841a28bf72252233424e892f1b7e040c8948bf7114a1d4c149817d045a146c29e85470aa224ec49c8911236a0d948c88503110620043b390cc81f32bec08186e101f22fdc89488cd112a36fc45288990ea71d4c1708938913308b408191290a36154448891b52322220c06d80591f3d1d4e4528ab91f9624ea07cc0f90ea50b862a382e08ea72bec0818349068e1c34469889917e240ec17a8927126603846fa89471c06188445590ed1bba0a4c0be822d110e23cc16391af0ea537d67d9834d122e383c4558f63052605f48c988e497e30d0c1a384791be9225e44b834d112103e60b4885702d2214457d907102ca05a4081886117e2213c81d829510ca36fc429805902fa03e48d7874ea36f0d241a289151c12228257dc1030dbe2bec5694495862e12528dacfb3020644a44908547069a24e28d9cfb31c06154c8bcc947069a249a8aec6310841452e5fb890b12121b4c47e508fa11e241289ac61f0c2d44a64ab86e112793ae63148616927f24fc75c511f83a243ce0f28d5e85cf0b9c36f86d912bd42ae3148343068e106260dc93d0dc625524aec22d183524fe4ae89430db224fa4aec6e30db62572847c9590db624f2345c349068e1a2a838c343068a15441cb5043862a170489c503b868e0d14511462f8c5e13c27f9c3b7003a3fc433581ce9fb3094c43a4fb3868631826fac62308310a4644c888712aa249c47280db052203246fa4f9d803a3b22128cfd915d5091e12883b7003a091c0e54ab986920d1455c4f2d895221aa786c8af1236447c4a549ed93da251a77cc3430026005c1a2837ba26a0dea703ce071df2250c36889409df31b5c36e895e9c0f256c4ae86d3127d370e11281ca9b130d0c1a283989aa7015c1cc4d1586920d142de8d52995b05fc6f94c97992e22c42a68916992f15242a388b497ef2fdc4af86db12812fde37086d512852fc643a86d510ed2eb67b188e695a72b4c4ad86e3128111de314847685cf257436a895a85b30b6417381ce95f705a44394ad38dbe1b8449f4ab98b761442511c4910869267e29088aa8c2f197c73d428b8516185a120c2411b8642aa28fc51f133e244a28fc51f14452aae486851f12452a7e292852712312a761a1834500de0e6a463cf3515d509e613c88c6915b22b445744a98952214a170c34906860b82511c51d123125464a88952915b227c36f88ac92a3254436f8900916b23e448c86df123522c64ab89550dbe24123abc3b5003605443ab470d92b21b544ab4383807a0e0a353c43510c912a6292887289130ed41d78adf09510b8631084ee85930b840e742c5858a22d416488da858b0b1416188b08477033c42c410382061a9c0548345175a08ec386848916d11c3654f80b306f22c82353c23b15f5122611d8b2d020602cc5448489175a1c343538cad004e))) (q (q (ReplayFast.packedGroup 6 0x121c428426f85e61e6c13742db86920d0c31742a79fda2bda04fc871013e21d2075c3b5068e0ebc1a28435087203ac252429d868e0d14075843c84a30ed41d781430949091614e863c836f0a7414a890681c721f4444887b10f20b1c6fc409f836e0d141a18397013e06dc1a483451c121aa41db83430026005c1d7834510d621846f78075048a038c2e788570b5a31cc67c837f19c1091643586a906860d1c1a28851091235344328365091633741c28d16847716b4812409f81b20a9c04f8877036e0d0c1a28397048a03643798013002e094403a887310ba215c6fc82c1059e08ea128c1b71bdd027e0db8013002e0ebc050809f04a2038c03a8dee84a33b5c0dbc1b710ea094406c82a78df621da128c1b710ea03642eb86cf04a20c142a5851b06920d14704842d0ca60a9c89c886b10d2215c32085ad1cd24092153c1b704a20c141538017075e02840c28f2884a306dc153854b0aa6146c1a483451c120884367870f0df621dc128895312b6252c47a89410b4e20a43fb8e1b0c82196c7e288d70906226c519893484a3146c2a9854b036e0a9c110870f0df621dc367865306920d14704801d0026005c00d886b10e621a442d90bb05fa169c41487f71c36190435882d710ae120c4288a3310c906de21683a9002601a42ee85d7036e024442a83b70686007412880df1f2909be32b82f3058e0ad20dbc85d10ea01a42ee86cf0aa610b443985530626152c2aa851b06920d1470483b70026005c14b86110c7620c43f9886b10d2216426082a109b205ec31882a304de01d416d81b7030a2032034c06901b22422216c42d10e209361db801d049910b61a18013002e0d1443a80d910e2178c1bd43fb86860d141cc876f10c10cf631a8853044e0d241a285db0a2237bc4358f2d00ae32b2195c349068a05f40bf88571aaa21aa189c34906861824309860b09e22522185c485126d0c2617982c706410bd60f590be85cf012c4f942e58d9e3cca16bc6d322a50abe14e91b08487090c39642a9877e3fa2152c61f06250a2e201849880ab0f8c02a426786161d3206cc67101b10916122904284cb00447a4420185ea080204bc023012d093e1c58ac08493066c5b2424787c636c211ec3ab08ad088606c887482f721a4430834d10c503e60be817f11a103ce1a1834701aa11e48ae40d980d208f40bd890505c223fc7d980d91bd208842a880f911f50366034817b047a091c47e89050492236c06c80f284930b8447f8fb3055e464447d834d0c9e23e2079c8db120a004c00d887d01e623ec06b846701922f7a079c2e111fe0d0c1a3862304f6108470e88f9018e227c02c80f281b301a411e817b048e241417088ff0c260364485828b12020ed41d4847d025a046c8c8862304f6357c43e8e1d11f223ac147889f0a4e0b2c32c424780d20a9411ec16b02f603641da8347075e0d1411e828506160c2418282650656250c47b889d094a189421e88e9126e0b2c846423d847a05ec154833d076e007412382d7039d091e11e817b05520b9419e423d81b2091c4ac832d02f60aa411e902b0d8d08f61db8f9d047a3f3c08180d9048e2564198817b1f660d0c00e8013002e0ebc1a28d5f0622083408d83371d923d6c127824902c601cc13389170a860e6a133c2670cf219dc55a837d1a21099e6688675226105ee0348267020605ec36e88fd054b05a442e4267820605ec36e816b003a004c00b801b02ce42ea0bdc069120e059c43940d980d2040c35480d91c0e05ec368890702e221ca132c3b7076a0c14337417b81b201a448481030d52381c0b8887481b33ecc081817b01b2099c5f889271ec60a94473861d1b8a192c28d894b069a099448d42a5820603641338bf1124e18540bd8fb31b8a192c28d9179122e099670785430206255c32988e5128e22ac4a7828d09820a9456f893307f61ca43bc87ef04ca19dc26b42a591ca102c009801b01ae221c13cc0c9176d099e4ab86d3127903660bd8dfd05c203644a5817b05523ecc48d834d1cfe24aa06cc2e102f6040c36980d912723d8c0b782e111c641c44898bf11246004c00b801b110a035c0648dc50aa601e4453805914d103660bd8dfd02061b4c0bd82a901b206841338e7f1241099e0bd816f17e2220400980171b7e228c03c805914f906864888bf11219036608186d302f63ecc1a38345069a24446e2853d0aa62454450817f1ec6237414681a1121e10e456f843b01b221fc4478f45060635f20d0c1030da63ecc1a689110c26194c1fd8267034205bc43f4267898217e20d0c755148105ee35480691f66040c8a58bf1120a23ec170907111fe03e61a688f880d33ecc081831900d21aa436a914b05ce1c348388bf105c2246c495834d129501a618c810301f2257c13388b112b601a44a5817b0a36147455c895082f703e44af810304ce0c644ad829700d2252c306817b22c206820bdc0f912be040c1338ad30632256c14b806912960a9445a903b126a18344bc889b05ee03843c0810311620d241a2817b085a146445689510aaa06042f6824504f10a964ad8103068e0d142948c07105220d43fb8dd7034225e444d831111ea0a945118934854b03843c5810306920d140bd851912a206041b28279085e11fc86341a1916216a42e085bb04f225440c08d4680d30684081831904ce03e44af88b1092a) (ReplayFast.packedGroup 6 0x18e4763824504ee147c46e887f20fe377c069890c81e7194c06c86cf00ee08ec06a86ad1192223c2d48242813f027c48b40d58606122c86140bf92322284489852b116e0b8c63f88c91a2a157204fc09f114246dc0bd891901aa1b3c38787050df223e448d891d052e194c0b7823b017e232206ac09f114205ec48c91b70206036448d80f301aa244c28f88f90c1a0a5c36c891d1ac6405430b888f1192108c17b8181121e03843c0417b8e1236fa0b7c0d90d9e182c8ac8846817f0be432980d90d9e01dc1a3834520361abc23f85a9086a090c487848b111d027e03b809f123202fc0b7817b12361c1408181a102e223e20d0c6d9045a247480a88c882f7027c48c89130c1a0d1c1a280d90d9e1c3c37c90d511f22474414822d0ca61fdc70d88c92036345423f8915086a130477d890f084e1ca20b7c0f31236036438788f9045a08bc46488b71a2a165448a82db0a4a184446e40bf813e246414d80bf01e6246c06c860b0d9e1c3c37c88f9123a0be431e88350e4e0c8416882cf116e23742ca82da81e7189c11040bf813e246448980bf01e60abc48d40f381b21c3c47c8ddb01e6237205fc09f1232244c295860d053601dc486834f0c7e20a470d80bf12360364367870f0df223e42a385870ca6406c17c88b70d5e094c1ed8f65011e2bfa05fc09f12322434489852b0e0a040c06a88f90db2151c80a80bf119103560b88076813f12ac009801b0e122fc47b181a101b2237448d870101ae09e443f407790e2027c12b809f01aa01dc7d9409f85b2027a06ac871013e0d0c1a283970026005c1cc8165215901de0bd830501aa040c8b780770c4e0a7a06ac077013e1c14438409f813e217400e8013002e006c85d80d500ee0b8437182a481ab035408140f9859a22ca06ac07701aa1a0c3478e7a81ab01dc00983a902de024417683b5003a0d1c00b83af00360d1485d88710b320aac1fd88730d9e1bb406a885901f23b1c332810f10520c3c42884a51bae218c86b86a681ab05bc43880770752004c04883fb0dda21dc04f885d05da0aac43986cf0b32007400d8017217618ac70680d50d4a213c4318651087643420b7c07702de090430f832b02061bfc4384241803a006c00980172176027c42e822700ee0d241a188730dc6040c12088590c56185c38c85e10bc613a4434824d0c1a0cf2120c09f10ba21cc14b86e300ee3b1c41a87271aae2074428810f10b505be4388241020601dc37f86ed060a05bc128809f00ee0ed41a383af01f2043c0b984a501a23534439887710a2218c1ee886481f300740098017003642ec439887710b603e442c88411d8d094603b82eb14b105be120830502de099c21e810300ee1bb437f809f068e0b24098837b04a217ec346837d13ce05cc6a684571fda0a9c2108afc88af230446288b9111a22ec1eec2970f990b2600e83b705910dee120843d0026040c03b86ed0686005c1a2813104a20df439285dd06f50df609883b50686004c00b801b068a1d5c0898073027e29f45ae8aef18c231b463e8c7b06fa0f7221ec16f00ee0edc00e8125022a1e22110c349068608820b7c07705da2daa06ac0d502dd10ee17c88291c3603e4358442183ae2b9a120c09f084221741208866885b306c482442180ee187c19543fb85da37ea195c2e110cd0c2617682c8860b027c42e42fd86920d1c34242e1813e217403b86db053f185c43b42418dc621ca0d3c349068e18ac303409f80ee069c03b809f0c52185c43b829f00ee040c36b8240853f0a7c43342d980ee0abe1a1834708ed0a7e03b8343068e11dc04f4267a15601da068c0d104cd027e04f886284cf18a40b7c343068e11ec210409f813e01dc0b78267053e21c2152c61f10e50a7e2d480770cbe06541a483470b76181c43586270c3e18ac254886910e6216440787fd1ce505be43b816f10e109066c6887282df01dc1a4834302de189c110c59309e105be20582210482219c12b88731f66027c1a1834510d205ec295829f10ae05bc320830910d505be205825710e6027c434852b0fee20a4157816f109d0a7e205825710e6027c434852b0c1e01dc14f816f10b2213c7a2877b09a9095e7d982e120e205ea120cfb3020601dc36b887310e20b84152855102f5088603b81a78e0e21c207cc43b05f9027e205885301f221c403b82570e0e027c7d9817b0aaa17b207cc85300ee0edc1a4801d068a21c4704870705b2090204fc54b0b26179a03bc0f910e2027c009801707f601dc182855110e503e604f8013002e0fec03b822110ea1b3c02b860b01f210b414d8ed70a36069a184c53f072d03e604f80f910a5069663f8c8309f631b20aac343068a17741cb40f98536055407c863504420c6438a832b013e21c411688571a2a3cb41fd8057003a006c0098017217621d48ad90ce82ab18d442e83050a36055411040f9813e004c00b83fb044201dc4388343068a1c3c8d383970a3614fc07c842d10ba21d404f8013002e0fec039822f10d221546ed885905d2033a07cc09f10a621d430582210d9e0fec02b829b21a620c441a87650e4e06940bf80f912022514184858711e2070c45e41558d9e21cc43a860b013e214c14d863b1052386c438801d0026005c00d86fb0e1e21dc85d82d702aa214221dc47f09060a74432442d813e214a189cd5503a10c1604f8ef885fb)) (q (ReplayFast.packedGroup 6 0x3e1200ecd211732341c69a8ca91a52010c742401b82aa03640d0801300d2178c2ee80df0bae0ddc1da83af068a006c6558c9f02b22dba00dc0d900ee0684009806902aa1c5435b85dd0bae178c00b80eb1cf618cc28d80d50036023c17481f0803703641bb80df00260ed41d4847d02de0d140d080690e2a1adc35e83b7003a0d1c1d7801b044a073c14382dd13ce10e4250401b81b20ddc0d0801302da006c233810e82df0ed41d783451a462e4c6808159a16e40020aac013034201a42f180d90bba175c1bb84ab021f037c1fc8c450f8235cc1a28c6d16ba39146414103881e2eda00bc0d906860d141cc8017083636f400981a100d217742f18077076e007408a80b3024a45fa00bc0d9002606840348017097a1c5200bc3430816004c0d080690bba178c1bb83471086049c20f8631034204b408d812b1abe005a075c0f301d6152406c40f98026068403486cf121224ac44588af12b624d44a988f5052e183c12280dd02fe265a075c013034201a407980d90a9a034438d40d38026255a00dc01b12b502fe33f8be4803722bc49588d71186183c78b401783e203e457440138ce201dc1da83a90686004c1d7801b068a03641bb801701a2068405f8103127e423c2a8827b01a60e6c6f481c300da03e406b82030b221eb462a81cb176102fe77e80d1002e0684075815901a60edc00e81cf00ee0edc00e816f017d034e33280d281d70edc00e830901b201dc1db801d02aa03ac087808f022e1e22079ced701b103ae06c80d102aa266c36780170ce20ed41a183af068a0e5c07585d70bc6127c0d380f3199a32946958d29172a075c00241a782a601da0d0c16700ed043e03b8343068a0e6c2f18f8c81ab01dc2aa8a9c81a7187c73d401781a2034c11081a10a36197c0d380d900ee005c2ab80d502c2054c187829081f30b1447580f911b1035606c81a1002e155c03b806f01a608841a4834701aa095421686850205035603b81291f19005e89a80170442043c06981a1076e0d2400e834501aa1562087c3490686112a069c0d3002f088403b801704a602fe03b82ed1a9d005e11081a10a36197c0d380d906ee19c403b83b7003a005c1d782410de21bac121830f011e06fc7c6824b047e39ec05f868f0ab213d40e88d5f021e02941318161022a2b441a2824d0f4a1eac3d88da504a2103c23888df110224a447d8891064e228a128cb171f162b1a126cf3915e106fe03b8221048609040d080d900de185c03b808f0dd60d241a286270ab207c46aa81be84870bf4120d1350442068432f80d900ee0edc1a4801d068a090411d806f04860b7c345869f0c4e0c4c2ac42439a9e01da120c0d900ee0d0c1a280b90731088675c82208477362406c422f80ee0d0c1a2822e8443036403b8343068a0884117c06d0731088632f81a71dfa040c1a483b7075e0ea475e801b0026035c06c83770ce22edc63d81cb881e3ce42598468834301dc1db801d03421bb480a81c30395080e63f8077068a17bc05a83b315ee2bb456883cd22ad070e2cc8dec8343036403b8a9d226a02fc4f68c7e82f73b04092918e82df08fc0e8416d914623ec11688ca82b310b438c810281e703cc4a1830b113903ce07988950906224a079c487091624ba06cc09f06f20d1463640d59aaa072a069c3b7003a40540e540d182d201da05fc6270c2d027e48b80d3013e034405f86f3226a01a205fc09f01a6245c06888f912222464371829702061bb448d80bf01aa433c41a872701b2223c80682c1059e38bc46e40d9813e034c48b80d1017e056403b40d59232246c47c829712221b8c486846712f620a44198dd70fd224344888077068e0d1425a847f086a243c86b8159111d02fe48c88f912221b8c08186ed1236182c03b8347068a21fc12288330fd202fc4868467096a11fc0a98435111e121448740bf91f2244448c86e302061bb448d8349068e02fc16782c711ba23b43188ddc817f244448c88f90dc6040c376891b0c1621fc12288350e4e20c43b2829700ee0d241a3900b1bf20c8c44788c905e6390c47682431bba070c31680be81a323e4488891d0db6040c06a89190e2a0a5c06880d91222247436d8103076a0d241a383af068a03cc48680e5093e243c2418685199903ce14b86db12f620d4393900e81a3244448e80d512320a5c36d83b5068e0ebc1a280f301a224344bd88291bae383446e82c311da043c252888f086a330c48740f392320a5c488891d0db6036643f80d90c5224744888343068e03ac20f890f018e120c21540d990fe246448e8911121a43440758829121e375c2418d6481ab1b6c08186ff1236035416082cf1d82237206ac6db02061bfc48d80d510961c9c42288050ca635a4486901105260a54450887f0aa636da06ad01b05ae11fc241888f053a243a069c07701a603540b6887f0026006c30b86290c56243406b827911b90356069809f1222247448b870702061b5c6c6891881a7246c06c80d30df6245a069c91b01b21b3c04f8077123a034c45080eb121e03cc48a816f12322a7c30586391052386c06a815d111d03ce075891b01b203cc0b7c70b122d03ce48e8911121e120c48d865301b21b3c48c87110536345486788c910520c0410140d39236247406c809f1222065448b870b236e03ac48c860b01b21b3c487848301e6211c41687cf219e) (ReplayFast.packedGroup 6 0x39e463484f50afa0fac720821f0b9e005488f871e808303ec0058041006a08ec5ae40419e960d8c0208a99170206ec1cd909f1f2103ee600805d01f61f0c67a40fb81f6010c12a83cd06821d641758eeb0cba08fc3e08cf481f73ee4221804304aa0f341a080fa847f35cc3d88d771f1607d426185010ff61eea07dc3f520121f0c3e081f503f21f643ac82eb0f6240f477585690ace3e2c4c985010ff21ffc3c787d3056a03ec81f423b81523d220e5c3c1015204a40514175848a3eba00bc5e31fc9002e63d8017001501760918bb6802f0f34612812300ba2eac00b81230615005e1a08123002e2eec0ba8129176105d61078bc10886090412b8bc280bb048c0ba805d175105d62c180df168101760918baf02520d041078443079a2ec433d81d7047e08ea005c05d184e017464481cb00ba05d405e8083007a009c09483c703d2002a0bac12317bd01760e58027079a0d140ba81231752048c5f283c703da0c2c0138017220e01741a984cf1e4e09ec7fd8bc084f7133c25983cd068209ec17585630b42177c2f08bf4868b072c1a28347005a0d260948c52868f015c1a5812317ca3b4c0208be2868b009c1e6817502462ea2133c04304cd0996016913b01dd072e0e580b3005e09941e68c2502463d2c5f242659e9234820e5ca7f079a30940918a6681bb02cc7a4404182460104054811701ba072c80087c30eb22ecc5fe81e90aee09942218e871dd1072e094879d18d103762c1812301ba04a408b81ca84a707a42bb826520b9072e5338a6d005a29da0c6c1e90aee09948cc404180822dfc2c180dd14c101060c681cb008231020e5c57703d202041e383cd068231a42e88f25200e136c2708305039631920c6c18d0b0603720c6c18d04a629d20c6ca67150e3ce42e8818d229e2a021a1cfaf191d0cf62568b948667037c5ae432b9f062dfa194d0e31f5d0c9e7108f151e1e0c1a191c67b16c63ad2190c37919c90c5e2bb81e709ed0c560738b5c862715c479d43118afa0a82089cfc31aee04cc0f991ab02250bce2be83e7053e0bca0c0c3e705560a7c6d140a7805e029c0228e9100ea06042a580e5138226c41b289b6861702ac5a343099f762bba182c3e7054a0bca17ac57705e90bf626782f9878e15dc6cd42f78a0a15ca179c3e71b320a5a176c6711b250bae0418fda85d30f9c14f42e380560e147b242e183c6101216fc4b32231004e0098ab685bb004c74f42db80261bda032c01300c90b660098d9e85af004c83a42c9802636420c9c01303250b160098fa8855f004c7fc42ab8026399a152c0130cc10a860099004853f004c2c0429d8026368214dc0130b6d0a5e00983ba803f004c00f4291802615c402283eb1b3e087c4d581111cc2132c2e485cf0ba60c5c24d80d884f71f0c89242798026268213bc4412329099e4108f4c84af176c199420f841e40020bac40f21e1002e2bb8379079a0d0489291010f86133c00581750b4909560fd900884a739143e5912484a31e4c2b7424d8f963eba125c1d70cf619f2121c1f3048509165bb87c0848713d47d242418cf212cc73a898684770f3411d83f4847f134c8bb912684771f0c3e087d91c4211bc23683290b1d005e09b8016846344fc33c84b31ce908be89b81ce8443177479e41e583ca028a0d3c013034e3e5c6af42039c2a1d3a0e8c4ad16e9072e2208faf095a20aa0e1c3cd0702440487891251da639e484984c10c321f140bf872f0ec20a6411840dd804e03720dfc6750dc903761e6912507060f341c09125212644048788e790f821f1430c840f09821ec439784d7206a08c43fa80dd0532284a0dbc6811e7d069e1f38324834315dc0e84191815a429a0c5cc8115de3de464141898c620a841394181830e14ec6f3416f81ba120c217416d8d260f0c4dd81d30b6630841dc8f7282b33c4c71a4037a28e0ff41df835d006e10720aac62d1d49043e841839f20ad03e6205906081e7004c18889a11c6503ae1c3826281c7004c0c58191003d03860098315031103660098eb721461b2206ac295235e207a069c38b07f1023e1e6808f1071034603f846320bd027e22688d480ef461c38d406fa32e43947ff80e105fe1db2034d09f196201660ce8c48803b15943bb858a8037119c67240139f6601dc009823b00de036200bc4ad21d5004e009822f01b1004e00b8013068e0d1407981a100d2006c00e86431cf610d435b84bb0e2d007600b801301e60684034801b0c86221c45589051266016400e817f129e150c06c405986920d1c17c82f312b23774479401d81ba0a64079851b0e3a1d940d1805700b2362404f401b81e6146c00b80eb002606840348349068a1c4c2ac8d55003623fc4a58949114e233c116860b02fa00746f9401b868a0d2400b8013034201a438980f301d615646aa851b0036184c455890511a625744aa408f8f6a0da200ec34501b20d0c6a9401b81a6005e07980170aa2036200bc343068a03641cb80d10026068403485d701b2006c00b85e30bba14fc06a801c80db009c549401d8342004c03487151e5e0ed41d4847d068a1fac06f80d906ee01dc1a18347073210d403680f9003a0fd45ae87c91032068400980690e2a3cbc3548345011e342471c8c9e811f1f043d88d7301b201dc036805706ee06840218d771f860d9c1b481f305fe03840c080e3036e))))) (q (q (q (ReplayFast.packedGroup 6 0x9461df8693097a45247f385a2821b20e43e187590e6a0dfc1e6834108860bac04380010006023c82c810d09f2197417d8250844702e4111426f841a3a9c1829144809f02c402742238baa08340f18ec91d4e097c265832d06760cdc2e383e71bc9082608c8bfc8387371c62b404f9d1a395c111804f07d604fc00a85cc80fb002c03e8aee81cf12fc4dc40978bbe02360f1826e80fb0234113807d00d600ac0e1808d00fa0de4073826280fb3184154808d044e31fc15e807d0702025a072cc01022a2eda03ec36300fa29f463d82f7036600cc1ca80b9014e25ac7788c83176e00a482d820918a501f61de8a7d18fa00cc1ca8e3509720d6c03e8ef1082203940a68edd0d82128a15ec08d18fe0af41c0808d044e025e7d18096857b0af417b807f068229f463d8395014e12b42208c1719050af615e82f794fa3e2464042bd857a076c53e8c53036600cc1ca80b90f0d0af61de8a7d1d420e540538fc7176e320c2678ecd1dfd0aa6630808d18fe0bcc15e831505522d72179cf1d19010aa605881db0552314a15ec2bd062a08445ae8f5519050af61c08314856b01345ae42a986621ebc550426f816202bc62b820b002a097c050809d0662442409f883e814f00cc408408d811a029a134c6a91ddd091669184ad1a550236767808c83cb415488d408d811a31120c5c6810e25028e163826e811b318463f80a7011a320c0518c811f1220f453e40a398fe002c0ec80a303ca0ef42c18a7d072a38d4267818a83cb0794122826904f73e0c63e424598fe09a41ca912118f609145db4269814629f20f2cb5d03b2079472241b58cf6324c7274113843605240c8408d988a029c0468c6118fe3dfc1e68a7d0702008c0518c810552074c7b2408d811a2d72051c3cd0702008c03a408d98fe029c08981b518c23e246408395077a00cc1ad84111f8e3a8404683bd062231f2046cc4503b22edc76e8eff011a1ccc6008d73014506d662281b5014d092e13c8c64836b06d453e411398f6044c6224245895a0f34841411398fe0914053811318c23e241258c8084cf12cc541424b83b2092c0f98d7703cb07943a0424b879a07641ca8181190a175c63e857d1c51028e22e80a2848b31fc053811318c23e2464084ad079a090e0ec83f7047f1f0c0f2c7350115060625983f70f8615ec18380f9899e03e2089c1e5154e044c0f28181048608fc8328c7f06ee2ab453c85d10ae20efc27189a906b20d74314801105ee0c145544243a0f608fe3e18735150a29e463f82a903a6022a0c0c18103cb20f405341b580460e041e69091106e3d943e0822920d9044e0898a7c8303002c52e411387020f34053802300ea3112053c00b15dd01d60ec8f64801704ac05380750642002a03ac00b06fe0e040538075154e02cc01a81131e9234fa089c00b0702029c03a8aa71f12348203acf0b0016029c1bf8d1f0246002c1bb80a71ab6044c0598bdf1b82074c08b857f0c5a133c1e084dd00ea2e4c6138ca31c4602f4691826703023472089c00b014e0e0455340a78016029c785837918c1029e0058379014e318207dc441095a39d483240a7814e044c005837f01f602cc6e081e500160ddc6ad84e300ea2e62053c11300160dfc07d8381014e09a403a8b6e814f160c00583770afe356c0918f111ab615fc094811706c6029c5a8844304962dea089c11300160dfc07d80b31b8206d40f2c1e91a5d06d600583770226356c2718c808227002c07d81130252326433d80b31b82074c08b8377181e110c33e4113801603ec2c1811306ee15fc6ad81231e2202cc6e081d31ab6133c71183c1025215fc31681b51f72110c1258ccd09ba0bcc66941b58252045c6098d5b09ba0f0408b857f0c5a092c2208c29030230ba089c129022e048c5e3837702462eac221824b179503ee00583771ab60dfc1c080fb155a138c63f40fb80160e040948a75022e002c1bb8381151e29c4221824a81bb2d6479c8b4081470af4089405d9e722eda005c1170256002a020c5a50d2a17b2005c00b18f500f61748e7c8017002c785803c8017002c630403d81462fe4051803d0a3601741e683410082312c41c820f0f861f04626875905d61ec481e8eeb0ac604cc1598a5716aa010c7dc90091f16090c624404180ba028c01e80fb006a03741e68a751ff60094626812900821e745aa40fb8146002c62040a3807a017405180fb18020d040da8c8116ba083c74a8c82836b20e43e18341079a0bac2b187c10f62146c3a18fb91ffe3e2c0f984f518fa3e9464140fb933229b44cc88390f821ec43e187590a360f341a082eb207a3bac2b1813305662a141078a8714ae297c7dc8fff1f16090c54040a3807a01740058f4b1332028c5368035133220e43e08d730f861d641e6834105d63bac2b182b303d23d240e680a903e635dc52f40418682010c02040a3933229e201ec03d188901062bb81e90eb500f6005834101f600f402080a3016630640948b4d1f063a5403a8c351872305461d85e910da3faa051cbfd078200d45a680a9025202440e980a314da30245fd83e9181500f607d805d001601040f2803c80eb01140598035072a3a4403a81b5047703fc7588a9483cb0f041a08b5d015237040f28c81041e320a01ec341007a2dfc6758e95041e33b201ec0bd08860d0453c8c6716b200f4012820f0152) (q (ReplayFast.packedGroup 6 0x105c26f84e702820a72037c0a107860b6413c8451089e2a047da806f082e2a2453384b1210502861e780a0842b0e1401582e32202074c0ea84cf09ee29da0d3c26f07c644cc0d380d914f1069e137836914be114c53690310e662ddc050c279150101a663f805904de069c0dd82b900d2028413c8214814331fc1c583cf213901a663f838b00460f0c16c8279087e01a42e9835903a60b8434e8cb318823194635909f079e1c0c25887c90f82087c39187bf01410d661c5802306f63d92034c3c305b2113c228827900d23ed41ac81d321f23cd21acd16318c90ae602c81a718fe114c1f1857106da0ae409681d307860cdc1ac869720ee0a721bdc3cf18f90db610f8311a02e054c73542e18fbe092c157c3cf09624462125cc4903aa33320d3c3e30496074c89985d507863a9c0d382e084970f8c2b885d506d2397c39987351ae61f0c1258279055e39b40f985c90a1a0c42157cc7f07162d8438182af16d1092e1b6836908a62d645fe898304950db663f838b07860db40e990c11e4d0db61b482b998fe0e2c72f837d0e6a1f0c15c8b6904f21c0c5b0431187c60f0c2b88f611ea2139c0a042af80de139c26f81411821026e2e88509152238042b883c3052e0abc0fb806e80d30f8c2b884751ea101661378a7d18f62bbc0058c6d04de016418880690176026c63f81bb188a427c09d89750ba60db210acc4902762d82034c311042a0dec034421586ee0e2c8448c7e80d33b648cd83e300d20852188c05906d20e0c1888c7f07160dea188c441095a0f3c1f18ee1209a14240f98b5915220c447364383870631f21b6c38b06d90e0e779836900462d741e9838185be321204dd04d18c101661c3809b06f601621bfce6d16b90dee84d8fae80b301641bd837f18fe2d7409d8c4486ff0f8c770850903e62a4435c8b5d190a0f4c4058e6c86f70e1c7a787d116c1016676c8c7f23360e1c1f18059042b087c0288e6b1eb204cc10a8c0481370e1c7a7802306f631f41e784ad08823ebc3e087c51ae61efc397809b16ba32842af877286f70e1c7a783690fa20dea1bec03b070e008c7bd8da91eb90dee1c38ef306db2da484d917a86d3014472b42158886396204dc0510baa085472a809b1cd50c96212848c8143174c02883e30ae2405c735815f014204cc0ae8597091e277c36a89ea86231aa43a28d730fca1f042468faf084a0ddc1b640d9877e15c42ea832503c63a9c6b0812f1abd028623f83eb014235740af81330292057424780d913be173c36c831084df3dfc137431380522ed2170c2e106250bae81182ea86cf01546c14007800e35d21b2cea3229a337a137cf4b04dd09066298b5d048232121b1c385194d0d6601583d3070a0ca487e9100869f2ebc0ea8bb0868f12c4677426f96ba2bbc17d826f204631fc1e9885f20610d1663291a117650d060f9813320f90cde5ab81d516a90ca61e982e28643311c0ea8c5484df09bc63043138baa078c7538e3306490c4627a8532860b310c0ea8c5084df09bc17d8fd7182109be137830505f50c2e6ea8307a14a06e41408436860b0efc70f8f190722012c74984df02aa0ff402a80331f1213cc08090a503720a043bf843685f7002c63642f780162c52175c3911e363bb402a8d8084df02e40198f890d8609ba15ec3cf07a62e2a137c5d5077e15c410681e31d923c7c820825f099605e413786f10b8d0ae60378405099e074c390423d8ae20f9c11e82968553087c4098e411abe39c20c6c117078e0632148c2e91c0a3c92134c3c30b3a444423e414d829a208a11bce0505f1026e1f58133013609a4247410d877e15c478f85a10b4a174c086422388ce05a44eb41a5a22a06920dfc2370a6a0c6436f86e3146229420d2c60508be17fc277412f9f6e0a5a08fc0bf19d5043615286a0818b007c20380c48217034480c40e59b4e06d2047c1d90be901f60e984cf107501be1e185d30625010e2218d7e8017002c577883d01ca010c097807d0a360d8c1118a7c808704bc08f83e700fa06942068043021a0394113837f190220e4804808f0f9207cc2be84f509fa1f9c08585cf00de32143548637096606fa08fcc7d025e069408680e500fa0dfc2568441023e32043ec91971afe04dc62982b9180104be03e81a5081a320a086c10d034a04bc03e840d18f6320c13c8c7c825f043403e81a5081a03941d98c7b190631f47568c60821b04340d2411f879a1d043d987c307e5043603e837f232e04dc60081151c762eda072cc45025e160c08f807d10721f0c39a9037034a103408680e484f72a1c5b38f83192104361bf83cd021a07542fa41a580fa20e414887c10f621f0c39a807d06fe146c1e68363034a400c1b4412f80fa04bc2068043023e0dfc28d8fff011e07cc27a827b19061f5463e427b80fa20e43e08d730f861f6402184ad08823d346408c011afe0464629412f823e04bc53e827b16b904be03e807f06fe0ca4097829194fa3dfc5ae412f99021594641411f80fa0dfc6228a7d18f620e43e187c10e6a35cc3d8812f00861d0c6bb8f8b190607cc27a857d05220af413c8029023e31f2148cc450a3632047d281d918fa3bfc08fcf4d176e047c600412f96ba01f428d836305520f0c15e800100520f5c5db8c83025e0a4215ec07d1fc220e2154cb5d00fa0dfc1e68c8100ea00041eb8f7f1905) (ReplayFast.packedGroup 6 0x2fea097c1b101d6026c0978b71025232642208230825f026c07581b1188e310425890650f861f043d387bf074a0be45fc84cf023a3bdc5d740eb825e2c9404d80eb025e01646958ca5172a07ec63290e9199a092c18e81759b5606f20a0c6db0da60b52097c059013603ac0a08c4515de0f3c25883f70f861cd40978b59037a15dc0e990bd066d04be1e784b107ee1f043df8d730f9220643e1873500161aac1e186cf00b204bc0fd8d951ca63b6c00081d30ac642f42d088c7060a133c1488377220105062588c4d15f231a45b3802b1506074c0ea90f918b903ae02c80eb028232441e8826115e505c601582de828303ac1e784b102822afc01591188283026c0d886ab079e12c462281fb07ee1f243e087e71ae636547c38001055e2bc456e90b502322ba209cd083176d04be05d89b913921b2c79791731bfe431c4bc82f1222e26940a0898b12d225d41168293063e07f409c8dc881d7319402c8cf7059a31a41fb87c10f7e1f0c3ec812f16b20e94104409b813602dc163409b95de026c0ba8c7d0a3603ac02c81b10d5605c453e41b180b2320a0bacce700b205d204dc05901360f0c13f81b10056324463f876b21f506c61e18c7f070a06c4381427f98ca05d60ba8c690d5605c20bacc65079e12c453c8023223105c605c81711391026e04d805902ea05c459280b9221a2caa0bac09b00b205c40ba8d2b07a23194130c02b03df0b7c643417581724434641417181721b3c8b986c51bfe431c78185fb021a3864130409b8136146c02c8171067e1b3c0ba83d103de2afc52d8af315e20204013838703ca43c42b5910083df00ac0758a3d223105d657c80eb150d05c602c82cd19ee0fdc3e1873515d63b9453c409b8d9e026c02c82e502e231fc1c283f90f861f243e287350fce1cbc8188abf15d2296c57c8af315e2009c3b990fb0d5619e429586e482e30b9467b83f70f861f64097cc4f18ca27fc631409b80b204bc6ff8331013604bc34c8646825f04bc0f7910922920b6a097c05902e245cc6e2812f031505c602c817104fe06e41658cf302e906e61df8059021a28d405d86cb22821b14141827d0b3a180c3348db503723dac1f68391214a35342574175897e05d213fc3bf03d643da0b8c05902e209fc0869173031505c602c827f03ce167c88a86c5146a04be0b88cf3025d09fe16c81e700b2167c31084ef0c921324263827f04fa370a16cc05903d60cc42cf91150d8a36cc51a42d189660b44169c409073e0b7a168c02300562a3453982311535026e67984bf01350b3625984b119e108b64ba89a5045a262a165c6cb0d8a09f42fd864885930ec482542c782520632027c817009d029e1ca80a685870f0c3f1422f877208ba15ec4551f410ae61e682bc85230f6c2da40098102002213cc4d317d10926306824884df0ef43f6424180b23e9211ec0591ed108de36789f084570e3c266421f86ae3db20f6cf7d18c10746850848c837f012c02a8d7100f104be525812f149906ae699838519dd069e4d181ab137a1b8c4e541a5895a2cea0c5c9c513921b444e34175949e293436a8a2e828326944ce82c7138d04be3688a4e821b271c4e286df1349034e0698a27143e0b2c51b405380aa014a07ec0e9003d03766678385197103660c58f3f0e25034e50c8a25058628a2050c98f132a0b1c167898c8137293c52586d9145d01be1e781d080d32cfc55e80eb19f5017e16982d11435014e88980531d25016602c812b00b204a402c826f0016017c6378a7b00d21e745ad806f18e207a40d3406f87a601bc3e08b77022e2ffa037c4ad1f5e2b641bb8f9318bd01a6005805f04de29ec02c8c7f07161e745ad80691886143c0128123176901a663783c703da026c8208c710ce211042568e751f5d017e02c83c700be0b240508059078e3d8402f845505d20b241f1826f00de29fc53b8a6d03d2048c0348a6714f21794016406f80de01641e38f6100be115404d82e907c609bc069849316be07a409180691772318c012809881a731fc1c5806f00b20f1c7b0805f087e07a411e824080d300d47da810c80bf09bc02f806f14be29fc540805920ca1f045bb811714d9017e02c805f0282028202fc059078e0f8c137857118fe0e2c06e803500d204340698c87025e300c3ce8b5f00762ddc7de872b0006017c06c849281a7037402c80691b8215c401a8f1f07c6043463f838b04de01bc0d281bb022e048c0ba827502d2059c84f80d3095a2eec012827881a7133c1c580d313ba277c4eb89e90f920b3407e822b0ba6164c71f872319aa17040df41a59e6e01620bacc4916aa05d45fc40dd98fe01640d280dd18c6311c013850f0f3a2d7a06ec059034a31fc1c583c71ec210fc0378123046e009c13c84ad1f5e087c3e1850f0f4e037213ccc490a1e2d8211bcbb318822d64012850e843f0e245d741a5878e3d840f68f27022e069210ac6990c0d069e1e3857107ce0a5c22a829081370f1c2b883e7052e0ba42ea81ed013502861e38f6107c615c428480a1152200546af8cbc82830f1c7b0845b08ba174411b409b847a026a050c3e30a122a441ba8669092d026e2d08df7229101be3ce805880d307a402cc00b18da2bbc1f180590ae2026c02c845307c609bc2b88c7f00d229b40d38a750142085453c806f14be05041628a808283112409b87c714ce))) (q (q (ReplayFast.packedGroup 6 0xc948118cec864b002c65b867b01f50c8e27681ed137d04861c28d1e823b0f8c8b5404398f60c8c63e80df03ca41943e08d73008629f45ae812113063002021cc5320ca1f0c3ec84ad00861e0c5db811d18010c8e0f28c7d088212b400e80b305f6012c16683932046365c20d833f10da26d460b8eb2863f002c66243078d46271a154c0a9022e04a415442c98f061f7479c423f8582075c33d8a0914223a046d641e583ca00741488c7d03ca0bdc1e7802b0016062481c41e595de08fc0f28c7d079e0764417802b037a40e439d8733095a38fc40c8d7301be0b245c9803f1a450b268118d1e847f00745758c7d003a33940ec823f20c9079663e801d07920b247c6830703ca2bc2164c01d15d631f400e83cf059212b467242c9a072008c53c41e5a0ca1f043df886d067e07942b184ad079e0b4419289b908820f8c2848b730b8a0b2435486fd0dde1bd424789a5138e271433d900a860f0f3c0ec802b221e0c7c81c43038016341a0e2cd2f07162ab20e0c3bd1e3210441c88e350c5a3f5c7474157898a3942051c40b08d5007600e8c8080f731f42568d20803b01ec09581c500f600740ab83950afe31f486c80a282af01ec0e28c7d003a0c0c051c117016637040e089b71372055c0b58165097e25a44d2896509160a544e486ef21e6028c4e341c5803a0bac03d401d803a0bea0e0c00b031312b46804049801631ba00ec07b0256062403d8c7d025207041c78d5b0afe133c157835700922d7c6458c5503ae00720e0c1bb06ae070424989e902d225d20e0c129009341943e187d91c420124629418980f6031602883e5006a0f0405481170246370480b8d59038a05140e080c5052d01268c18049064501ee63e807b15de062417d424380162f5a0c4c18904850b965af82611915090e1e7824285c32d041308bc0831300cc0ec83910096002c02b834b095a31ec1de8fb11a9238441ad84e50a360b84208818905ca38b40f842e59402283c4fc838d0f6e39ca123c3ad048d01ee63e8aef14fa0c1c0ec800b1d3a1cec399881906b231b409681f1130a22fc05d8e0b07ca0b94115901f0236158c03d4359879e008c81c8357895a31ea1aad0490ce23a2a183ca7d037607641e7909f0046276481c81f1095a04b4183432596462cac2b281e4863f12b45534307879e2a9c0118aaf00e90b9e5cf838b14c5007e025840107fa0b9c00f4305874e3c62175c0b305d50bc61c8804b006638441d3836f1ca2384c071830507fa0bc483043059a9a0c1a0acc3c1006615fc81781588607436421a82f106c10bf68428d7e85e317fc27542ed83e61202175c3c11e32387c175821e85cb0f941c78e7709ea014484381f31e61028e051899c85c30e5415190a505c237542e184af074e14e47e342e180663c641af83a71dea3942151c04b072a153c2a28a531f8d0626151818900f10b6620785891e710b561e987bc85a317948b242cd9efa4612165c12d19a10abe1c7850907c6374c2fb4293871e356c2bf8b5309ba13cc0aa427f84661dc47c042618ada06540fd81d90e7a133c2ad84f51f02205440d87350e92394a116c39322f906460fd8f8082ff42cc632415f8016340a01fc1d90aca07ec1ef873d0ada365471c8e451f7e42c42d8817f1df600fc1818f2a82b70f8c031c063055505266e68360827f119c1aa412f8456053c1f2857481370efc70f821f220902360138387220101ee8978c2e809b04bc0a4804d02562c92026c1490136016409f8ccd009a0c740ea800b18ca00ac0de873b1c7e08e411a819503e602342148377216602b40c889a502b601ea046c3111a310136130815f03de02340268ca4811b023454541ef870e05d684d9000827f43a4097c12f022e05245798059013605240978175027e07bc666822d2286023465781d50016443c68687d7156508b601584b30cf20b4a0f7c119025d05d608b8b0f023233340ba8c9d215e389c1164175822e2c3c026825b152e20f466e412f8292026c02c817503de09fc0978b2e84ff07bc648812f199a2b8c221823084c3023464e41ef999a1b3c0f7831d03aa002c045873b0e6a38fc3e1823503e608b40158d2b085244fc80c83871a1a28f40569016845b33dc8778cf083df07bc0af822d011a32ba116c3d102e107be6668c9d19e2013433c82d082eb05240948b25029201640ba802b045a0f440f7422d80b234f461b84b3088644f40928bf282eb33dc1669083024a2f420afc08d1969052604d86cf00b209fc0af86cb22e637fc8638175029239ac81683991cba291452386df1459057e13f81b109621aac04d8a4f02be08b4130415f896201441f2815f03e640641f2805109620f6c35587c90f8241a440c87bf09ea3b6c1ba83a3064909fe04d86cf00b209fc36590c7029239ac148c00b18bd09fe0d884b10d56293c0b489c884c339741cc8a4882eb02b40ba422d815a27220bac6cb218e0524853412f81520b1a075c1d502e9026e075812b025e2e5404d805901d604bc6958c651e960f441308123045909868779001070e2aca116c7c30f821e9c6b98f09156629ac17e8ef68137026c652812f81d604ac0974209991a3c22097c1b101d604bc10481290d560f3c25883c707ee1f243f38b7b063a0bb437442098d560f3c25881fb02520fdc3e487c10fce35cc7c38209216a045c6014209822e) (ReplayFast.packedGroup 6 0x33147548b1503ae12ec2308e4f007a023c2b2912d047d00f61f38e31011600f439d83b706321dd2002c0051889001e0058d0a8007002c1e98c1f0212000c00340d386ee06ac130902319fd020e5908b9119c60f4c0158e3d00e9001609280051a6e020c0028cd503ae006c08080c708fe349425c83e88107001469b84610d4633540eb867b1d75001600d8083024e04047c1800b000a034c6688d1116662e8485281d507ae06548458d4081a70014005801b0106049c0808f8301a62c245638b1703ae0f8472890a507ae13d40ca8b3503f609fa069c0050036020c0698127020242940ca8f83172615b41eb8d2281a7002c00281271a010016041801b000a334409384bb022a0404181804b07c20e4472890a506de061c21983d71c9a131470f83ab21723b0c6a88e8101a50016041801b01f22c1c0eb867b05ee3e0c56283d7000a2caa07cc01b0106040407a831f214a06547c183d716f615b466940f58cf642bc727873b0e720e841d184a71b4a023c237918306ee03e2041c1d10106006c25d847f01e90a9e7be832281eb0404063805712ca03d44dc41d198a6020c00d83b916523e0c0ea8ceb0016118415381d11a0d0ee61928083803612ec080808307da2c1c66880c708fe015c0ec83b887db020c00d83f3165207541f643fb905e347a1f9c01b03ae020c1f6c4bb0202031c23f83e980ae0ee60f88a0701ea2742194cb29054f34bc1948b98847f393c2b28cec830700ac417905b1a61020e62981f108c20f24005801b0976040401883e90106110c1dc83ed00960f840c181f109da08fc1538a091fc633aa1f6cd07160219ec75488bf1fde34221dcc4bb07710fa625d8115020200c41f6832f00960f840c1c3930b86467c84b882708660fa40c143ed822a30b411fc46103da08fa197c00b17fd03f61b7909901f9011e0598129024612ec095802f072a15fc2798dcd008e0a14141832f134d0fae1c98a6f008e425c1f4c6bd065e151438c43dd8726170c1ee909681a71c5c38d8d5f0f2e034a1eec433086206de283850b1c9a06dc4d340d98d7a03621ebc4bb07220f5c02a81011ae2027c0a643db877a09bc1ad43d7a0461ae402584bb072242947498055203a10cc72643cd877a09bc78c42a3854629521dcc16700790ede2be87471cdd006e00e801b04ef02cc1634189895a09da00dc01d00b2006c0c483b7013609ec00f828716590ede0c482f68763002c58f427b820209ea0c4c01b003a062402c83b101360a1c64243b180b23e241b9836d0016049c6858bd704a200a40e9865508510dce0058d048313007400d800b03120dcc00f8d0286e7002c02c810104f6340a0c4c00b079e0dcc00f8189075f0fdc3e18735206e2f5a1b9c00b00b2040413d8c6c8617002c5ad81fb2006362a143cfd71f1212f40b38161109a429200fc3bf00663e241c88f191c3e139c00f841c84f70efc7c483911e32387c852804b0826137c6a8837312ce09a6143830a81cf454403ecb2315aa12b4239401b95de09a400d800b045a31b200dc01b04d201f4673800b015a049c08d8cd918322f3c6ac844902661f1a03ec01d04d2024c02c805700fa0f441e7827a80fb007402c826900360f0c1dc802b220201f47b2401b84d20074056805901ce0edc20d83b119ee0ebc4da83e51cc6325488c81310d2a006c4e343b187ae0ec2073ccf301cd09a61e682690236049c1ed8c9d16da30347ba8bc487b7329408d90310e662dbc5bb8c0e84d30f341ed826919ce007402c83cd07b609a45bf8ced03f604b408d8f35183a3062134c01d04d234b425e8693025a0f746664269803a321419f84bd0d26046c09690310e660fa45a88b7b225e07542b1826887d340c4399869316ee304c1eec57703aa09a679e81f704d10f6e1e68c61003a0f6c1ee43df87a6276a1eecd271a5a0e140b6c4bd02d90f6e1e7811b20621ccc39a87c3224e0d645cb43cd879a31f21d8cd271a3a0ec45f043cd879a31821ebcc7b079e12b409c43cd805631ec1ddc3cf095a44621dcc0ad06ee453473b8b5307ca405c6ac902905163a5a1dbc045015a04048908eaf072e0f9480b8d591d0606140a28e4d20ce111a1dad05321e90ec61c28f4e875f002c66e8cdb23422f321b1c36319350ea60058c9e803b00746224043888212b417e401d803a010c63043a5a13e27921cfc37709ea39da1ccce3f103235cc01f438d83b23bfa1c4cb7f179e33b439e856d04c200a46d48ce887070ddc047437d96ee1ccc827437b9306302204cc02701310b2e17181d50595010e0218c80826f002c5ad4043808604ac09b436d801631da09bc13706650d861308d3886b32ddc6154357967a455c56d413798fa04dc021432583e22c044c24137823604b40f88b01130a04dc0a989d4826f04dc600432389da07c450442a99e121f2c80c41e5800236520e8c04b0726365c20d80bf1369010e640801d0086339463e8441095a010c00e81e503a22d6405482a910de21b460b8c6883a331f40058043003a07941918c5f18fa41943e08441079e00243df8d73003a0c946768441095a0f3c2be8ee30a120f8c0f985c5020e1aa401c81d0864b41943e08441079e00246b984ad037631a4276857d05220f8c53c909f007627bc4f488a91b16385c0f985850b9631ac37789f4864704a422090650f8202cc1e780090646)) (q (ReplayFast.packedGroup 6 0x3312033c2a700c7075c61f8b06808f07c4192816713f9006e0de873b0fce38fc253802b063a19dc34d8239046a3c8c5e48e4b032a05f481c84cf0ad212c42b086350dce0c0410288490d69001e0de873b0fce1e5471f802b0a360c7433b80eb04722f24725817d03f2065426785690ac218d437386b5108e1d8c0d1828d0281000e01591a28003000400182eb000e011c00d8f8316b9011e0008003008e0bac1d440478036000400180b305d60b1c00583d3010202cc08b812b008e3404005886f02520f0460f8cc51a0e110c33d9175138e34246e782e90291000e000800301660b1c09580b3025234943518d37007b40844e34003800202cc163801b09760004059802f00060f841f58c61000204ac09180b3083626d416680be8007000409581230166106c00589b51a0228fc66c4001990a006c001805900c600f400083a880c70004001801b1f060ea40318aff16de0d8c83d87c30e6a40c464d40018036000c02c800100ce00f61df803d1c3d019e0058b1500060164000801b00ce01640058f831a120f4480087c30f821cd46b9830a80cf0efc0198f8906ee0d74002803d87c2026c7288287098a007c08090a4800b195463f400195de000400d800300b200f2000c01b00060bec0318001177a2c32000c2fb0006016400d80010009018e1f084bb07b900f67c1803d16fe41ec3e1873519da400c12a403d9f0600ac01e8b9b07a210a488081d303aa133c7808b7a807b00f48299000807b0f4c0158aa52202074c0ea84cf0b3e1a54669400580960f8425d8f8306ee425c1b78433086206dc0028bef16fd001600281fb18c212ec1c28be3058a106c68f840f142e26d40b3818f205209f435e85fd0c9a1c62002cced070a34c2000c2fb0036000c02c80051f0600045cd90010f861cd48188b58800300f480082550f8600045e9403d9ad631a2002c1010062012c00d83e100060ddc84b807906de061c21984311c9a00147ea85070a8a0362002c01b00960f841bb836f0866000c84b8031020201e40c38e4d0862016408a84bb1f0642646a8901d0bfa1af46dd818f0e363f442404003988a320401e80050036000c17b8b2d07c20e4404f90b900c60f841c8804b06de10cc7288b2301864672031cf83158a0f5c1c8809f07c242e4025836f0866394427a80331656030c0c8881501fa388408c9169160d000e01e800500363e0c0018b9d0036001401e80031f0600fc03183e1079a2e4a031c3e11ca2012c1c8836f0866027c85c8f8301860f5c07a803316f6046407e403f80163e0c5c34003990a00cc00183e10722394427a803f00c60e3439d881907ae064403340c38a163b0c6b890a480cf0f841ed8d2280c70f841c8803307ae018c0ec873d03f615b413084cf00ce14b46a48bea80c70f6c5f6403f87c2394427a80f5007e40dc39d881907ae06441f0839100960dbc21884331ca212ec0198cd302320cd407480fd01c603e201fc0f500960f841c8803317960f5c08c8be704c203f2001c00b0006018c1c6873b0e6638fc40c8d730016340401f811e80c707645ec83bd00c62f6c39e81fb099e019c1bb8d4880c70f9c031400383b2002c07a8bd7005240dc552873b0e660ddc71f88191ae6331404f803f023234244128002817b110c05e903d1dd611bc06580cd14720a3c3c88751204d020e0ec800b2302332201ec01b007a020c5948ceb1f062e6469b830307a612ec02583e11a42113416590b91a5e0e4c2e18371086610c40c14083800a006c7c180c30016020c59681d902122f545c2802901a62a92084cb9d0056076455283770356408c1b040c395de002c00d803d000a030c6728cd906560f4c1f081d91f062f3c0da838d07061ccc1c48d731c6212dc1a083b6818707647c1882f037a1cec25380c3089a050c1f090b902120f8402584bb1f062e5c1c985c320460dc42198b9b0a160d52084c44d07c242e402581d9037a1ccc6b9873b103238fc015882f09762a941bb836f06e210cc21881090307142c2838e4d1d161e7c8544109807e04246984143801639940ec81bd0e6635cc015800b00ea0ddc1b28aa304c2047e68483e702131ae425b857d0682172a061c3fb00920e4c81182e4807b001400d803d1a6e118408f841b19d62ca425d80c3066a0c0c02583e117ca3d3c1bb838506de0dc40848d2e818733440ea81f1140900f6002801b1f0600f4596800b010633bc0058057105e030c35d839306c22e7201ec01b097600147c1803d066a060c58682f707c22b1456a83d3081e455c8198b2706ee050a0c1c335003612ec17d8183036b0f8402581d9066a3e0c5e78b7f00522a941bb909706de0e2428684310d0a2e320c1c2fb07c2030c1c981438b86425c084c4330862142c07cc50714c9030e4178be303da3e3a01ec01b09761184002841b07923e0c07c83e1007a2c34084818308b2050c7b780c3208e0e4c85c84a50cce10cc84b8ec30a16141c7268d7105123a2c30386450c560ac20c1c3e109762ef40848459028638c47b784a52312158c35483f506ae1f0c3e48e210f4e206475a8f391c722d0a084c461026100f625d84611f06076401e810907260e24085c1d9067e06f439d87330e721cd42538da50f86042c5f38cd3081e06d2084c1d90212022c39a87c316fe076483d8377071104264178183199d03e600584610792) (ReplayFast.packedGroup 6 0x1c0958009025a000a004c21d01b1001e000800302560bec811807900b23204577802b1f3220bc3998b970236054c1ac84b71a4d000e00180b3005e3d240008007008a000c059802f1c8217a485681050475001e00180b3005e3d245ae800305f6012c059802f0002001c675803120460e4c53790ad0bd606b42a080ff212e12bc1d383e112ce384c0488e4d0bfe180c0328129019e1a940e380a1198232ec0048ccc8063001c67282fb000217a40038ceb07a6000c059802f0252032c1bb83f50f86388465c81ed2305001e00182fb009602cc0178001000e408c1c98a6f215a17ac6cb81ad0a8203fc84b84af074e0f844b380911c2639342ff86030252455403286a5038e02846688ccd18aa0024669400780060bec00085e918f600bc059812907a6032c1bb83f50f8638843d38f3902462efc0038bb08007011c631804700063e0c056800100fa405c1168d590106016467b8031068a2c32041c3e5008a0f242f485bd0b720dd41458b7280fb0a44023cc7b0006037c02c8f83015a00040418abb008e08b4031807d006302b46ac8145008a0f94731822d202e3e0c018810107b206147fb808707de0dd2043c5771b8e144c3008605052e04942cd8f20808f000c7c180df00b2020c55d8001010e026c2ee80bd01ce2cec56b8047163102f658f8b3915b60de4715408780063e0c06f805901062aec58d8397224201f603e8b248107000c7c180dc80130f4c832844100121f02001cc61000631ea014c4b30349000e5778087000200a42ee8003190a12cc0418b41081e043a041c3d3027100a6043802b067e00a4041902317322e6c0ec808907a21cec3999039094e0342041c13700530f4c0438001000600a481183930bd6020c19a8bb721063e3c81b84ab095a133c20d80bd07c2170c84b8431086614f428585070d0a1c5435b86bd0c0e0a241358632817b34ac0338d288107042c64040298016015c7fe8029037a1cec39987370e72129c71f88191ade1d2c6d28c790bae090c0638083017a046419740bd881e00ac05e40c780163ff40638c748107020c6684087800631fc1c28f4f176d000e0928c7b0006016400080e301d617748c4811505ee021c1c98541212e0f8406b80d30f8103ae00180e316ba0f4c000802b0bba0e02071caef0006016407180e583aa314a071c1bd0e6a1f0c64190f518fd035e87790651675034e5798add16ee2afa001c0d70006040401880010016340402590ad01a6038c0eb81d51665038e06c8d2081af08740808003000200c406b804b215a0ca40008101000600c406b804b215a03660f884ed1301000e000800b0006036468090230726021c10e85411a42425c1e583e115e200ac0de9039048a019c5af40d98006000406b8393010e08742a0909707c2037458380d91651037601583bb18f9036633d80c701f62c9206bc00b198a0c0c00580d705ee031e33d90af018e039206bcb1d19a2076458240d399a22df458482d519ad033633d8f7d1419031e0158bc91e460d340474003843a031c0018cd11efa03743908ae8818f087427681f1000217a42be80790d9e0f240808031018e045406c8b73045e00640a9816902ce033406b817b01a63df469040d9843a002c75482f705c6343a001c21d09da07c400085e90afa01e436783c9020200c4063811500062dcc117801902a605a40b380cd01ae05ec1948f7d01a7282c50189cf1bb2274a066cdbd07fe0c3c22f84190d72188c38a400380163aa417b8303163a00ac00190388197012c1b3409b808a02b401881012159021e0188101233d01e62f780590bd9019e39d83990e65018e06f805906ee453480b8b531cee356410b897c800f3df48c140039efa04fc5e44001988a0bec001807921fe0004367806305f6000c7c48079000e441420880590136411417580670d0e3b4203cc06305f6000c1df8e1f00b2007c080827b214a0f840ab40678d9e059c0dc406385f6000c000804d07c20b1400182770002000c026805919062bbc7c18b5d00c6339489f87c30f821cd46b981e5010d018e1e8817118f5011e1bc8ff480530f4c00584b3075d000e0018c80800f0e446dc801b2149000e0008003005202cc09586cf02521a8c6e081d305d63aa402383950302001a023c12b008e02cc0948ea91b82074c36786a30782048c019815906ee0fc43e18327000f002c003404789660122014cc4515de000400181d9008e0ef417d904507223f5c7d88e1f1e323844267862d0822408c17080291dfe447439d84a71f5a32441f082dc808f31ec00182fb0722411400081d903020f4c5ae403d87a60f3c564401b80660a8a001cc810006000400d812b016604a43678237060d006e09580b3005e1b3c166801b009629bc81183931b2e26c420d89b5069a26fc8958e030f423d9c086818b07c2200a00dc12900161b3c351803d000f271c33b8cc6800731146408c6115de266c00182fb0726408c5ae82611905000e0008003000e04b41fd40078002001c65f804700362c0c0058b0b204608b45898ac30eee41aa00dc047000e002c00d8cb70726408c1168cc104c22de200dc007197e006a023c007197e07b4191400780ce018c000899b000e2c1c00dc001063a011a003c00716f606f439a87c3005619dc00d8e5b1595001e005802b00ae2a945418377096209840038cd32046)))) (q (q (ReplayFast.packedGroup 6 0x15948008af1157e440487887c3010209e471087b908ca1632060c3bd0f460e3c006835b0af20aba00dcc4514fa006c7858c6080ef00945d9404f804a2ee200dc01b009e01dc0058cd900ee2dfc00d8aef00ee201c2f280c080ef006c57782fb00ee2d741c580230b520f4c83990790e6242543e08299033235cc76582ff01b61db2069cb2513062b82068c6930bc2016a00dc01b18c1033e1988cd08037006c17d40cb964a44bc570401b902e006a061c3d112c502b639d873510321f0c7c0839f2001006e17d801b015a030c5778c7b019643fc69a40cba1fe003c0e2817481872d7457780c318f5031e1c58c7e818711341f084b9077a160c060800f06ee09bc74b847d1f5625fa060c3d32139003e1c783bd07c209bc14f835b12fe003c15e8edc817b0f841628b28815b02b417d40b383b63142056c01b015a2d745778c7b18fa001c641812d004602cc62981db06fa2a0c258811b186102ce059838f0aca008c1de84bd0676178c3cf8c5303b6397c7ef8e4b0e66133c3388d7306ba1e6438b8e6d00223cbc17640b3a13a0ddc1c58dd117c635b408d8c2a815b02b45778c81000e3c740f180bd0182030c77287350f8635e405940c38bc20942060c0071dca1ccc39a87c31af230cc69d8b77173d02f60118007223102b66408f1d15de046c05640b39a4e12c469940ada2862abc84e409b853e3b72020c3bf0aee079c0d787f11f92010204ac125077e0f94028857703ce06bc3f086050a260dd4201843708be0a042fd86890cda09cc2d1906305dd022e73581af02220a2c77381a0811309344c1407f9b8205a40a9812309e610740aa84550941006e622801b14f9016e2bb8a3a8037318404582fb102e3c2c00d401f806a15dc78f83c107c23dac14f84551b3a08ba00dc05b003e006c57740678826030200fcaef05e6007a02dc05b15de0f4404d808918fd016e03f8aef16ba008c28d833107a200ec0338c850bc604646008ee51aea1ccc39b81351ae6457c3978e89120607f41008dcb052a016a033c02300cd01fe03f8aef07a2025404dcb97213635e204ac02305820f4401d809b071635e462c90950e621f0c3e081dd033e1cd46b98769206e02543a880db01ed026e69783bf213644fc17a8d3280ff0bec04d8b2901360cc41e8807f00462e6401d811903be02b469b8c2d0bc6110c7728d750e661cdc09a8d731ade1cbc74481f303fa0724092819517ca016c77580f10566372c0e68903224502b601183d105bd026e2ef838f077e053c6f084e303d600342228f771441022e04d808a8143340c12b8d0a813f0164640409b809e026a04ec20b18ae005404e409b902e0db2027cf55009d022e6308b5d0116320a047cd2b1a62053c881840b1a862f9a045c087011201f617d807798fe01f403b4089a13641e2043cf0b15dd01f62ec83e7071e17dc284843308620eb42e28e010d7e352c76e855a80ef17641c78213048d019e259867505a5018e02c8c2c80a701645cc4047871e356c26e857f078217dc15782e902a900fe0e19170803f31fc84d918a8037008c82d8c52800b0f1c0f3857705f2169434a80788003000402382fa8003006c0968053000a000c00d812905ee007c0008003003604a40028079007e0bda029c125003500fe02985e8800b006c0968001000a17a4001806305f50016001801b000201e402c812d00a60ea47bf800b00b23ff400d800100f2000c0028e311a0e3404092803f07a6022c047873306ee35bc5eb8c1f013e209481e40058572002c7fe80050be9014e1f18e510a1a16ec1c8804b1d260cd401982f10a2a12ec21883ab1dbe1a140a6805300ee0ab40df406580162c5a023c0031f12408c0234063803e0efc70f84df02024294031827a80370bec00d80030722012c00083bd1a92019c03e8f19008e104410f84df02c21a446a88e51095e46341f082688037000c17d83910096006c032804780060e4401980010bd217ac02390a501fe015429b80c31c3e0d7c1d383ab0b8642e46ea40558722012c72884af231a0c1200dc00305f6000402c902307c601e472885bb0b7a021c1c8804b02021a4400d8055204604541f18e510a1a0bac17885151d3212ec76f8077107e39ba043d02305d60bc4718813081070f8414f407d877a3c6420883911a92012c0238537214a12bc07f896680cf070400140659f120efc00f8e1f020209ec26f869100c70f846a88e50808f15042a58e51074e387a022ce4f07460bf2001c0031889001e1e783de8007000c0958aef000e044c05680451c823e0c001812b0002011c0318cf700ca405c11683e51ab2085c03c829d028a35c471b84bd0d2604b42288e4d118e1b3409387151a360ab47e08f6480cb0a44031c047000e044c05680451c823e0c001800105f6405c11683e5042e01e414e8f29097a1a4c09684511ebe0ce436687150f2e40c403180a10e6a33343e18218808f001c05680451c8200044cd85e9045a0a42003c00718c100ae12a8af8800f000c003800982562bba003c003025a000400480070bba000c17d90ff01ca2d740158a8318fa12c4642403189622ddc61e4007800600242bb8007025a00ac63f838500622d9c19b8428806300ac1e98aa52202074c267823c8013000c0968003000e04ac10e8b5d0056022464180671901001e63080591902000c02c82fb2046) (q (ReplayFast.packedGroup 6 0x1439a87c300cb33b480c800519ca12b40bf404d8aee01342718fdd000a006c0328abb029e102c0368ac903122b1a036cabb071e053c20583e500de3dac4d485dd15e210fc014919480cb0e3c6f0814f08160084881806d1cbe10a439a87c300ea01bc4d485dd07ea0fe403284b3228501d65d18b83174d01be31483bf07ca2d4c7b582a507fa3d5c22f406d844e0c84125806f069d0136002801b009a01a60028aea809b089c0118f3519ee3d9201ec03d190100fe65f8cfd04222c4201ec3e1005a06bc8818459026100b60028c60804f0f9c01f400594fa00b4002804d00d2025c01e82fb07a60e1c1fa87c11ae600ec08381f320de009c1a98c8300da0f8c1e2857d02b63df477185090b9e38cc14d8e61002a0472036c57d191e43141bd403d812e00f4016806900da0f4c1c383f50f8235cc08d80d280db0f4c013838701563d92034c03d005a41bc013838706a6143c01d83d3000a089c005804d0696020403a900909a2026403683f503ea07e40cd87c11ae63b2c09980db012e04ac7c682f7165612dc034808d1e5613fa04bc02d007a0e1c01d90090132066c0fa906f00da0f4c1c383f50f8235cc76580db01ae31ea040c0050016341c01e802d20de3f4c013838706a61864287803b07a6089c0268005069602040958f8d1a6a026403683f5032e1f047a98d73020e3b2c0fc813301b6023425b8068811b14244d789c10aa20232040c027007a00b428780051a5e00140268027007a00b469a906f1fa60e1c1a986190a1e00ec1e985090102026403683f5032e1f047a98d73135e27040838ecb0aa207e406d808d8492270a040c005007a00b48378fd3017e089c06f8123017500b601e80050059013653e803d044e001406f809c805b089c199400594fa001404b802d02560bda016c0af000a00b4058803d000a02bc016800b004e0e1c1e88e2521e22e242078123168900b6005838700b204a40918117015201346898cc917b600b4611404d87a2023426783c704a50016002812b0099001604b8081009a0f4404684cf062e02dc002803d009a0e1c80087c90fce0f4404684cf1c4a0f0c113857721fe07a411e82c30b4a19c45ab8b6116d20c74258916c816f001401e8e25012e2b12026c04d016e02c60588059017a0f4c5cd40bd817a009c1c3805921e2103c0918bc0817b025c04040b7809a00f47128b93007a0f441c3802721e238940268097081e2afc0918b4681630164691404d800a025c0318080800b013401e83d1011a133c04b822715de15dc0f383e5078e001416d82f90b4a3f747e6866308060852026c09715de0f94054804c815f025c57740ab870e0f4c83d80990f8208a41ea409d9c4a2d7204bc1ef036101a603c82d080c702a409483e5009b0b5c6ac403f8d72175c2e2403d988a00f4055803d007e006c03180590696205c034800b012e0e6c684838700b20134058820b03c61f8405789890a2e03cc4d989ae80d3016440b83b103260d2c40b809707360e1c02c809700d2082c0f187e1023602bc28b80f3070e0cfc5968b250e061aac3e08a15148616ac0654069816201642f08693097a0cec096871b0e2e3cbc093827100162644582406587a20f3c6a24063807a006c40b8303102e01ac17b403d807e04ac00d8065007a0e1c1d98059000e01a2026c5e102d900f65628065007e006c031804d007600f41c3834b073a027404c808d07ea065426787c11ae6041c0f983c300b2078c2bb8f5b0b4a371c86489e3164d02761e180d0809b0d2c2ef804d165a177c84040638036018c01380e51651018e00d806305ee201c595406380c62ca2032c03f00360e1c03283b304c6027402c800b0eba1f0c87a90ff171d02761c38d6a80d31d745a7406580ca01a401f408180b22caa034c00b017a2bb2032c01b00d6009c072801b00ca002c03580dd15f1019600d806b158a018e1e8838720021f046b980271ee200ec04c806d20123b2c06d829903fe07f46bd403f807e02ac5ae8c7b00ca00fc00d8069024602dc08b8059070e018c5f280ef005a033a034cc7b00ca00fc091801b007e01a405b800b070e045c4038bb517fe404c259826480d30f4c034406596ba31ec01f801b00ca0e1c091809c80cb020401d83d3070e019463f90f5049e1f0c04c806d1d96041c3d3819f0332036c06bc20321b5019605b8027070e048c883835100ca02fa040c081190502768838f3917cd02061e98081004e0e1c19f90011d5643c404687c308ca388413c916680d33df404640658252177c0c6403f803600fc03280590765019601f806506d20bda032c03f00b2006c034806515ee027401e8027070e3dc459b8f7d2215027600580dc80cb00f401f80590036009c032809d166501a601f801b01ae038c02c8b2900b2009c1c3834b04ae2bd41a987a90f8a45ec567825d00d10396593825d1589038e005803f01bb201c58a40d7807e016400d8027158e019459983d3013b3dc44038b30807f037406b801b0696038c07280e7012e027401f836c813b025c1c38817013a426c00590f51f5e345a04ec0b102960272073c0e50016341c1c390df21360d0a072c00b102e31ba071c0dd0016205c57640dd9906006c1c38aef01b30ed413140d7803601ac17b801b01ae01ac1c38b2b067e2bc4107825b15b9035e00d806b23122cac0138387067e) (ReplayFast.packedGroup 6 0xaec86540078016001c006c0010009001e6368005000e0ef478c8e1f0172087a003c2fb000a0e4402580330002361405c8ef11b2e3bb4142828300aa36d46a8902f20c1001653e80050036002c00680070026007409d8b5a800f0034002801b000e008c0ce838b0026076462c8daf1eba0f2c1e781f3007202940a5815e801b003400f800500360074003801303b2316409d8b48801b003c002801b003e0074003800d03e641cc7248ac4801b003c002801b044e02ec00681bb033a001c2c180210bd201e435c89770d9e15f42d4838b12de11fc005896d04820c041b586b312e2211c3e784bb12e6128c0b7815112c1007e00e80050036001c00981d91b5e31640f983cf0b7e31f2009caef001f04a400e838b000a006c0ce800f07a641cc28783f503ea00943e487c10f8a38fc6b9872f20a2018406d80050036001c62980d503ae08e2007cb5d001e0074003800d000a006c0ce838b044e06ec2c184ed073a07b44f0400f8396003c00f800d000a006c005801306d9008e0068372803f001c2c1800d000a006c11385e901520082007c12b001d00760068c7e801f003c0068005003600745578d232002008c3e0401d800a006c0068007190631fc8c587c31c4245a41a4400f800e160c00680050036089c2f480c5073a179411381bb07490036006802d05f604ac1c7800f18fa31ec051857e801f003c006c00d15dd003e01682fb001e0bec00e804700590076016801d05f60f8401a83c1071e0d6c1ae84dd09ca04a426780050036001c00f8d230aca01fc0e9858b1012008e6b98f091725007e002801b000e320c6299169003e202200ec02d05f60f8401a83c105260e3c1ae80670135003617d8007000a006c016801d001a009c74e87331ae61cec25381d90046320c1578f05075a0304267858b07420dfc81c81f319e6175c7714027803a00a2006c00500360074003802d0052076464180270f4600341c783bd05420d742b18ebe804f142474e87331ae60764011802707a63b2c0998f0718f6099c64240278a122e4c1d691a3004e2e72014c0050036001c74e8733003f35cc7848b5c803b00ac018802d071e39dc27a8e0b000e001400d8e9d0e6a1f0c39d8819094e160c11383d10aca00a482490190b5e07cc33884ab0d521b4c80b8e6b003a057400f4031800e001400d85bf03e600a4015c02d1c16320a014c0ad1d39007e18d85ea80272d6c63f803b07160952003c2fb14fa3204009802b0256001400d8029213e07a4091857700b200c46e08035022e059c0b481610252007c00380c7006e00f4027873f191500f601d808904aa302a01bcc911776009439f4007800a006c11381bb213e001c1bb838b05ce46940518ba4800f01640038f1f04ea2d845af8189095a03ec11189dd139a017c0648b428063001400d909f024601dc00285e5006100a6002801b005201647cd90ff03d215dc1618cf716b231946348c6b09620822014c00500363e6c02c802916b2318c6328c69095a0aa2014c00503d23e6c02c83c70aee0f8404182db087e11542988e051fba16943038699005100c684a8b7e8057018c009402999da32e4672823119dd0086113909f037625d2009cc8100260084002801b0052016401d8ab1005500a609d8c7e8043004c0108aef16ba15dc02c80050036089c1f280511ed6427c0148451089e3ed418b823d03a6397c39d8e3f046607cc045402987ca0164002801b044e00a4020805902320252014c0590062391c01440318aee0f947b583bf00b2001400d82270b7e020c7b78fc908aa07cc10d82bf18fe36bc0e987f1039e16942f681791e7d00a6063909c8043004c0348023000a01642f28c691fc24002009c0050036004c6408093044e01642bb8c61071e3784271814f077e004401081e7062e169486e81cf0d3200da010cc61007a2bbc6f084e31fba00841df814f0aee016401f802904421e6420a86070d0e16940e98a831cbe1ccc695811b006100fe0a7840b220600fc02c851b00e900fe01d82271b2a1d0439a8e5f04960c846a1834e807b0efc881857721fe3dbc09840298076365415487410e6a397c0e981d5058637c2009c005007a00a464080050036089c2bb81e7007e004c1c78de109c6053c1df80111fba0c5c2d290dd039e1a640378037861a00dc7628224802700145bf8005161a0f94009803f000a013484d800500c901360118cf71fc20fd201fc1e70aee0f8401684e3077e3dac7ee80830b4a115410a4029800a00a401ec05919d6382c0294029800a006c014803d007e030c0268377173239dc27a8b2907ca001400d80c318b6397c39d881919d608ac80f85631a6a3b54188404d809a2bda01fc03d00522d742bb80050036089c1f2812f053a33dc0fb88c704422bac0028e5f0e6a1f0c1fb8347000a319201ec029000a006c00790ff15ca00fa014c03d0052001400d8b290186316c72f87350f8601ec1fb404d8046316c7b24029807a001400d804d06ee01b4881814f081600a40408acd17462d2c6a18ba68103053c2058081159211ac5634081844e0cdc72f87350f86406419e8b5e8053138c7ee83bf029e15dc28d806f135216942ee81d300522be403ac08f191500a62bb83e51ed6102c03a8b23087e00a474d901880eb397c39a87c319e64062036c005161a0134002801b044e01b479a8e5e80db))) (q (q (ReplayFast.packedGroup 4 0x1c0918005005e04a42768f7d016a07840488117074e0eac009804b0c360064136801b097605ac3518a1d0199004e7be8007229a004a00acaef0252003c004801519960014017804b0c3604a4091826d07c2001c2768f7d016a078404881170756006400d84bb02d61a8c50e89f713f60b3c506401b83520f84025801b00e235c40a680fc80370f840258f4102e6128419684331b1d00661d5861b00e603fc0b2816302a2096476f84a101d2038200ac00f0012048400384ed1efa001457780b500270e5c4d6400f98c2001e0028001000e027c007807d000d003e0028057062a001c0078015000a00cc00d80190a36003c043800b07a6118400381df1d4e083400280b90662004c12c825f0bb636fc7198cf3097e420c09281a717b90066003800f002a0014019801900370e447784019801e04b4024400f800e016400c800507c6394428690230a2a0eac106857d010e006c1c8804b010a00cc05c8ef11b2e3bb400781308037001c1f18005077a3f5c1554019810e002c00380190166331402280430966028200cc019056a001200cc005000e029c0058d05010e002c1e980b30092049c18986551ec900560ef82b71d4d004e1f38331017215f40ef820d040e3a9c12c8019002a132c0bb82b71b1e173c6b8814701da12440b9400f827a) (ReplayFast.packedGroup 3 0x2e40058c5f1f4e046c00880178aee078c3c4805a802b002402c8c83001a003c00380050006024c63f838501b1004e0818c7a801b001400480070612000a004cc8100120006002822700010026622800900d6003a004c00500022bbc0048005016a00bc7d382fa801300240078aef18fe048c006812902562edc6298385059231ea006cd2702523334095800d02462eea006c4d3070a0b646434009801a2bbc009800f0012001405a802f1f4e00541bc8c6c802b048c08181e1002a1f6c3d4805c802b00140948c53036602d400b8785190900260028aef005e02d40098fa700120122009c00f15de0024094801518a6)) (q (ReplayFast.packedGroup 1 0x3c131837712d6106c00989b48017002c0038005000600242ef851b0126098c1bb80b91b0e28ac1e1811b002d002e00483c3000e001400185df1456) (ReplayFast.packedGroup 0 0x8c45000a0ad40038005000602e400680930012005428d85df0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25355 : (runProg 6 (evenMask 217) (s25355,get4 s25355 0) p25355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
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
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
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
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h38 h44 h56 h78 h80 h82 h85 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6373 u18 18) u44 44) u82 82) u108 108)
  have u89 := (R (R (R (R Z6374 u18 18) u44 44) u82 82) u108 108)
  have u59 := (R (R (R (R Z6375 u18 18) u44 44) u82 82) u108 108)
  have u123 := (R (R (R (R Z6376 u18 18) u44 44) u82 82) u108 108)
  have u40 := (R (R (R (R (R Z7539 u18 18) u44 44) u82 82) u104 104) u108 108)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s25355 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3792,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1170 u21 21),(R Z5469 u56 56),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u121 Z2100 121),(R (R (R (R Z7313 u18 18) u44 44) u82 82) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4088,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1381 91),(R (R Z6801 u18 18) u82 82),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2385,(R (R (R (R Z7549 u18 18) u44 44) u82 82) u108 108),Z2385,Z2385⟩,Z3186⟩,⟨⟨(R u80 Z602 80),Z4536,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u27 Z1571 27),Z6977,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2616 u59 59),(R (R Z7776 u44 44) u108 108),(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3302⟩,⟨⟨(R u27 Z954 27),(R Z4807 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u40 Z1825 40),Z7133,(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R u101 (R u85 Z2746 85) 101),Z3572⟩⟩,⟨⟨⟨Z35,Z3835,Z35,Z35⟩,⟨Z1193,Z5611,Z1193,Z1193⟩,⟨Z2168,Z7366,Z2168,Z2168⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z349 u69 69),Z4276,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u91 Z1422 91),Z6850,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2430,Z7655,Z2430,Z2430⟩,Z3207⟩,⟨⟨(R u78 Z705 78),Z4596,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1628,Z7008,Z1628,Z1628⟩,⟨Z2651,(R (R Z7820 u44 44) u108 108),Z2651,Z2651⟩,Z3322⟩,⟨⟨(R Z1011 u18 18),(R Z4849 u8 8),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u37 Z1880 37),Z7160,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2802,Z3619⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3880,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1232,Z5780,Z1232,Z1232⟩,⟨(R u37 Z2278 37),(R (R Z7502 u18 18) u82 82),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R (R Z3077 u44 44) u59 59)⟩,⟨⟨(R u65 Z441 65),Z4360,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1500,Z6889,Z1500,Z1500⟩,⟨(R u57 Z2490 57),Z7695,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3253⟩,⟨⟨(R u80 Z753 80),Z4668,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7039 u18 18) u82 82),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2680,Z7840,Z2680,Z2680⟩,Z3384⟩,⟨⟨(R u85 Z1069 85),(R (R Z4894 u8 8) u56 56),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u101 Z1938 101),(R (R Z7213 u18 18) u82 82),(R u101 Z1938 101),(R u101 Z1938 101)⟩,Z2841,Z3689⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4012 u8 8),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1252,(R (R Z6741 u44 44) u108 108),Z1252,Z1252⟩,⟨Z2329,(R (R (R (R Z7524 u18 18) u44 44) u82 82) u108 108),Z2329,Z2329⟩,(R u121 Z3136 121)⟩,⟨⟨(R u27 Z531 27),Z4444,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u78 Z1536 78),(R (R Z6925 u44 44) u108 108),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2578,Z7739,Z2578,Z2578⟩,Z3280⟩,⟨⟨(R u80 (R u78 Z814 78) 80),(R Z4735 u8 8),(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨Z1763,(R (R Z7090 u18 18) u82 82),Z1763,Z1763⟩,Z2699,Z3509⟩,⟨⟨(R u85 Z1124 85),Z5376,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1995 101),(R (R Z7273 u44 44) u108 108),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2900,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3810,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 Z1176 85),(R Z5495 u56 56),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2112,(R (R Z7317 u18 18) u82 82),Z2112,Z2112⟩,Z2946⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4112,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z6805 u18 18) u82 82),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2398,(R (R Z7554 u18 18) u82 82),Z2398,Z2398⟩,Z3193⟩,⟨⟨(R Z640 u14 14),Z4548,(R Z640 u14 14),(R Z640 u14 14)⟩,⟨(R u91 Z1585 91),Z6986,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2626,(R (R Z7780 u44 44) u108 108),Z2626,Z2626⟩,Z3307⟩,⟨⟨(R u91 Z973 91),(R Z4816 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1834,Z7139,Z1834,Z1834⟩,(R (R Z2774 u38 38) u56 56),Z3578⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3858,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1202,(R Z5703 u56 56),Z1202,Z1202⟩,⟨Z2188,(R (R Z7378 u44 44) u108 108),Z2188,Z2188⟩,(R u121 Z2978 121)⟩,⟨⟨(R u80 Z381 80),(R Z4299 u56 56),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u91 Z1427 91),(R (R Z6864 u44 44) u108 108),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2434,(R (R Z7670 u44 44) u108 108),Z2434,Z2434⟩,Z3211⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4612,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1634,(R (R Z7019 u44 44) u108 108),Z1634,Z1634⟩,⟨Z2661,(R (R Z7824 u44 44) u108 108),Z2661,Z2661⟩,Z3341⟩,⟨⟨Z1021,(R Z4857 u8 8),Z1021,Z1021⟩,⟨(R u101 Z1890 101),(R (R Z7174 u18 18) u82 82),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2806,Z3635⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3884,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1238,(R Z5785 u56 56),Z1238,Z1238⟩,⟨(R u37 Z2291 37),(R (R Z7507 u18 18) u82 82),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R Z3100 u123 123)⟩,⟨⟨Z475,Z4384,Z475,Z475⟩,⟨Z1505,Z6896,Z1505,Z1505⟩,⟨(R u121 Z2523 121),Z7703,(R u121 Z2523 121),(R u121 Z2523 121)⟩,(R Z3260 u123 123)⟩,⟨⟨(R u80 Z758 80),Z4684,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7050,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2685,Z3390⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),(R (R Z4900 u8 8) u56 56),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R Z1957 u104 104),Z7235,(R Z1957 u104 104),(R Z1957 u104 104)⟩,Z2855,Z3694⟩⟩,⟨⟨⟨Z182,(R Z4028 u8 8),Z182,Z182⟩,⟨(R (R Z1331 u18 18) u25 25),(R (R Z6757 u44 44) u108 108),(R (R Z1331 u18 18) u25 25),(R (R Z1331 u18 18) u25 25)⟩,⟨(R Z2350 u38 38),(R (R Z7529 u18 18) u82 82),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u91 Z554 91),Z4468,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u78 Z1543 78),(R (R Z6948 u18 18) u82 82),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2588,(R (R Z7750 u44 44) u108 108),Z2588,Z2588⟩,(R Z3288 u56 56)⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R (R Z4780 u8 8) u56 56),(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨Z1788,(R (R Z7094 u18 18) u82 82),Z1788,Z1788⟩,(R u37 Z2708 37),Z3530⟩,⟨⟨(R u85 Z1131 85),(R Z5399 u56 56),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1999 101),(R (R Z7277 u44 44) u108 108),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R Z2908 u104 104),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3817,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1182,(R Z5504 u56 56),Z1182,Z1182⟩,⟨Z2148,Z7343,Z2148,Z2148⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z296 u69 69),Z4220,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u27 Z1398 27),Z6837,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2414,(R (R Z7559 u18 18) u82 82),Z2414,Z2414⟩,Z3197⟩,⟨⟨Z660,Z4564,Z660,Z660⟩,⟨(R u91 Z1592 91),Z6998,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2641 u123 123),Z7784,(R Z2641 u123 123),(R Z2641 u123 123)⟩,Z3311⟩,⟨⟨(R u91 Z982 91),(R Z4828 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1848,Z7144,Z1848,Z1848⟩,Z2781,Z3593⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3862,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1222 u8 8),Z5736,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2207,(R (R Z7382 u44 44) u108 108),Z2207,Z2207⟩,(R u121 Z2982 121)⟩,⟨⟨(R u80 Z387 80),Z4320,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1446,(R (R Z6868 u44 44) u108 108),Z1446,Z1446⟩,⟨(R u40 Z2443 40),Z7678,(R u40 Z2443 40),(R u40 Z2443 40)⟩,(R Z3234 u59 59)⟩,⟨⟨(R u78 Z722 78),Z4628,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R u80 Z1646 80),Z7023,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R Z2670 u56 56),(R (R Z7828 u44 44) u108 108),(R Z2670 u56 56),(R Z2670 u56 56)⟩,Z3359⟩,⟨⟨Z1033,(R (R Z4864 u8 8) u56 56),Z1033,Z1033⟩,⟨(R u101 Z1895 101),(R (R Z7204 u18 18) u82 82),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R Z2829 u56 56),Z3642⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3984 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1242,Z5852,Z1242,Z1242⟩,⟨(R u101 Z2310 101),(R (R Z7513 u18 18) u82 82),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3105⟩,⟨⟨(R u78 Z498 78),Z4404,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1515,(R (R Z6903 u18 18) u82 82),Z1515,Z1515⟩,⟨Z2547,(R (R Z7715 u44 44) u108 108),Z2547,Z2547⟩,Z3265⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z4700,(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨(R Z1734 u38 38),(R (R Z7061 u44 44) u108 108),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2690,Z3434⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),(R Z4962 u56 56),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u40 (R u37 Z1961 37) 40),Z7252,(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩,Z2886,Z3721⟩⟩,⟨⟨⟨Z187,(R (R Z4036 u8 8) u56 56),Z187,Z187⟩,⟨(R Z1356 u89 89),(R (R Z6772 u44 44) u108 108),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R (R Z2355 u14 14) u38 38),(R (R Z7534 u18 18) u82 82),(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,Z3158⟩,⟨⟨Z579,Z4496,Z579,Z579⟩,⟨Z1553,(R (R Z6953 u18 18) u82 82),Z1553,Z1553⟩,⟨(R Z2592 u82 82),Z7754,(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3294⟩,⟨⟨(R u80 Z823 80),(R Z4791 u8 8),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1814,Z7112,Z1814,Z1814⟩,(R u101 Z2729 101),Z3545⟩,⟨⟨(R Z1147 u82 82),Z5405,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R (R u40 (R Z2032 u38 38) 40) u56 56),Z7284,(R (R u40 (R Z2032 u38 38) 40) u56 56),(R (R u40 (R Z2032 u38 38) 40) u56 56)⟩,(R u57 Z2915 57),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3824,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1187 85),(R Z5594 u56 56),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R Z2164 u108 108),(R (R Z7355 u44 44) u108 108),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u57 Z2954 57)⟩,⟨⟨(R Z324 u8 8),(R Z4240 u56 56),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u27 Z1402 27),Z6844,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2421,(R (R Z7636 u44 44) u108 108),Z2421,Z2421⟩,Z3202⟩,⟨⟨(R u80 (R u78 Z700 78) 80),Z4580,(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1606,Z7004,Z1606,Z1606⟩,⟨(R Z2646 u123 123),Z7789,(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3315⟩,⟨⟨Z999,(R Z4838 u8 8),Z999,Z999⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z7155 u44 44) u108 108),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,Z2794,Z3614⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5749 u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R (R Z2220 u108 108) u123 123),Z7392,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R (R Z3073 u44 44) u59 59)⟩,⟨⟨(R u80 Z396 80),Z4336,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R u85 Z1481 85),Z6876,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u80 Z2465 80),(R (R Z7690 u44 44) u108 108),(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3245⟩,⟨⟨Z742,Z4652,Z742,Z742⟩,⟨(R u80 Z1651 80),Z7029,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2675,(R (R Z7832 u44 44) u108 108),Z2675,Z2675⟩,Z3376⟩,⟨⟨(R Z1037 u82 82),(R (R Z4885 u8 8) u56 56),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u101 Z1901 101),(R (R Z7209 u18 18) u82 82),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2836,Z3661⟩⟩,⟨⟨⟨Z161,(R Z4000 u8 8),Z161,Z161⟩,⟨Z1248,(R Z5871 u56 56),Z1248,Z1248⟩,⟨(R u101 Z2317 101),(R (R Z7518 u18 18) u82 82),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 Z3117 57)⟩,⟨⟨Z512,Z4424,Z512,Z512⟩,⟨Z1530,Z6913,Z1530,Z1530⟩,⟨(R Z2565 u18 18),(R (R Z7734 u44 44) u108 108),(R Z2565 u18 18),(R Z2565 u18 18)⟩,Z3271⟩,⟨⟨(R u80 Z808 80),(R Z4720 u56 56),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1759,(R (R Z7085 u18 18) u82 82),Z1759,Z1759⟩,Z2695,Z3443⟩,⟨⟨Z1111,(R Z5323 u56 56),Z1111,Z1111⟩,⟨(R u37 Z1971 37),Z7259,(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2892,Z3743⟩⟩,⟨⟨⟨Z191,Z4068,Z191,Z191⟩,⟨(R u27 Z1374 27),(R (R Z6796 u18 18) u82 82),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u78 Z2368 78),(R (R Z7538 u18 18) u82 82),(R u78 Z2368 78),(R u78 Z2368 78)⟩,Z3174⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4516,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u27 Z1560 27),(R (R Z6957 u18 18) u82 82),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2597,Z7764,Z2597,Z2597⟩,Z3298⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4800 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u40 Z1819 40),Z7118,(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R u101 Z2738 101),Z3563⟩,⟨⟨Z1156,(R Z5439 u56 56),Z1156,Z1156⟩,⟨(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56),(R (R Z7308 u18 18) u82 82),(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3799,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1173,Z5475,Z1173,Z1173⟩,⟨(R u121 Z2102 121),(R (R Z7314 u18 18) u82 82),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4096,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1387 91),(R (R Z6802 u18 18) u82 82),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2388,(R (R (R (R Z7550 u18 18) u44 44) u82 82) u108 108),Z2388,Z2388⟩,Z3187⟩,⟨⟨Z605,(R Z4539 u56 56),Z605,Z605⟩,⟨(R u27 Z1572 27),Z6982,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2618 u59 59),(R (R Z7777 u44 44) u108 108),(R Z2618 u59 59),(R Z2618 u59 59)⟩,Z3303⟩,⟨⟨(R u91 Z964 91),(R Z4808 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1828,Z7134,Z1828,Z1828⟩,Z2753,Z3574⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3839,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1194,Z5641,Z1194,Z1194⟩,⟨(R Z2169 u108 108),Z7368,(R Z2169 u108 108),(R Z2169 u108 108)⟩,(R u121 Z2975 121)⟩,⟨⟨(R Z350 u69 69),Z4280,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u91 Z1423 91),Z6851,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2431,(R (R Z7667 u44 44) u108 108),Z2431,Z2431⟩,Z3208⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4600,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R Z1629 u16 16),(R (R Z7016 u44 44) u108 108),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2655,(R (R Z7821 u44 44) u108 108),Z2655,Z2655⟩,Z3326⟩,⟨⟨(R Z1013 u18 18),(R Z4852 u8 8),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R u37 Z1885 37),Z7161,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2803,Z3620⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3881,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1233,Z5782,Z1233,Z1233⟩,⟨(R u37 Z2285 37),(R (R Z7503 u18 18) u82 82),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3089⟩,⟨⟨(R u65 Z450 65),Z4364,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1501,Z6891,Z1501,Z1501⟩,⟨(R u57 Z2499 57),Z7696,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3257⟩,⟨⟨(R u80 Z754 80),Z4672,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7042,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2681,Z7846,Z2681,Z2681⟩,Z3385⟩,⟨⟨(R u85 Z1070 85),(R Z4895 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1939 101),(R (R Z7214 u18 18) u82 82),(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2850,Z3690⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4016 u8 8),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1253,Z6742,Z1253,Z1253⟩,⟨Z2332,(R (R Z7525 u18 18) u82 82),Z2332,Z2332⟩,(R u121 Z3137 121)⟩,⟨⟨(R u91 Z544 91),Z4448,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1539,Z6927,Z1539,Z1539⟩,⟨Z2579,Z7740,Z2579,Z2579⟩,Z3283⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R Z4736 u8 8),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1765,(R (R Z7091 u18 18) u82 82),Z1765,Z1765⟩,Z2700,Z3510⟩,⟨⟨(R u85 Z1125 85),Z5377,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1996 101),(R (R Z7274 u44 44) u108 108),(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2903,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3811,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u85 Z1177 85),Z5496,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2117,(R (R Z7318 u18 18) u82 82),Z2117,Z2117⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),Z4116,(R (R (R Z271 u8 8) u14 14) u38 38),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨(R u27 Z1395 27),Z6824,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2401,(R (R Z7555 u18 18) u82 82),Z2401,Z2401⟩,Z3194⟩,⟨⟨(R Z642 u14 14),Z4552,(R Z642 u14 14),(R Z642 u14 14)⟩,⟨(R u91 Z1586 91),Z6992,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2630,(R (R Z7781 u44 44) u108 108),Z2630,Z2630⟩,Z3308⟩,⟨⟨(R u91 Z977 91),(R (R Z4822 u8 8) u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u40 Z1837 40),Z7140,(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R (R Z2776 u38 38) u56 56),Z3579⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3859,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1203,Z5711,Z1203,Z1203⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z7379 u44 44) u108 108),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R u121 Z2979 121)⟩,⟨⟨Z382,(R Z4300 u56 56),Z382,Z382⟩,⟨(R u91 Z1428 91),(R (R Z6865 u44 44) u108 108),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2435,(R (R Z7671 u44 44) u108 108),Z2435,Z2435⟩,Z3219⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4616,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u80 Z1635 80),(R (R Z7020 u44 44) u108 108),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2662,(R (R Z7825 u44 44) u108 108),Z2662,Z2662⟩,Z3351⟩,⟨⟨Z1022,(R Z4858 u8 8),Z1022,Z1022⟩,⟨(R u101 Z1891 101),(R (R Z7181 u44 44) u108 108),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2819,Z3637⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3886,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1239,(R Z5847 u56 56),Z1239,Z1239⟩,⟨(R u37 Z2294 37),(R (R Z7509 u18 18) u82 82),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨(R Z481 u14 14),Z4388,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1507,Z6897,Z1507,Z1507⟩,⟨(R u121 Z2529 121),(R (R Z7712 u44 44) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R Z3262 u123 123)⟩,⟨⟨(R u80 Z759 80),Z4688,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1712,Z7051,Z1712,Z1712⟩,Z2686,Z3415⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),(R Z4902 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1958,(R (R Z7241 u44 44) u108 108),Z1958,Z1958⟩,Z2856,Z3696⟩⟩,⟨⟨⟨Z183,(R Z4032 u8 8),Z183,Z183⟩,⟨Z1346,Z6759,Z1346,Z1346⟩,⟨(R (R Z2351 u14 14) u38 38),(R (R Z7530 u18 18) u82 82),(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u91 Z557 91),Z4472,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u78 Z1545 78),(R (R Z6949 u18 18) u82 82),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2589 u82 82),(R (R Z7751 u44 44) u108 108),(R Z2589 u82 82),(R Z2589 u82 82)⟩,Z3291⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z4784 u8 8),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1799,Z7107,Z1799,Z1799⟩,(R u37 Z2712 37),Z3536⟩,⟨⟨Z1136,Z5401,Z1136,Z1136⟩,⟨(R u101 Z2000 101),Z7279,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R Z2909 u104 104),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3818,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1183,Z5545,Z1183,Z1183⟩,⟨Z2152,(R (R Z7346 u44 44) u108 108),Z2152,Z2152⟩,(R u57 Z2951 57)⟩,⟨⟨Z300,Z4224,Z300,Z300⟩,⟨(R u27 Z1399 27),Z6839,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2415,(R (R Z7562 u18 18) u82 82),Z2415,Z2415⟩,Z3198⟩,⟨⟨(R Z670 u69 69),Z4568,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1596 91),Z6999,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2642 u123 123),Z7785,(R Z2642 u123 123),(R Z2642 u123 123)⟩,Z3312⟩,⟨⟨Z985,(R (R Z4834 u8 8) u56 56),Z985,Z985⟩,⟨Z1854,(R (R Z7152 u44 44) u108 108),Z1854,Z1854⟩,Z2790,Z3596⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3863,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5741,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2214,Z7384,Z2214,Z2214⟩,Z2998⟩,⟨⟨(R u80 Z390 80),Z4324,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1447,Z6869,Z1447,Z1447⟩,⟨(R u40 Z2449 40),Z7679,(R u40 Z2449 40),(R u40 Z2449 40)⟩,(R Z3236 u59 59)⟩,⟨⟨Z724,(R Z4636 u56 56),Z724,Z724⟩,⟨Z1647,Z7024,Z1647,Z1647⟩,⟨(R Z2672 u56 56),(R (R Z7829 u44 44) u108 108),(R Z2672 u56 56),(R Z2672 u56 56)⟩,Z3372⟩,⟨⟨Z1034,(R Z4867 u8 8),Z1034,Z1034⟩,⟨(R u101 Z1896 101),(R (R Z7205 u18 18) u82 82),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R Z2830 u56 56),Z3644⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3988 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1243,Z5854,Z1243,Z1243⟩,⟨(R u101 Z2311 101),(R (R (R (R Z7515 u18 18) u44 44) u82 82) u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 Z3106 57)⟩,⟨⟨Z501,(R Z4408 u56 56),Z501,Z501⟩,⟨Z1518,Z6905,Z1518,Z1518⟩,⟨Z2553,(R (R Z7716 u44 44) u108 108),Z2553,Z2553⟩,Z3267⟩,⟨⟨(R u80 (R u78 Z805 78) 80),Z4704,(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨(R Z1735 u38 38),Z7064,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2691,Z3437⟩,⟨⟨Z1095,Z5216,Z1095,Z1095⟩,⟨(R u40 (R u37 Z1962 37) 40),Z7254,(R u40 (R u37 Z1962 37) 40),(R u40 (R u37 Z1962 37) 40)⟩,Z2887,Z3722⟩⟩,⟨⟨⟨Z188,(R Z4040 u8 8),Z188,Z188⟩,⟨(R (R Z1357 u82 82) u89 89),Z6774,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨(R u78 Z2362 78),(R (R Z7535 u18 18) u82 82),(R u78 Z2362 78),(R u78 Z2362 78)⟩,Z3160⟩,⟨⟨(R Z586 u16 16),(R Z4500 u56 56),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u27 Z1554 27),(R (R Z6954 u18 18) u82 82),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2593 u82 82),Z7756,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3295⟩,⟨⟨(R u80 Z828 80),(R Z4792 u8 8),(R u80 Z828 80),(R u80 Z828 80)⟩,⟨Z1815,Z7113,Z1815,Z1815⟩,(R u101 Z2732 101),Z3546⟩,⟨⟨Z1148,Z5409,Z1148,Z1148⟩,⟨(R u40 (R (R Z2033 u8 8) u38 38) 40),Z7285,(R u40 (R (R Z2033 u8 8) u38 38) 40),(R u40 (R (R Z2033 u8 8) u38 38) 40)⟩,(R u57 Z2916 57),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3825,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1188 85),Z5601,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2165 u108 108),Z7357,(R Z2165 u108 108),(R Z2165 u108 108)⟩,(R u57 Z2955 57)⟩,⟨⟨Z334,Z4248,Z334,Z334⟩,⟨(R u27 Z1403 27),Z6846,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2424,(R (R Z7645 u44 44) u108 108),Z2424,Z2424⟩,Z3203⟩,⟨⟨(R u80 (R u78 Z701 78) 80),Z4584,(R u80 (R u78 Z701 78) 80),(R u80 (R u78 Z701 78) 80)⟩,⟨Z1608,Z7005,Z1608,Z1608⟩,⟨Z2647,Z7792,Z2647,Z2647⟩,Z3316⟩,⟨⟨Z1006,(R Z4839 u8 8),Z1006,Z1006⟩,⟨(R Z1867 u104 104),(R (R Z7156 u44 44) u108 108),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2795,Z3615⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3873,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1228,Z5774,Z1228,Z1228⟩,⟨(R (R Z2221 u108 108) u123 123),Z7393,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R Z3074 u59 59)⟩,⟨⟨(R Z402 u104 104),Z4340,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u85 Z1487 85),Z6877,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u80 Z2471 80),Z7691,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3246⟩,⟨⟨(R Z749 u16 16),Z4656,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u80 Z1652 80),Z7030,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2677,Z7833,Z2677,Z2677⟩,Z3378⟩,⟨⟨(R Z1038 u82 82),(R Z4886 u8 8),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z7210 u18 18) u82 82),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,Z2837,Z3663⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4004 u8 8),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1249,(R (R Z6717 u18 18) u82 82),Z1249,Z1249⟩,⟨(R u101 Z2320 101),(R (R Z7519 u18 18) u82 82),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u27 Z518 27),Z4428,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1531,Z6915,Z1531,Z1531⟩,⟨Z2568,Z7735,Z2568,Z2568⟩,Z3274⟩,⟨⟨(R u80 Z809 80),Z4724,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1760,(R (R Z7086 u18 18) u82 82),Z1760,Z1760⟩,Z2696,Z3445⟩,⟨⟨Z1115,Z5333,Z1115,Z1115⟩,⟨(R u37 Z1972 37),Z7263,(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2894,Z3745⟩⟩,⟨⟨⟨Z192,Z4076,Z192,Z192⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z6797 u18 18) u82 82),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u78 Z2374 78),(R (R (R (R Z7546 u18 18) u44 44) u82 82) u108 108),(R u78 Z2374 78),(R u78 Z2374 78)⟩,Z3178⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4520,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u27 Z1565 27),(R (R Z6958 u18 18) u82 82),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2600,Z7765,Z2600,Z2600⟩,Z3299⟩,⟨⟨Z936,(R Z4801 u8 8),Z936,Z936⟩,⟨Z1821,(R (R Z7121 u44 44) u108 108),Z1821,Z1821⟩,(R u101 Z2740 101),Z3564⟩,⟨⟨Z1158,Z5458,Z1158,Z1158⟩,⟨(R u57 Z2067 57),(R (R Z7309 u18 18) u82 82),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2931 121),Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3805,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1174 u21 21),(R Z5477 u56 56),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u121 Z2106 121),(R (R Z7315 u18 18) u82 82),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2942 121)⟩,⟨⟨Z247,Z4100,Z247,Z247⟩,⟨(R u91 Z1388 91),(R (R Z6803 u18 18) u82 82),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2389,(R (R (R (R Z7551 u18 18) u44 44) u82 82) u108 108),Z2389,Z2389⟩,Z3188⟩,⟨⟨(R u80 Z608 80),(R Z4540 u56 56),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u91 Z1580 91),Z6983,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2621,(R (R Z7778 u44 44) u108 108),Z2621,Z2621⟩,Z3304⟩,⟨⟨(R u91 Z967 91),(R (R Z4809 u8 8) u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u40 Z1830 40),Z7136,(R u40 Z1830 40),(R u40 Z1830 40)⟩,Z2758,Z3575⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3841,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1199,(R Z5648 u56 56),Z1199,Z1199⟩,⟨Z2170,Z7369,Z2170,Z2170⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z352 u69 69),Z4288,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u91 Z1424 91),Z6854,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2432,(R (R Z7668 u44 44) u108 108),Z2432,Z2432⟩,Z3209⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4604,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R Z1630 u16 16),(R (R Z7017 u44 44) u108 108),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2656,(R (R Z7822 u44 44) u108 108),Z2656,Z2656⟩,Z3337⟩,⟨⟨Z1014,(R (R Z4855 u8 8) u56 56),Z1014,Z1014⟩,⟨(R (R u37 Z1888 37) u38 38),Z7163,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z2804,Z3632⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3882,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1234,(R Z5783 u56 56),Z1234,Z1234⟩,⟨(R u37 Z2287 37),(R (R (R (R Z7505 u18 18) u44 44) u82 82) u108 108),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3096⟩,⟨⟨(R Z455 u89 89),Z4368,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1502,(R (R Z6894 u44 44) u108 108),Z1502,Z1502⟩,⟨(R u121 Z2516 121),(R (R Z7698 u44 44) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R Z3258 u123 123)⟩,⟨⟨(R u80 Z755 80),Z4676,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7044,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2682,Z7848,Z2682,Z2682⟩,Z3386⟩,⟨⟨(R u85 Z1072 85),(R (R Z4898 u8 8) u56 56),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 Z1940 101),Z7228,(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2853,Z3691⟩⟩,⟨⟨⟨Z175,(R Z4020 u8 8),Z175,Z175⟩,⟨(R (R Z1329 u18 18) u25 25),Z6744,(R (R Z1329 u18 18) u25 25),(R (R Z1329 u18 18) u25 25)⟩,⟨Z2335,(R (R Z7526 u18 18) u82 82),Z2335,Z2335⟩,(R u121 Z3138 121)⟩,⟨⟨(R u91 Z548 91),(R Z4456 u56 56),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u78 Z1540 78),Z6928,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2581,(R (R Z7748 u44 44) u108 108),Z2581,Z2581⟩,(R Z3285 u56 56)⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R (R Z4747 u8 8) u56 56),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1773,(R (R Z7092 u18 18) u82 82),Z1773,Z1773⟩,(R u37 Z2703 37),Z3512⟩,⟨⟨(R u85 Z1129 85),(R Z5378 u56 56),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1997 101),(R (R Z7275 u44 44) u108 108),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R Z2906 u104 104),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3813,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1178 85),Z5497,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2122,Z7333,Z2122,Z2122⟩,(R u57 Z2948 57)⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z4196,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R u27 Z1396 27),Z6829,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2403,(R (R Z7557 u18 18) u82 82),Z2403,Z2403⟩,Z3195⟩,⟨⟨(R Z643 u14 14),Z4556,(R Z643 u14 14),(R Z643 u14 14)⟩,⟨(R u91 Z1590 91),(R (R Z6994 u44 44) u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2632,Z7782,Z2632,Z2632⟩,Z3309⟩,⟨⟨(R u91 Z979 91),(R Z4826 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1842 u44 44),Z7141,(R Z1842 u44 44),(R Z1842 u44 44)⟩,(R (R Z2777 u38 38) u56 56),Z3589⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1206,(R Z5713 u56 56),Z1206,Z1206⟩,⟨(R (R Z2194 u44 44) u59 59),(R (R Z7380 u44 44) u108 108),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u80 Z384 80),Z4304,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u91 Z1429 91),(R (R Z6866 u44 44) u108 108),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u40 Z2437 40),(R (R Z7672 u44 44) u108 108),(R u40 Z2437 40),(R u40 Z2437 40)⟩,(R Z3232 u59 59)⟩,⟨⟨(R u80 (R u78 Z713 78) 80),Z4620,(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨(R u80 Z1640 80),(R (R Z7021 u44 44) u108 108),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2663,(R (R Z7826 u44 44) u108 108),Z2663,Z2663⟩,Z3352⟩,⟨⟨Z1025,(R Z4862 u8 8),Z1025,Z1025⟩,⟨(R u101 Z1892 101),Z7185,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2824,Z3639⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3891,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1240,(R Z5848 u56 56),Z1240,Z1240⟩,⟨(R u101 Z2304 101),(R (R Z7510 u18 18) u82 82),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨(R Z484 u14 14),Z4396,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1511,Z6899,Z1511,Z1511⟩,⟨Z2537,(R (R Z7713 u44 44) u108 108),Z2537,Z2537⟩,(R Z3263 u123 123)⟩,⟨⟨(R u80 Z760 80),Z4692,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1726,(R (R Z7054 u18 18) u82 82),Z1726,Z1726⟩,Z2687,Z3417⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),Z4945,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u40 (R u37 Z1959 37) 40),Z7248,(R u40 (R u37 Z1959 37) 40),(R u40 (R u37 Z1959 37) 40)⟩,Z2857,Z3716⟩⟩,⟨⟨⟨Z185,(R (R Z4033 u8 8) u56 56),Z185,Z185⟩,⟨(R (R Z1354 u82 82) u89 89),(R (R Z6765 u18 18) u82 82),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R (R Z2353 u14 14) u38 38),(R (R (R (R Z7532 u18 18) u44 44) u82 82) u108 108),(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,(R u121 Z3150 121)⟩,⟨⟨Z560,Z4476,Z560,Z560⟩,⟨(R u78 Z1546 78),(R (R Z6950 u18 18) u82 82),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R Z2590 u82 82),(R (R Z7752 u44 44) u108 108),(R Z2590 u82 82),(R Z2590 u82 82)⟩,Z3292⟩,⟨⟨(R u80 Z820 80),(R Z4785 u8 8),(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1812,Z7108,Z1812,Z1812⟩,(R u37 Z2714 37),Z3539⟩,⟨⟨Z1137,Z5403,Z1137,Z1137⟩,⟨(R Z2009 u104 104),Z7281,(R Z2009 u104 104),(R Z2009 u104 104)⟩,(R Z2910 u104 104),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3820,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1184,Z5550,Z1184,Z1184⟩,⟨Z2160,Z7349,Z2160,Z2160⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z322 u8 8),Z4228,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u27 Z1400 27),(R (R Z6841 u44 44) u108 108),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2418,(R (R Z7563 u18 18) u82 82),Z2418,Z2418⟩,Z3199⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z4572,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R u91 Z1597 91),(R (R Z7002 u44 44) u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2644 u123 123),Z7786,(R Z2644 u123 123),(R Z2644 u123 123)⟩,Z3313⟩,⟨⟨Z989,(R Z4836 u8 8),Z989,Z989⟩,⟨Z1860,(R (R Z7153 u44 44) u108 108),Z1860,Z1860⟩,Z2792,Z3603⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3864,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5747 u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R (R Z2217 u108 108) u123 123),Z7388,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,Z3052⟩,⟨⟨Z391,Z4328,Z391,Z391⟩,⟨(R (R Z1469 u21 21) u25 25),Z6871,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨(R (R Z2458 u16 16) u44 44),Z7680,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,(R Z3237 u59 59)⟩,⟨⟨Z735,Z4644,Z735,Z735⟩,⟨(R u80 Z1648 80),Z7025,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R Z2673 u56 56),(R (R Z7830 u44 44) u108 108),(R Z2673 u56 56),(R Z2673 u56 56)⟩,Z3373⟩,⟨⟨Z1035,(R (R Z4872 u8 8) u56 56),Z1035,Z1035⟩,⟨(R u101 Z1898 101),(R (R Z7206 u18 18) u82 82),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R Z2831 u56 56),Z3645⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3992 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1244,(R Z5869 u56 56),Z1244,Z1244⟩,⟨(R u101 Z2313 101),(R (R Z7516 u18 18) u82 82),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u78 Z504 78),Z4412,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R Z1526 u14 14),(R (R Z6910 u44 44) u108 108),(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2558,(R (R Z7717 u44 44) u108 108),Z2558,Z2558⟩,Z3268⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R Z4712 u56 56),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R Z1737 u38 38),(R (R Z7083 u18 18) u82 82),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2692,Z3439⟩,⟨⟨Z1109,(R Z5218 u56 56),Z1109,Z1109⟩,⟨(R u37 Z1969 37),Z7256,(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2889,Z3724⟩⟩,⟨⟨⟨Z189,(R Z4044 u8 8),Z189,Z189⟩,⟨(R (R Z1358 u82 82) u89 89),(R (R Z6794 u18 18) u82 82),(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R u78 Z2365 78),(R (R Z7536 u18 18) u82 82),(R u78 Z2365 78),(R u78 Z2365 78)⟩,Z3172⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4508,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u27 Z1558 27),(R (R Z6955 u18 18) u82 82),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2594,Z7760,Z2594,Z2594⟩,Z3296⟩,⟨⟨Z830,(R (R Z4795 u8 8) u56 56),Z830,Z830⟩,⟨Z1817,Z7114,Z1817,Z1817⟩,(R u101 Z2734 101),Z3550⟩,⟨⟨Z1154,(R Z5413 u56 56),Z1154,Z1154⟩,⟨(R (R u40 (R (R Z2034 u8 8) u38 38) 40) u56 56),Z7289,(R (R u40 (R (R Z2034 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2034 u8 8) u38 38) 40) u56 56)⟩,(R u57 Z2917 57),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3830,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 Z1189 85),Z5602,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R Z2166 u108 108),Z7359,(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u57 Z2956 57)⟩,⟨⟨(R Z347 u69 69),Z4252,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u27 Z1404 27),Z6847,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2427,Z7647,Z2427,Z2427⟩,Z3204⟩,⟨⟨(R u78 Z702 78),Z4588,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1621,Z7006,Z1621,Z1621⟩,⟨Z2649,(R (R Z7818 u44 44) u108 108),Z2649,Z2649⟩,Z3319⟩,⟨⟨Z1008,(R (R Z4845 u8 8) u56 56),Z1008,Z1008⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z7157 u44 44) u108 108),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,Z2800,Z3616⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1229,(R Z5775 u56 56),Z1229,Z1229⟩,⟨(R Z2222 u123 123),Z7397,(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R (R Z3075 u44 44) u59 59)⟩,⟨⟨(R u1 Z411 1),Z4352,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u85 Z1493 85),Z6880,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u80 Z2477 80),Z7692,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3247⟩,⟨⟨(R u80 Z751 80),(R Z4660 u56 56),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1654,Z7032,Z1654,Z1654⟩,⟨Z2678,Z7835,Z2678,Z2678⟩,Z3380⟩,⟨⟨(R Z1039 u82 82),(R Z4888 u8 8),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R u101 Z1936 101),(R (R Z7211 u18 18) u82 82),(R u101 Z1936 101),(R u101 Z1936 101)⟩,Z2839,Z3666⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4008 u8 8),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1250,(R (R Z6724 u44 44) u108 108),Z1250,Z1250⟩,⟨(R u101 Z2322 101),(R (R Z7520 u18 18) u82 82),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u57 Z3123 57)⟩,⟨⟨(R u27 Z522 27),Z4432,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u78 Z1532 78),(R (R Z6918 u18 18) u82 82),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2570,Z7736,Z2570,Z2570⟩,Z3276⟩,⟨⟨(R u80 Z811 80),Z4728,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1761,(R (R (R (R Z7088 u18 18) u44 44) u82 82) u108 108),Z1761,Z1761⟩,Z2697,Z3463⟩,⟨⟨(R (R Z1117 u18 18) u21 21),Z5345,(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨(R u37 Z1973 37),Z7264,(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2896,Z3746⟩⟩,⟨⟨⟨Z193,Z4080,Z193,Z193⟩,⟨(R u91 Z1379 91),(R (R (R (R Z6799 u18 18) u44 44) u82 82) u108 108),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2376,(R (R (R (R Z7547 u18 18) u44 44) u82 82) u108 108),Z2376,Z2376⟩,Z3180⟩,⟨⟨Z593,Z4528,Z593,Z593⟩,⟨(R u27 Z1566 27),Z6971,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2604,Z7766,Z2604,Z2604⟩,Z3300⟩,⟨⟨(R u27 Z941 27),(R Z4803 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1822,Z7122,Z1822,Z1822⟩,(R u101 (R u85 Z2742 85) 101),Z3568⟩,⟨⟨Z1167,(R Z5460 u56 56),Z1167,Z1167⟩,⟨(R u121 Z2093 121),(R (R Z7310 u18 18) u82 82),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2932 121),Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3809,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 Z1175 85),(R Z5490 u56 56),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u121 Z2109 121),(R (R Z7316 u18 18) u82 82),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),(R Z4108 u56 56),(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨(R u91 Z1390 91),(R (R Z6804 u18 18) u82 82),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2392,(R (R Z7552 u18 18) u82 82),Z2392,Z2392⟩,Z3192⟩,⟨⟨(R Z615 u108 108),Z4544,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1584 91),(R (R Z6985 u44 44) u108 108),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2623,(R (R Z7779 u44 44) u108 108),Z2623,Z2623⟩,Z3305⟩,⟨⟨(R u91 Z971 91),(R Z4810 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u40 Z1831 40),(R (R Z7138 u44 44) u108 108),(R u40 Z1831 40),(R u40 Z1831 40)⟩,Z2771,Z3577⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1201,(R Z5659 u56 56),Z1201,Z1201⟩,⟨Z2181,(R (R Z7377 u44 44) u108 108),Z2181,Z2181⟩,(R u121 Z2977 121)⟩,⟨⟨Z380,Z4292,Z380,Z380⟩,⟨(R u91 Z1425 91),(R (R Z6863 u44 44) u108 108),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2433,(R (R Z7669 u44 44) u108 108),Z2433,Z2433⟩,Z3210⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4608 u56 56),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R Z1631 u16 16),(R (R Z7018 u44 44) u108 108),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2657,(R (R Z7823 u44 44) u108 108),Z2657,Z2657⟩,Z3339⟩,⟨⟨(R Z1015 u18 18),(R Z4856 u8 8),(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R u101 Z1889 101),Z7165,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2805,Z3633⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3883,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1236,(R Z5784 u56 56),Z1236,Z1236⟩,⟨(R u37 Z2290 37),(R (R Z7506 u18 18) u82 82),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨Z459,Z4380,Z459,Z459⟩,⟨Z1504,Z6895,Z1504,Z1504⟩,⟨(R u121 Z2519 121),Z7699,(R u121 Z2519 121),(R u121 Z2519 121)⟩,(R Z3259 u123 123)⟩,⟨⟨(R u80 Z757 80),(R Z4680 u56 56),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7046 u44 44) u108 108),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2684,Z3388⟩,⟨⟨(R u85 Z1073 85),(R (R Z4899 u8 8) u56 56),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 Z1941 101),(R (R Z7231 u44 44) u108 108),(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2854,Z3692⟩⟩,⟨⟨⟨Z181,(R Z4024 u8 8),Z181,Z181⟩,⟨(R Z1330 u25 25),(R (R Z6750 u18 18) u82 82),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2341,(R (R Z7528 u18 18) u82 82),Z2341,Z2341⟩,(R u121 Z3142 121)⟩,⟨⟨(R u91 Z550 91),Z4464,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1541,(R (R Z6947 u18 18) u82 82),Z1541,Z1541⟩,⟨Z2584,(R (R Z7749 u44 44) u108 108),Z2584,Z2584⟩,(R Z3286 u56 56)⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R Z4769 u8 8),(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨Z1787,(R (R Z7093 u18 18) u82 82),Z1787,Z1787⟩,(R u37 Z2706 37),Z3515⟩,⟨⟨(R u85 Z1130 85),Z5379,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1998 101),(R (R Z7276 u44 44) u108 108),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2907,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3816,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1180,(R Z5503 u56 56),Z1180,Z1180⟩,⟨Z2135,(R (R Z7336 u44 44) u108 108),Z2135,Z2135⟩,(R u57 Z2949 57)⟩,⟨⟨(R u78 Z287 78),Z4216,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u27 Z1397 27),(R (R Z6832 u44 44) u108 108),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2406,(R (R Z7558 u18 18) u82 82),Z2406,Z2406⟩,Z3196⟩,⟨⟨(R u78 Z647 78),Z4560,(R u78 Z647 78),(R u78 Z647 78)⟩,⟨(R u91 Z1591 91),Z6996,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2639,Z7783,Z2639,Z2639⟩,Z3310⟩,⟨⟨(R u91 Z980 91),(R Z4827 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1847,Z7143,Z1847,Z1847⟩,(R (R Z2779 u38 38) u56 56),Z3591⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1212,(R Z5734 u56 56),Z1212,Z1212⟩,⟨(R (R Z2195 u44 44) u59 59),(R (R Z7381 u44 44) u108 108),(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,(R u121 Z2981 121)⟩,⟨⟨Z385,Z4308,Z385,Z385⟩,⟨(R u91 Z1430 91),(R (R Z6867 u44 44) u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2438,Z7673,Z2438,Z2438⟩,(R Z3233 u59 59)⟩,⟨⟨(R u78 Z716 78),Z4624,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u80 Z1642 80),Z7022,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2667,(R (R Z7827 u44 44) u108 108),Z2667,Z2667⟩,Z3353⟩,⟨⟨Z1032,(R Z4863 u8 8),Z1032,Z1032⟩,⟨(R u101 Z1894 101),(R (R Z7203 u18 18) u82 82),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R Z2827 u56 56),Z3641⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3976 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1241,(R Z5849 u56 56),Z1241,Z1241⟩,⟨(R u101 Z2307 101),(R (R Z7512 u18 18) u82 82),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u78 Z497 78),Z4400,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1513,Z6900,Z1513,Z1513⟩,⟨Z2541,(R (R Z7714 u44 44) u108 108),Z2541,Z2541⟩,Z3264⟩,⟨⟨Z768,(R Z4696 u56 56),Z768,Z768⟩,⟨Z1732,Z7056,Z1732,Z1732⟩,Z2688,Z3432⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),Z4960,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u40 (R u37 Z1960 37) 40),(R (R Z7250 u44 44) u108 108),(R u40 (R u37 Z1960 37) 40),(R u40 (R u37 Z1960 37) 40)⟩,Z2858,Z3719⟩⟩,⟨⟨⟨Z186,(R (R Z4035 u8 8) u56 56),Z186,Z186⟩,⟨(R (R Z1355 u82 82) u89 89),Z6770,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R (R Z2354 u14 14) u38 38),(R (R Z7533 u18 18) u82 82),(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,Z3155⟩,⟨⟨Z565,Z4488,Z565,Z565⟩,⟨Z1548,(R (R (R (R Z6952 u18 18) u44 44) u82 82) u108 108),Z1548,Z1548⟩,⟨(R Z2591 u82 82),(R (R Z7753 u44 44) u108 108),(R Z2591 u82 82),(R Z2591 u82 82)⟩,Z3293⟩,⟨⟨(R u80 Z822 80),(R Z4789 u8 8),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1813,(R (R Z7111 u44 44) u108 108),Z1813,Z1813⟩,(R Z2722 u21 21),Z3540⟩,⟨⟨Z1141,(R Z5404 u56 56),Z1141,Z1141⟩,⟨(R u40 Z2016 40),Z7283,(R u40 Z2016 40),(R u40 Z2016 40)⟩,(R Z2911 u104 104),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1186 85),(R Z5555 u56 56),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2161,Z7353,Z2161,Z2161⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z323 u8 8),Z4232,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u27 Z1401 27),Z6843,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2420,(R (R Z7566 u18 18) u82 82),Z2420,Z2420⟩,Z3201⟩,⟨⟨(R u80 (R u78 Z699 78) 80),(R Z4576 u56 56),(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨(R u91 Z1598 91),Z7003,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2645 u123 123),Z7787,(R Z2645 u123 123),(R Z2645 u123 123)⟩,Z3314⟩,⟨⟨Z995,(R Z4837 u8 8),Z995,Z995⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z7154 u44 44) u108 108),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,Z2793,Z3613⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5748 u56 56),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R (R Z2219 u108 108) u123 123),Z7390,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,Z3070⟩,⟨⟨(R u80 Z393 80),Z4332,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u85 Z1475 85),Z6873,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2464,Z7688,Z2464,Z2464⟩,Z3240⟩,⟨⟨Z739,Z4648,Z739,Z739⟩,⟨(R u80 Z1649 80),Z7027,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2674,(R (R Z7831 u44 44) u108 108),Z2674,Z2674⟩,Z3375⟩,⟨⟨(R Z1036 u82 82),(R (R Z4879 u8 8) u56 56),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u101 Z1899 101),(R (R (R (R Z7208 u18 18) u44 44) u82 82) u108 108),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2834,Z3658⟩⟩,⟨⟨⟨Z141,(R Z3996 u8 8),Z141,Z141⟩,⟨Z1245,(R Z5870 u56 56),Z1245,Z1245⟩,⟨(R u101 Z2316 101),(R (R Z7517 u18 18) u82 82),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 Z3112 57)⟩,⟨⟨Z509,Z4416,Z509,Z509⟩,⟨(R u78 Z1529 78),Z6912,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R Z2563 u18 18),Z7719,(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3270⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R Z4716 u56 56),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1752,(R (R Z7084 u18 18) u82 82),Z1752,Z1752⟩,Z2693,Z3441⟩,⟨⟨Z1110,Z5320,Z1110,Z1110⟩,⟨(R u37 Z1970 37),(R (R Z7258 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2890,Z3742⟩⟩,⟨⟨⟨Z190,(R Z4048 u8 8),Z190,Z190⟩,⟨(R u27 Z1365 27),(R (R Z6795 u18 18) u82 82),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2367,(R (R Z7537 u18 18) u82 82),Z2367,Z2367⟩,Z3173⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4512,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u27 Z1559 27),(R (R Z6956 u18 18) u82 82),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2595,Z7761,Z2595,Z2595⟩,Z3297⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4798 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1818,Z7115,Z1818,Z1818⟩,(R u101 (R u85 Z2736 85) 101),Z3551⟩,⟨⟨Z1155,Z5437,Z1155,Z1155⟩,⟨(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),Z7292,(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56)⟩,(R u57 Z2923 57),Z3784⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3833,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 Z1190 85),(R Z5604 u56 56),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R Z2167 u108 108),(R (R Z7363 u44 44) u108 108),(R Z2167 u108 108),(R Z2167 u108 108)⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z348 u69 69),Z4272,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u91 Z1421 91),(R (R Z6849 u44 44) u108 108),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2429,(R (R Z7653 u44 44) u108 108),Z2429,Z2429⟩,Z3205⟩,⟨⟨(R u78 Z704 78),Z4592,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R Z1627 u16 16),Z7007,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2650,(R (R Z7819 u44 44) u108 108),Z2650,Z2650⟩,Z3321⟩,⟨⟨Z1009,(R Z4847 u8 8),Z1009,Z1009⟩,⟨(R u37 Z1879 37),Z7159,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2801,Z3617⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3875,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1230,Z5776,Z1230,Z1230⟩,⟨Z2276,(R (R Z7501 u18 18) u82 82),Z2276,Z2276⟩,(R (R Z3076 u44 44) u59 59)⟩,⟨⟨(R u65 Z434 65),(R Z4355 u56 56),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1496 u89 89),(R (R Z6887 u18 18) u82 82),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R (R Z2482 u104 104) u108 108),Z7694,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3251⟩,⟨⟨(R u80 Z752 80),Z4664,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7033,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2679,Z7837,Z2679,Z2679⟩,Z3382⟩,⟨⟨(R Z1041 u82 82),(R (R Z4890 u8 8) u56 56),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u101 Z1937 101),(R (R Z7212 u18 18) u82 82),(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2840,Z3668⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4009 u8 8),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1251,(R (R Z6734 u18 18) u82 82),Z1251,Z1251⟩,⟨Z2325,(R (R Z7522 u18 18) u82 82),Z2325,Z2325⟩,(R u121 Z3132 121)⟩,⟨⟨(R u27 Z524 27),Z4436,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1535,Z6920,Z1535,Z1535⟩,⟨Z2573,Z7737,Z2573,Z2573⟩,Z3277⟩,⟨⟨(R u80 Z812 80),Z4732,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1762,(R (R Z7089 u18 18) u82 82),Z1762,Z1762⟩,Z2698,Z3508⟩,⟨⟨(R u85 Z1123 85),Z5366,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u37 Z1974 37),(R (R Z7272 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2898,Z3747⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4084,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1380 91),(R (R Z6800 u18 18) u82 82),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2382,(R (R (R (R Z7548 u18 18) u44 44) u82 82) u108 108),Z2382,Z2382⟩,Z3181⟩,⟨⟨(R u80 Z596 80),Z4532,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u27 Z1570 27),(R (R Z6975 u44 44) u108 108),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2615 u59 59),Z7768,(R Z2615 u59 59),(R Z2615 u59 59)⟩,Z3301⟩,⟨⟨(R u27 Z945 27),(R Z4804 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u40 Z1824 40),(R (R Z7130 u44 44) u108 108),(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R u101 (R u85 Z2745 85) 101),Z3569⟩,⟨⟨Z1168,Z5467,Z1168,Z1168⟩,⟨(R u121 Z2096 121),(R (R Z7311 u18 18) u82 82),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2933 121),Z3791⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25355 ok25355)
