import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s11571 : Store4 := (node (node (node (node (node (lf 141839281831942) (lf 141302345441489) (lf 12885819456) (lf 127558247841886)) (node (lf 127555161366694) (lf 62129856946281) (lf 9150621013826612281444) (lf 127555161366694)) (node (lf 12953526425) (lf 2089087) (lf 9530212366) (lf 12953526425)) (node (lf 51133264076821) (lf 3227975) (lf 118753430536224) (lf 51133264076821))) (node (node (lf 1425551) (lf 131407277777095) (lf 139654889193596) (lf 9445795924111591833670)) (node (lf 61026049810447) (lf 111830139851395718072385586) (lf 2023456) (lf 61026049810447)) (node (lf 17114325151) (lf 70926889590897) (lf 14496235540) (lf 17114325151)) (node (lf 48934106603545) (lf 3285391) (lf 122052099670052) (lf 48934106603545))) (node (node (lf 14497022105) (lf 66527500738601) (lf 954846691403137048) (lf 14497022105)) (node (lf 62125695688749) (lf 16980549861) (lf 213000) (lf 62125695688749)) (node (lf 48933703852103) (lf 3227913) (lf 11408850970) (lf 48933703852103)) (node (lf 16846151899) (lf 109961363914776) (lf 118759067680816) (lf 16846151899))) (node (node (lf 1297089471455674392) (lf 62129722662957) (lf 8486529186987256873000) (lf 1297089471455674392)) (node (lf 1515699) (lf 9445854497302006923448) (lf 15972810760) (lf 1515699)) (node (lf 127557846040777) (lf 3244315) (lf 140746079043610) (lf 127557846040777)) (node (lf 70925010329693) (lf 123156577386536) (lf 122059750096976) (lf 70925010329693)))) (node (node (node (lf 40134926082057) (lf 140752589619408) (lf 136353669906516) (lf 129757942218856)) (node (lf 129205167055019) (lf 62129856913489) (lf 1135043453861691504) (lf 129205167055019)) (node (lf 1531963) (lf 9445881521099734106302) (lf 140747018862606) (lf 1531963)) (node (lf 1761367) (lf 3178833) (lf 936845484885409828) (lf 1761367))) (node (node (lf 1243039678253408274) (lf 9076843046387410583718) (lf 756688307798474776) (lf 1044957166320730204)) (node (lf 131403519221903) (lf 2056439) (lf 16577593424) (lf 131403519221903)) (node (lf 17248559281) (lf 70926621089857) (lf 15972810772) (lf 17248559281)) (node (lf 53332287332425) (lf 3252619) (lf 96768432144426) (lf 53332287332425))) (node (node (lf 1302559) (lf 136904835915977) (lf 9150548914451132366872) (lf 1302559)) (node (lf 62126769446953) (lf 974935) (lf 129749620129800) (lf 62126769446953)) (node (lf 57729259986953) (lf 3211535) (lf 14496235546) (lf 57729259986953)) (node (lf 1576329145255452758) (lf 125354526933016) (lf 129754184122416) (lf 1576329145255452758))) (node (node (lf 1297089473536073752) (lf 16913375466) (lf 9150620980841263448104) (lf 1297089473536073752)) (node (lf 1466535) (lf 16980599019) (lf 1153030364848504840) (lf 1466535)) (node (lf 893009) (lf 3244321) (lf 294944) (lf 893009)) (node (lf 53332689952801) (lf 138549740404776) (lf 140751448047696) (lf 53332689952801)))) (node (node (node (lf 9740205152083657170950) (lf 59930430971941) (lf 136354743648356) (lf 140753327095916)) (node (lf 26941055131685) (lf 70926084186217) (lf 2023432) (lf 26941055131685)) (node (lf 1581237) (lf 70927023841401) (lf 118753161674772) (lf 1581237)) (node (lf 119311441748119) (lf 3408215) (lf 14898937892) (lf 119311441748119))) (node (node (lf 18143619751945) (lf 62129454243941) (lf 1143997876691894296) (lf 9445795937305731367006)) (node (lf 7010555477762724118670) (lf 1859795) (lf 2023516) (lf 7010555477762724118670)) (node (lf 1468229558448218118) (lf 1157564759124410560) (lf 118753430536212) (lf 1468229558448218118)) (node (lf 66526963769369) (lf 3187075) (lf 122057199960106) (lf 66526963769369))) (node (node (lf 52228882915343) (lf 16040960235) (lf 9150611964845915668504) (lf 52228882915343)) (node (lf 11216124835161333661736) (lf 2023639) (lf 1062946276330831880) (lf 11216124835161333661736)) (node (lf 57730333745161) (lf 3326223) (lf 15972810778) (lf 57730333745161)) (node (lf 123710025195679) (lf 139648178307096) (lf 114362497499206) (lf 123710025195679))) (node (node (lf 11745435815) (lf 1648386740367253606) (lf 8265006131814288850990) (lf 11745435815)) (node (lf 1368215) (lf 2072701) (lf 1062977062656868360) (lf 1368215)) (node (lf 15034097864) (lf 3195179) (lf 13959299104) (lf 15034097864)) (node (lf 70925010313297) (lf 13422362668) (lf 129756868477016) (lf 70925010313297)))) (node (node (node (lf 148437156880390) (lf 134155989721314) (lf 16912449648) (lf 999907975236386886)) (node (lf 1433647) (lf 70926084153393) (lf 135804182265876) (lf 1433647)) (node (lf 12953575583) (lf 70927023808625) (lf 1062942977795899412) (lf 12953575583)) (node (lf 9076798002144061571270) (lf 3211615) (lf 17180917796) (lf 9076798002144061571270))) (node (node (lf 12349284502) (lf 62129454243881) (lf 9371756720948718764056) (lf 12349284502)) (node (lf 8781505959783715618958) (lf 7852564565) (lf 9529573384) (lf 8781505959783715618958)) (node (lf 14362935495) (lf 3260675) (lf 1153043558988234772) (lf 14362935495)) (node (lf 123709622395033) (lf 92369177608216) (lf 8707836073776157229098) (lf 123709622395033))) (node (node (lf 122056462221454) (lf 16846282987) (lf 9372062965723380514840) (lf 122056462221454)) (node (lf 1482931) (lf 141303956054201) (lf 753672) (lf 1482931)) (node (lf 128107668971721) (lf 3277077) (lf 1062958370958917658) (lf 128107668971721)) (node (lf 1008928926708973726) (lf 11274649640) (lf 127556637229126) (lf 1008928926708973726))) (node (node (lf 57727112224777) (lf 140203773485231) (lf 9150548947436481200212) (lf 57727112224777)) (node (lf 8120639541) (lf 141304224719085) (lf 93468018163726) (lf 8120639541)) (node (lf 5839167571) (lf 3309873) (lf 15570108448) (lf 5839167571)) (node (lf 70925010214945) (lf 116559910174766) (lf 15570108508) (lf 70925010214945))))) (node (node (node (node (lf 1006706695) (lf 123709958062288) (lf 136352327729216) (lf 129757271130206)) (node (lf 127555698237606) (lf 70926084202605) (lf 1117018059967430756) (lf 127555698237606)) (node (lf 16711688377) (lf 70927023726687) (lf 122055320911886) (lf 16711688377)) (node (lf 14497259730) (lf 3260743) (lf 1062968266563715104) (lf 14497259730))) (node (node (lf 11678236815) (lf 131407143526599) (lf 8412426949922274918424) (lf 1153035862406824016)) (node (lf 97318524510351) (lf 2056437) (lf 13959299123) (lf 97318524510351)) (node (lf 1581121) (lf 70926889590849) (lf 753684) (lf 1581121)) (node (lf 66526963769431) (lf 3309935) (lf 130849266434084) (lf 66526963769431))) (node (node (lf 155033153003538) (lf 66528037642281) (lf 9150539907251877609496) (lf 155033153003538)) (node (lf 62125695688745) (lf 16980549813) (lf 108856348983304) (lf 62125695688745)) (node (lf 57729796874311) (lf 3260681) (lf 1071950177184858138) (lf 57729796874311)) (node (lf 137453853434066) (lf 116558433779736) (lf 11811913776) (lf 137453853434066))) (node (node (lf 10625756967207516225560) (lf 139104127639781) (lf 1026913081534218280) (lf 10625756967207516225560)) (node (lf 1564857) (lf 8523849851) (lf 17180917768) (lf 1564857)) (node (lf 1925339) (lf 3277083) (lf 1044957166320730138) (lf 1925339)) (node (lf 53332690051105) (lf 125355600674856) (lf 127557308317776) (lf 53332690051105)))) (node (node (node (lf 1188972293469052934) (lf 1859683) (lf 138553498501216) (lf 130857453863016)) (node (lf 12483674283) (lf 62129856913457) (lf 1144050653250650224) (lf 12483674283)) (node (lf 16845856939) (lf 9445881521099733975230) (lf 8781587005880947834894) (lf 16845856939)) (node (lf 52232775721031) (lf 3244369) (lf 13959299108) (lf 52232775721031))) (node (node (lf 10671562903) (lf 9076870068535266164902) (lf 9371702677753190219800) (lf 1071984262045827164)) (node (lf 96218744414351) (lf 2023651) (lf 14496981080) (lf 96218744414351)) (node (lf 1153027620231119024) (lf 141304359002337) (lf 17180917780) (lf 1153027620231119024)) (node (lf 66526963769429) (lf 3408249) (lf 114360618450986) (lf 66526963769429))) (node (node (lf 18144022454287) (lf 136904835899593) (lf 9371909843336049639448) (lf 18144022454287)) (node (lf 91882494649641645491191848) (lf 2040055) (lf 999892582073188360) (lf 91882494649641645491191848)) (node (lf 57730333810761) (lf 3244303) (lf 753690) (lf 57730333810761)) (node (lf 1576312652513853470) (lf 10201464856) (lf 130853695766576) (lf 1576312652513853470))) (node (node (lf 2885984291) (lf 16913375460) (lf 1116985074618597416) (lf 2885984291)) (node (lf 1466519) (lf 16980599003) (lf 972891874627551240) (lf 1466519)) (node (lf 893021) (lf 3277089) (lf 11408850976) (lf 893021)) (node (lf 70925010329633) (lf 139649252048936) (lf 14496268376) (lf 70925010329633)))) (node (node (node (lf 1188989886728962057) (lf 130307766132963) (lf 15435956326) (lf 140753461313646)) (node (lf 59926672416811) (lf 62129722695729) (lf 1466388) (lf 59926672416811)) (node (lf 2072769) (lf 70927023841393) (lf 122052099211284) (lf 2072769)) (node (lf 122610110881991) (lf 3211609) (lf 15570108452) (lf 122610110881991))) (node (node (lf 48930482233365) (lf 66527500755045) (lf 8412526029114077249560) (lf 9445795942803289505896)) (node (lf 8781505959783715651750) (lf 1859763) (lf 15973376110) (lf 8781505959783715651750)) (node (lf 1468229559387742214) (lf 1157563659344150720) (lf 1062968266563715092) (lf 1468229559387742214)) (node (lf 103972048137830297449857048) (lf 3219847) (lf 127554758180906) (lf 103972048137830297449857048))) (node (node (lf 122606218043535) (lf 15906726115) (lf 9150620972045170425880) (lf 122606218043535)) (node (lf 12886352046) (lf 113643749955258445950943288) (lf 13288128520) (lf 12886352046)) (node (lf 119311039013063) (lf 3178773) (lf 17180917786) (lf 119311039013063)) (node (lf 123710025162911) (lf 92369580261406) (lf 118760544075846) (lf 123710025162911))) (node (node (lf 15503581351) (lf 1648379043718676526) (lf 1116998268758130752) (lf 15503581351)) (node (lf 2023591) (lf 14020102025499227619436) (lf 9529622542) (lf 2023591)) (node (lf 15034097864) (lf 3260715) (lf 14496235552) (lf 15034097864)) (node (lf 70925010313249) (lf 917548) (lf 130856380121176) (lf 70925010313249)))) (node (node (node (lf 148437157003279) (lf 134156258181349) (lf 17046683760) (lf 8560289158177139441734)) (node (lf 26941189349391) (lf 62129454063665) (lf 1466394) (lf 26941189349391)) (node (lf 12819325103) (lf 70927023808577) (lf 11811553300) (lf 12819325103)) (node (lf 1777753) (lf 3277151) (lf 108857825738788) (lf 1777753))) (node (node (lf 14496768150) (lf 66527500754985) (lf 7822320290746845429784) (lf 14496768150)) (node (lf 8781505959233624260750) (lf 16980582645) (lf 163848) (lf 8781505959233624260750)) (node (lf 15436677319) (lf 3318163) (lf 1062977062656868372) (lf 15436677319)) (node (lf 136904298930329) (lf 10200907800) (lf 8781650071668893925418) (lf 136904298930329))) (node (node (lf 122058542669974) (lf 16040943787) (lf 900812289283031080) (lf 122058542669974)) (node (lf 1532083) (lf 9445854497302812360920) (lf 14898937864) (lf 1532083)) (node (lf 118761216090310) (lf 3326229) (lf 1062968266563715098) (lf 118761216090310)) (node (lf 1144037465621446814) (lf 95668786282536) (lf 129755660517446) (lf 1144037465621446814))) (node (node (lf 57727649128457) (lf 139654017663206) (lf 9150593983432754987092) (lf 57727649128457)) (node (lf 8120639529) (lf 17249050861) (lf 96766553096206) (lf 8120639529)) (node (lf 14698602707) (lf 3391797) (lf 15838576672) (lf 14698602707)) (node (lf 123710025179345) (lf 11677859886) (lf 15838576732) (lf 123710025179345))))) (node (node (node (node (lf 4764803079) (lf 140752589668568) (lf 138551351017536) (lf 130856782774366)) (node (lf 127555698294953) (lf 62129856946225) (lf 1117019159479058534) (lf 127555698294953)) (node (lf 12416524441) (lf 141304358887647) (lf 129751902421006) (lf 12416524441)) (node (lf 134154915848402) (lf 3293511) (lf 11408850980) (lf 134154915848402))) (node (node (lf 11678236815) (lf 9076870068535266394310) (lf 8412471985918548705304) (lf 1044953867785830488)) (node (lf 131403519221931) (lf 2007267) (lf 13960110160) (lf 131403519221931)) (node (lf 70922862469153) (lf 70926889525313) (lf 15570108436) (lf 70922862469153)) (node (lf 53332287348761) (lf 3441009) (lf 140746079043620) (lf 53332287348761))) (node (node (lf 155035032051730) (lf 108807456308923179341512744) (lf 9371900836136794882072) (lf 155035032051730)) (node (lf 35737416605737) (lf 16443547829) (lf 262152) (lf 35737416605737)) (node (lf 44535120453641) (lf 3326217) (lf 11811553306) (lf 44535120453641)) (node (lf 1567320846489067604) (lf 117657945423896) (lf 122057602613296) (lf 1567320846489067604))) (node (node (lf 1297089473536073758) (lf 138554371817700) (lf 9150611973642008690728) (lf 1297089473536073758)) (node (lf 1515687) (lf 8523833403) (lf 999907975236206600) (lf 1515687)) (node (lf 1917146) (lf 3178785) (lf 1062971565098647578) (lf 1917146)) (node (lf 53332690018385) (lf 11275206696) (lf 129756331606096) (lf 53332690018385)))) (node (node (node (lf 1188989885655097350) (lf 15504023779) (lf 139653010145376) (lf 140753058660456)) (node (lf 15704899755) (lf 70926084202577) (lf 1144052852273938544) (lf 15704899755)) (node (lf 1126004372998078634) (lf 9408965512754617893054) (lf 262164) (lf 1126004372998078634)) (node (lf 103367511432038939215151174) (lf 3293521) (lf 14496235556) (lf 103367511432038939215151174))) (node (node (lf 14429708439) (lf 9076870067985174806694) (lf 810731499300421656) (lf 1153049056546455644)) (node (lf 131403384971407) (lf 2056419) (lf 16577658968) (lf 131403384971407)) (node (lf 1630279) (lf 141304224555201) (lf 999907975236206612) (lf 1630279)) (node (lf 53332287332377) (lf 3424633) (lf 118758665027626) (lf 53332287332377))) (node (node (lf 52229017165851) (lf 128108474212521) (lf 9150593950447406153752) (lf 52229017165851)) (node (lf 11216124826914795126824) (lf 2089207) (lf 1062942977795899400) (lf 11216124826914795126824)) (node (lf 48933703852041) (lf 3260687) (lf 15570108442) (lf 48933703852041)) (node (lf 1576329145255452702) (lf 136349643374616) (lf 140749300564016) (lf 1576329145255452702))) (node (node (lf 29140078370853) (lf 1957999) (lf 1134999473396514856) (lf 29140078370853)) (node (lf 1564839) (lf 17114816747) (lf 1062968266563715080) (lf 1564839)) (node (lf 1712209) (lf 3195173) (lf 11811553312) (lf 1712209)) (node (lf 53332555800657) (lf 11677319212) (lf 122060286967896) (lf 53332555800657)))) (node (node (node (lf 1171471) (lf 134706081112293) (lf 136354877866086) (lf 972886377337913414)) (node (lf 59926403964965) (lf 70926084186161) (lf 2023444) (lf 59926403964965)) (node (lf 138551351525556) (lf 70927023841377) (lf 129749620129812) (lf 138551351525556)) (node (lf 119311441649815) (lf 3342685) (lf 15838576676) (lf 119311441649815))) (node (node (lf 48929945329673) (lf 57731273498665) (lf 8486313005409049673752) (lf 48929945329673)) (node (lf 8781442908838841073806) (lf 9224480056518695862450) (lf 16577839214) (lf 8781442908838841073806)) (node (lf 127008023060679) (lf 3195139) (lf 127550328897556) (lf 127008023060679)) (node (lf 123709622493385) (lf 3391869) (lf 129753781469226) (lf 123709622493385))) (node (node (lf 122608365592719) (lf 16846266603) (lf 1116976278525575192) (lf 122608365592719)) (node (lf 12886352040) (lf 113643491687329514818043960) (lf 13959299080) (lf 12886352040)) (node (lf 128107132035271) (lf 3195157) (lf 108857825738778) (lf 128107132035271)) (node (lf 140202833862815) (lf 10603560990) (lf 13288308806) (lf 140202833862815))) (node (node (lf 26940786647049) (lf 13503584177088541540398) (lf 9298276011418640646208) (lf 26940786647049)) (node (lf 2023575) (lf 141304224768237) (lf 9529671694) (lf 2023575)) (node (lf 1712328) (lf 3178801) (lf 753696) (lf 1712328)) (node (lf 53332287299617) (lf 16643981356) (lf 140751984918616) (lf 53332287299617)))) (node (node (node (lf 1215997190170861574) (lf 1892455) (lf 138555109113976) (lf 8707908146763358076998)) (node (lf 61026184060971) (lf 70926083956785) (lf 2023450) (lf 61026184060971)) (node (lf 12819226783) (lf 70927023743041) (lf 13288128532) (lf 12819226783)) (node (lf 53332287348821) (lf 3318163) (lf 999907975236206628) (lf 53332287348821))) (node (node (lf 118759605084310) (lf 66528037642341) (lf 7896161310237346398232) (lf 118759605084310)) (node (lf 1450033) (lf 16712114405) (lf 114354578161672) (lf 1450033)) (node (lf 15436792007) (lf 3178761) (lf 262170) (lf 15436792007)) (node (lf 9150593986187843240088) (lf 102264782405656) (lf 108863462883376) (lf 9150593986187843240088))) (node (node (lf 122058542669966) (lf 9224444023324234498218) (lf 1008898681950535720) (lf 122058542669966)) (node (lf 11363716797751741530148) (lf 9445854497302812360888) (lf 15570108424) (lf 11363716797751741530148)) (node (lf 127557309112518) (lf 3162395) (lf 127550328897562) (lf 127557309112518)) (node (lf 1843297) (lf 105564391079976) (lf 118761215164496) (lf 1843297))) (node (node (lf 128105521225897) (lf 131407344877742) (lf 9150593984532266614870) (lf 128105521225897)) (node (lf 16711622837) (lf 16980549869) (lf 114358739402766) (lf 16711622837)) (node (lf 119861130461395) (lf 3350935) (lf 15972810784) (lf 119861130461395)) (node (lf 141302345490649) (lf 109964048269376) (lf 15972810844) (lf 141302345490649))))) (node (node (node (node (lf 4764852231) (lf 140752589668560) (lf 139650862661696) (lf 140752387571806)) (node (lf 1342097980676988962) (lf 70926084202601) (lf 1144040757645934694) (lf 1342097980676988962)) (node (lf 16711622825) (lf 9445881521099734106334) (lf 130851414065166) (lf 16711622825)) (node (lf 16376332501) (lf 3342663) (lf 11811553316) (lf 16376332501))) (node (node (lf 1812111379) (lf 9076870068535266394278) (lf 8486258962213521129496) (lf 1062968266563747928)) (node (lf 97318524477583) (lf 2007251) (lf 13959618640) (lf 97318524477583)) (node (lf 12953526449) (lf 70926889394241) (lf 15838576660) (lf 12953526449)) (node (lf 66526426882073) (lf 3391859) (lf 1153051255569743908) (lf 66526426882073))) (node (node (lf 1270046982769172498) (lf 128108608659657) (lf 8265105198911463276568) (lf 1270046982769172498)) (node (lf 62125695672361) (lf 991351) (lf 129749620097032) (lf 62125695672361)) (node (lf 48933166964745) (lf 3162383) (lf 13959299098) (lf 48933166964745)) (node (lf 1826911) (lf 123155503644696) (lf 127555160834096) (lf 1826911))) (node (node (lf 10625756967207516225560) (lf 15906717924) (lf 1035920280788975656) (lf 10625756967207516225560)) (node (lf 1515671) (lf 17114833147) (lf 1062958370958917640) (lf 1515671)) (node (lf 761937) (lf 3211553) (lf 1062977062656868378) (lf 761937)) (node (lf 70925010329681) (lf 136350717116456) (lf 130855843250256) (lf 70925010329681)))) (node (node (node (lf 1188989886728839174) (lf 15772475619) (lf 15301738596) (lf 130857722298476)) (node (lf 15704998059) (lf 62129856716849) (lf 1466376) (lf 15704998059)) (node (lf 2072763) (lf 2105473) (lf 129749620097044) (lf 2072763)) (node (lf 122610110882003) (lf 3342673) (lf 753700) (lf 122610110882003))) (node (node (lf 1253401) (lf 1908841) (lf 1116976278525018136) (lf 9445777922907221852254)) (node (lf 131403384938639) (lf 2056371) (lf 1466460) (lf 131403384938639)) (node (lf 1468220762355195910) (lf 141303956119745) (lf 972891874627551252) (lf 1468220762355195910)) (node (lf 66526426865689) (lf 3449251) (lf 11409260586) (lf 66526426865689))) (node (node (lf 52229017165839) (lf 136904835670185) (lf 1026904285441196056) (lf 52229017165839)) (node (lf 11216124835161333678120) (lf 2023655) (lf 11811553288) (lf 11216124835161333678120)) (node (lf 57729796874249) (lf 3293455) (lf 15838576666) (lf 57729796874249)) (node (lf 140202833862875) (lf 138548666662936) (lf 8560226095687728234544) (lf 140202833862875))) (node (node (lf 10773348923201055662114) (lf 69826572574823) (lf 1144006672785473576) (lf 10773348923201055662114)) (node (lf 1564823) (lf 17114816731) (lf 130849266434056) (lf 1564823)) (node (lf 1513271053890756680) (lf 3162411) (lf 13288128544) (lf 1513271053890756680)) (node (lf 53332555800609) (lf 12885426220) (lf 127557845188696) (lf 53332555800609)))) (node (node (node (lf 148436083138566) (lf 129757943210210) (lf 16643981424) (lf 8707836089169320017990)) (node (lf 59926672416805) (lf 70926084153425) (lf 118759269007380) (lf 59926672416805)) (node (lf 12953575599) (lf 70927023841345) (lf 11408850964) (lf 12953575599)) (node (lf 122609976631495) (lf 3162463) (lf 15972810788) (lf 122609976631495))) (node (node (lf 48930482233353) (lf 66528037642343) (lf 810731503327019032) (lf 48930482233353)) (node (lf 8781505959783715651726) (lf 8121131061) (lf 972891880734523472) (lf 8781505959783715651726)) (node (lf 126458200129735) (lf 3227907) (lf 1044957166320730132) (lf 126458200129735)) (node (lf 136904298930377) (lf 3416479) (lf 130853293113386) (lf 136904298930377))) (node (node (lf 104464276177038) (lf 15906726059) (lf 1134990677303492632) (lf 104464276177038)) (node (lf 434227) (lf 141303956185305) (lf 14496235528) (lf 434227)) (node (lf 128107668906183) (lf 3227925) (lf 1044943972181000218) (lf 128107668906183)) (node (lf 140202699612375) (lf 95668115193886) (lf 122059079008326) (lf 140202699612375))) (node (node (lf 57727649128485) (lf 131407411994799) (lf 8265105231896812109908) (lf 57727649128485)) (node (lf 9076653869361316282518) (lf 16980599021) (lf 9529720846) (lf 9076653869361316282518)) (node (lf 1835217) (lf 3244337) (lf 14898937888) (lf 1835217)) (node (lf 70925010280481) (lf 17046683692) (lf 14898937948) (lf 70925010280481)))) (node (node (node (lf 1294479) (lf 61029942616135) (lf 139654620758136) (lf 9445777909713082318918)) (node (lf 61026184060943) (lf 111225898279994892218925104) (lf 1466400) (lf 61026184060943)) (node (lf 17114325167) (lf 70927023611969) (lf 13959299092) (lf 17114325167)) (node (lf 66526426882133) (lf 3309929) (lf 1062968266563715108) (lf 66526426882133))) (node (node (lf 118759605084310) (lf 62129454227497) (lf 8265096191712208519192) (lf 118759605084310)) (node (lf 26941189365801) (lf 16712114357) (lf 129749619998728) (lf 26941189365801)) (node (lf 1646665) (lf 3211529) (lf 294938) (lf 1646665)) (node (lf 14967070931) (lf 105563317338136) (lf 114361021104176) (lf 14967070931))) (node (node (lf 53330676293657) (lf 1941613) (lf 8412670153098246389800) (lf 53330676293657)) (node (lf 134152768102578) (lf 9445854497302812229816) (lf 15838576648) (lf 134152768102578)) (node (lf 127557845983430) (lf 3195163) (lf 130849266434074) (lf 127557845983430)) (node (lf 53332690051161) (lf 109962437656616) (lf 13959397456) (lf 53332690051161))) (node (node (lf 101166882300070) (lf 139654017663150) (lf 1035953266137808996) (lf 101166882300070)) (node (lf 12953526441) (lf 1153060609606975724) (lf 118756785979406) (lf 12953526441)) (node (lf 1744981) (lf 3162439) (lf 17180917792) (lf 1744981)) (node (lf 141302345490641) (lf 123158187999296) (lf 17180917852) (lf 141302345490641))))))
set_option maxRecDepth 524288 in
private def p11571 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x110a09ac13503391a8e03d83b48d430494034406783d60494033430583fa0c1214ec29d0d3f07e40b74519804201cc3464029806a00a228ac51501221462165c2cb03791a7608080388a5f00dc018852e8d3705840c9813c8d33055c09d469781de03c40594273843e09ca34ac095010d1a4e056802086bb00c41cb802706b91a3600f868d004109ce04e827282ab08b40aa82268d23058c13442cf859e0b4409e468f84ae099a243c2a3055a086223bc2fb0489049e10f82870606121a07cc12701a9017607c805c887b11dc21e418f837e063a023c485008d19fe20f840706461082161c15502e907860f0867e842f0b0c13d4001842e0002098c14502611a3608e80b28d17064c0ab83a88d13000c32c468782a605d2342c049003d0b5603a8003001e0cf431b865481af052416a405d81ae017406e427984f2059206bc2b701ad046e08d80da858f0554163464d85f609a21bdc63f000e0dec16a463b80d618ea1c2c3850bf505ce1008172870b059c2f24271870a0e741384225841a08921cdc34d073607321dac005029219341da82d48747059c2fd438d80960e8c03241c9871a0e241ce8339039a07240248189004a04f404c821d04e91a0e05082cc8c9f001c31b837f0c9e0062051c0a3004104be0a380050316072c09741d983f605ca00bc37f0c6e001c33e801703120762340c15302e504c600281308ba707fc0b8447d83ea053401b847b88f605ba1a2c34502dd11ee1a28012837306e401d447980660f0a169c05105a511de0a681470ba110f62e981450bb90b36001843d003106be111813c803b001c00e41ad835a13540a485d0835b050c0a784d281bb0adc06e41a5859e0b3413d41a38006003a0cec19d034606b40d281a108f506b623c81ad08f9068e0d781a3034e11da0ecc04903b119fe18181cc8cfb001c097467b8062009c01483530c6e1222175c073044d0ba617482eb02c90b9e1288268848b0b9c1854183843e09140c183848cf30484186467782fa194233ac16304cd1946135826705d21942339c16304c90e3e0358334868b0d141c74305860a076a037c06b00dd0e860a383a08ce30e54029c053003d19be128830504f5006e04f801a81bb03e406e466d83261994113813c8ccb055c0c34397804e1992179c39705e5198e02781e30cc519ae002814905aa0ed432b466984e60e741a7465d8006195c19e86370cb9122602582d28747197c00d4395803e0e8c010435b86b60e5207bc05300aa03da1d1c11d07450e86244800503160e820cbc19702f9199e071805a8ccb0134021444d8096010c030c44d00c10ece02583b30085198e32c866180c2197e1b5834c8cbb012c00b465b804e00a232cc04f002d063e0c7817c801b00dc001800c8caf00c40064655813600621abc35706c1194e12a865184a60ad2327c1310132087413e458d86fa0d1c005448b82620dec31c43b784ae023219dc21506750e0e10682268397072c1cd8382876b0dfc19e43b386c60d3400b43b1804e010a043c06b010d0ea6110813687430cf41bf812e86fb000c2344045804e011216ac21f026102a6054802085a7000c00b42c98152008a163c221027506c610082d4834706c40d1418d8592063206ec2c705a5035e06b80dc86b70df41ad435186fa0d4219ac3b306690a861db82a0872f0edc1da433787520cda1c0c3a907010ce61d8839680030ce40004335866a000219bc337000108a61678228860f0b2c327410d859a0c1a06dc0db02190c36166830c86130b3418442dd85960b7216dc2cb05b50b7e16582de845b0b3c1164225859e0892113c2cf044d08ae167822a83330b440cc439b87420e6a1d1c0a701ed0e761ce83a2868b0df41a240a584b602940464489800a12221afc3b306bd122601b8147001911ce177830a86bb0d7401483b106a50e9e03d864c85430e9c150444b86ba112c031435580f600dc009434187660d52068c0d106820ea41bb435787520d5a226c35d08970ec41b2437583fe05da1b5c3a106d50dbe1b783b106e90d8e1d08362889308442c64379873a0de2223c25702c90c2e166830a8887005c21ec00d068f0d1c1d8833c820f0b2c0db8106875f0ea41a0405781ce038c02b43ad81de04aa083c24f020d0e7e078805686f70e041d4834a86b3014429e433b84260ad216ac15902e10b1608c812a817701c405d42c3823e09f2157c2c3016d0a9616682e7060d03ee1d783ac80db03ec16380d7056e01b416a80dd00bb0a941d5405980b203bc02e4229841a08a2152c3b706f5086e15780f681bf0b1405b40d982b205d205bc0d901bd02d605a80ed016d085e1d083588083085c152821a80770104073803a85c3038c0768082835711cc24483170915061e0c9813883070cec1cf4107820e0b82042c183054e061a040c08101ca02120cec1ab088611240ce844c8357068c223819f087d068e0d181ab0879111622c844b033e1112327c2bd05b519360a4863c8c97012c324c007002d191e03c800e8c8b09440b24643837e0ad2320c25104cd18fe0038469813e00621b8c46906e118f6002800e8c770274043437f87620dfa1b6c36d07660cfa31cc007003108d609082e7046918de1d883468c6b0ec41ae448586be11a61d98348846b0b340ea832b061508b6039822c846308c4242823f08d108c6118823508d5) (ReplayFast.packedGroup 6 0x8d628f84d50ae211d42f04233800e04c428f85710766151a007c25f001d04b616a85aa815f121c19781c3054e086203bc6c708e5003e05780a9001e08cc09684690c1202042e482910b2a01dc1f2423382621792106c3570761066611b82430465003e054800f025a08d40cc41bd84fe121c114830a833304c4096815d035a020422d80b189aa18ec2e780790b11003e00780a9015d003e0988295001e02be282813109fa1904128812d0331003e0028297015e1a4c00f80490162172431d800f0a2902c60a48608801f003c19f835f0762153a057c12d0c82094417382290582086410680ad04fa02bc0de80b0852f0204098812d02ba06b42df863b07bd0a5625c812d09aa1a4c00f81bd0992134404884cc846b19041288199833208a60768229042d06f6320825102ee09fc11a82e683331904128817704fe0b9c363847681ef07f416581bd05b203da0a2c2550885050e0bd8198826304c40a18144843b192c02582948263059c291854b0d76051426c8005062619ac36085f70bfa0cf41d7837f071604c40b48297043a17ec33785fe8cab0a6c1f244438382059212cc1c104b205921c4c1670bfa0a3c2e14145828a07d214ec0070ca905160b3829d0d760e242fc86bf0c82084c26c8145088518f6174840e888702a428082e70c820b04128863d0a46103c01884430bed0e2635d816d066a17f426c8501028a0e2435b85ff0c9a148c12b80310d0616ba1c4c3890c6e192c2a5429d82ce1a7c14e86ba8c8701d423e40ad815a0232207c1a50c86059214ec4d90b86163c0a2840f075e0e2c0e5829d0bfd1a7e35d81670b86163c2fe84d9051e0514207809d075e16bc1c582570d6e19342ff463d85ee0b9a1cfc1bf0675047608e839f01710dbe01a850c813b027403a809106dd0a5e14b869e8b8317042e181810a3511ce239848d0615103e0a2863c8483103c12084168d5b059c2fe468582ce16ba329c1670bed17be0b385c28b5305ac2f8458382ce17aa2a1c1670ba913ee0b385f889f3160c018853285a306d404242cb85a20b2a038c0710d7a02e2234c17702ea08040af40ab8156008221ec04d0a850fb60b3858e83f30fb40fc8469014216a20fcc4f9013a13ea0f8c1f10bbe07e42ba4141887a134c26b814109a917362f481670bfd172e03d8414875b039c1d6403f81d6038401f4483810a05f213fc27f045209ea0a5c14b09aa12060a885dc87db172c234850681870fcc1ec80c307d904661238224822f046408b802284ff09ec039827e88ff094413d44658bf611942c744698136027c2db446782d6152a169c0ab076d09960a7868480a309441324029804e00a2023c051008e0b4a1a3c347034511360df8164857f085415f826880b71b2402d4347868e00621b7c36f0b99105600181a3068e11a2209c25b0c9d0afe17b82b481fb0afc07e80b68757009c226436d827e05d20e6c303039907c60f881f30ae10c1e0eb8472846f08dc20b42398d5a01020d6c1ad04710be6079839483d315d40f485de8163007c05842f38232016a11dc14b0bc508e626e85d9028a178a11bc23b082508ce11c8414846308cc1188483046e1202014c18100510b6e003836c84cb0b6c18382bb04c90bb61068218856f0bb408640dd856e037417983aa85eb0bd432982f9042a09aa17ac26704d2085410982f488cb08442fc446384021a02224c4490bdd11863668578865f0ac415681c2847b0cbc102423784721192119c237047a118c1198466847b090411d847e846f090c11b823d08c11b362bd82110ad11b2e0ac82048d7b03b4071807e8cab026c043c6550122021a33ec0490761192612383828c7b01d431e463b80ea01ec2c94313809a0c4a0d5c3010355052e35e814a82ab01cc0aa45cd812218ea246c2ed02c9122e0fd817688eb00c433143998062110a1b6c27f04f6026410e848a86270e5c0f480618062018214cc153030d01be13d821708e50046008836d00dd0a561cc834885230a44304861105321722148c2950b8e0a442e64295852a0a4c30641ab862606ac24686ca86270c6418e831308e91236194831b06461232221c04f0885121602883b1090a192213bc27700e6089a0e5c2fb05cd062e0c581cb0cf91b2e18884048d93008408e801e8d8f073c0b246c58a4e06042f846c38096110a350c1f30d410dc635f84a4810f0dc404342cd829a00d41664647829e191a1b7c36f019903ee07d80dc8d83051432b46bf82ce12ba24bc031006e125a1d9c0270765052e26b814b09b91af60a7814d0bdd1a1603c8012844f083c1134271843e035c143830304e10cd634283350d77059c2ba43358d0a028c19a86b982ce136219ac33502ce148a19ac145000a195c19f81670b1e16bc0358335004e152a342c6850b15035e00280d6839b01340e683968d6f07e4146816e8d0b135400280a30b5601ac28f8547004e0cdc1b08685008500060138000876b01e41da46b582d615d2359c16b0bbd1ac60b585228d5f02140c083c2874705ac26c439986be0ec20fac169074507b60fa81ed0ae907361af839903991ab6134826b04a60862154c02b00b5086e154821a8203040406a46ab8006195a33bc0f101ca00f20c8c19102f9194613582fd0ca119d633a867685eb0bd415a46a982520352037c07900dd1a9e0ac81d88d4b08040bb44438006)) (q (ReplayFast.packedGroup 6 0x51e0a380370352163c0f782590a7d051e1138151028e00042de82c30b8d089e11380ae84ef05ac2bd423782d602d2113c0370002029c0d4814c83ef02d40cd803b0d5e05ba0f2c56701ae1562045c1f703de0792034c08f04ee022a00cc18102dd000611b8001032e05d409f80370006003419e83430c6e0dac0bb801903ba02641138068832f08dc0008037016a07bc12c814e8003059c11b80030aea15a428681970ad601ac29e80010051065e12b819704e7043c0474167846e066c01d816703e217ec121c6c5010a0f0a0b3c16b046e1ad429181670a9508ee19d8650846f066c26c803b010a131425d818108f107160c0802906b60712119c16b0709081e0f8820680df058c037412181ca04820b8c171001d08860bb800e841b05d4007412d825a099a0fcc099046507d62cd85a10b26049c2d241a9800601d42c64167806e197433d81a904b100d60fa803502cd052e0a5823a839315bc0a384c4806b00d40e441f5806a14ba0f4c035053d079601a8622837f00d425141ab806a129a0bdc03509f905be01a851e82db00d42ee4169806a12a20b3c0350979055e01a85e6829f00d42a3414d806a162a09cc0350a15034e26281510ae5030601a84d48177035405d80d2816b00d42ef40af806a15c2053c0350b7d027601a85e2810f00d42d540478ba200d60b480c10d72011c01a81f5010e05b40078597014e0a3c05e80b4810f029c04e80bd02da003c0fc85070b6e000c043409d814e0a3c04e4035808e029c05e8035010202bc05383ed02da003c356816d001e08dc04ec09d0d0900d6023816d0442029c05e816d001e00d428c8698806b0fb40538139051a05b4007814f029a00d20a7c5ad013a17ca01ac0a700ea05b40078685013a17cc0f2847b006a14a209cc16d001e029c332828d041a0fb403a809d048611f42be4047808e07d2057c29d0c11011e0578047014e05b4007814f0271011e12b8157011e04240b385f70a02148c023854a82730fb403a813882af029c0b6800f0cca09cc144813982ce140420a85fc815f1afc09c81bf015d053e0a784fa815f111c057868e8273111c0df8157027e04e40bd844704ae08fc0e14157837e111c167816d001e029c146827302ce17dc2fe857503d211f40b785eb0356055c2ff813902f60bd2146c16d001e02f41c441bf82da06fa144c14d0b0509ce053807507d9099605e863b01020f92121c6650be506fe1678145001e1a3c22382d3037e0cec1c1813a844f048c06941ed80620f220cac1450d1e0e7c22340a78bde059c26c816d014e003c0fa4131806200dc28840a782ce04c4132816702da0dc40b485fb0a46163c2fe8021014e0b3c0b68575006207b40ca8139027a04fc0ab82270bf219341ab824283db148c2ba803102da17ac042803b029a07b41e083c702c2080c1048137826e0bd2132c1670262059c13285010aea152c13985f70626148a139c0030aea152c244834b075e163c32386650bf109960b381690a0217f42fd85eb029a148c16680350d0602641db85ae84b3012c330848884870a241a2826483e313e401b81f081770b8405d4195832a064c02d424184ae19320f2c60503ca17ca11fc2f704d102d60fc80b4826304c42ea4237851e0a6c3054223806200dc2904221870a07d4359420d8ad6161432185ac840f12fc2768033098d07c601a850e83cf083401441c9806614bc27541af8ca61782086c2b7021a0bbc0b241ab851a079c18181c8818304c42a140b5816a0fea056c0c1054a02b20cbc25704d106161458272824303a40904137837e065a096c213057d048607882f88187094411b40c1824203041928329083903062018321080902fe06180c107ca02fc1fd40c7882e106c18884188183031c06083da815b02b40968329063a107a096c4170636106a090c419082e0c8c20040b1824211ca056c40108060c6420340778482090c11f8410807f06ac33f400f835e003c2e88645035e0944056822108fe085c0e5864105b20c1c03b82150d160a5c0df83a9030a00fc25b824b033902b60d784d5035e162c0d78137016202b40f8812d076e026416541f18c8a06bc09f813902f607c40c3834683e302bc0e182e90ce502b60f88251015907c60d7813706e2072c058808103e20b3c3228259037e04ec11182b505fa1a420f8c2070b5616fc048845d03e217a21a3c48104750b2e27e823380060d1a096c5bf025a13f209bc3710152190417382c10c8a06bc12882cb046e08cc111827b03ae04dc09f85470ae2197428f423389fa06be0d78232852f09440b281bf034a0a5a1abc1f10bfd06be128835702ca096435f82e705fa103c111827b03ae06ba1abc00f0596150a185c0310006198a16cc251044201ba165c6450396094432082e700de0bf41108223043104ee34d813a853b18ec32a405b80b6007a11ac1ef00660eaa119c543001f003c11980a9026213f400382e70c820b041b88251042618f409882350bbd011e0138046852f096419d864084fb013c1ac423784b2103a119c27d026216fc119823702620a5c2f084850a8d0a5e0078251026209640d28165037e129419d868f053a16aa14ac12503e6019213ec131046613f4098823709aa151c2df8005004e01d413e833f001600c42b8427d84a20e3c05685aa846f04c42c542338262147a007c233001d) (ReplayFast.packedGroup 6 0x6c12b827280970294019848b09b5006e08980ba800f001c0524003814a000c003c0d90065000e025803d009e006c001863f069e0d2c1ce8381000e015c02c80d7030a09042654059800e006c3004057800e013c01e801d013e006c02b862f03e604941c6856280af013c01e806f0005001e027803d003a000c31f834b07020d3c1ce8007013e00cc00880a5002a07ec02c80650516035c10f813304ea062418081db023a015c16280c309c5019602c804f007a027c00e860d012a15340f9838c80b30294027803d0006174c09f837b09ba000c00e804f007a02942e9813f06f618fc1a583af000e195c292400380660294001805908c6176202cc003007a013c04f801d00b2187c0f98125071a155a02cc0a500660a64001801b00660294343861a800700cc052800300b2118c00d85d680b3000c01e804f0516027c00e801b00b20df403d834f06f2033c092860680b3000c00d8033014a1a1c2724003807a013c04f801d00b2000c03284e903e604941c684c280cb029434380328007016401e804f0516027c00e800306fa01ec1a78379019e049429583b30aa50166052804f007a174c09f85cb014a00cc23184d28097013c01980a5009608040b58059036200f426f837d06960e0403280d70c11019601980a500ca1a0430e406589be00f401980a50136172a02cc16b0036180a025c16b009600f4027809f003a006c31881f3024a0e342b2404b809e00f401980a503f607643538681027e05ac02584f106f6139a025c01d007a0df41a5834d075e0e041b581e500960a5431983a70c41013e28d801d0a8a0ecc00184ce8037007402781e3038e00f400880150142027c00d834d06d60334038805907aa0f4c0628064819b01641eb40a1803a133c185851a807b004427080a50066028400e801103b204fc01e40a180220074294830b0c0900ce019801d014a00040ba813f09ae088c36140778382123200ec01d000215ca00ec16b0af6007434380a4803b15bc26280cd00ee029424585790aee035c1c38351014209f400e40a1813202841db856a819b036405240c383e6049423840a5818202bc0b780030766053a04ac579024a1832046c5130a6e0ed4296408b83d6073203bc0110af901be04f828b0c72087c334403580ee04640cc4019816a05b41198085003201bc0ad8141007602bc01a843a80df00640428371059e02bc0f7803500760234037808b026e080a046c085003210fa045c08b041210fa037c14b02c210ea005c14d008e01d4002800a80cf013c04a8688806700042a44017801e0e12008c011000200cc2a48521002e15cc111865d00de0eaa019c011001e019c000808d0bda148400b80330ae502360468010802f000426b84c50022003c00b81fb0d02134c260821d0975005e00084d70022003c052801702a6134a052c01104a2001c00b813f05b6136c26284d906021964027809583c60e6a046c00f04a205d40ac81530d4a0232037c1dd027e05c2033c1fb0441005e106801180220e1429380010be202e42bd80670c06076414c813f0bb61aac00b833c80cf0c2c2fd401180ce00440b780010916148200bc01703b2058c04a406781720004033816d0ae605d409f865d0a91019e008848b046d004635880b9000200442b985ed00670c2c2f540118172033406180030022019c2e285770c0200c403d829300160cf41a1836b0bee1a84303820102e61a0409f85d7006601ba033c0b9019a0044061806701c205ca008c0c30006038c2bb860102ea0294018813f0b2200442d840e3818605d4070c13f07321ad2066c6b10172030c00080cd0ae617b4069c36d0731033606c80c280cf05ac2e185f70aea019c2ff40c3835e02bc18580b480cf00c402786890cbe019a05cc3a309bd005e0fd8017013704fc0ec4095827e193a046c1bd0c8100ce04980328023084403c8095002101be20985b08067026c05c4001800200cc2be8197006601bc250849f0aea059c0468579032a0b1c2bb81c90ade077c13e818a811b00cc262806f0ad202942b6807504b6066c06981f9011901be0cb8033033615ac0b384c500de15b40618579058e15a40e482d48187131406982d50ad102e60668377075e068a037c25102ca05d40bb80b9093e190417382150426093412380c301aa0cb403740b984a205940ba817702be19041738135027a09ec10b832b060d01460c0850c806700cc00080510a52000405c82350cf613ba028c0010aa100ce0198251001e05940d2819b01c6113404281cb0c820b9c160803b00a204b407082df01de09ec123817480a30b9c320825102ca066c02880ef04f604d616082ec81df073c0d440e3833600cc00780e3007609440b28085026a081403782c702e209240a1819c81c700cc1288165033602140e5864105ce0814028806f01de00ec07141a983ae067209ac1cb006503be13f82290489038e09a8170817306042fe403d89c214a432e8550806700cc2fd8033033600ec1038242806708dc0b584d902ea04fc291865d0a95003604182308003000400684c48003003401e84bb013e000400a8032807b003400084ce806700cc13684d90336060404283f9078619dc05c80ef01c600f2006c001001a15d42b6837d06920d0428680290a79051e13b8574801b051c0d4837d06960ebc00641a9828e00dc00086c30a89))) (q (q (ReplayFast.packedGroup 6 0x8bc051844f084a0a0404180290592108c21e85ba8053039c333401b803e0002003c003005e00d41ba802903f61a9c00380190102010401983e3006e183401c801b0b4d00e61088598806f01041f083e303e61182014c003005e00a42d44035800600a41ba8019091600ec2b985f10be617d41118283079500ce31d85c700f2161a017c02f005200cc0ec85ea806705642f5402f805200bc14c8019007616042988627008211240f6402f805200bc09f81d90c2a18940a48018805f00642ea85f9005e000401985fd0d260dd400285fb0aea148c14885ff0b8616bc32b812500f6024c068403389b215d43358522805f001c00c85750a46175433585fc8053000400f8029003200dc1b74029833600ec0428177078600040e8816503a6000c02a8053005200bc05180a901f20004090821b04ba0aac1598394805f066c0e981ff010a00ec2e0802b058a040c01983c480570f2c1df80c9077100a60ff819b007600a41e6810702e900a60cd803b033e0f12012c57500a215ca003c0a900030004003401d85760bfa00dc2110c21006600180b8801f0c2402a800e800f00640034017823e11ca001c00304aa08fa008c679061a003e08f802280070004005800304a6094412b816300421b2400f8049001e016c18680e701d603c407a802d00561a5c0bb817502aa04f40088159090608ea008c1dd0106057c35480d5036a06dc09181130222005400d8011003a14a42a884e10c2600c400b401d804a00d4018804a80231814012801d0a6e14e41438010803b00c426d401b81aa048c00d860501aa048c26d80290062018c1b2837f005e0074317402f80f2035c2ce40298a6e01e4289401b803600a4025802f006b149429581270a3900be018806306ce0d941af8339072e07842a94029806a182a00dc4d9003600a42d180790c5500a60fa80790a6a022c316401b8aaa157c2ae82710ac100562bb85790afe15bc093857c801f000c000800b003e00841298251001e0b0c175813d03a605da007c0030002002c00f825102c6003c0bb8175091612cc0e9808502be05f425a823a801f002c00080210006094c128822d003e095c08d8163001e05dc0ba848b03aa074c0dc808502be05f400a849f094208ea00ac1dd003601f4126826b05e2005401484af096219c2014c0290ca2124c25581c5093500a624a84ad038a127200dc22f010a097c07c80d502260444135824b002a02f40148025003600740178457086e115417180dc805f07a413783a508a603ec21a401d804a00740634029806e00c424b84990ce1007600d826f0632114a00dc44508b210c40368438802b123c2488670802311bc235831108d9003e000825104ae1a3407980e9001e000400f817702ea09ac0e982fd05a219d2007c00104a2095c34680e5003e098c06f8375058a0452001c00b00060a9c158844d02ee05d4133826904320bec365400382ca00040e1801f03a205da000c01b000600a400e800f002a019401e82e705e2072c02b800103e607142458010802b00f4032800100260052014c01d009d003e0078058803b019401e801d0002000c00d8031005e077401c801506ea122c02b8011010a00ec0ba802903020714220834106420e4c09f81b280730d74045818100ae0804008402f82ee0072012c42b084e09bc214401982d6000a00bc397009a07ac225400b829e0304005817f015e05bc018865b06a618d433e8024801702bc060816f001606bc05a814f0027078c1cb804d00c1002e00c8013014e005c057816f001608dc1c280c10062051405380c102d20dc40a680750122063c1dc80870102111c12b808f0676043c339401382de02bc0608031003a028c0908025002607dc0b680a9066a007402383c300aa071c0d581bf06e2066c3328193030e19b409d80f7078a192410582ad061205e40c683c901b60f441c882b9077a0b941504013802600ea00bc16f015e030401880190776004e00e80130016199400b80a6804b007c00e400b802608dc0054017866a011a009c01d0026029c0298039020a0402009c03b02de0274060802f015e01ec00b8187027604fc0dc8013067e0d0c1af836b032600740a78027017a02d402186a1008a01242e68109004a076c182811f00e601a40594017813a030400e8047035a05743518157002e1a4c043809307e1002e1c280af005e05a41b8803b016a199400586a10b9a0bec033400b81820da41d7800a80cf00ec17a81fd05ae1a440c8869d0665000600084f480cb00042794059800204e202bc0010a11013e0008506807b000425c4033806610240d383c2806706840cf83cc803b00040bd401b800213da00ac0010a05004600084fe800f000428240038a020006000800309b1000600880150002000c29180d30149000600d800102ea0292000c001014a001c001815902a6122c31483b50c31000600180010bd5006e00185fc802b000c2ba40078b1e000e0528033091605ac00380030c05001e001801d000e0c2c0b58526800f000c0b584de8007029401e80330022122c3438007000605dc134826b04020adc11280150036012e26984dd024e138a00dc03d003a0c2c03383030a55005600e80a5000605dc0ba81b904d6001c11c82bd00660044245820104d20adc343803d0096023401883cf079a0f4418886068007001c0018011002a) (ReplayFast.packedGroup 5 0xfa418b83ea800b0c3c005800d003a006c00380050032005c01a801f0002000c01c80290552009c01680fd022a0224085816503860a9c16f82dd02b20024062803a805b002c003801b003a0c3c002802c803b003400e8003008d0076005830f0086000c1748113003a001c18780ac805b000401f40218042101c202831507fd00860108421064e1032010c317063e102a002c00505e5003600683f700420fbc18e83f2804300341fb830f005a040c1fa831907e50036005830f00030034000802102ed00b601e802c806300f40184025804a08dc1c28025804a00dc0bb80d9000e081201bc0250032010406c82c306ea00dc2fb85d5008b0e842f540418d6a012201dc00907d60c5c18d83e907ce0ba400e403782d60122015c2230055009601b8019002e18ec011803b04460214020802508c2117a01dc03b077100de3528019006e0112024c0190bf6012400b804701b2008c31d83d880931b14042803b03e20f0a023c017008e025c0498584808f005c2da80910b290116132801680030004086403386aa005a018c0ff0059000603b80008043073c0ea82790041005e018816b000600ca007c28b002d0006007800080871a4c0004005800a0eb201ec117000100e60558000806f001414840358d920002019c0050b9100c600285c2805f0014059402d800a04aa013c00500fd008e00280808043008c000401f80420002004c3bf07fa00241ee401780f6060c06b401585160992008c00501ca03b4095400d800202c400b8022800b00040548001001600140038003001a0064010801f00b60124016817703ba05d4018813d0bb604bc30140058016000c002800d000e180a002c003001605dc000800d0c1e007c0008049001605d400881c7001a048400286a501b206dc014810d045601040418015046214ec2b3808b0c650016000800d0032028c30b859f0b72156c299800500d6009c19b836107610046005800d0d0e17c2006c00b005e000412f812102ea05dc00380210152007c02d8031005200b409e80330022164c020800c802300040ba8177000e016c00f802d004202a4018813d006600a40dc8019045e0364102830f02521aa41268011006a04c42b44035806e017401a4011800202dc15782a3002100de228842f04c2115201ac42d0866098421b4033836e08f40af824f01a90046008833080630554107832f02c900be005802f0d620004010801f0132012434a837306c60ec4233402f8002028c28b8001014615ac003802f003216cc2a085b10b5e036402681e70b5900be000801900f20844117817502ee06e4051825f0242001c020856b005e00c428b402f8002)) (q (ReplayFast.packedGroup 3 0x118c005401186ea002a006c1b10015001600280ca80130b0c005400180160004004800d0c2217c416183750af6176c1d08602801b005c01280430c1e0054304400980161a940008610800b00140054007800217fa002c0050032002400380170006009401c8035003600a41548027001a18ec1dc805f07c20804111400d8032001400b8003004a00e40038009003600a401380350552048c0d8802a80130014000852b0bfe001c00c86070026154a002c003028d000600c800b000e005c187800d000a011c00e82e7000200f40088031005e02fa000c017061e002c000801d007e008410281b701b206ec011863b0012) (ReplayFast.packedGroup 2 0xc800102d6000c000825f002e001c2ea8025003e002c021858f013217ac2fe809700ea0a140028377075e00242fc8151006615d2001c003000e00442fb4003800617e4003800d008a15d2001c0170002097c1178149004a010c232800f0bf9000600180008017))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11571 : (runProg 5 (evenMask 217) (s11571,get4 s11571 0) p11571).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h34 h38 h70 h72 h86 h94 h98 h103 h110 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have u66 := (R (R (R (R u70 (R Z296 u69 69) 70) u72 72) u86 86) u102 102)
  have u78 := (R (R (R (R u70 (R Z297 u69 69) 70) u72 72) u86 86) u102 102)
  have u14 := (R u78 Z671 78)
  have u77 := (R u94 (R u78 (R u70 Z705 70) 78) 94)
  have u80 := (R u94 (R u78 (R u70 Z711 70) 78) 94)
  have u74 := (R u94 (R u78 (R u70 Z714 70) 78) 94)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u70 (R u66 (R u65 Z62 65) 66) 70)
  have u82 := (R u70 (R u66 (R u65 Z67 65) 66) 70)
  have good : Claims4 f s11571 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33),Z2478,(R (R (R Z4855 u8 8) u72 72) u120 120),(R (R Z7759 u34 34) u98 98)⟩,⟨(R (R Z1038 u68 68) u82 82),Z2860,Z5854,(R (R Z1038 u68 68) u82 82)⟩,⟨(R u91 Z1426 91),Z3211,(R (R (R Z7131 u34 34) u98 98) u110 110),(R u91 Z1426 91)⟩,⟨Z2130,Z3645,(R (R Z7468 u80 80) u110 110),Z2130⟩⟩,⟨⟨(R (R (R (R Z349 u67 67) u69 69) u72 72) u103 103),Z2626,(R (R Z4903 u8 8) u72 72),Z7795⟩,⟨Z1164,(R u57 Z2929 57),(R (R (R Z6312 u34 34) u80 80) u98 98),Z1164⟩,⟨(R u91 Z1598 91),Z3275,(R (R (R Z7250 u34 34) u74 74) u98 98),(R u91 Z1598 91)⟩,⟨Z2227,Z3823,(R (R Z7552 u82 82) u110 110),Z2227⟩⟩,⟨⟨(R (R (R Z617 u68 68) u74 74) u80 80),Z2662,(R Z5025 u120 120),(R (R (R Z617 u68 68) u74 74) u80 80)⟩,⟨Z1205,(R u121 Z2977 121),(R (R (R (R Z6769 u34 34) u68 68) u77 77) u98 98),Z1205⟩,⟨Z1823,Z3353,(R (R (R Z7322 u34 34) u77 77) u98 98),Z1823⟩,⟨(R u101 Z2316 101),(R (R Z4741 u8 8) u72 72),(R (R Z7645 u34 34) u98 98),(R u101 Z2316 101)⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z2766,Z5403,(R (R Z799 u8 8) u14 14)⟩,⟨(R u91 Z1378 91),Z3103,(R (R (R Z6846 u34 34) u68 68) u98 98),(R u91 Z1378 91)⟩,⟨(R (R Z1870 u68 68) u98 98),Z3445,(R (R Z7387 u77 77) u110 110),(R (R Z1870 u68 68) u98 98)⟩,⟨Z2438,(R (R Z4792 u8 8) u72 72),(R (R Z7743 u34 34) u98 98),Z2438⟩⟩⟩,⟨⟨⟨Z161,(R (R Z2487 u80 80) u110 110),(R (R Z4873 u8 8) u72 72),(R (R Z7763 u34 34) u98 98)⟩,⟨Z1083,Z2865,(R Z5869 u120 120),Z1083⟩,⟨Z1447,Z3259,(R (R Z7136 u34 34) u98 98),Z1447⟩,⟨Z2170,Z3689,(R Z7504 u82 82),Z2170⟩⟩,⟨⟨(R (R Z481 u2 2) u14 14),Z2644,(R Z4948 u120 120),(R Z7833 u110 110)⟩,⟨Z1184,(R u121 Z2935 121),(R (R Z6540 u34 34) u98 98),Z1184⟩,⟨(R u94 Z1647 94),Z3282,(R (R (R Z7255 u34 34) u74 74) u98 98),(R u94 Z1647 94)⟩,⟨Z2234,Z3854,(R (R Z7568 u34 34) u98 98),Z2234⟩⟩,⟨⟨Z724,Z2681,Z5033,Z724⟩,⟨Z1219,(R u57 (R u27 Z3015 27) 57),(R (R Z6803 u68 68) u82 82),Z1219⟩,⟨Z1828,Z3384,(R (R (R Z7355 u34 34) u77 77) u98 98),Z1828⟩,⟨(R (R Z2403 u39 39) u45 45),(R (R Z4745 u8 8) u72 72),(R (R Z7649 u34 34) u98 98),(R (R Z2403 u39 39) u45 45)⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),(R (R (R Z2803 u86 86) u102 102) u120 120),Z5409,(R (R Z803 u8 8) u14 14)⟩,⟨(R u91 Z1384 91),(R u121 Z3136 121),(R Z6855 u68 68),(R u91 Z1384 91)⟩,⟨(R u38 (R u37 Z1908 37) 38),Z3471,(R (R (R (R Z7401 u34 34) u80 80) u82 82) u98 98),(R u38 (R u37 Z1908 37) 38)⟩,⟨Z2444,(R (R Z4797 u8 8) u72 72),(R (R Z7747 u34 34) u98 98),Z2444⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z2554,(R (R Z4891 u8 8) u72 72),(R (R Z7767 u34 34) u98 98)⟩,⟨Z1096,Z2870,(R (R (R Z5992 u34 34) u68 68) u98 98),Z1096⟩,⟨(R u94 (R u78 Z1538 78) 94),Z3265,(R (R Z7208 u74 74) u82 82),(R u94 (R u78 Z1538 78) 94)⟩,⟨Z2200,Z3718,(R (R (R Z7526 u34 34) u82 82) u98 98),Z2200⟩⟩,⟨⟨Z576,Z2648,(R Z4965 u86 86),Z7847⟩,⟨Z1195,(R u121 Z2942 121),(R (R (R Z6548 u34 34) u98 98) u110 110),Z1195⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z3312 u120 120),(R (R Z7272 u74 74) u110 110),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2242,Z3866,(R (R Z7592 u34 34) u98 98),Z2242⟩⟩,⟨⟨Z739,(R u101 Z2729 101),Z5044,Z739⟩,⟨(R Z1227 u8 8),(R u121 (R u91 Z3041 91) 121),(R Z6826 u68 68),(R Z1227 u8 8)⟩,⟨Z1838,Z3390,(R (R (R Z7360 u34 34) u77 77) u98 98),Z1838⟩,⟨Z2412,(R (R Z4750 u8 8) u72 72),(R (R Z7733 u34 34) u98 98),Z2412⟩⟩,⟨⟨(R u91 Z967 91),(R (R Z2827 u39 39) u53 53),Z5535,(R u91 Z967 91)⟩,⟨(R u91 Z1390 91),Z3158,(R Z6878 u68 68),(R u91 Z1390 91)⟩,⟨(R (R (R Z2058 u102 102) u103 103) u120 120),Z3519,(R (R (R Z7445 u34 34) u80 80) u98 98),(R (R (R Z2058 u102 102) u103 103) u120 120)⟩,⟨Z2449,(R (R (R Z4803 u8 8) u72 72) u86 86),(R (R Z7751 u34 34) u98 98),Z2449⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R (R Z2591 u82 82) u98 98),(R (R (R Z4899 u8 8) u72 72) u120 120),(R Z7782 u110 110)⟩,⟨Z1148,Z2877,(R Z6208 u74 74),Z1148⟩,⟨(R u91 Z1585 91),Z3269,(R Z7224 u74 74),(R u91 Z1585 91)⟩,⟨Z2217,Z3752,(R (R (R Z7530 u34 34) u82 82) u98 98),Z2217⟩⟩,⟨⟨(R (R (R Z612 u68 68) u74 74) u80 80),Z2654,Z4990,(R (R (R Z612 u68 68) u74 74) u80 80)⟩,⟨Z1199,(R u57 Z2954 57),(R (R (R Z6738 u34 34) u68 68) u98 98),Z1199⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),Z3323,(R Z7286 u74 74),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩,⟨Z2267,(R (R Z4735 u8 8) u72 72),Z7615,Z2267⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R u101 Z2740 101),Z5055,(R (R Z772 u77 77) u80 80)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z3097,(R (R (R (R Z6842 u34 34) u68 68) u98 98) u110 110),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z1861,Z3417,(R Z7367 u77 77),Z1861⟩,⟨(R Z2430 u103 103),(R (R (R Z4784 u8 8) u72 72) u86 86),(R (R Z7737 u34 34) u98 98),(R Z2430 u103 103)⟩⟩,⟨⟨Z1005,Z2847,Z5793,Z1005⟩,⟨(R u27 Z1398 27),Z3195,(R (R Z7097 u34 34) u98 98),(R u27 Z1398 27)⟩,⟨(R u57 Z2067 57),Z3550,(R (R (R Z7449 u34 34) u80 80) u98 98),(R u57 Z2067 57)⟩,⟨Z2455,(R (R Z4817 u8 8) u72 72),(R (R (R Z7755 u34 34) u98 98) u110 110),Z2455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z2483 u80 80) u110 110),(R (R Z4856 u8 8) u72 72),(R (R Z7760 u34 34) u98 98)⟩,⟨(R (R Z1039 u68 68) u82 82),Z2861,(R Z5857 u120 120),(R (R Z1039 u68 68) u82 82)⟩,⟨(R u91 Z1427 91),Z3219,(R (R Z7132 u34 34) u98 98),(R u91 Z1427 91)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u110 110),Z3647,(R Z7471 u80 80),(R (R (R Z2165 u74 74) u98 98) u110 110)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z2632,Z4931,(R Z7807 u110 110)⟩,⟨Z1177,(R u121 Z2931 121),(R (R Z6537 u34 34) u98 98),Z1177⟩,⟨Z1606,Z3277,(R (R (R (R Z7251 u34 34) u74 74) u98 98) u110 110),Z1606⟩,⟨Z2229,Z3824,(R (R Z7555 u82 82) u110 110),Z2229⟩⟩,⟨⟨(R (R (R Z640 u5 5) u14 14) u45 45),Z2665,Z5026,(R (R (R Z640 u5 5) u14 14) u45 45)⟩,⟨Z1208,(R u121 Z2979 121),(R (R Z6770 u68 68) u77 77),Z1208⟩,⟨Z1824,Z3355,(R Z7330 u77 77),Z1824⟩,⟨(R (R Z2325 u77 77) u110 110),(R (R Z4742 u8 8) u72 72),(R (R (R Z7646 u34 34) u98 98) u110 110),(R (R Z2325 u77 77) u110 110)⟩⟩,⟨⟨(R Z800 u14 14),Z2784,(R Z5404 u120 120),(R Z800 u14 14)⟩,⟨(R u91 Z1379 91),(R u57 Z3106 57),(R (R (R Z6847 u34 34) u68 68) u98 98),(R u91 Z1379 91)⟩,⟨(R u101 Z1901 101),Z3446,(R Z7388 u77 77),(R u101 Z1901 101)⟩,⟨Z2439,(R (R Z4793 u8 8) u72 72),(R (R Z7744 u34 34) u98 98),Z2439⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z2488,(R (R Z4887 u8 8) u72 72),(R (R Z7764 u34 34) u98 98)⟩,⟨(R (R (R Z1089 u69 69) u81 81) u86 86),Z2866,(R Z5870 u120 120),(R (R (R Z1089 u69 69) u81 81) u86 86)⟩,⟨(R u94 Z1482 94),Z3260,Z7150,(R u94 Z1482 94)⟩,⟨Z2175,Z3691,(R (R (R Z7523 u34 34) u82 82) u98 98),Z2175⟩⟩,⟨⟨(R u91 Z544 91),Z2645,Z4951,(R Z7838 u110 110)⟩,⟨Z1186,(R u121 Z2936 121),(R (R Z6542 u34 34) u98 98),Z1186⟩,⟨(R Z1657 u80 80),Z3293,(R (R (R Z7256 u34 34) u74 74) u98 98),(R Z1657 u80 80)⟩,⟨Z2235,Z3859,(R (R Z7589 u34 34) u98 98),Z2235⟩⟩,⟨⟨Z726,Z2687,Z5035,Z726⟩,⟨Z1223,(R u121 (R u91 Z3029 91) 121),(R Z6813 u68 68),Z1223⟩,⟨Z1835,Z3385,(R (R (R (R Z7356 u34 34) u77 77) u98 98) u110 110),Z1835⟩,⟨(R (R Z2404 u39 39) u45 45),(R (R (R Z4747 u8 8) u72 72) u120 120),(R (R Z7650 u34 34) u98 98),(R (R Z2404 u39 39) u45 45)⟩⟩,⟨⟨(R u1 Z836 1),(R (R (R Z2805 u86 86) u102 102) u120 120),(R Z5412 u120 120),(R u1 Z836 1)⟩,⟨(R u91 Z1385 91),(R u121 Z3137 121),(R Z6856 u68 68),(R u91 Z1385 91)⟩,⟨(R u38 (R u37 Z1913 37) 38),Z3472,(R (R (R Z7413 u34 34) u80 80) u98 98),(R u38 (R u37 Z1913 37) 38)⟩,⟨Z2445,(R (R Z4798 u8 8) u72 72),(R (R (R Z7748 u34 34) u98 98) u110 110),Z2445⟩⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),Z2568,(R (R (R Z4894 u8 8) u72 72) u120 120),(R (R Z7768 u34 34) u98 98)⟩,⟨Z1099,Z2872,(R (R (R Z6194 u34 34) u74 74) u98 98),Z1099⟩,⟨(R u94 (R u78 Z1542 78) 94),Z3266,(R (R Z7210 u74 74) u82 82),(R u94 (R u78 Z1542 78) 94)⟩,⟨Z2201,Z3726,(R (R (R Z7527 u34 34) u82 82) u98 98),Z2201⟩⟩,⟨⟨Z578,Z2649,Z4985,Z7850⟩,⟨Z1196,(R u121 Z2943 121),(R (R Z6562 u34 34) u98 98),Z1196⟩,⟨(R (R Z1791 u33 33) u39 39),(R Z3316 u120 120),(R Z7275 u74 74),(R (R Z1791 u33 33) u39 39)⟩,⟨Z2249,Z3868,(R (R Z7593 u34 34) u98 98),Z2249⟩⟩,⟨⟨Z768,(R u101 Z2732 101),Z5048,Z768⟩,⟨(R (R (R Z1251 u72 72) u86 86) u120 120),Z3074,(R (R (R Z6839 u34 34) u68 68) u98 98),(R (R (R Z1251 u72 72) u86 86) u120 120)⟩,⟨Z1849,Z3412,(R (R (R Z7361 u34 34) u77 77) u98 98),Z1849⟩,⟨Z2415,(R (R Z4768 u8 8) u72 72),(R (R Z7734 u34 34) u98 98),Z2415⟩⟩,⟨⟨(R u91 Z980 91),(R (R Z2829 u39 39) u53 53),(R Z5747 u120 120),(R u91 Z980 91)⟩,⟨(R u91 Z1391 91),(R Z3180 u30 30),(R (R (R Z7043 u34 34) u74 74) u98 98),(R u91 Z1391 91)⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z3522,(R (R (R Z7446 u34 34) u80 80) u98 98),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨Z2451,(R (R (R (R Z4809 u8 8) u72 72) u86 86) u120 120),(R (R Z7752 u34 34) u98 98),Z2451⟩⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R (R Z2593 u82 82) u98 98),(R (R (R Z4900 u8 8) u72 72) u120 120),Z7787⟩,⟨Z1151,Z2878,(R (R (R Z6254 u34 34) u77 77) u98 98),Z1151⟩,⟨(R u91 Z1590 91),Z3271,(R (R (R Z7228 u34 34) u74 74) u98 98),(R u91 Z1590 91)⟩,⟨Z2223,Z3754,(R (R Z7533 u82 82) u110 110),Z2223⟩⟩,⟨⟨(R (R (R Z613 u68 68) u74 74) u80 80),Z2656,Z5012,(R (R (R Z613 u68 68) u74 74) u80 80)⟩,⟨Z1200,(R u121 Z2973 121),(R (R (R (R Z6754 u34 34) u68 68) u74 74) u98 98),Z1200⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),Z3326,(R Z7287 u74 74),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩,⟨Z2268,(R (R (R Z4736 u8 8) u72 72) u86 86),Z7625,Z2268⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R u101 Z2742 101),(R Z5317 u86 86),(R (R Z773 u77 77) u80 80)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z3099,(R (R (R Z6843 u34 34) u68 68) u98 98),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z1866 u68 68) u98 98),Z3420,(R Z7380 u77 77),(R (R Z1866 u68 68) u98 98)⟩,⟨(R Z2433 u103 103),(R (R Z4785 u8 8) u72 72),(R (R Z7738 u34 34) u98 98),(R Z2433 u103 103)⟩⟩,⟨⟨Z1008,(R (R Z2853 u103 103) u120 120),Z5799,Z1008⟩,⟨(R u27 Z1403 27),(R u94 Z3199 94),(R (R Z7108 u34 34) u98 98),(R u27 Z1403 27)⟩,⟨(R u121 Z2102 121),Z3564,(R (R (R Z7450 u34 34) u80 80) u98 98),(R u121 Z2102 121)⟩,⟨Z2466,(R (R (R Z4822 u8 8) u72 72) u120 120),(R (R (R Z7756 u34 34) u98 98) u110 110),Z2466⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R (R Z2484 u80 80) u110 110),(R (R Z4857 u8 8) u72 72),(R (R Z7761 u34 34) u98 98)⟩,⟨(R (R Z1041 u68 68) u82 82),Z2863,(R Z5863 u120 120),(R (R Z1041 u68 68) u82 82)⟩,⟨(R u91 Z1428 91),Z3245,(R (R Z7134 u34 34) u98 98),(R u91 Z1428 91)⟩,⟨(R (R Z2166 u74 74) u110 110),Z3649,(R (R (R Z7491 u34 34) u82 82) u98 98),(R (R Z2166 u74 74) u110 110)⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u103 103),Z2641,Z4946,(R Z7819 u110 110)⟩,⟨Z1178,(R u121 Z2932 121),(R (R Z6538 u34 34) u98 98),Z1178⟩,⟨Z1626,Z3279,(R (R (R Z7253 u34 34) u74 74) u98 98),Z1626⟩,⟨Z2230,Z3828,(R (R Z7556 u82 82) u110 110),Z2230⟩⟩,⟨⟨(R (R (R Z643 u5 5) u14 14) u45 45),Z2670,Z5028,(R (R (R Z643 u5 5) u14 14) u45 45)⟩,⟨Z1212,(R u121 Z2981 121),(R (R (R (R Z6783 u34 34) u68 68) u80 80) u98 98),Z1212⟩,⟨Z1825,Z3359,(R (R (R Z7333 u34 34) u77 77) u98 98),Z1825⟩,⟨(R (R Z2352 u14 14) u45 45),(R (R Z4743 u8 8) u72 72),(R (R Z7647 u34 34) u98 98),(R (R Z2352 u14 14) u45 45)⟩⟩,⟨⟨(R (R Z801 u8 8) u14 14),(R (R Z2800 u102 102) u120 120),Z5405,(R (R Z801 u8 8) u14 14)⟩,⟨(R u91 Z1380 91),(R u57 Z3118 57),(R Z6851 u68 68),(R u91 Z1380 91)⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),Z3469,(R Z7389 u77 77),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,⟨Z2440,(R (R (R Z4795 u8 8) u72 72) u120 120),(R (R Z7745 u34 34) u98 98),Z2440⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),(R u121 Z2516 121),(R (R Z4888 u8 8) u72 72),(R (R Z7765 u34 34) u98 98)⟩,⟨(R (R (R Z1091 u69 69) u81 81) u86 86),Z2867,(R Z5871 u120 120),(R (R (R Z1091 u69 69) u81 81) u86 86)⟩,⟨(R Z1499 u77 77),Z3263,(R (R (R (R Z7192 u34 34) u74 74) u80 80) u98 98),(R Z1499 u77 77)⟩,⟨Z2191,Z3694,(R (R (R Z7524 u34 34) u82 82) u98 98),Z2191⟩⟩,⟨⟨(R u91 Z557 91),Z2646,(R Z4953 u86 86),(R Z7839 u110 110)⟩,⟨Z1190,(R u121 Z2939 121),(R (R Z6544 u34 34) u98 98),Z1190⟩,⟨Z1765,Z3306,(R Z7260 u74 74),Z1765⟩,⟨Z2236,Z3860,(R (R Z7590 u34 34) u98 98),Z2236⟩⟩,⟨⟨Z728,Z2689,Z5039,Z728⟩,⟨(R Z1224 u8 8),(R u121 (R u91 Z3038 91) 121),(R Z6815 u68 68),(R Z1224 u8 8)⟩,⟨Z1836,Z3386,(R (R (R Z7358 u34 34) u77 77) u98 98),Z1836⟩,⟨(R (R Z2406 u39 39) u45 45),(R (R Z4748 u8 8) u72 72),(R (R Z7651 u34 34) u98 98),(R (R Z2406 u39 39) u45 45)⟩⟩,⟨⟨Z894,Z2806,(R Z5413 u120 120),Z894⟩,⟨(R u91 Z1387 91),(R u121 Z3142 121),(R Z6866 u68 68),(R u91 Z1387 91)⟩,⟨Z2011,Z3489,(R (R (R Z7424 u34 34) u80 80) u98 98),Z2011⟩,⟨Z2446,(R (R (R Z4799 u8 8) u72 72) u86 86),(R (R Z7749 u34 34) u98 98),Z2446⟩⟩⟩,⟨⟨⟨Z300,Z2578,(R (R Z4895 u8 8) u72 72),(R Z7776 u110 110)⟩,⟨Z1102,Z2874,(R (R (R Z6196 u34 34) u74 74) u98 98),Z1102⟩,⟨(R u94 (R Z1548 u86 86) 94),Z3267,(R (R Z7212 u74 74) u82 82),(R u94 (R Z1548 u86 86) 94)⟩,⟨Z2205,Z3749,(R (R (R Z7528 u34 34) u82 82) u98 98),Z2205⟩⟩,⟨⟨Z580,Z2651,Z4986,Z580⟩,⟨Z1197,(R u121 Z2945 121),(R (R Z6564 u34 34) u98 98),Z1197⟩,⟨Z1799,Z3319,(R (R Z7279 u74 74) u110 110),Z1799⟩,⟨Z2260,Z3874,(R (R Z7594 u34 34) u98 98),Z2260⟩⟩,⟨⟨Z770,(R u101 Z2734 101),(R Z5051 u120 120),Z770⟩,⟨(R (R (R Z1253 u72 72) u86 86) u120 120),Z3076,(R (R (R Z6840 u34 34) u68 68) u98 98),(R (R (R Z1253 u72 72) u86 86) u120 120)⟩,⟨Z1850,Z3413,(R (R Z7364 u77 77) u110 110),Z1850⟩,⟨Z2418,(R (R (R Z4769 u8 8) u72 72) u86 86),(R (R (R Z7735 u34 34) u98 98) u110 110),Z2418⟩⟩,⟨⟨Z1001,(R Z2831 u39 39),Z5750,Z1001⟩,⟨(R u91 Z1392 91),Z3186,(R (R (R Z7058 u34 34) u77 77) u98 98),(R u91 Z1392 91)⟩,⟨(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),Z3545,(R (R (R (R Z7447 u34 34) u80 80) u98 98) u110 110),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120)⟩,⟨Z2453,(R (R (R Z4810 u8 8) u72 72) u86 86),(R (R Z7753 u34 34) u98 98),Z2453⟩⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),Z2594,(R (R Z4901 u8 8) u72 72),Z7791⟩,⟨Z1152,Z2879,(R (R (R Z6256 u34 34) u77 77) u98 98),Z1152⟩,⟨(R u91 Z1596 91),Z3273,(R (R (R Z7248 u34 34) u74 74) u98 98),(R u91 Z1596 91)⟩,⟨Z2224,Z3756,(R Z7534 u82 82),Z2224⟩⟩,⟨⟨(R (R Z614 u74 74) u80 80),Z2658,Z5021,(R (R Z614 u74 74) u80 80)⟩,⟨Z1201,(R u121 Z2974 121),(R (R Z6756 u68 68) u74 74),Z1201⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z3351,(R (R (R (R Z7297 u34 34) u77 77) u80 80) u98 98),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,⟨Z2272,(R (R Z4739 u8 8) u72 72),(R (R Z7643 u34 34) u98 98),Z2272⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z2748,(R Z5320 u86 86),(R (R Z774 u77 77) u80 80)⟩,⟨(R Z1329 u30 30),Z3100,(R (R (R Z6844 u34 34) u68 68) u98 98),(R Z1329 u30 30)⟩,⟨(R (R Z1867 u68 68) u98 98),Z3441,(R (R Z7384 u77 77) u110 110),(R (R Z1867 u68 68) u98 98)⟩,⟨Z2435,(R (R Z4788 u8 8) u72 72),(R (R Z7741 u34 34) u98 98),Z2435⟩⟩,⟨⟨Z1033,(R (R Z2855 u103 103) u120 120),Z5820,Z1033⟩,⟨(R u91 Z1424 91),(R u94 Z3202 94),(R (R Z7129 u34 34) u98 98),(R u91 Z1424 91)⟩,⟨(R (R Z2112 u73 73) u97 97),Z3613,(R (R (R Z7451 u34 34) u80 80) u98 98),(R (R Z2112 u73 73) u97 97)⟩,⟨Z2467,(R (R Z4849 u8 8) u72 72),(R (R (R Z7757 u34 34) u98 98) u110 110),Z2467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z2485 u80 80) u110 110),(R (R Z4858 u8 8) u72 72),(R (R Z7762 u34 34) u98 98)⟩,⟨(R (R Z1065 u5 5) u53 53),Z2864,(R Z5865 u120 120),(R (R Z1065 u5 5) u53 53)⟩,⟨(R u91 Z1429 91),Z3258,(R (R Z7135 u34 34) u98 98),(R u91 Z1429 91)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u110 110),Z3651,(R (R (R Z7502 u34 34) u82 82) u98 98),(R (R (R Z2169 u74 74) u98 98) u110 110)⟩⟩,⟨⟨(R u1 Z411 1),Z2642,Z4947,(R Z7820 u110 110)⟩,⟨Z1180,(R u121 Z2933 121),(R (R Z6539 u34 34) u98 98),Z1180⟩,⟨(R u94 Z1643 94),Z3280,(R (R (R Z7254 u34 34) u74 74) u98 98),(R u94 Z1643 94)⟩,⟨Z2233,Z3835,(R Z7565 u82 82),Z2233⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z2676,Z5029,(R (R Z644 u5 5) u45 45)⟩,⟨Z1214,(R u57 (R u27 Z3003 27) 57),(R (R Z6790 u68 68) u80 80),Z1214⟩,⟨Z1827,Z3382,(R (R (R Z7354 u34 34) u77 77) u98 98),Z1827⟩,⟨Z2382,(R (R Z4744 u8 8) u72 72),(R (R Z7648 u34 34) u98 98),Z2382⟩⟩,⟨⟨(R Z802 u8 8),(R (R (R Z2802 u86 86) u102 102) u120 120),(R Z5408 u120 120),(R Z802 u8 8)⟩,⟨(R u91 Z1381 91),(R u121 Z3132 121),(R Z6853 u68 68),(R u91 Z1381 91)⟩,⟨(R u38 (R u37 Z1907 37) 38),Z3470,(R Z7392 u77 77),(R u38 (R u37 Z1907 37) 38)⟩,⟨Z2443,(R (R Z4796 u8 8) u72 72),(R (R Z7746 u34 34) u98 98),Z2443⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),(R u121 Z2525 121),(R (R (R Z4890 u8 8) u72 72) u120 120),(R (R Z7766 u34 34) u98 98)⟩,⟨(R (R (R Z1093 u69 69) u81 81) u86 86),Z2869,(R (R (R Z5990 u34 34) u68 68) u98 98),(R (R (R Z1093 u69 69) u81 81) u86 86)⟩,⟨(R u94 (R u78 Z1536 78) 94),Z3264,(R (R Z7199 u74 74) u80 80),(R u94 (R u78 Z1536 78) 94)⟩,⟨Z2197,Z3696,(R (R (R (R Z7525 u34 34) u82 82) u98 98) u110 110),Z2197⟩⟩,⟨⟨Z565,Z2647,(R Z4963 u86 86),Z7845⟩,⟨Z1193,(R u121 Z2941 121),(R (R (R Z6546 u34 34) u98 98) u110 110),Z1193⟩,⟨(R (R Z1787 u33 33) u39 39),Z3309,(R Z7265 u74 74),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2239,Z3861,(R (R (R Z7591 u34 34) u98 98) u110 110),Z2239⟩⟩,⟨⟨Z733,Z2693,(R Z5043 u120 120),Z733⟩,⟨(R Z1226 u8 8),(R u121 (R u91 Z3040 91) 121),(R (R (R Z6819 u34 34) u68 68) u98 98),(R Z1226 u8 8)⟩,⟨Z1837,Z3388,(R (R (R Z7359 u34 34) u77 77) u98 98),Z1837⟩,⟨Z2411,(R (R Z4749 u8 8) u72 72),Z7663,Z2411⟩⟩,⟨⟨(R Z906 u2 2),Z2811,(R Z5414 u120 120),(R Z906 u2 2)⟩,⟨(R u91 Z1388 91),(R u121 Z3143 121),(R (R Z6872 u68 68) u110 110),(R u91 Z1388 91)⟩,⟨(R (R Z2036 u8 8) u39 39),Z3517,(R (R (R Z7444 u34 34) u80 80) u98 98),(R (R Z2036 u8 8) u39 39)⟩,⟨Z2448,(R (R (R Z4802 u8 8) u72 72) u86 86),(R (R Z7750 u34 34) u98 98),Z2448⟩⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R (R Z2590 u82 82) u98 98),(R (R (R Z4898 u8 8) u72 72) u120 120),Z7779⟩,⟨Z1108,Z2876,(R Z6206 u74 74),Z1108⟩,⟨(R u91 Z1584 91),Z3268,(R (R (R Z7217 u34 34) u74 74) u98 98),(R u91 Z1584 91)⟩,⟨Z2207,Z3750,(R (R (R Z7529 u34 34) u82 82) u98 98),Z2207⟩⟩,⟨⟨Z583,Z2652,(R Z4987 u120 120),Z583⟩,⟨Z1198,(R u57 Z2950 57),Z6602,Z1198⟩,⟨(R (R Z1812 u97 97) u103 103),Z3321,(R Z7283 u74 74),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2266,Z3875,(R (R Z7595 u34 34) u98 98),Z2266⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R u101 Z2736 101),(R Z5052 u120 120),(R (R Z771 u77 77) u80 80)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z3095,(R (R (R Z6841 u34 34) u68 68) u98 98),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z1852,Z3415,(R Z7366 u77 77),Z1852⟩,⟨Z2420,(R (R Z4770 u8 8) u72 72),(R (R Z7736 u34 34) u98 98),Z2420⟩⟩,⟨⟨Z1002,Z2845,Z5789,Z1002⟩,⟨(R u91 Z1393 91),(R u94 Z3193 94),(R (R (R Z7072 u34 34) u80 80) u98 98),(R u91 Z1393 91)⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),Z3547,(R (R (R Z7448 u34 34) u80 80) u98 98),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120)⟩,⟨Z2454,(R (R (R Z4812 u8 8) u72 72) u86 86),(R (R (R Z7754 u34 34) u98 98) u110 110),Z2454⟩⟩⟩,⟨⟨⟨(R (R (R (R Z348 u67 67) u69 69) u72 72) u103 103),Z2600,(R (R Z4902 u8 8) u72 72),Z7793⟩,⟨Z1158,Z2885,(R (R (R Z6310 u34 34) u80 80) u98 98),Z1158⟩,⟨(R u91 Z1597 91),Z3274,(R (R (R Z7249 u34 34) u74 74) u98 98),(R u91 Z1597 91)⟩,⟨Z2226,Z3799,(R Z7549 u82 82),Z2226⟩⟩,⟨⟨(R (R Z615 u68 68) u74 74),Z2660,Z5022,(R (R Z615 u68 68) u74 74)⟩,⟨Z1202,(R u121 Z2976 121),(R (R Z6761 u68 68) u74 74),Z1202⟩,⟨Z1818,Z3352,(R (R (R (R Z7310 u34 34) u77 77) u82 82) u98 98),Z1818⟩,⟨(R u101 Z2313 101),(R (R Z4740 u8 8) u72 72),(R (R Z7644 u34 34) u98 98),(R u101 Z2313 101)⟩⟩,⟨⟨Z796,Z2753,Z5384,Z796⟩,⟨(R (R Z1357 u74 74) u82 82),Z3101,(R (R (R Z6845 u34 34) u68 68) u98 98),(R (R Z1357 u74 74) u82 82)⟩,⟨(R (R Z1868 u68 68) u98 98),Z3443,(R (R Z7386 u77 77) u110 110),(R (R Z1868 u68 68) u98 98)⟩,⟨Z2436,(R (R Z4789 u8 8) u72 72),(R (R (R Z7742 u34 34) u98 98) u110 110),Z2436⟩⟩,⟨⟨(R (R Z1036 u68 68) u82 82),(R (R Z2856 u103 103) u120 120),(R Z5853 u120 120),(R (R Z1036 u68 68) u82 82)⟩,⟨(R u91 Z1425 91),(R Z3205 u110 110),(R (R Z7130 u34 34) u98 98),(R u91 Z1425 91)⟩,⟨Z2117,Z3642,(R (R (R Z7452 u34 34) u80 80) u98 98),Z2117⟩,⟨Z2469,(R (R Z4852 u8 8) u72 72),(R (R (R Z7758 u34 34) u98 98) u110 110),Z2469⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11571 ok11571)
