import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s27330 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 57349) (lf 57349)) (node (lf 106113677861009) (lf 7084333445201925619756) (lf 106113677861009) (lf 106113677861009)) (node (lf 9298023808194401632412) (lf 6493947549655459119124) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 141303419363561)) (node (node (lf 11745239183) (lf 783712106733486108) (lf 11745239183) (lf 11745239183)) (node (lf 12550774947) (lf 806232304161914900) (lf 12550774947) (lf 12550774947)) (node (lf 1958097) (lf 6936714446720102334490) (lf 1958097) (lf 1958097)) (lf 8523833403)) (node (node (lf 2214797335) (lf 8264843990133075312664) (lf 2214797335) (lf 2214797335)) (node (lf 62126769446953) (lf 15570878583) (lf 62126769446953) (lf 62126769446953)) (node (lf 12839366271999406669852) (lf 1071971071261786144) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304359002305)) (node (node (lf 121506840682637) (lf 9150341751067296202780) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362543145) (lf 8781650055176219508748) (lf 4362543145) (lf 4362543145)) (node (lf 15638241507) (lf 1071965575582695484) (lf 15638241507) (lf 15638241507)) (lf 3457321))) (node (node (node (lf 1204359) (lf 3277185) (lf 1204359) (lf 1204359)) (node (lf 1859747) (lf 9371909865326282195008) (lf 1859747) (lf 1859747)) (node (lf 12819325087) (lf 8781370836397368541204) (lf 12819325087) (lf 12819325087)) (lf 9445818464106941382832)) (node (node (lf 936845490254913676) (lf 963857191340261406) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 59927477723149) (lf 990890334647713818) (lf 59927477723149) (lf 59927477723149)) (node (lf 6241820755) (lf 990900780008177690) (lf 6241820755) (lf 6241820755)) (lf 139105067180253)) (node (node (lf 32437673631771) (lf 7822176175558769311768) (lf 32437673631771) (lf 32437673631771)) (node (lf 8855234388183685070992) (lf 999920075568562268) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 69825498701911) (lf 8707709969688055742500) (lf 69825498701911) (lf 69825498701911)) (lf 9482770504547611443392)) (node (node (lf 52229017165839) (lf 9371981903129110954012) (lf 52229017165839) (lf 52229017165839)) (node (lf 11585104751532957909018) (lf 936833394418073614) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 128108608643271) (lf 130855843971182) (lf 128108608643271) (lf 128108608643271)) (lf 3440955))) (node (node (node (lf 1351813) (lf 1008893184392585246) (lf 1351813) (lf 1351813)) (node (lf 8412526040113757855906) (lf 9372026976508780085344) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 96718788228421268019740704) (lf 1044938477575569428) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 9224480056518695862450)) (node (node (lf 83418980840616371454885892) (lf 1135006071808557108) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 130304007577741) (lf 1112485875990003748) (lf 130304007577741) (lf 130304007577741)) (node (lf 1108003719927611542) (lf 8781650062872800903194) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 9445872510601273245884)) (node (node (lf 33537319477275) (lf 9297969744653746339864) (lf 33537319477275) (lf 33537319477275)) (node (lf 103916265447573) (lf 1044919785340747788) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332690051105) (lf 8707854084876131860516) (lf 53332690051105) (lf 53332690051105)) (lf 3326221)) (node (node (lf 122608365592731) (lf 9297933724652820332584) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723570860061) (lf 936838891976294414) (lf 68723570860061) (lf 68723570860061)) (node (lf 62129722662957) (lf 1153052359779156078) (lf 62129722662957) (lf 62129722662957)) (lf 3293515))) (node (node (node (lf 1155085) (lf 774702708455473176) (lf 1155085) (lf 1155085)) (node (lf 3288670247) (lf 1112510063635562508) (lf 3288670247) (lf 3288670247)) (node (lf 9445602263833815416992) (lf 1044956069761875988) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 16443416757)) (node (node (lf 7822230220957683957892) (lf 1117015862554853472) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040468655) (lf 135803646115888) (lf 16040468655) (lf 16040468655)) (node (lf 696345) (lf 1044931881311010848) (lf 696345) (lf 696345)) (lf 70927023808609)) (node (node (lf 51131384569877) (lf 8855464059666025971736) (lf 51131384569877) (lf 51131384569877)) (node (lf 1515687) (lf 114362497990668) (lf 1515687) (lf 1515687)) (node (lf 141302345474209) (lf 127557308907568) (lf 141302345474209) (lf 141302345474209)) (lf 3277083)) (node (node (lf 10625612834976808796184) (lf 8265006128515753967656) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 103916399599773) (lf 127556637540366) (lf 103916399599773) (lf 103916399599773)) (node (lf 69826572574823) (lf 8707863122861712195676) (lf 69826572574823) (lf 69826572574823)) (lf 3424613)))) (node (node (node (node (lf 155655) (lf 3449251) (lf 155655) (lf 155655)) (node (lf 7084274890716363292816) (lf 7084387488397454164012) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 4362592303) (lf 8191048004439824875540) (lf 4362592303) (lf 4362592303)) (lf 141303419347177)) (node (node (lf 97316511015053) (lf 954848892573876252) (lf 97316511015053) (lf 97316511015053)) (node (lf 12483657890) (lf 114361222987796) (lf 12483657890) (lf 12483657890)) (node (lf 1630351) (lf 8707601877799440515098) (lf 1630351) (lf 1630351)) (lf 139654890217658)) (node (node (lf 204821) (lf 9297861658262689251352) (lf 204821) (lf 204821)) (node (lf 106114751783081) (lf 120960238452787) (lf 106114751783081) (lf 106114751783081)) (node (lf 139103322218709) (lf 8781641058972081029152) (lf 139103322218709) (lf 139103322218709)) (lf 141304224751857)) (node (node (lf 121508719730837) (lf 7084333436405832597532) (lf 121508719730837) (lf 121508719730837)) (node (lf 12416622761) (lf 5903624714399380570126) (lf 12416622761) (lf 12416622761)) (node (lf 15906709733) (lf 127557309005884) (lf 15906709733) (lf 15906709733)) (lf 3309873))) (node (node (node (lf 1089541) (lf 92368640958504) (lf 1089541) (lf 1089541)) (node (lf 29140078370853) (lf 9371954901322555981888) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325151) (lf 936838892378947604) (lf 17114325151) (lf 17114325151)) (lf 2056437)) (node (node (lf 5570207763) (lf 1134993977180651550) (lf 5570207763) (lf 5570207763)) (node (lf 15906250925) (lf 1112479278651703328) (lf 15906250925) (lf 15906250925)) (node (lf 14832804051) (lf 1071965573300994074) (lf 14832804051) (lf 14832804051)) (lf 141304224719037)) (node (node (lf 85232590957988797898440714) (lf 6641602569237720039448) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 434227) (lf 130857454428270) (lf 434227) (lf 434227)) (node (lf 52232909938719) (lf 999907979934023716) (lf 52232909938719) (lf 52232909938719)) (lf 3547567)) (node (node (lf 52231030431759) (lf 9297915704756752678942) (lf 52231030431759) (lf 52231030431759)) (node (lf 16845873339) (lf 6051252710184853962766) (lf 16845873339) (lf 16845873339)) (node (lf 136905372803301) (lf 1062970471626932316) (lf 136905372803301) (lf 136905372803301)) (lf 3309885))) (node (node (node (lf 1543626759) (lf 1116985074618007563) (lf 1543626759) (lf 1543626759)) (node (lf 8412526040113757855876) (lf 9298276037806919712880) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 141300197744801) (lf 990900779605524500) (lf 141300197744801) (lf 141300197744801)) (lf 8389566549)) (node (node (lf 117108257235091) (lf 1008911879311720512) (lf 117108257235091) (lf 117108257235091)) (node (lf 130304812884109) (lf 114360216117284) (lf 130304812884109) (lf 130304812884109)) (node (lf 8120885333) (lf 9445804907121590779930) (lf 8120885333) (lf 8120885333)) (lf 115457138711704186634616894)) (node (node (lf 51129237069845) (lf 8855301930079440338968) (lf 51129237069845) (lf 51129237069845)) (node (lf 134702859460757) (lf 8117288045344570212364) (lf 134702859460757) (lf 134702859460757)) (node (lf 8657838173) (lf 891816092124020784) (lf 8657838173) (lf 8657838173)) (lf 3260687)) (node (node (lf 8191210140627843104910) (lf 8264952085320225423400) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723839311901) (lf 891809492772454414) (lf 68723839311901) (lf 68723839311901)) (node (lf 13429734148749317144620) (lf 1071977671552778332) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3244381))) (node (node (node (lf 9887652997285959254020) (lf 864774701003046936) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 10920724719606218145828) (lf 806232303759261710) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1867988) (lf 8781650059574266019860) (lf 1867988) (lf 1867988)) (lf 2040055)) (node (node (lf 10268893331) (lf 1135039057157390448) (lf 10268893331) (lf 10268893331)) (node (lf 12819226767) (lf 114361827221564) (lf 12819226767) (lf 12819226767)) (node (lf 8120967193) (lf 8707709967489032486944) (lf 8120967193) (lf 8120967193)) (lf 70927023611969)) (node (node (lf 103914654638235) (lf 9298239960631389061144) (lf 103914654638235) (lf 103914654638235)) (node (lf 1466535) (lf 1062958373106712588) (lf 1466535) (lf 1466535)) (node (lf 1153045214564941984) (lf 1044956071640924208) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3211553)) (node (node (lf 10625756967207516209176) (lf 9371810772940340330536) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115557138589) (lf 990906276761010190) (lf 106115557138589) (lf 106115557138589)) (node (lf 13503584177088541573222) (lf 8781713149551467921500) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3195245)))) (node (node (node (node (lf 286731) (lf 3391869) (lf 286731) (lf 286731)) (node (lf 8265006124671624741008) (lf 8265105209906579554348) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8523341883) (lf 6051252713483388846100) (lf 8523341883) (lf 8523341883)) (lf 132507057660081)) (node (node (lf 114909770817677) (lf 1134992877669023772) (lf 114909770817677) (lf 114909770817677)) (node (lf 26941055082509) (lf 999897533499818004) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206673) (lf 8191147086930162090010) (lf 15101206673) (lf 15101206673)) (lf 70926889492541)) (node (node (lf 101715631349909) (lf 7084261376612771282968) (lf 101715631349909) (lf 101715631349909)) (node (lf 132503030849681) (lf 135804585902174) (lf 132503030849681) (lf 132503030849681)) (node (lf 138553499295956) (lf 891809494248849444) (lf 138553499295956) (lf 138553499295956)) (lf 141304224686273)) (node (node (lf 8117414157133615939732) (lf 8855301932278463594524) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12953526425) (lf 936830095883141134) (lf 12953526425) (lf 12953526425)) (node (lf 16443613413) (lf 1044956072446230588) (lf 16443613413) (lf 16443613413)) (lf 3473717))) (node (node (node (lf 1409392645) (lf 810731500307120152) (lf 1409392645) (lf 1409392645)) (node (lf 88255274414894044227608610) (lf 9298276011418640646208) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 35738221944865) (lf 8781388850795878055956) (lf 35738221944865) (lf 35738221944865)) (lf 2056439)) (node (node (lf 10403111059) (lf 1008898685172187176) (lf 10403111059) (lf 10403111059)) (node (lf 12684992653) (lf 114359947681824) (lf 12684992653) (lf 12684992653)) (node (lf 14832803989) (lf 127557308727322) (lf 14832803989) (lf 14832803989)) (lf 139104664527069)) (node (node (lf 837756402579759250) (lf 8855211858086892765208) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1532083) (lf 891794099475218444) (lf 1532083) (lf 1532083)) (node (lf 12913153249393756520478) (lf 1153030367264899108) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3227913)) (node (node (lf 105014166282395) (lf 8855446048566051340318) (lf 105014166282395) (lf 105014166282395)) (node (lf 9224227824150620029082) (lf 936836692953006094) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1117024664621465828) (lf 1062971571138560094) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3408193))) (node (node (node (lf 13355901063) (lf 1008911876090257472) (lf 13355901063) (lf 13355901063)) (node (lf 11745435815) (lf 1112477078286237708) (lf 11745435815) (lf 11745435815)) (node (lf 141300197728417) (lf 1071965572898340884) (lf 141300197728417) (lf 141300197728417)) (lf 16712114405)) (node (node (lf 99516071190661) (lf 1144019868133081152) (lf 99516071190661) (lf 99516071190661)) (node (lf 34637904994319) (lf 1112510065246175268) (lf 34637904994319) (lf 34637904994319)) (node (lf 6510272537) (lf 8117306070738196004896) (lf 6510272537) (lf 6510272537)) (lf 9445881521099733975230)) (node (node (lf 18143888187405) (lf 9150539907251877609496) (lf 18143888187405) (lf 18143888187405)) (node (lf 9002839869819446395028) (lf 936838891842076684) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12987084341976450695200) (lf 990900781484572720) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3195157)) (node (node (lf 18144022470681) (lf 9371756729744811786280) (lf 18144022470681) (lf 18144022470681)) (node (lf 95509714816837451367415836) (lf 8781442890692871716878) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 139104396091565) (lf 1071978771064406110) (lf 139104396091565) (lf 139104396091565)) (lf 3162463))) (node (node (node (lf 94567664820356) (lf 1026904287588679704) (lf 94567664820356) (lf 94567664820356)) (node (lf 128104984289445) (lf 114361222938638) (lf 128104984289445) (lf 128104984289445)) (node (lf 15302557828) (lf 6051252716781923729434) (lf 15302557828) (lf 15302557828)) (lf 13872528070710259515448)) (node (node (lf 14429642899) (lf 1144052853481914492) (lf 14429642899) (lf 14429642899)) (node (lf 35737416622125) (lf 127555966754876) (lf 35737416622125) (lf 35737416622125)) (node (lf 8255152219) (lf 999907979665588256) (lf 8255152219) (lf 8255152219)) (lf 70926889525345)) (node (node (lf 121506572230805) (lf 8264852999531353325596) (lf 121506572230805) (lf 121506572230805)) (node (lf 1368215) (lf 999913475881549836) (lf 1368215) (lf 1368215)) (node (lf 6778806307) (lf 8707863098672456384560) (lf 6778806307) (lf 6778806307)) (lf 3326241)) (node (node (lf 106113677910169) (lf 9298167911833444024360) (lf 106113677910169) (lf 106113677910169)) (node (lf 139101174472861) (lf 1071971070053826574) (lf 139101174472861) (lf 139101174472861)) (node (lf 17114718383) (lf 9445804944504986124382) (lf 17114718383) (lf 17114718383)) (lf 3342701)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 8855301945472603127860) (lf 11208532131) (lf 11208532131)) (node (lf 12953575611) (lf 936836693355659284) (lf 12953575611) (lf 12953575611)) (lf 141303419117745)) (node (node (lf 936836693155233932) (lf 810734804009386014) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 59926672416781) (lf 114359544471578) (lf 59926672416781) (lf 59926672416781)) (node (lf 14295916691) (lf 8117414153830718210074) (lf 14295916691) (lf 14295916691)) (lf 114852675792889672658288700)) (node (node (lf 101165338640532) (lf 6346436649659320827928) (lf 101165338640532) (lf 101165338640532)) (node (lf 132504104607917) (lf 135805525426284) (lf 132504104607917) (lf 132504104607917)) (node (lf 1135030266232471708) (lf 8707655926492527198244) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 141303956119745)) (node (node (lf 18144022454287) (lf 9371909845535072895004) (lf 18144022454287) (lf 18144022454287)) (node (lf 16711622809) (lf 6051225688587089690638) (lf 16711622809) (lf 16711622809)) (node (lf 9003074085041039229092) (lf 120960239321180) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3473719))) (node (node (node (lf 11074117765) (lf 774704902311346204) (lf 11074117765) (lf 11074117765)) (node (lf 95119098552453) (lf 9150593983432754987092) (lf 95119098552453) (lf 95119098552453)) (node (lf 70922862469153) (lf 1044931880505704468) (lf 70922862469153) (lf 70922862469153)) (lf 2056371)) (node (node (lf 83417800140907063963435012) (lf 1080958478233501740) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 97318390243469) (lf 127554086658080) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609976631495) (lf 1044956070164529178) (lf 122609976631495) (lf 122609976631495)) (lf 9445872513900345131228)) (node (node (lf 102265185853586) (lf 8264925054926368129048) (lf 102265185853586) (lf 102265185853586)) (node (lf 33538661720085) (lf 5903651734897633214476) (lf 33538661720085) (lf 33538661720085)) (node (lf 1144037465621446814) (lf 1062963872275464228) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3195149)) (node (node (lf 105014166282383) (lf 7084324435803647606824) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723839311931) (lf 8781370833098833657870) (lf 68723839311931) (lf 68723839311931)) (node (lf 7449976939) (lf 130857454583918) (lf 7449976939) (lf 7449976939)) (lf 3547567))) (node (node (node (lf 1188972293469028356) (lf 1144046255204073539) (lf 1188972293469028356) (lf 1188972293469028356)) (node (lf 15503515811) (lf 114358604947468) (lf 15503515811) (lf 15503515811)) (node (lf 7121298999747529801888) (lf 127557308678164) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 16980549845)) (node (node (lf 6641530511650192507012) (lf 1008923973939626070) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 61027123585039) (lf 108863665078320) (lf 61027123585039) (lf 61027123585039)) (node (lf 794709) (lf 891809493980413984) (lf 794709) (lf 794709)) (lf 70927023841401)) (node (node (lf 51129505521677) (lf 8486511163792654336024) (lf 51129505521677) (lf 51129505521677)) (node (lf 516135) (lf 8781442889593360089100) (lf 516135) (lf 516135)) (node (lf 123710025113761) (lf 1071965574777389104) (lf 123710025113761) (lf 123710025113761)) (lf 3326229)) (node (node (lf 53328528793625) (lf 9150422822457658785832) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557187741) (lf 8781496933888400261134) (lf 106115557187741) (lf 106115557187741)) (node (lf 138554573168812) (lf 140753059315840) (lf 138554573168812) (lf 138554573168812)) (lf 3342687))) (node (node (node (lf 1215988393071165446) (lf 1143997877900525592) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1044936279962468516) (lf 999897533097164814) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 876635) (lf 8117288053041151606810) (lf 876635) (lf 876635)) (lf 1153058410315284664)) (node (node (lf 7895918115861830975622) (lf 6420169582758764707864) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 62126769446959) (lf 13960265847) (lf 62126769446959) (lf 62126769446959)) (node (lf 68725987057755) (lf 990906277968969760) (lf 68725987057755) (lf 68725987057755)) (lf 70926620958785)) (node (node (lf 88521223348365) (lf 6862945485923151052828) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362543157) (lf 1153035863212425228) (lf 4362543157) (lf 4362543157)) (node (lf 1876069) (lf 990900782289879100) (lf 1876069) (lf 1876069)) (lf 3309861)) (node (node (lf 88521223381137) (lf 9372026945722454507560) (lf 88521223381137) (lf 88521223381137)) (node (lf 139100905906333) (lf 1044957168870866958) (lf 139100905906333) (lf 139100905906333)) (lf 70926084202545) (lf 3359091))))) (node (node (node (node (node (lf 155653) (lf 3375481) (lf 155653) (lf 155653)) (node (lf 123705863905425) (lf 6862999537914772619308) (lf 123705863905425) (lf 123705863905425)) (node (lf 9298010295745849426076) (lf 891797398547021844) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 132507192074449)) (node (node (lf 11745353871) (lf 810733704497758236) (lf 11745353871) (lf 11745353871)) (node (lf 102266259734690) (lf 738671706172063764) (lf 102266259734690) (lf 102266259734690)) (node (lf 1712271) (lf 891802896507895834) (lf 1712271) (lf 1712271)) (lf 17114833147)) (node (node (lf 204823) (lf 8486204919017992585240) (lf 204823) (lf 204823)) (node (lf 11216124826914795126824) (lf 135805525344364) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12839492374438441861148) (lf 1153035864554602528) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304358904033)) (node (node (lf 121508719763613) (lf 9297915703657241051164) (lf 121508719763613) (lf 121508719763613)) (node (lf 4362543129) (lf 8781713105571002810380) (lf 4362543129) (lf 4362543129)) (node (lf 128108474425509) (lf 1153030368875511868) (lf 128108474425509) (lf 128108474425509)) (lf 3178801))) (node (node (node (lf 1335431) (lf 83572547936280) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 8855446067257749012544) (lf 1351717) (lf 1351717)) (node (lf 17114325179) (lf 6493992585651732906004) (lf 17114325179) (lf 17114325179)) (lf 9445818463007429755056)) (node (node (lf 1204243) (lf 1008893187614048286) (lf 1204243) (lf 1204243)) (node (lf 11879686309) (lf 1112510064575086618) (lf 11879686309) (lf 11879686309)) (node (lf 51132995624981) (lf 999907979262935066) (lf 51132995624981) (lf 51132995624981)) (lf 139105067180221)) (node (node (lf 50029859676187) (lf 8264898033328603856920) (lf 50029859676187) (lf 50029859676187)) (node (lf 8855301943827497320592) (lf 1112518865097424988) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53332690001951) (lf 8781496945983028166692) (lf 53332690001951) (lf 53332690001951)) (lf 9482761497348356702400)) (node (node (lf 17044242358287) (lf 9150666010240467468316) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819341499) (lf 8191048001141289992206) (lf 12819341499) (lf 12819341499)) (node (lf 9076870068535266394278) (lf 140751448621184) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3522875))) (node (node (node (lf 122887) (lf 810740295393411083) (lf 122887) (lf 122887)) (node (lf 8412490009117514285188) (lf 9298276029010826690656) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 96718788228420168508112928) (lf 8707709960891962720276) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 8389599349)) (node (node (lf 83418980840616371656237060) (lf 1008908580776837178) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 103915460010125) (lf 108863664980004) (lf 103915460010125) (lf 103915460010125)) (node (lf 1108007568553853078) (lf 9445732849527552720922) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2089087)) (node (node (lf 51129505521691) (lf 8486340027006813945880) (lf 51129505521691) (lf 51129505521691)) (node (lf 101716973625493) (lf 8781343810401557757964) (lf 101716973625493) (lf 101716973625493)) (node (lf 8657838175) (lf 8781641061171104284708) (lf 8657838175) (lf 8657838175)) (lf 3162383)) (node (node (lf 7010483411371519295630) (lf 9371720700947792756776) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 35738221977645) (lf 8117306060842591354894) (lf 35738221977645) (lf 35738221977645)) (node (lf 68727060930605) (lf 999920077514719324) (lf 68727060930605) (lf 68727060930605)) (lf 3342667))) (node (node (node (lf 1206980094170578948) (lf 783709907710230552) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 3288670245) (lf 127555362455564) (lf 3288670245) (lf 3288670245)) (node (lf 680003) (lf 8707854076080038838292) (lf 680003) (lf 680003)) (lf 991351)) (node (node (lf 7822230220957885309060) (lf 1135030261064368224) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 97318524477583) (lf 127555362750512) (lf 97318524477583) (lf 97318524477583)) (node (lf 8120868889) (lf 891816091050278944) (lf 8120868889) (lf 8120868889)) (lf 70927023808577)) (node (node (lf 51131384569869) (lf 9298194924635115274264) (lf 51131384569869) (lf 51131384569869)) (node (lf 1515671) (lf 990900779068653580) (lf 1515671) (lf 1515671)) (node (lf 141302345375905) (lf 1062963873080770608) (lf 141302345375905) (lf 141302345375905)) (lf 3293467)) (node (node (lf 10625756950164884652056) (lf 8855301938875533361192) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139100906021037) (lf 1062958373240930318) (lf 139100906021037) (lf 139100906021037)) (node (lf 62129856897071) (lf 8781650099156684619868) (lf 62129856897071) (lf 62129856897071)) (lf 3359079)))) (node (node (node (node (lf 286727) (lf 3187075) (lf 286727) (lf 286727)) (node (lf 8264866511433774596240) (lf 9297996777246626889772) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 4362592287) (lf 8707556838504631844884) (lf 4362592287) (lf 4362592287)) (lf 132507057856721)) (node (node (lf 114908697059469) (lf 963856091828633628) (lf 114908697059469) (lf 114908697059469)) (node (lf 12483674274) (lf 114359142375444) (lf 12483674274) (lf 12483674274)) (node (lf 1958111) (lf 891809493577760794) (lf 1958111) (lf 1958111)) (lf 2072701)) (node (node (lf 270361) (lf 9371648634557661675544) (lf 270361) (lf 270361)) (node (lf 97318524493969) (lf 120960239165532) (lf 97318524493969) (lf 97318524493969)) (node (lf 123709890928797) (lf 8707863089876363362336) (lf 123709890928797) (lf 123709890928797)) (lf 141304224751841)) (node (node (lf 121508719730829) (lf 8264952078723155656732) (lf 121508719730829) (lf 121508719730829)) (node (lf 12416622745) (lf 6051198666989325418510) (lf 12416622745) (lf 12416622745)) (node (lf 130307766132901) (lf 1062963873886076988) (lf 130307766132901) (lf 130307766132901)) (lf 3375413))) (node (node (node (lf 106501) (lf 105562780491840) (lf 106501) (lf 106501)) (node (lf 55528357437477) (lf 9150666030031676768320) (lf 55528357437477) (lf 55528357437477)) (node (lf 1581121) (lf 8117306064141126238228) (lf 1581121) (lf 1581121)) (lf 2007267)) (node (node (lf 10134659219) (lf 1144001176435408926) (lf 10134659219) (lf 10134659219)) (node (lf 12684992677) (lf 1112492472791433248) (lf 12684992677) (lf 12684992677)) (node (lf 121510330785941) (lf 1153030366593810458) (lf 121510330785941) (lf 121510330785941)) (lf 141304224653533)) (node (node (lf 85232590957989897410068490) (lf 7084324427007554584600) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 483379) (lf 140753059078272) (lf 483379) (lf 483379)) (node (lf 69825364451359) (lf 127556637720612) (lf 69825364451359) (lf 69825364451359)) (lf 3383707)) (node (node (lf 86441664369572064459407374) (lf 7895981169550786134046) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 138001394393243) (lf 6493974567954688507918) (lf 138001394393243) (lf 138001394393243)) (node (lf 132506789388457) (lf 1071977670881689692) (lf 132506789388457) (lf 132506789388457)) (lf 3326269))) (node (node (node (lf 2617368583) (lf 1116985074618228776) (lf 2617368583) (lf 2617368583)) (node (lf 3154452519) (lf 9372063014101892137072) (lf 3154452519) (lf 3154452519)) (node (lf 106115557171377) (lf 999907978860281876) (lf 106115557171377) (lf 106115557171377)) (lf 8389566517)) (node (node (lf 117110136283283) (lf 1080969473349779520) (lf 117110136283283) (lf 117110136283283)) (node (lf 8707709976289488437388) (lf 135803646017572) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839167513) (lf 6936714450018637217824) (lf 5839167513) (lf 5839167513)) (lf 141304358985951)) (node (node (lf 33537051025421) (lf 9298023787849274884120) (lf 33537051025421) (lf 33537051025421)) (node (lf 6936804533563976614036) (lf 1044923083875680268) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510321697) (lf 936852088397725744) (lf 6510321697) (lf 6510321697)) (lf 3293455)) (node (node (lf 8191210140627843072142) (lf 8855247895680004816936) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723570810909) (lf 936845489046159374) (lf 68723570810909) (lf 68723570810909)) (node (lf 13429788193594314407980) (lf 1153042464845594716) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3277149))) (node (node (node (lf 86321394720901) (lf 954846693550620696) (lf 86321394720901) (lf 86321394720901)) (node (lf 97318121824421) (lf 1112485874513608718) (lf 97318121824421) (lf 97318121824421)) (node (lf 1736836) (lf 1071984264596013076) (lf 1736836) (lf 1736836)) (lf 2089207)) (node (node (lf 10671562903) (lf 1144046256412147824) (lf 10671562903) (lf 10671562903)) (node (lf 16040452239) (lf 114361826730044) (lf 16040452239) (lf 16040452239)) (node (lf 991257) (lf 8781496943784004911136) (lf 991257) (lf 991257)) (lf 70926889590897)) (node (node (lf 121506840682651) (lf 9372026936926361485336) (lf 121506840682651) (lf 121506840682651)) (node (lf 1466519) (lf 1071965572361469964) (lf 1466519) (lf 1466519)) (node (lf 1153045214564843680) (lf 8707854091473201627184) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3244321)) (node (node (lf 88521357631633) (lf 8265096200508301541416) (lf 88521357631633) (lf 88521357631633)) (node (lf 139101174472885) (lf 999913476015767566) (lf 139101174472885) (lf 139101174472885)) (node (lf 110621361578709332567834670) (lf 9445804943405474496604) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3244397)))) (node (node (node (node (lf 286739) (lf 3416479) (lf 286739) (lf 286739)) (node (lf 8265006124671490523280) (lf 9371909854331165917228) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 4228243487) (lf 6493974571253223391252) (lf 4228243487) (lf 4228243487)) (lf 141303419314385)) (node (node (lf 114910844559501) (lf 1144000076923781148) (lf 114910844559501) (lf 114910844559501)) (node (lf 59926672416805) (lf 127555362521108) (lf 59926672416805) (lf 59926672416805)) (node (lf 132506252353681) (lf 8707655920994969059354) (lf 132506252353681) (lf 132506252353681)) (lf 70926889361469)) (node (node (lf 828750302635278484) (lf 7895918115857467949080) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 106114751766697) (lf 15570960563) (lf 106114751766697) (lf 106114751766697)) (node (lf 123160135106716) (lf 936845490522554404) (lf 123160135106716) (lf 123160135106716)) (lf 141304224555201)) (node (node (lf 8117414157133615939724) (lf 9298023790048298139676) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16711688377) (lf 8191020979543525720078) (lf 16711688377) (lf 16711688377)) (node (lf 134706081079461) (lf 8707854098070271393852) (lf 134706081079461) (lf 134706081079461)) (lf 3359031))) (node (node (node (lf 2483134469) (lf 954846689523949592) (lf 2483134469) (lf 2483134469)) (node (lf 88255274378863047984037892) (lf 9372062987713613070400) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 70922862567473) (lf 891809493175107604) (lf 70922862567473) (lf 70922862567473)) (lf 2023635)) (node (node (lf 14161240211) (lf 1080956279210246184) (lf 14161240211) (lf 14161240211)) (node (lf 15906349229) (lf 990890335050367008) (lf 15906349229) (lf 15906349229)) (node (lf 16443416725) (lf 1062963871604375578) (lf 16443416725) (lf 16443416725)) (lf 139104664527037)) (node (node (lf 86871888846994) (lf 9150359763266782461976) (lf 86871888846994) (lf 86871888846994)) (node (lf 1466531) (lf 936830095748923404) (lf 1466531) (lf 1466531)) (node (lf 12913288357932669026334) (lf 990906278237405220) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3260681)) (node (node (lf 122606352326811) (lf 9371954882630858309662) (lf 122606352326811) (lf 122606352326811)) (node (lf 1548349) (lf 8117288046444081840142) (lf 1548349) (lf 1548349)) (node (lf 1080992019110461608) (lf 1071978770393317470) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3440961))) (node (node (node (lf 13356032135) (lf 1135012667535679552) (lf 13356032135) (lf 13356032135)) (node (lf 11342766215) (lf 1112492471449255948) (lf 11342766215) (lf 11342766215)) (node (lf 106115288670369) (lf 1153030366191157268) (lf 106115288670369) (lf 106115288670369)) (lf 16712114389)) (node (node (lf 117108257235077) (lf 963886878154211412) (lf 117108257235077) (lf 117108257235077)) (node (lf 61027123601455) (lf 999889283538378788) (lf 61027123601455) (lf 61027123601455)) (node (lf 991319) (lf 8191093047033168429088) (lf 991319) (lf 991319)) (lf 9445881518900173848766)) (node (node (lf 33537319477269) (lf 8265105198911463276568) (lf 33537319477269) (lf 33537319477269)) (node (lf 9002857884217955877012) (lf 6936768482219049484300) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 141302345490653) (lf 999907980739330096) (lf 141302345490653) (lf 141302345490653)) (lf 3227925)) (node (node (lf 35736342749213) (lf 7084387486198430908456) (lf 35736342749213) (lf 35736342749213)) (node (lf 95509714830349899516968988) (lf 891816089842319374) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 139104127590573) (lf 1153043564357222494) (lf 139104127590573) (lf 139104127590573)) (lf 3211615))) (node (node (node (lf 94568470151309) (lf 1080947483117223960) (lf 94568470151309) (lf 94568470151309)) (node (lf 128105521225897) (lf 135803645837326) (lf 128105521225897) (lf 128105521225897)) (node (lf 126458200121478) (lf 6936696432321592819738) (lf 126458200121478) (lf 126458200121478)) (lf 141303956185273)) (node (node (lf 10671546503) (lf 5829873772398985314328) (lf 10671546503) (lf 10671546503)) (node (lf 62125695688749) (lf 1062952878165819452) (lf 62125695688749) (lf 62125695688749)) (node (lf 6241869851) (lf 127556637687840) (lf 6241869851) (lf 6241869851)) (lf 70926889525313)) (node (node (lf 103914386186381) (lf 9371657643955939688476) (lf 103914386186381) (lf 103914386186381)) (node (lf 2023591) (lf 127557308612620) (lf 2023591) (lf 2023591)) (node (lf 15504023779) (lf 8781650074967428808752) (lf 15504023779) (lf 15504023779)) (lf 3195173)) (node (node (lf 123705863954585) (lf 9371954888128416448552) (lf 123705863954585) (lf 123705863954585)) (node (lf 103915996946589) (lf 1153035863346642958) (lf 103915996946589) (lf 103915996946589)) (node (lf 1974385) (lf 9445804952201567518828) (lf 1974385) (lf 1974385)) (lf 3285391)))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (node (lf 1351843) (lf 8855446060660679245876) (lf 1351843) (lf 1351843)) (node (lf 12953575583) (lf 8117288049742616723476) (lf 12953575583) (lf 12953575583)) (lf 9445818464107210014928)) (node (node (lf 936845489248256140) (lf 837756401773658142) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 33538124849165) (lf 114361223036954) (lf 33538124849165) (lf 33538124849165)) (node (lf 14430134419) (lf 1044938477978222618) (lf 14430134419) (lf 14430134419)) (lf 114852565098911132447113276)) (node (node (lf 101165808427158) (lf 6641584554839210524696) (lf 101165808427158) (lf 101165808427158)) (node (lf 106114751733905) (lf 130855843815534) (lf 106114751733905) (lf 106114751733905)) (node (lf 1826911) (lf 891816091318714404) (lf 1826911) (lf 1826911)) (lf 141303419248833)) (node (node (lf 52229017165851) (lf 8855446047466539712540) (lf 52229017165851) (lf 52229017165851)) (node (lf 1531963) (lf 6493947546356924235790) (lf 1531963) (lf 1531963)) (node (lf 1892455) (lf 122059750948958) (lf 1892455) (lf 1892455)) (lf 3522871))) (node (node (node (lf 1155205) (lf 864776894858919964) (lf 1155205) (lf 1155205)) (node (lf 125905692598437) (lf 9150593984532266614870) (lf 125905692598437) (lf 125905692598437)) (node (lf 96718788228421268288241712) (lf 891816090244972564) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 1859795)) (node (node (lf 83418980732527781374738436) (lf 1135001673762045996) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 130304007577765) (lf 127554087215136) (lf 130304007577765) (lf 130304007577765)) (node (lf 122609976533143) (lf 8707854079378573721626) (lf 122609976533143) (lf 122609976533143)) (lf 9445872513900345000124)) (node (node (lf 1286173) (lf 7084360455804573614104) (lf 1286173) (lf 1286173)) (node (lf 93091568025198314593337380) (lf 891797398010150924) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1843297) (lf 1071971071530221604) (lf 1843297) (lf 1843297)) (lf 3244301)) (node (node (lf 122606352326799) (lf 8264916056523206393896) (lf 122606352326799) (lf 122606352326799)) (node (lf 33539064504349) (lf 6493992582353198022670) (lf 33539064504349) (lf 33539064504349)) (node (lf 8255283307) (lf 140753059233920) (lf 8255283307) (lf 8255283307)) (lf 3162443))) (node (node (node (lf 106507) (lf 702645114417414168) (lf 106507) (lf 106507)) (node (lf 11745419399) (lf 114361222922252) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933595545776) (lf 1062963871201722388) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16980549813)) (node (node (lf 7822122132367603810436) (lf 1144031962760986710) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702695) (lf 114361020866608) (lf 11879702695) (lf 11879702695)) (node (lf 8120967253) (lf 936845490254118944) (lf 8120967253) (lf 8120967253)) (lf 70927023841393)) (node (node (lf 51131384602653) (lf 8855446045267516456984) (lf 51131384602653) (lf 51131384602653)) (node (lf 93696104730989123072213014) (lf 891816089708101644) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 141302345490593) (lf 1153030368070205488) (lf 141302345490593) (lf 141302345490593)) (lf 3162395)) (node (node (lf 53330676293663) (lf 9297996775047603634216) (lf 53330676293663) (lf 53330676293663)) (node (lf 139101174472891) (lf 114362498007054) (lf 139101174472891) (lf 139101174472891)) (node (lf 138554371768492) (lf 1071986467645800556) (lf 138554371768492) (lf 138554371768492)) (lf 3514795))) (node (node (node (lf 1215997189164187654) (lf 711654512695427100) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1044936280432255142) (lf 999877190588547086) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1486246157188874250) (lf 1044923084815204378) (lf 1486246157188874250) (lf 1486246157188874250)) (lf 1121531563521933496)) (node (node (lf 1253401) (lf 6641530511643681980440) (lf 1253401) (lf 1253401)) (node (lf 35737416605737) (lf 16577593542) (lf 35737416605737) (lf 35737416605737)) (node (lf 68725987057749) (lf 999913477223727136) (lf 68725987057749) (lf 68725987057749)) (lf 70926084087873)) (node (node (lf 103914654638229) (lf 7084306414808068325404) (lf 103914654638229) (lf 103914654638229)) (node (lf 3825639465) (lf 1044956069225005068) (lf 3825639465) (lf 3825639465)) (node (lf 59930162520101) (lf 999907981544636476) (lf 59930162520101) (lf 59930162520101)) (lf 3326245)) (node (node (lf 106113677893785) (lf 9298275998224501112872) (lf 106113677893785) (lf 106113677893785)) (node (lf 7084401006900703232156) (lf 9445732842930482954254) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 70926084186161) (lf 3391859))))) (node (node (node (node (node (lf 286725) (lf 3408249) (lf 286725) (lf 286725)) (node (lf 123708011454617) (lf 7084360466799689891884) (lf 123708011454617) (lf 123708011454617)) (node (lf 9298023808193998979228) (lf 936833394820726804) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 132507192074417)) (node (node (lf 783713206245908614) (lf 837755302262030364) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11678351522) (lf 738671710735466516) (lf 11678351522) (lf 11678351522)) (node (lf 1827015) (lf 936838892781600794) (lf 1827015) (lf 1827015)) (lf 16980598971)) (node (node (lf 2214797333) (lf 8855139800492854706200) (lf 2214797333) (lf 2214797333)) (node (lf 11216124835161333678124) (lf 135805659562094) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12839492372788973043740) (lf 1044956070567182368) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304358904001)) (node (node (lf 103914386137229) (lf 9371702679952213475356) (lf 103914386137229) (lf 103914386137229)) (node (lf 8120705081) (lf 9445804899425009385484) (lf 8120705081) (lf 8120705081)) (node (lf 15906676963) (lf 990906279848017980) (lf 15906676963) (lf 15906676963)) (lf 3211569))) (node (node (node (lf 1335443) (lf 85771571191836) (lf 1335443) (lf 1335443)) (node (lf 29139809902627) (lf 9150593972437638709312) (lf 29139809902627) (lf 29139809902627)) (node (lf 12819226783) (lf 6936714443421567451156) (lf 12819226783) (lf 12819226783)) (lf 111830139851395718072385586)) (node (node (lf 1543675923) (lf 1080950781652107294) (lf 1543675923) (lf 1543675923)) (node (lf 12685025453) (lf 999897533902471194) (lf 12685025453) (lf 12685025453)) (node (lf 7852499029) (lf 127556637638682) (lf 7852499029) (lf 7852499029)) (lf 139105067049149)) (node (node (lf 85231410240267290920763402) (lf 8855193843688383250456) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8855301943827497287824) (lf 1153057309192093790) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 69825498701855) (lf 114362498187300) (lf 69825498701855) (lf 69825498701855)) (lf 3162371)) (node (node (lf 52228882915343) (lf 9372026939125384740892) (lf 52228882915343) (lf 52228882915343)) (node (lf 105016045559963) (lf 1044919785474965518) (lf 105016045559963) (lf 105016045559963)) (node (lf 9076870067985174806694) (lf 999920076843630684) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244349))) (node (node (node (lf 188423) (lf 810740296400142376) (lf 188423) (lf 188423)) (node (lf 8412526037914533249156) (lf 9372063005305799114848) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115691421857) (lf 8781496937186935144468) (lf 106115691421857) (lf 106115691421857)) (lf 8121131061)) (node (node (lf 86321931657363) (lf 1116994971833925690) (lf 86321931657363) (lf 86321931657363)) (node (lf 130304812884133) (lf 114360215560228) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510272597) (lf 1071984264998666266) (lf 6510272597) (lf 6510272597)) (lf 70927023726687)) (node (node (lf 15944730714125) (lf 8855274908481676066840) (lf 15944730714125) (lf 15944730714125)) (node (lf 103915996881045) (lf 891800696545083404) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510338081) (lf 8707863092075386617892) (lf 6510338081) (lf 6510338081)) (lf 3211535)) (node (node (lf 8191075032088930599054) (lf 6862999535715749363752) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738221977629) (lf 8191093037137563779086) (lf 35738221977629) (lf 35738221977629)) (node (lf 68726792429613) (lf 127558114476124) (lf 68726792429613) (lf 68726792429613)) (lf 3178845))) (node (node (node (lf 1206988890263601156) (lf 810731505474502680) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 3825541157) (lf 806225706689396750) (lf 3825541157) (lf 3825541157)) (node (lf 811075) (lf 8781641052375011262484) (lf 811075) (lf 811075)) (lf 1040503)) (node (node (lf 2080579607) (lf 1144037460319125600) (lf 2080579607) (lf 2080579607)) (node (lf 131403519221903) (lf 1112518862144634928) (lf 131403519221903) (lf 131403519221903)) (node (lf 991329) (lf 936852087323983904) (lf 991329) (lf 991329)) (lf 70927023743073)) (node (node (lf 88521223397525) (lf 9371981900930087698456) (lf 88521223397525) (lf 88521223397525)) (node (lf 2023609) (lf 999907978323410956) (lf 2023609) (lf 2023609)) (node (lf 1153045214564942032) (lf 1071971072335527984) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3490079)) (node (node (lf 10625756967207516225564) (lf 9150449844055423057960) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139100906021021) (lf 1071965572495687694) (lf 139100906021021) (lf 139100906021021)) (node (lf 69826572574767) (lf 1062977070173093980) (lf 69826572574767) (lf 69826572574767)) (lf 3457383)))) (node (node (node (node (lf 548871) (lf 3219847) (lf 548871) (lf 548871)) (node (lf 8265006124671624773784) (lf 8855301941074556616748) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8523358271) (lf 8781343814799604269076) (lf 8523358271) (lf 8523358271)) (lf 132507057856689)) (node (node (lf 97317584773263) (lf 1008892088102420508) (lf 97317584773263) (lf 97317584773263)) (node (lf 1417261) (lf 135803645886484) (lf 1417261) (lf 1417261)) (node (lf 1826959) (lf 936845489851465754) (lf 1826959) (lf 1826959)) (lf 68727732019293)) (node (node (lf 466969) (lf 6198817661073102192664) (lf 466969) (lf 466969)) (node (lf 132503030849705) (lf 120960238674012) (lf 132503030849705) (lf 132503030849705)) (node (lf 139103322218653) (lf 1062977066146562080) (lf 139103322218653) (lf 139103322218653)) (lf 141304224751809)) (node (node (lf 6936696433977169445004) (lf 8855247889082935050268) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 16711622837) (lf 6493920524759159963662) (lf 16711622837) (lf 16711622837)) (node (lf 16443580645) (lf 1071971073140834364) (lf 16443580645) (lf 16443580645)) (lf 3391797))) (node (node (node (lf 172037) (lf 123154966773827) (lf 172037) (lf 172037)) (node (lf 55528894308389) (lf 9298239982621621616704) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738356162593) (lf 8191093040436098662420) (lf 35738356162593) (lf 35738356162593)) (lf 2007251)) (node (node (lf 10403094675) (lf 774711504548495400) (lf 10403094675) (lf 10403094675)) (node (lf 11611185293) (lf 114359947124768) (lf 11611185293) (lf 11611185293)) (node (lf 14295916693) (lf 990906277566316570) (lf 14295916693) (lf 14295916693)) (lf 141304224653501)) (node (node (lf 102815008792731) (lf 7895981166252251250712) (lf 102815008792731) (lf 102815008792731)) (node (lf 417827) (lf 891790800940285964) (lf 417827) (lf 417827)) (node (lf 69825364418591) (lf 1062958374717325348) (lf 69825364418591) (lf 69825364418591)) (lf 3178761)) (node (node (lf 88521357615255) (lf 8264916051025648255006) (lf 88521357615255) (lf 88521357615255)) (node (lf 12819325083) (lf 6936696425724523053070) (lf 12819325083) (lf 12819325083)) (node (lf 136904835899561) (lf 1153042464174506076) (lf 136904835899561) (lf 136904835899561)) (lf 3350935))) (node (node (node (lf 11208351879) (lf 864785690951942188) (lf 11208351879) (lf 11208351879)) (node (lf 6912548903) (lf 9372081028500401651824) (lf 6912548903) (lf 6912548903)) (node (lf 106115557105825) (lf 127556637589524) (lf 106115557105825) (lf 106115557105825)) (lf 7852564533)) (node (node (lf 86321931657349) (lf 1116998270368809024) (lf 86321931657349) (lf 86321931657349)) (node (lf 1433647) (lf 990882084149420068) (lf 1433647) (lf 1433647)) (node (lf 794711) (lf 891802896910549024) (lf 794711) (lf 794711)) (lf 9445881521099734106334)) (node (node (lf 51129237069837) (lf 7896161310237346398232) (lf 51129237069837) (lf 51129237069837)) (node (lf 9002857885867424759972) (lf 6936714439023520940044) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 70925010313249) (lf 8707709976285125509168) (lf 70925010313249) (lf 70925010313249)) (lf 3326223)) (node (node (lf 8191210140077751713934) (lf 9150395800859894513704) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 95507501207548606221221916) (lf 8191147080333092323342) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 13429788191944845590572) (lf 127558248693854) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3293533))) (node (node (node (lf 95118293082253) (lf 963853892805378072) (lf 95118293082253) (lf 95118293082253)) (node (lf 128104984289447) (lf 108863664799758) (lf 128104984289447) (lf 128104984289447)) (node (lf 1867908) (lf 8781713109969049321492) (lf 1867908) (lf 1867908)) (lf 2023655)) (node (node (lf 10268893319) (lf 1135043455203901560) (lf 10268893319) (lf 10268893319)) (node (lf 8781505959783715618958) (lf 135803646214204) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6376104027) (lf 114362498154528) (lf 6376104027) (lf 6376104027)) (lf 70926889590881)) (node (node (lf 86322065875085) (lf 7084261378811794538524) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564839) (lf 1153030365654286348) (lf 1564839) (lf 1564839)) (node (lf 1153045214430625952) (lf 8781641067768174051376) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3277089)) (node (node (lf 106113677910173) (lf 8855446054063609479208) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557073053) (lf 127557308629006) (lf 106115557073053) (lf 106115557073053)) (node (lf 13503521126143666995246) (lf 1071984269562069086) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3260781)))) (node (node (node (node (lf 548883) (lf 3539325) (lf 548883) (lf 548883)) (node (lf 2617548835) (lf 9371954890327439704108) (lf 2617548835) (lf 2617548835)) (node (lf 8523341871) (lf 6936696429023057936404) (lf 8523341871) (lf 8523341871)) (lf 141303419314353)) (node (node (lf 114910844690577) (lf 774706006990356510) (lf 114910844690577) (lf 114910844690577)) (node (lf 33538393350157) (lf 1153019920830693396) (lf 33538393350157) (lf 33538393350157)) (node (lf 131956429430928) (lf 891816090647625754) (lf 131956429430928) (lf 131956429430928)) (lf 68727329366109)) (node (node (lf 87971199107220) (lf 8264852997332330070040) (lf 87971199107220) (lf 87971199107220)) (node (lf 97318390276241) (lf 16577790160) (lf 97318390276241) (lf 97318390276241)) (node (lf 138553499295900) (lf 8117360116132747804708) (lf 138553499295900) (lf 138553499295900)) (lf 141303956250849)) (node (node (lf 8117414157133615890572) (lf 8265096193911231774748) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12416524441) (lf 1044916486940033038) (lf 12416524441) (lf 12416524441)) (node (lf 15906676901) (lf 8781641074365243818044) (lf 15906676901) (lf 15906676901)) (lf 3408183))) (node (node (node (lf 2483200005) (lf 1080947480969371672) (lf 2483200005) (lf 2483200005)) (node (lf 88255274414894044026257412) (lf 8265105231896812109908) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 70922862567457) (lf 936845489448812564) (lf 70922862567457) (lf 70922862567457)) (lf 2056419)) (node (node (lf 1220629) (lf 864785696119324716) (lf 1220629) (lf 1220629)) (node (lf 15906218125) (lf 1112510064977739808) (lf 15906218125) (lf 15906218125)) (node (lf 1098999269653364884) (lf 1071971070859132954) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 139104664395965)) (node (node (lf 102265185861787) (lf 9297933715856727310360) (lf 102265185861787) (lf 102265185861787)) (node (lf 1466515) (lf 1044916486805815308) (lf 1466515) (lf 1466515)) (node (lf 12913288357932668993566) (lf 999913477492162596) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 3293449)) (node (node (lf 88521357582479) (lf 6641602578033813061672) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738222026805) (lf 8191075022739054264334) (lf 35738222026805) (lf 35738222026805)) (node (lf 1117024664621465768) (lf 1153043563686133854) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3506497))) (node (node (node (lf 891803995751956615) (lf 1144037459110920259) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 15503532199) (lf 108863664783372) (lf 15503532199) (lf 15503532199)) (node (lf 141300197695649) (lf 990906277163663380) (lf 141300197695649) (lf 141300197695649)) (lf 16712114357)) (node (node (lf 117110136316053) (lf 1080980468466057300) (lf 117110136316053) (lf 117110136316053)) (node (lf 61026184060943) (lf 999889285216452644) (lf 61026184060943) (lf 61026184060943)) (node (lf 712729) (lf 8707601881097975398432) (lf 712729) (lf 712729)) (lf 9408965512754617893054)) (node (node (lf 51129505521685) (lf 9150548914451132366872) (lf 51129505521685) (lf 51129505521685)) (node (lf 516153) (lf 891809492638236684) (lf 516153) (lf 516153)) (node (lf 123710025212065) (lf 127556637818928) (lf 123710025212065) (lf 123710025212065)) (lf 3277077)) (node (node (lf 53328528793629) (lf 8264979106917989695528) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115557187765) (lf 936852086116024334) (lf 106115557187765) (lf 106115557187765)) (node (lf 138554573168868) (lf 129757943038060) (lf 138554573168868) (lf 138554573168868)) (lf 3277151))) (node (node (node (lf 94568470126724) (lf 1116976280136253464) (lf 94568470126724) (lf 94568470126724)) (node (lf 828759099802173604) (lf 990890333842407438) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 745539) (lf 891800697484607514) (lf 745539) (lf 745539)) (lf 1153058410315284712)) (node (node (lf 14429708439) (lf 6198808653873847435288) (lf 14429708439) (lf 14429708439)) (node (lf 35737416622121) (lf 13960265779) (lf 35737416622121) (lf 35737416622121)) (node (lf 6376087579) (lf 1062958374448889888) (lf 6376087579) (lf 6376087579)) (lf 70926621089889)) (node (node (lf 121506572230797) (lf 6346436651858344083484) (lf 121506572230797) (lf 121506572230797)) (node (lf 2023575) (lf 1062963870664851468) (lf 2023575) (lf 2023575)) (node (lf 15504007331) (lf 1062977067220303920) (lf 15504007331) (lf 15504007331)) (lf 3227941)) (node (node (lf 123705863954577) (lf 9150666016837537234984) (lf 123705863954577) (lf 123705863954577)) (node (lf 139100905971885) (lf 1044956069359222798) (lf 139100905971885) (lf 139100905971885)) (lf 70926084202605) (lf 3309935)))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 9150593965840568942644) (lf 15235063971) (lf 15235063971)) (node (lf 17114341567) (lf 1044923084412551188) (lf 17114341567) (lf 17114341567)) (lf 8892402629997261095088)) (node (node (lf 7674638256168252850316) (lf 864777999537930270) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 59927477723173) (lf 114359545028634) (lf 59927477723173) (lf 59927477723173)) (node (lf 117661972979858) (lf 8781496940485470027802) (lf 117661972979858) (lf 117661972979858)) (lf 141304224768221)) (node (node (lf 101165808427156) (lf 6862945483724127797272) (lf 101165808427156) (lf 101165808427156)) (node (lf 7084346957107568115856) (lf 135805659644014) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 53332690034775) (lf 936852087592419364) (lf 53332690034775) (lf 53332690034775)) (lf 9482770506747171700928)) (node (node (lf 18144022421519) (lf 9150593952646429409308) (lf 18144022421519) (lf 18144022421519)) (node (lf 11585104751533025091634) (lf 6936669404126758780942) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1612353544697692198) (lf 15570960582) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3359035))) (node (node (node (lf 11074183301) (lf 1080949679992627228) (lf 11074183301) (lf 11074183301)) (node (lf 125906229502117) (lf 9150666047623862812768) (lf 125906229502117) (lf 125906229502117)) (node (lf 96718788228421268288241696) (lf 936852086518677524) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1859763)) (node (node (lf 83418980840616371656237074) (lf 864786795630952494) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 103915728511117) (lf 1062947929088426016) (lf 103915728511117) (lf 103915728511117)) (node (lf 1108007568553951430) (lf 8781641055673546145818) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 9445872513899808129212)) (node (node (lf 18143888236565) (lf 8264952076524132401176) (lf 18143888236565) (lf 18143888236565)) (node (lf 93091568025198314593337364) (lf 936833394283855884) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510338141) (lf 1153035864823037988) (lf 6510338141) (lf 6510338141)) (lf 3260685)) (node (node (lf 122606218076311) (lf 8855211866882985787432) (lf 122606218076311) (lf 122606218076311)) (node (lf 68723570860085) (lf 6936714440123032567822) (lf 68723570860085) (lf 68723570860085)) (node (lf 1941613) (lf 1071986466974711916) (lf 1941613) (lf 1941613)) (lf 3195211))) (node (node (node (lf 122891) (lf 711652313672171544) (lf 122891) (lf 122891)) (node (lf 1384489) (lf 114358605504524) (lf 1384489) (lf 1384489)) (node (lf 9445602264933595480224) (lf 1071971070456479764) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 16443547861)) (node (node (lf 7822230220957885309074) (lf 1026943870007279712) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12819243183) (lf 114361223217200) (lf 12819243183) (lf 12819243183)) (node (lf 6510256153) (lf 8117360113933724549152) (lf 6510256153) (lf 6510256153)) (lf 70927023841345)) (node (node (lf 33537050976269) (lf 9150593950447406153752) (lf 33537050976269) (lf 33537050976269)) (node (lf 1515699) (lf 936852085981806604) (lf 1515699) (lf 1515699)) (node (lf 141302345474257) (lf 990906279042711600) (lf 141302345474257) (lf 141302345474257)) (lf 3195163)) (node (node (lf 53330676293661) (lf 9371783751342576058408) (lf 53330676293661) (lf 53330676293661)) (node (lf 103916399665325) (lf 990900779202871310) (lf 103916399665325) (lf 103916399665325)) (node (lf 1135039063399366828) (lf 1153051260938616940) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3539297))) (node (node (node (lf 1215997190170861578) (lf 756690508969213980) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 1044936280432255140) (lf 127555362471950) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1712327) (lf 8707583863400931000346) (lf 1712327) (lf 1712327)) (lf 8523849851)) (node (node (lf 1677910037) (lf 7084252369413516525592) (lf 1677910037) (lf 1677910037)) (node (lf 62125695672361) (lf 15570878515) (lf 62125695672361) (lf 62125695672361)) (node (lf 68725987057693) (lf 127557308776480) (lf 68725987057693) (lf 68725987057693)) (lf 116061638510497148659695712)) (node (node (lf 121506840682645) (lf 8264898035527627112476) (lf 121506840682645) (lf 121506840682645)) (node (lf 3825639449) (lf 8781641047976964751372) (lf 3825639449) (lf 3825639449)) (node (lf 64328745918501) (lf 127556637917244) (lf 64328745918501) (lf 64328745918501)) (lf 3375401)) (node (node (lf 123705863938193) (lf 9372062974519473537064) (lf 123705863938193) (lf 123705863938193)) (node (lf 9298023808194401697964) (lf 1071984264193359886) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 132507192107241) (lf 3424627))))) (node (node (node (node (node (lf 548869) (lf 3424633) (lf 548869) (lf 548869)) (node (lf 123708011454609) (lf 9297969755648862617644) (lf 123708011454609) (lf 123708011454609)) (node (lf 4362592315) (lf 8117261028144852451348) (lf 4362592315) (lf 4362592315)) (lf 132507191877809)) (node (node (lf 88520417992845) (lf 864776900026302492) (lf 88520417992845) (lf 88520417992845)) (node (lf 12483674284) (lf 114359141818388) (lf 12483674284) (lf 12483674284)) (node (lf 1958087) (lf 8117306067439661121562) (lf 1958087) (lf 1958087)) (lf 17114816699)) (node (node (lf 2214797333) (lf 9150287705672744402968) (lf 2214797333) (lf 2214797333)) (node (lf 11216124835161333661736) (lf 140754065866880) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 12839492374438441811996) (lf 8707854082677108604960) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304358772929)) (node (node (lf 121506572181645) (lf 6641602571436743295004) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953526453) (lf 5682263785514463297550) (lf 12953526453) (lf 12953526453)) (node (lf 15369789605) (lf 999913479102775356) (lf 15369789605) (lf 15369789605)) (lf 3244337))) (node (node (node (lf 89070240841860) (lf 86871082819614) (lf 89070240841860) (lf 89070240841860)) (node (lf 55528088969251) (lf 9298167925027583557696) (lf 55528088969251) (lf 55528088969251)) (node (lf 17114325167) (lf 891802896105242644) (lf 17114325167) (lf 17114325167)) (lf 2023669)) (node (node (lf 1812111379) (lf 1116979578671136798) (lf 1812111379) (lf 1812111379)) (node (lf 11879686285) (lf 1112511164086730778) (lf 11879686285) (lf 11879686285)) (node (lf 6241820693) (lf 1062958374046236698) (lf 6241820693) (lf 6241820693)) (lf 141304224719069)) (node (node (lf 85232590831888008332066826) (lf 9297915701458217795608) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8855301943827363070096) (lf 129757942800492) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 69825364451415) (lf 990900780679266340) (lf 69825364451415) (lf 69825364451415)) (lf 3227907)) (node (node (lf 52228882882575) (lf 9372062967922403770396) (lf 52228882882575) (lf 52228882882575)) (node (lf 12685107355) (lf 8781343811501069385742) (lf 12685107355) (lf 12685107355)) (node (lf 136904835916005) (lf 127558114394204) (lf 136904835916005) (lf 136904835916005)) (lf 3277117))) (node (node (node (lf 319495) (lf 954855485616971816) (lf 319495) (lf 319495)) (node (lf 8412526040113556504708) (lf 9372081019704308629600) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691323553) (lf 114362498056212) (lf 106115691323553) (lf 106115691323553)) (lf 8389566565)) (node (node (lf 99516071190675) (lf 1135009370343440442) (lf 99516071190675) (lf 99516071190675)) (node (lf 130303739076749) (lf 114361223118884) (lf 130303739076749) (lf 130303739076749)) (node (lf 712789) (lf 8781713113267584204826) (lf 712789) (lf 712789)) (lf 115457138711704186634747966)) (node (node (lf 33537051025429) (lf 8265006119719660945432) (lf 33537051025429) (lf 33537051025429)) (node (lf 134702859460773) (lf 936836692818788364) (lf 134702859460773) (lf 134702859460773)) (node (lf 70925010329633) (lf 8781650068370359042084) (lf 70925010329633) (lf 70925010329633)) (lf 3244303)) (node (node (lf 8191210140627843104918) (lf 7084360464600666636328) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723839311925) (lf 8781388847497343172622) (lf 68723839311925) (lf 68723839311925)) (node (lf 13429788193594314408036) (lf 1062970472298020956) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3195229))) (node (node (node (lf 1206988891270258698) (lf 837753103238774808) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 3825606697) (lf 806229005224329230) (lf 3825606697) (lf 3825606697)) (node (lf 15369674885) (lf 8707863083279293595668) (lf 15369674885) (lf 15369674885)) (lf 974951)) (node (node (lf 2080563219) (lf 1117024658647875696) (lf 2080563219) (lf 2080563219)) (node (lf 11745419407) (lf 114361826246707) (lf 11745419407) (lf 11745419407)) (node (lf 794649) (lf 8117414157129253093408) (lf 794649) (lf 794649)) (lf 70927023743041)) (node (node (lf 88521223397517) (lf 9150666008041444212760) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564851) (lf 127556637523980) (lf 1564851) (lf 1564851)) (node (lf 1013431976714698912) (lf 1153035865628344368) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3178785)) (node (node (lf 10625756967207516225560) (lf 9298023796645367906344) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 106115557138605) (lf 1153030365788504078) (lf 106115557138605) (lf 106115557138605)) (node (lf 69826438291503) (lf 1071984269427851356) (lf 69826438291503) (lf 69826438291503)) (lf 3178861)))) (node (node (node (node (lf 155659) (lf 3375485) (lf 155659) (lf 155659)) (node (lf 8265006124671624773776) (lf 9298023798844391161900) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 4228341791) (lf 9445426601454356086804) (lf 4228341791) (lf 4228341791)) (lf 141303419347121)) (node (node (lf 97317584773261) (lf 1116978479159509020) (lf 97317584773261) (lf 97317584773261)) (node (lf 33538393350181) (lf 990890334245060628) (lf 33538393350181) (lf 33538393350181)) (node (lf 1958031) (lf 8117360110635189665818) (lf 1958031) (lf 1958031)) (lf 70926889492573)) (node (node (lf 88520954929301) (lf 6346391613663047041048) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751783057) (lf 122059750793310) (lf 106114751783057) (lf 106114751783057)) (node (lf 139103053717661) (lf 6936768495413189017636) (lf 139103053717661) (lf 139103053717661)) (lf 141304224686305)) (node (node (lf 8117288054694580748428) (lf 8265006121918684200988) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12953526441) (lf 891794099609436174) (lf 12953526441) (lf 12953526441)) (node (lf 15638241445) (lf 1153035866433650748) (lf 15638241445) (lf 15638241445)) (lf 3424565))) (node (node (node (lf 303109) (lf 131951059927107) (lf 303109) (lf 303109)) (node (lf 88253503491431971867082756) (lf 9372026958916594040896) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738222010401) (lf 8707601874500905631764) (lf 35738222010401) (lf 35738222010401)) (lf 2007219)) (node (node (lf 14161191059) (lf 810740301567524904) (lf 14161191059) (lf 14161191059)) (node (lf 15906218149) (lf 114361223086112) (lf 15906218149) (lf 15906218149)) (node (lf 16443482325) (lf 999913476821073946) (lf 16443482325) (lf 16443482325)) (lf 141304224522429)) (node (node (lf 102815008776339) (lf 8264916047727113371672) (lf 102815008776339) (lf 102815008776339)) (node (lf 1482931) (lf 936826797213990924) (lf 1482931) (lf 1482931)) (node (lf 12913288357932669026390) (lf 1071965573972082724) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 3211529)) (node (node (lf 88521357615247) (lf 9371720695450234617886) (lf 88521357615247) (lf 88521357615247)) (node (lf 16845856923) (lf 891800696679301134) (lf 16845856923) (lf 16845856923)) (node (lf 136905372803241) (lf 127558248611934) (lf 136905372803241) (lf 136905372803241)) (lf 3375425))) (node (node (node (lf 13355835527) (lf 1135006070465912884) (lf 13355835527) (lf 13355835527)) (node (lf 11342766243) (lf 9372081032898448162936) (lf 11342766243) (lf 11342766243)) (node (lf 141300197728433) (lf 1062958373643583508) (lf 141300197728433) (lf 141300197728433)) (lf 16980582645)) (node (node (lf 117108525703317) (lf 1135012668878323776) (lf 117108525703317) (lf 117108525703317)) (node (lf 61026184060967) (lf 990882085961695268) (lf 61026184060967) (lf 61026184060967)) (node (lf 8120967255) (lf 936838893184253984) (lf 8120967255) (lf 8120967255)) (lf 9445881521099734106302)) (node (node (lf 51131384569883) (lf 8265096191712208519192) (lf 51131384569883) (lf 51131384569883)) (node (lf 9002857885867424759956) (lf 891802895568371724) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8657838113) (lf 114362498285616) (lf 8657838113) (lf 8657838113)) (lf 3178773)) (node (node (lf 1318945) (lf 9297969753449839362088) (lf 1318945) (lf 1318945)) (node (lf 95509714830349899919622172) (lf 1044931880103051278) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 13429788193594314358828) (lf 1062971571809648734) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3342685))) (node (node (node (lf 85771571798148) (lf 1008889889079164952) (lf 85771571798148) (lf 85771571798148)) (node (lf 101716705222821) (lf 135802974748686) (lf 101716705222821) (lf 101716705222821)) (node (lf 15302557828) (lf 9445804903823055896596) (lf 15302557828) (lf 15302557828)) (lf 2023639)) (node (node (lf 10671546515) (lf 1144050654458658936) (lf 10671546515) (lf 10671546515)) (node (lf 1450033) (lf 1112510066856788028) (lf 1450033) (lf 1450033)) (node (lf 6241869907) (lf 990900780410830880) (lf 6241869907) (lf 6241869907)) (lf 70926889590849)) (node (node (lf 103914386186389) (lf 7895918118056491204636) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564823) (lf 990906276626792460) (lf 1564823) (lf 1564823)) (node (lf 6913040483) (lf 1044957171152568368) (lf 6913040483) (lf 6913040483)) (lf 3293473)) (node (node (lf 123705863954589) (lf 9150593959243499175976) (lf 123705863954589) (lf 123705863954589)) (node (lf 139101174472877) (lf 1062963870799069198) (lf 139101174472877) (lf 139101174472877)) (node (lf 13503584177088541573166) (lf 8781713150650979549278) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3309933)))) (node (node (node (node (lf 548899) (lf 3359103) (lf 548899) (lf 548899)) (node (lf 6644080675) (lf 8855446057362144362542) (lf 6644080675) (lf 6644080675)) (node (lf 8523341855) (lf 891800697081954324) (lf 8523341855) (lf 8523341855)) (lf 132506789224625)) (node (node (lf 792721505079378060) (lf 783713206245113886) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 59927477755949) (lf 806232304564568090) (lf 59927477755949) (lf 59927477755949)) (node (lf 14430150867) (lf 936852086921330714) (lf 14430150867) (lf 14430150867)) (lf 68726792364093)) (node (node (lf 828750302635278484) (lf 8855148807692109463576) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 106114751766673) (lf 129756332187756) (lf 106114751766673) (lf 106114751766673)) (node (lf 138553297895580) (lf 8191147092427720228900) (lf 138553297895580) (lf 138553297895580)) (lf 141303956250817)) (node (node (lf 1302559) (lf 8265105201110486532124) (lf 1302559) (lf 1302559)) (node (lf 16711622825) (lf 8781316789903305113614) (lf 16711622825) (lf 16711622825)) (node (lf 16443547813) (lf 1071984267280367676) (lf 16443547813) (lf 16443547813)) (lf 3424567))) (node (node (node (lf 10000375941) (lf 711654507528044572) (lf 10000375941) (lf 10000375941)) (node (lf 88255274414894044227608580) (lf 9150548947436481200212) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 35737953509409) (lf 8117360107336654782484) (lf 35737953509409) (lf 35737953509409)) (lf 2056403)) (node (node (lf 46732801122323) (lf 1008900884195442732) (lf 46732801122323) (lf 46732801122323)) (node (lf 103915728511141) (lf 999897534305124384) (lf 103915728511141) (lf 103915728511141)) (node (lf 1761367) (lf 1153035864151949338) (lf 1761367) (lf 1761367)) (lf 139104127525053)) (node (node (lf 102265051635858) (lf 9371720692151699734552) (lf 102265051635858) (lf 102265051635858)) (node (lf 1482805) (lf 8781316788803793485836) (lf 1482805) (lf 1482805)) (node (lf 17114587295) (lf 127557308809252) (lf 17114587295) (lf 17114587295)) (lf 3178765)) (node (node (lf 122606352326807) (lf 6862963506918730334248) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738222026781) (lf 1044923084009897998) (lf 35738222026781) (lf 35738222026781)) (node (lf 1117024664621449384) (lf 129757942956140) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3522881))) (node (node (node (lf 2751668231) (lf 1135039055815114819) (lf 2751668231) (lf 2751668231)) (node (lf 11745419427) (lf 135802974732300) (lf 11745419427) (lf 11745419427)) (node (lf 141300197630113) (lf 999913476418420756) (lf 141300197630113) (lf 141300197630113)) (lf 16980549861)) (node (node (lf 117110136348821) (lf 1117009265485086804) (lf 117110136348821) (lf 117110136348821)) (node (lf 61026049777679) (lf 846775148047990832) (lf 61026049777679) (lf 61026049777679)) (node (lf 8120885273) (lf 9445471644047699640352) (lf 8120885273) (lf 8120885273)) (lf 2105473)) (node (node (lf 33537319477261) (lf 8412724187497681911832) (lf 33537319477261) (lf 33537319477261)) (node (lf 466983) (lf 936845488911941644) (lf 466983) (lf 466983)) (node (lf 141302345490641) (lf 1062958375522631728) (lf 141302345490641) (lf 141302345490641)) (lf 3293461)) (node (node (lf 35736342749209) (lf 8855274917277769089064) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557187757) (lf 1044938477172916238) (lf 106115557187757) (lf 106115557187757)) (node (lf 131957302001836) (lf 130857454665838) (lf 131957302001836) (lf 131957302001836)) (lf 3318163))) (node (node (node (lf 1171471) (lf 1134990678645768216) (lf 1171471) (lf 1171471)) (node (lf 1044931881915957412) (lf 999877188910473230) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 876611) (lf 936836693758312474) (lf 876611) (lf 876611)) (lf 9445854497302812360888)) (node (node (lf 14429642887) (lf 6346382606463792283672) (lf 14429642887) (lf 14429642887)) (node (lf 62125695688745) (lf 13960265907) (lf 62125695688745) (lf 62125695688745)) (node (lf 1810525) (lf 1071965573703647264) (lf 1810525) (lf 1810525)) (lf 70926621089857)) (node (node (lf 121508719730843) (lf 6641584557038233780252) (lf 121508719730843) (lf 121508719730843)) (node (lf 9076653869361316282518) (lf 1071971069919608844) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 126459139874978) (lf 114362498383932) (lf 126459139874978) (lf 126459139874978)) (lf 3260709)) (node (node (lf 123708011454623) (lf 9298239969427482083368) (lf 123708011454623) (lf 123708011454623)) (node (lf 139100905971869) (lf 8781641049076476379150) (lf 139100905971869) (lf 139100905971869)) (lf 62129856946225) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 9371954894725486215220) (lf 1368227) (lf 1368227)) (node (lf 12819325103) (lf 8707583860102396117012) (lf 12819325103) (lf 12819325103)) (lf 9445818464107209818288)) (node (node (lf 936845490254913678) (lf 954849992085504030) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 59926403915789) (lf 135803645935642) (lf 59926403915789) (lf 59926403915789)) (node (lf 1744981) (lf 114362498105370) (lf 1744981) (lf 1744981)) (lf 141304224768189)) (node (node (lf 1269787) (lf 7084306412609045069848) (lf 1269787) (lf 1269787)) (node (lf 8855301943827497320616) (lf 140751448465536) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 69825498701915) (lf 8117414159328276348964) (lf 69825498701915) (lf 69825498701915)) (lf 9482770506746634698944)) (node (node (lf 34636831121423) (lf 9371954881531346681884) (lf 34636831121423) (lf 34636831121423)) (node (lf 94905178124558541550665754) (lf 891797398144368654) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 131407277777123) (lf 129756332343404) (lf 131407277777123) (lf 131407277777123)) (lf 3391803))) (node (node (node (lf 1220741) (lf 1144000075715338268) (lf 1220741) (lf 1220741)) (node (lf 6641602578041397330052) (lf 9298240000213807661152) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 96718788228421268288176160) (lf 8117414150532183326740) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 1728691)) (node (node (lf 83418980840614172431630340) (lf 864790094165835828) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 130304812916909) (lf 1112518861070893088) (lf 130304812916909) (lf 130304812916909)) (node (lf 1108007568553951382) (lf 8707863086577828479002) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9335178535360133824700)) (node (node (lf 18143888236557) (lf 8855247886883911794712) (lf 18143888236557) (lf 18143888236557)) (node (lf 103916265447589) (lf 8117261023746805940236) (lf 103916265447589) (lf 103916265447589)) (node (lf 70925010329693) (lf 8191345250811324891172) (lf 70925010329693) (lf 70925010329693)) (lf 3293453)) (node (node (lf 122606218076303) (lf 9150359772062875484200) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723570860077) (lf 891802895702589454) (lf 68723570860077) (lf 68723570860077)) (node (lf 68727060930661) (lf 1153051260267528300) (lf 68727060930661) (lf 68727060930661)) (lf 3260747))) (node (node (node (lf 221195) (lf 756688309945958424) (lf 221195) (lf 221195)) (node (lf 2751782949) (lf 135803645820940) (lf 2751782949) (lf 2751782949)) (node (lf 9445602264933327044768) (lf 1153035863749296148) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 16443547829)) (node (node (lf 7822230218758660702340) (lf 1080987065535823968) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879702671) (lf 114361021423664) (lf 11879702671) (lf 11879702671)) (node (lf 991317) (lf 8191147090228696973344) (lf 991317) (lf 991317)) (lf 70927023808625)) (node (node (lf 51129237020685) (lf 9371954879332323426328) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564857) (lf 8781496932788888633356) (lf 1564857) (lf 1564857)) (node (lf 123709890896033) (lf 999913478297468976) (lf 123709890896033) (lf 123709890896033)) (lf 3244315)) (node (node (lf 53330676293657) (lf 7822284270745919422504) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100906021045) (lf 999907978457628686) (lf 139100906021045) (lf 139100906021045)) (node (lf 1957999) (lf 1153052360450244718) (lf 1957999) (lf 1957999)) (lf 3375461))) (node (node (node (lf 9961448981879698046982) (lf 774704907478728732) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12550791341) (lf 806229005626982420) (lf 12550791341) (lf 12550791341)) (node (lf 1827025) (lf 6493992588950267789338) (lf 1827025) (lf 1827025)) (lf 8389615675)) (node (node (lf 1677910037) (lf 7895909108658213191704) (lf 1677910037) (lf 1677910037)) (node (lf 62126769446957) (lf 15570878643) (lf 62126769446957) (lf 62126769446957)) (node (lf 12839492374438441861204) (lf 1062963872007028768) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304359002353)) (node (node (lf 103914654638221) (lf 8855193845887406506012) (lf 103914654638221) (lf 103914654638221)) (node (lf 8120639541) (lf 1044957168736649228) (lf 8120639541) (lf 8120639541)) (node (lf 1603345245797105700) (lf 1062958376327938108) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3424553)) (node (node (lf 123708011454621) (lf 9372080988917983051816) (lf 123708011454621) (lf 123708011454621)) (node (lf 9298023808194401697948) (lf 5903651739295679725588) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 132507192107217) (lf 3539315))))))
set_option maxRecDepth 524288 in
private def p27330 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19027aac05b008600ac031873710161d0c03c873b10021d4c0d28d870aaa3d547abce8d18793d5605381090176127c289475b82fa30f4018816b192e029c02d80630e6e202c3ad8e73090a361a3fac7d70fe93d3e1468f4e9ea716042c686409ea30a8c7a7c2df12ad3d3611280b89e971a141444eb3811e3aca7a4c08f1c893d1e10d8f429e8b05ac0994f4385c20a127a0c6970a050926085854b03d10906124801f04813cfe22c838707220362789ce970b991e6e1ad87b90f351d76406875c8edb3c4c3b64f3d9e7a053c0ad8c769e7b33e40a08cac99730e3c22c47c799721f1a79dc5b70b6a15cc2d24ea19d42173279cc76903d132662fb8da098e731cc09f8159193131ce673814d18e53cde3978f35901a1ce2799c1af1c8d3cc634b85ca9e5f158c24a45598ab21252793c3911e12046a5a4c41b1e4e072a59fc3911e12044a1d8c33108420ec259ccb3902ae05040ad8b3e96732d240b1814f16712d265a4814b18f13cb646888c90dc22332795c54d0a053ca619883b09e4f0d8c22c44c18cde1302792cec703c13c8e3ad80bb10161d3a790c43106093c7e0a6815f192e391c61e4f1d8b1e362278dc2ad1e33086c1444eb7920a01b449847fb8ff618924c9ceb713251f6e01b816d015a03823b2c7db0ec93c5e08a88fc9e2b05040a98c049e271fcc399423b822a21a211cc239047611b2788c19b1e1f1514786c10b03c53c2e083802d01751d4640687509bf737ec1c88f0986de1162783c03b00de142c2354f0589623bfa781c04108d93c0639e8ec703d13bfe01f84709dfb041c05d4efb89ce078277cc8010ea53bde10d82449deb0784779c75b10161d9a3b8c7ad0ee139ae3378e6a9de310c40f2444988920ddc33987229ddf055c2188739101a1da47714eed836604ca775c0a701713ba6110828a9d9700e47654ee7855a255a772c21b05053b8e2a28ee1821607a276fc21b047d3b760b3806e9db7276c1da89ce9db30e4422c4ed78a7e140a76ac01d026d38e61568e389da7127c2824ed180723b0e10d8ec29d931ce440687691d911e9e3f987a69d9f163c12247418f5a1d02766c13b00dd3b2e15680749d93042c0f04ec78fe61db2754c28b1d520a1a762c80d0f8d3b0e156823e9d830bac4ab4ebf82b6140a75ec4a908d53aee01d8eb98b1e11b275bca0f00da233a75ac0871d6706040374eb180560192757c21b004d3ab60c182129d570e9c09a47618fe61d82754c21b05953a9e34f86a90c813a96155821b04853a8e74980649d43141474fc5791d3b127c2374e9b8d2e0a840b185cb1c02019a74cc5cb1d2f3a1c3e64449889211541bb4e95866a0ccc0134e939c02172a748c263045d1e263eb87889d1f3a3c6e5853d1ba53a3e2a185491b853a3601f84b108d53a2e02d803102a2018a744c03100d238042e44e878fae1fba742c04108dd3a0e1ca811a9d0303c425f4e5b8cd6108c72d46d18cd61b4273fc18302f612d273ec74310161cb240bc5550a291f0e3e1847a8e63200439847f78fee205a3f4c80d0fd1385e3348e169cf70e6470b4e79819e045a1cfc32b073d39de1b1835f038539d63d788199032205a72ece5d087539ce27a81a5024d39c61b7845e9cdf049c736ce050e6d39ae24b84c09cd30dc40e147b78f6e1ee440a478f90121e3a3cec8190f39399e59b8e65827e30320e4c1c9067939662fd85f91bb538363348e588c6f18dc35d477d84d20d6c706877c86a3196c1a8433d86520cf2731c66b0d061b323fbc81910051e063fb8780900f1ecc3c6c809100d0d4e197835283931e3440241c5838a0dbc0e44e6183c6397e39c8cb9901a1da2394c7290f6d1fe665c8b7b027e34123f2c7f70fc91cae39587f90c4939763d8878d90261e3272dc6870da11e4e395879306b51dfe3d988090efd1f8e40c87e29cb3193c33b4bff82b22ffa72bc63906ed39560a6813f18350d36197834c86a30cbc1a84e538cfe0e76195839c9ca31a0c367495784360a123aac0e902311706497895b0b82255a360c7f30ea90d2e197834a8d7b1b0431486bc8caf25ec4e383bb13a51946334865112a118d632b86bf0c6a16622bac6590d7d1026204844108c30d6c70687ae84b319b412c85750b45047631486370969045608e836302291176230835f08b9393e5148a410dee2912726c35f06da09e2524ca2b14921b745254e4b82fa12c42894e498366391e05681329c8b0604721c03b00dd39060bc8e3c9c7f033c71ec03700dd38ee1638e39807201c271bc037030e01ba71ac03b08d938ce01d807084fb0ae4038427784ee0d8413e4951872e19ea4a7c94f12a22554262895c929f25344a984c9129d253626784db129938c632886749c5f00cc14880651c5b0c0c715c739101a1e12714c5031c4f1cf43e5c7f30f95389615a85d68ef31f5c3bc4e23874a06c40984e218bfe175a70fc2d500f537fe0198dff00c9387634b85cc80cb016c0324e1b8126384a70cc60b0bad385e32786789c2b0ad4038407b80ba01ea709c2a700e138462fb85c89c1f0d6c3c58e0d90321e4a705c10503c5382639b8e0790161d0a702c80b0eb5380e3ae880d0e8938063f787d70e7d37fe1198dfd8e761dd64008774819b13ec3248698818b031406680269bf70e44100811a9bf301b46fbc1f903290c5618a806d059537d6139826d06ed) (q (ReplayFast.packedGroup 6 0x1cf43e5853b0b722b9c5758583187a15447238c968aa31cf43e5873709e61ce428085030cfe104432485508b0714ec2c18d8709da129c28047dd853e347414689568e73381427981290ce700543cb45838a76156c6c7868f094e141a229c4f30893029c09442e58276068c09d853b1b1636342dc81231b0a016c39f87370e7a3a1c70287cb05ca172c3478d8f0ab6361c27687970a02005425387f3187a059464b42e59b160a7c68e828d0e6e381c0fe81ff008601ec166831d04e236220fac1231b0a362c6bb82e503ea3ac45748aed053e347410d81a3029a057c64b8c3d015a00f40988027075a014402983770256114c10641f59b1a16e439f873b1d0e1fd439881f50b92172c2bc868b0d1e363c22b820d01f600ac021805904ba362430a85b30e3e166c36185e885cb04ec0d18d8d1b1616e40918d850e7e1cdc39d8e870e623be417285c90b96191c3468e070276361402d8ae715d6104c015804300f60b5c16c8551192e059422445519c0a13cc3cb8465002a118c09486250f460e72224c13b1b0a2b9c5758c3d094e04240618059017608b41bd833b01ce383a172cd8b03eb0a7c78e8d1c834700ac03141239b162ba457687390be6048c0d181f50ac207dc6c785f50bf636246c68d4b08922f540dc81b505ca37d419244499b161ce40d185611b1e17ec6a585f51b1a1544091819708261d1479a8eb08347362c0d187dd0346362c2c181a302461ce42f98d8b1b1a17d46c78d8908ae2ba4576802b1d62018c146829f1a3a09c418f842505b63d6c0d981ad06ee1124339869d0daa1c820d1c1230e72362c39b8e071e6636343ad81a29e6717cc5748aed0bea17dc6c78d4b1b12115c7378bd5011a06e40da8df505be0c92737c7371c0e1d6e0cb8413808601e2091c7390eb6362c09184130ac2363c2fa85fb1b1a160c6a5485185323ac2209c4130fbb352c14c8f328827104c6c685839d621546146829f1e8e3472209c5f315d22bb42fa85f71b1e352c6c48457041a00ac7588063051a0a7c68e821b04e20c7c16e82db025630f40a28c97026604d400e80b30b0504ae087811106ed048e39c8d8b024615846c785f51025048e39c8d8b024617dc6c681a30e72362c09185f71b1a122c6c3875b0e6e01840958c97026602b461e803100ee0bbc39d87310e6e381c04d8043041601ec07d82f700b104ae1778e051c0e04ac0d2807d059a3aa20d1c48f17a9048e6c5875b0e7220446a587371c0e1cec39887410be613dc02d81cf15ce2bac6c685f50b72363c6c48457041e083404680fb17aa00ac021807900f6016416682d704ba0c7c1518d1d04ca048c64b8133026a0ebc1d680ad1cde1b5439086730ea9048e20981a5034610243cd87dd0aa2263c42881230f853d76021807a9eaf16e42478d8c8f6f1fd43c48305060617bc20683810dba19f421e87b70d313d0e2438d8c9e6701940188f569d1302b406d481390223632095c39b102613d403c8009025539ce39b8e070e7e1fd402d85b905aa208403d807d0a5600343cb4e6f890a35da72ac1a50fe625360048078904316e416a85ee902706942458d869023121c6bb480d8be60a3414f82991a3a352c10d8f431b1a17d46c78d8908ae09c418f82cd05be2f54031880b80861cdc703807a8eb71d6c404cbd5100312246bb475b82761d6c6bb47ff809e35da3fec05b1d111fee0188e6e8fe7017c73947e1828a3952338c4e912991676333859c87430cac1d046638cc619c2364c6650d911b1e33286c68257017c095412580be0492094c05f0251049e02f812680fb017403e433b86520cea03fc05d00fd01e602e807880c7016c031406780b6019a034c05b00d11ee60b28f328f471ee43d147bd90121ef23cac8090f291eb640487e08f571eb43d5477b8f5a1dea3acc7ad0eb11d363d6874c8f7720343dd4773901a1dca3ebc8130ff51f4640988108f3f204c3cf47a98fae1ea23e0c7f31041006640080188f2f202c3cb472590161c923dfc80b0fa118963ff86248f7b1ff4312447b8f7e11ea3ddc7bd08f51e663e0847a8f2f1eec23d435b8f320d6a3cac79706b51c9e3ca835a80331c9c00c47258e4a006273dc6691cf53a0624d8e809ca319ac7284e318cd238c24a8c66912a11b3633586cc8dab19ac36a46cf8cd61b3a33dc6690cf519de33486768ceb19a433a46d38cd61b4a33cc6690cf10d3e197834e8b4b19b42d245a38cda168a25ec66f097912fe33784be898719bc2614651855e255a2d6c5ad0ca13d566a587391e922d7239ccd7709121ce23eac7f30fa939be02d8145014e39bc0344281804a0a0409b47438546255a39ccd7717aa3d5409d8d8b00b62bb4574804300563d743a180ad0266065c0d881ad00f21d14406873900ca0a7c68e803d0436009c0298f6186ee04441a180d88e873d5409d8d8b0e8630f23f7c2a304851d4e13882428e8700ac021805b02123c7468e829f00ca1cfc39b87390e761f5c405880d10021fbc39287430e5e1d4c03c8059032e04cc00e80a308d611b424f8579017e1724112847700313c760208f1d08d93d7e02084af0b2e11c27aecbd51aee3d547adcc97028a3d5a7aac75b00b6010c01580630e6e1cec40588010e861d4c03c81971eaa325c099801d014602b461e810901763d6624f846a8b072bb4574828d047e090c32f8583075e) (ReplayFast.packedGroup 6 0x1f4a2d9cb5d02462f542d98d851aee36247c68d4b1b1b1624236803f090e30f46c6815f05aa3c7a7c6cf7f02453e2e1d781369eb70aa42eb45b396ba2f540158d771b123d6c68e85b31a96098c0218e8d187a121c6c681091f0f06a473ece7d00b116ce091860d008600ac5748aed1d1a162461e846d08d2007c25484af02123e1c3a3873100b209742d985a10c821a842ea4f89871a19e2071c02504850376071801d01b93e1e7ae82cd1f0b0aa41424f83829a127c40846bb8c121aea79bcf3700c53e060d280789eff0aa43b14f7d851a175a7b7c2af0bad3a7e1578e9e9ed73cd403448138d5617520fcc123102607e47b4c0870f6f0ad471941f997aa204c0bc8c3d02461edc01d8f771a963da468e8263056a3dbc03881a903f236347b5810912313dee1c4834e9ef30e24330834e9eef023c456c2c11c65204e6bb848916ba1edc09d802b024622b41548d4b00d22f5439b8e070352204a7bac73700d13dce020859508e13dc670480689edb1c8c3908f558d061b523f2c4230d0e1b522d1c5f31ed915ce2b985a286b71f941ad48ad96ba00ac3db813b02463a7c6bb8f5500d21cdc70388ad09122f52456cd4b1a3a098c03b81a9013636344568f6b84ee3d5e2c48f6a9eab3d540914f43892e12fa3dbc7b71a3a3d5c0bc8c3d051a38cc04780871a962f541318d771ede06a47a14f6f808600b43a3873112ad3db62bc85d68f6f3d5c0b38c9702f230f405381811b0a13cc146813b024638ec0438bd500861eda7b5c5fd0bad3da62ca8e349d3f01042ca847104363c6c123824307123a7a7b3c4f3025112ee276850081f312ec07c481189da20427b2c74100c53d8e39b80629ec318342c585d69eb71e6c0914f5796ba0a34091879b1a3a0a446a58f558ec636227a3c41f1e513c7e40581a29e3716442ed865908e13a7e06b834e9057196435d479b8082165423647638c1a06ee2c485d6835b176c28784708247048c5ae879b17aa021c72181ad0f362f540dd8d87035e325c27a812316ba021c0cb8d8b02f207b478d8c3d192e017c3b087630ef238cc14682a7055a352c68e80351eae11ec78f8e9f060220aa74fc0171ce608ca744c37701e703bc07980268f3706b40cb812316ba3d1c0478d4b08261d143b981eb1d123a7c6c5805d00763b2c3cd8d1d04c600bc23685790466005c3dd85b910253d1e0918b5d1e8e390a7a7ce0700f13d1e0d68e891d3e065c0918b5d1e361d843a4875a9e671d843a480789e3f1d8c7438e730b913c6e09d816702f2325c61e80a7024d3a7e27984ed192e06cc6c34e899b0a048c5ae8043030206b40cb8f491a9601e43a387311d963474017826300b23a340848c3c9ce715e471a4d8f84c600bc02189578212016241dc57908d903f607e8058902314f4280480d806a08dc74f80c08fff1a3c2fd85ca8f6f3c6c4ab82cd073601ec70181288bdf036c32f823d07160d320d6c811035a2022229c0bb09ce1402133c0871c8906b66c681ad1b1617dc3db8d4a835b36340d687b71a96114c16a8d8b0b72073c0d487450e961fa43c487f50b96172418283030bda17bc347869504cd114e6c687b71a9606b46c5812316ba0a4c68e81a90e8a1d743ff813b08a51ffe3cd8d4a88a7059c0bc8c97187a114c1cd8f1a8f6f048c5ae87ad811e191e1538e32835b048c5ae8d8b039e36140c081ad05aa06a43a2874b0fd21e6c2fb85b90b96172432387b68f370a341498075007234720d6c12316ba06046c58d4b1eaa023c2fa8d8f0ac2115c10741a98086387a091c1a9024636146c5879b0e6e06b45ea883b035e325c0a68066835b1e6c39b8d8b0352048c0d68d848f3706a40cb8e0708262f540d787ad192d06a640881a88aa3059472341a99b1606a46c685f71a961ffc0d48d8b024636144068eb1024636142a8879a9cdf3d4c2364e0f9d3a14123cdc79b1b1636342dc81231b0a06a4406873f1d0e17342bc873d0f9635dc2428d8708d213b4769479b8352362c0918d85101a362c0918d850d2a1a340d485bf0e6e381c5ea8d8d0bee352c2dc879b059a3d723cdc7371c0e1cfc3bc874117aa363402d8ae715d6104c015804300f60b5c16c87431a3a35dc2428d8709da069c3e1801708ca118c119862504ca1e6a406c02b0aa220323cfc43d0f3e1ec241dc2991076352a3d6c1231b0a05346c5805b1eae0b920d4c1a91011099e2b7826704c6103421e87b30f5a15fa3ffc08d05be1ffc042483b853e3d3c68e42198432009a41bc4ad0c81207e3d1881e8fbb057c01880688e5311e4281467382ca3a22324c5870b2e19020d4c811024636146c581a91cde06b6324814d02be325c61e81b1035a02b4758813b15d22bb414f8d1d007a086c339802700a635da339c03d1ec1192673781a285cb38142798673024d06a66c58d8d024636145738aeb0352352c14c82e500ce154609d8f1e85cb0b5414c85b90e7e1cdc7398e870f121fd470385cb06060c1441085ed00f601f4347868d049a102c1c086c9009207d63ca881c8353362c6c681231b0a07d417281a91e3e068a0d4c2ef0b72016c0e78ae715d61cfc39b8e870aa217242e585790c8e1a3c3468d8f08ae156c6c384ed0f2e119423186250e5206a40af8c3d007e11b20d4c837107606a421f45518e7e1fd42dc805b0fba0b342f78f1f0aa1160e27687968aa3))) (q (q (ReplayFast.packedGroup 6 0x9f2822c4f30286049a821c15b0a8213b47a0504182ae01a281fc21b074e0a2281ec68b0b8d40ee14c80649f2f10e47cb503982b240de2818f659eca1f3a81ac09509291276059849ca03f407c03450338cb212d2818ce6d00c540be0ac902da03e019a576c05115d940ae1ca811294330ce450c498786720a3c4c3502982ba05446745027829628e2812c03b08e1408e02387929fa3086c1234ef79dee0b2a7cbc54f03d139560828d4d867223ea444c36f06be046a115c22b045a0f4a264c88f111213244454a3b834a104a507c29b00d1282e21486d29413062c03a40d381a603240134761814e00c43b08128940f0cc41978a3a940b060c2004a039406283c50383b51415280e5018a09077a2812501c3b9078e280a0e6c0eb039903b601d846a81d303b407480269a1f05f4258803f01c12d360c186af0a3128ee0c184510d5e0ffa2cfc5810b3e3e6a51cce051c0e39524aec0f1004d255625e84cc8ec31d8439e806892a70a8414f8d0e9037206c6a6829b1a31206e14a82911a41139633e8ffb0d321f4440d44cd899a25744a984e512a9257627584e71475133626684d309aa2572125c2f50496102251bc29905260a5c5a64a358c8a3f424a7c79d101d19c60a5806689c7166423644dd807a036226bc0551d2913467cb8e030fe5132e4a784d709ba13442658a3889bb28dc26e8a3a89af138c33884d7146940860218f4f9e9e1cda4a6c94d024d407e7138500a03b04fc14c8066a0371f1428150198d8a14ca749ce9300d1405e15a8288a02b129c4085013826e40460128288a01f00c40af8062a01b041409e80a701761d3c805ce071f8540260569007874e04da3bfc6d30d9a0d7c314867884af009c74a825706ed11063bf8440a00b105436350038036008c12350018e421c7c32789509fff1a041cf4ffd88323ca27fdc67d0d8d3fe632d86851e520d7c20f865106993fde206843c8d071a0c3684ff5812601ca76bc4ed1dad048e02e81a509ea048c03c47538082086c2c787529fe700cc14f80649fe30ae403a479188521b5213ec03904f91e06116833b04d21e043c84fcb9f96391a7f7c16b0a2520de01b818700e912ce25988369fcf183401d82c10b123f9a7f6c16d1c8d035e01d858f04e211c415c824101ae01d27f5c02b1fd305640314fa383023e8a7f3c07508e2143c2ee4fe58d1614527f1c14d09e6140223dc47b1fc31f2c27f4e4982ca39227efc5891e093f1e40884ed1f8d3f76020858f08e13f6625486409f83042405d4fbf88ae0c9a6c2c08f1c811dee3bd87f09aef00ac2e48e0100c9339601880648f07381c3c14aeb8f120c1a400c5530a29048e3a687c2816f2bac09d80b70246390c6728801013d17be01d85ee99cb02dc575813b1f7d325e01b8fa895d735dc2448aea987b002402c47999d0e1e622f7c0ad0fb617bc03a4bd582163f02575c12317aa3f6461e80b7013e38f471b816d1b0a325c0918ce5033213cc05b8c3d006e042c2a581e30ed23b145754fd9816e30f401b8fd91fb705b47de4fd9992e048c6728199016e30f401b8e8d08d6042c6c2849f09e6152c0f187c70a013f5e16a807c9fab05d40374fd38d1e15342834fd186fe198a7e7c6c512151a1e0538b5c88471a1c21186ce9f9b10ac1924fcb884204da230c46108753f260d085411f6d361e01d8d868b0b16142c886409f8f1f2c23d4fc589763ed43a687ce9f8706642094e1382ea3ef26c3c0891c2530f661e812319ca35dc244848517aa361c0838fc180863ee27dfc03b1f7b0a9c03a4fbb8bee1ff2708c5b91c210d3e1c5834e9e9b1d643e744c18996078a24dc49b098112ee2a084ba9d5f05c4404c0ad026d02de05b88089b1b013c75744b9815e12e424e4d898146004c07083370469352e7c586408c4b1e8c3124b5d833613d40934ae79e9a1c9205bcae716ba02dc6c28d771b1236347bf8d4a9b1713cc0cc81271de6078a573c0b71b0a048c672854b16ba056403b8099034600ac021810b0e6e1cec39e8e070e623b1c02c824903c6102c0ce8d8915ce01ea575cf590a012b9e215838104ba36140918ce50a96362c5738aeb059a092c17a87931a961ebc192843b0c2a1a3c35ec6bd0ada238a799c4f303323ccc0934efd894e3bf27dcc1a10a8a3ede7da8f1d83c63476763874895db014c1bb40b796ba048c67280771d1a30f40a880b715d3041c04c8689822a216a29bc19900f1089605380ba816f3a3461e812319ca2d7474587370062054439d8ef9008606346c481070e6201dc02d8099022a3c7402c8d1d016e11a4438849f045a030a05bcd1d187a048c672810710462ba457685810b1a0d4c43282250e4a028c05b886b0952142c287864110de0ebc2a281390d1214dc6c34fb5834201e27d9c0791c12018a3f7c21b0fdd3ec608a810510b53ebe2ca8f049f5b0e2c08d45b3850a0a24128841f05d907e629f84fe8247048c0fc85b31f5700ec7d4c2b500e93e9e2c48e349f4b0b1c01c80749f47023c16080729f4302ec0318f9f8d821cf27cec29100c93e6e11085769f1319547c447fb834a1fea7ccc2db05093e5e0d2807c87631a141d84f958ac214527c9c21f004d3e4606c80db0cc20d327c7c65f06a53e3605381450fe5164e11f82430b260d3a78fc60f0d5617622d9c8010b651f4e3a087c285d70bac14547bb8f76) (ReplayFast.packedGroup 6 0x454e0cb819b065a327a8a8c13f03c543462a090d0a29f05ac09a514d82be1a3c74951498bee375a818c13f2062452210ec21d004d452e3f28134a29304fc5ae4e2d9c5a40ea8a3c2911a5945161c38376a27f0cc4199828a9dbb44fc76e51438212052405d51419d2e173a89fc01d035e059c099513d8cde19ac29c513b852e1a5c2e751398d2e053c281513782d2421a89ac1af1e891016202827f07fd3bae0a0810506723baa055c0ab004d44ce2dc8582a2631a5c8674ef583363bd4343512f87521902887c107221d44b646588eb225710743694d219a423b546445129843a15da893c39b079d44962dc85caa24705b4404433f84360aac19f8246848b0cbc1998244a243000c822511f82de04da790c2971e41417610d905c825f1234013828b010a03bc097505d855641721a6c2ab06993bc60a08ef09e630a5c798511d858602da88cc4f32231433e0f487c70a0d1eae3d587f0a13f1f6c0b68837213e433a88dc013018144660a18500a22f02c41bb511581d602c4099510d84364432889c0b1027144460ba8516a21f054c0f4510d874e0aac1414f23820a1a1c09e80a71e4500463ba80110465442e88583069d33410c34b8e989dab0ac41d381731daa01d2885c7e90f094426056816d01b543de056816f09b9017e02f90f6a20f0e9c20051058af20a3470841c788361162097c421025e071a63cc15b0a82410c3e38ef098e7055c0f24c07886a07925ffc15702ba30623f0c7e117fe05440af8c7897ff1f845ff8c0681c700740714b3980c22ce4639510382ae058c67c5101832a0c840c950ff89e605342814d09889a1012673c1af0269306e60d816302be305260dcce702ba306a675cceb02c6342287ec44d08ae360a682cd0502be307287dc2bf1c5543e60ac84baa1ef13d43cb50f589e613b465750f385be0a1a84ec335066204da638ccd1029a31c21e6c069213a0f3286ec0ad02de00f41a280e09e8f0a247a3828487bf091c1ef85da826300940984fd182f606bc843434d807a0d147e84321815a04e2104c65f069904ae0bd812b041109e61908323071e09e285ac6b70306205a82ac34504810e06150905484970e041254f3382863cca6c5c1431b151ce602f873885cb017c172505b9cc642d2736c14d1cd91fee27a87fa8ec305143b045ef8bde4092410c5f710413a6e02d8e9a865300bc194432b85420caa820c02b20814036016900c8ce30a8433849538532254a81fc05101f13ffe15990dc9dbb021c76e440d881a416a33dc4110cf53fe6155903e969b15845a6475385461d4a1efc3df1ff13a062088ffe91e319bc74043478c820d1c12348d191de234437788f0a1e303ac0e550ef82d61452298c4ed0a6143b60cb8138a1d70e9c808813080a700f402950e9832e421a873c2e120a1439608480b8a10f02b4843505d807a4172029c34500a604ac26e50e39df21daa748c03b00e90cb60b88e4686530cb41948e9086570cac19481630d2e0f42711c1691c45437e0d990dea1c30a941d182dd0505437e0b48132a1bb0e8c14350db859201c286cc0090ed21d4405d50d7873219e2268c2d509a143560638026a1a7010c7da50d189da140a7b0c2bb1ec1433e41b8187006e02b43ed80db0a2e196c1c582ad06991a1e09e8686a19b0b1c2ed4225827a089233ac6530ce9432e76287e90a0211e42e450c98b1e3c0a863c57908d1431604988aca18716242364d839b06430623e80b6a17f16242344ff5854e3fd285ec03700e942ee0488e44897b05445ea4497892e12f285cc29100d13ede0d08fb6903f1044340839d0d8f207c3634219815a04c2029c053043142de0478e3aa16b1b4c72d841d080142ce1708742a16319fc34c433d8c9a0cf21a7c66101aa0d3a32ac4110ca942be3ce8e52a15b192c19e50ab8cb60d32386c70d0726385a1cfc79d073d42a607581c2a14f060c7b5464f8c9e19d2852c78f0679428e21386d2a0b71b74810c67d0d91068e81081a28253004c0944dfd9bfa08d2736c4f320b639b40334f6b8d5e145233dc6810d91195634085250d9111063a2802b1ed50e3632a838c84d30e042208268871b0e3433d50a1871a19541a6509f87ea145a84ec7a70e79426e1668324a133183c35685d8a12f1cc402c4e2b8d6e17623ecc3071c56019a3a6c74d0fb11e0e03e8783060942560ac8066824b066409f807d0e8a3cd43ae806300060492849c30307020c12848c2b11411423e0c5906aa11b05d403a4f9d80663e7235ac6b50c81422e0bb8eaaa113098c1488306a10f0e9c098500982de4022811c045204542160228058809f013c013508382da38f2840c10b00b141fe0d482d520f941de0a381990862041483b507d8f060c0a83dc09120f30ac4039495784c6255a835c03920d541de0f08d1d082541d60c58037056201d2839c09100dd41c60488e40a0df00e41618070a0db10c4124506b858601d2834c1551c15419e1ca8274a0cb1a74320506386e209d2830c3ad05050676024819d00f1417e1418025026d230619c88c09d5b04e4012828287131134756434b87120d2a82ec345047d416e0a68126a0b3389c0335057858a40fa82ac6970b723a4a829c38b01aa04622cec24d0ade1672828c3a7050d413e1578f18a09b022416f8071003e0a12825c243048208741a38640a0930b2403950478126)) (q (ReplayFast.packedGroup 6 0x41e271ec1851c7947d62dc85f71e6147ce2fb8f20a36b15e48da48c98ada11744644f2b856238ca3ffc299212a1cfc39e8e870f961ffc23c8f2aa3e3019c39f873d1d0e1f2c394c7290b9916a62d48e308df747c437d8a250dce291237dc6e50df628ca8f8c6f70dea1b7c51451ef8db2233a682c8e111c931863478ea296f72dec6828b4a96f747bc5bd815118c147be0aa8159166947b6340839ca3d716540208242a3d305e404f51e7829a018a7f8c0391fe14796329867884e301041388ece824f1d7409351e382fe3e928f0c0871c81477e0bf9048809f0ccc19a804ea3bb408c3d74af386620cbc15e844d07f5015e005805695af0a4414d8ad7235e2bca89fc2cd227d476e176913e85d70ccc19882eaa3b31e3c40e51d78b1217528eac28d03a9474e15981d4a3a3042c42f498f878a27120ecc173213907561998331051107460ea81d903a2263a0eac94703aa23f280bc3330662405a8e7c4790a09473601d8e94a3970b3414151c786620cd409c5165806a45928e2c2bd0321470e8dd900c9e1f0d741b5832f066a00dc0c38f0ea3030ccc198918091831a5c46051af86660cc41548288a2a70b341454ecf86660cbc767514b8276051484e8a96a23f05d484e50b182ee427281ec64b21613c3e08d80d89d3b0b2403a4b5d80da24a241ec0db071603822d3c13f16b908d624682348a073a744b1423589122d842d38d9d007e366c015805b0b723c3c05b90551d1a34946cc829f1fd605642768541205a1cfc39b873d0f2e127c743877916ba1f2c00b9175193e140c6d180ad02de1854070883d066e16fc11a4f0f9b3600ac0ab903d00c6366439e91531d8e3c3a81ec2a102ae016c2dc90430f8a1f3c2c18741000e01a26fec76703c52d76702805f002a2d724b2c0ad0756447a4b1c15b235d256e2a791c2928b20ec2e64943854245da28bc517207a11a22d3c5a7106b12246ce47b58a8a152c6e145a78b4e1d962448c468b4f169c38ec48916c106ae0d5843b0eca1ed22d3c489022a1234745873d0f963b1c39b8e0502a2016c08285b90bbe366c3438f0f0a8a40547718c9f1b32471c30a82df0b4e20d4482895b0f2e05dc286852b016e25a44b583b90fca25122d3c1511d161cf43e58d9b202a36647638ee31e1e065c39b8e050d0e327c2a2873f1d0e041421585b90bbe250c4b185790b1e169c692829f1bfa173405b868b02ee452c38e49639e0611b4692801d1bfa4714099494382a2472c4a188f902ee142c05b84691bfa163c69249438bbe178c2f2890312ca05dc28687e5016e258c1dc8942a39724e42f18958a39316042c68fd8a38f366c2a28da30ad610d448091c582ee02da8e1c54b1b9547066e585411ba5417e152905ea37f389c28351bd815e03827e6c25d1f99464e2c4860d23254156138858f20a946ee24f80eca3731a2c283503d8af240f23d5c15306720a7434887aaa36f3cd47f551b5893e11a28c3c2a522f537f614f91870e763be40a88033067246a40618013093e431c6fe51b3837e0c82333c4f30286199a814c691205145b6347916ca0030a9482847aba0021eac2e751b182c246be34b8506a0bf05dc82f442f8cb60d4a0fac42f03e9461e01891868ef71dec2e451ad82be1f748d5ce27202943ce15490f2941f00cc50751a9806a054c19c80b8a2cb0ce411a4dfd82ba0ce46fe80689f0b0b7c7c24f9188f214ca65dc15919752afe09f8cbc81d703ac7c8463785be4592316c62d0c6d2af609f815118150dde55e8abf06ed46168c28062987f05440ac8157187d469e0c7887ea34b1abc8aa46b58d4a1ad28d1c1772229467e2a68dc29807467c0a8813f180546860ac8c54a33f31d40a28c169caf0a9414246318c62395a830c391022d40a621a83ce81c741840714c43a052307c0ab8c42a0c309bc13583769b270b748304ce999d2055c0b18d0699d333a40ac8d92a33b0dc41b08116a3370e9c1fd4057845e002402b80b8a0bf0e9c82f5199874e04e27a5c183074e404a7a3cf4b1e8d465e15485d8a32b157c81a5193857e175a7adc6111eb546463498ed6a31f066c5d04cbb827e32ea8c6c0ad02ca036263ecd07029a31f2822c19920893ffe16e8ffea3171adc2ed50fb8c1a43ea8c4c60d0bad4066166825d063d27ce27a81a5203127b64f689f30dce27825ffcbff016d461e0a880688cdb155c24a45b58cda19a42da50e1865e0ccc11f500782ee401a055c21b21c24174135821b007a4174137837715da02aa8c2c15902a230aa8c1c53b092945161979144a3030b84145517d8c2a45f28bfce5f00c545f6227831ea2f718542278322a0031a4421a83d291c31b0c79686e30dd223824a8c163029632b236acf6d2002254431486d4a2f3115c30c8322a2ef1a4489251758d1e44928b9c2a5063d45c63e58504a2df0b348864f9b8b423e6a18ec26b05b60c728b6c5b90bea171a8b5c55f0a2945a65d081451721459e23c84fea2cb0a9418e51638bea16e48af51618a861b142fa8a40a2bf1a440ae8e92a2bb0d0c57651258bea44928adc15d00d1415615b90549d5706cc0b48eaaa2b3084c075820ea2af18648ab4ee99dd219028abc0951e5d0e060b18380a137097484d4f2b82b2199e3478f2a8ccb199433385e8a2ab05dc28a50f7868a43da7bac14500be3dd2262c59d081a17aa260c4c50981) (ReplayFast.packedGroup 6 0x7244018805016a1f4481e84f70f3a27a438189e1019a12d44ef43eb8dae0cc419784510e0a1c6c55783eb136a27144e489cd13a20fb433f8643082225da1f5c3310c960fac4df89d913de27f41f6867f1302104627e894f0d310fae325837f146a0724401880510321f441f589b713ba27541f6867d12f213f434c43eba07a055420883ed13860fac4dd441192fa26141f5c541082240821cfc0b70dae0cc4197844507d611443828711155e27fc4ed89cf138227ec340841107da0dfc51a89830392200c09e839e87d7111405b86d706620cbc4dc89c713a6279c4f286af07f21bfc1bf8a35161625ec4f481c9100605243408411073d07b611f83eb03da111638b870913cd07b611f83d507d60ecc31c862f06620cbc0f6865713ce279438786bf13c2143c26d89de83db0ecc36b836706ba0cc419787050e221c6c22c89ff13b6273c4fd89f1077628d44c1880303da206432a89a887d70ecc1b3835d07d61c5c38d845906620cbc22289c5139227341e0897709d207ec48d4445877a0f2c4ea89d912f207ec274891c87d70cc419789c7077a274a1eac23f0c122c4a175c331065e3b6c171c331065e0ee41e389c4847f048430f8b1f15ba0d9c1ae8331065e474c0ea845b016e174421989c713a60ef44f34121847e405c8c0823f02420d741b4827b065e3b4431e862f0b3238d211fc23f02422c4a11fc5ff05d6048411f8b2714fa0ccc1988a6310a21cdc70391531eb908fe303812115c507c673f8e7882430bac3018601163e181456e85f302420ccc1978a71227e010c03d8e0b0e9609741318789158e0c1401c8433223a08fa090c2eb14b629c475880430e6e381c199833122a601ea068c4d311ad031e1c5811b05c6114422281f10a4a0f9c1f483d507d60e2c08c80d1018e086412d81208c6718cc25a466f8286483a334ccbb18f9107601888a084b73e4c10f825b0505048620e81212289117e1b6845e824344f409045218ff214845a0815918f5148637687f8824319a43378521154e2c94090888e9187468460c46ed828605345a54121918a230c090888d0dda2242461c8c70dda230a462c8a30dda22a2447c88f118a048445348a182be403c7cf80c28bcb081438d845e8bc717942f189a08a5b1c4c22e4525840a3eb2291c0250515148629685231156148445045238a46149446d44d389be134c469426d88fa09b2296c8e511b214b4451466b85463b921a7c539069e35ea20ec66b083a45124b9c139031925c6150869723e125be4b78a5114c2056c529496f92de2bbc0ab8ab492df05640b18aaa869f0d3c4b789970a5a267a4b7c5250a4626621a7c97112de14844b942e3869e2b5c068846a809b0134171808495af0e2c08c425381a24352127c253049d253e4a78ad6a0570e54831902aa28700b425391429bfb066451c8dfca45b35ec23f80b6a457152434790fea1b311fc6bd50c18d1e3b5a7dcc1a11f72436469b4d49a1823522914ce091f69489e0488e3a9e033fac0ac8f00849f093c01342378c2e40d2118c02f00b1001611b80050461489669582631ad1488e01b8e1a9c7f38fc07647299d8a1fa43945221a2e21fb290fc7190ad109b624085b70b6209b42d24443830a110a1b6c36d06be09d290ec08b1c29486e0b68ecaa43306148ff51b9893e46e28ccc03f0b0a11b27c6c03f21851e763ce8ad69c073e347018a3aa17b04641064f5582ee1a226b3c1972331284e5098d668357102c0d54d5b834234da509c47d1ab5284684b873a8b43029c0a380ba8aef16842bb49f588ca085c39246e7893204da221c2c9217910fe2138f5486ab110c1aa843e8c8b1b9c52341c98c8a072451a4807900e28d24d7c6e30dce27d24d5c9ab142226b42968a149357284c4d58521135d284e291852514252d4e1b08371023528de3398a3710362d4a8f6c03b056a3ea48bcce330302027a8a5c2631a5540f61de903c863b0a8c18e50eb812a45e2791c02d1e45428e15990ea8bdf05b42f74af382fe2bca7e5c0ad1f95412e0a8914a9d9f01047674ad7882247b224dc29f15ad03c6078849a95cf00d4573405382f6014a122c245209536260018d88942f285c8518a409f3b1d1479a8f9ca42f059c8394dff84c600ac7ce8dff0e76002c84b4d7f8a9640b2339d0c11afd07ce01f84b1065a392c0f98672a42b065c7a252139c123faa908c05d1c0e1e5c0068fb49e6705340cc82e50e6e3fa400080031e6507060e083ad06413bf60aa8efca41f06644b8520d856a176a905c1811d9535ee6bd80b68f3316e43cc8e10a28f10e46c1463b8076386a315c63b0c5612d2873c29f0bea16e4630507d807e11aa792cf250e913c6671a80969af711f46bd4e29854a439a524c6131e5d28ce14c914694630aac78c4a219462292451984d31441293e0af8e290fb9254e0b18a0e9037254c40d4a4d884a0732524ca4d149229345274a3194622924526907c94631b7c37386db1461293e3798a4e949b1bdc3718a4ca0fb1b7c36c8a2c949b1bbc52644bf86d618fc25f4e0ba0fa01ea69bc5451c1534ae69b847d1a5548260aa8fc8a357403c0af91aaa40f43e40ac8fc50f9e00043a08fe89de73bcc343520582ea0b047484f958d563e52901c579204948060c591ff85623a428fed101026947ee1648e90a3f300dc0bc8fa8a0f3062c83c51f782fe)))) (q (q (q (ReplayFast.packedGroup 6 0xcea136c65321ad03de07b895c83ff398c2ec41ef9f4a16547b9850f2199077e24f92028243062c82440db81b6037c1a281928227029c6c540d18b721f0a066c39f02260334068827108fa2b0a068cd2b0082120c1b4836b08fa135a066c113073e0484241804f019a18f431c862f06d20d741b58331066a077c04a9157206a11f42ac86790abe01541368e950b12119c01f86b901a204dc0f7813881a318bc1ae86790c720d9c36884bf061603440ff84a7029a29fa0ffc0cd01a2132425381ff14422a520efc113073e048424181df009d0c2e5908a75151e380c55041df86d60d9c23f81cb06ba046c0ef810b061605647f5854b0e7a3b1c3e581e3061e127c235803f094e29940d08a90861f0564198833521f21404279813915490c2e1b5835d02360d9c0e5832f066a0c2c1bb803f1d1a036409d830e86ef29945488bd5238e04fc53f430b821612fc1b5835d02360d9c0e5904b238e0c2c5528a7903324034263891286172f545338ef31e21077e1b58367039629a455b81df15663a348e38a811c062a5a0efc36906ce0d741b5832f066a13b48d5853d150200fc06f90c301b2127c1bb813b053e40b20e1c6f30dde259a090c47d15fd044e0ef839f009e044c5388b1304e204847bf8b16824300ac0308331066a048403287371c0e43b42094113873e044c5388b131536070c7bf804f00562c2c8f3873f1d0e1cdc589827100c218e43178b170242126c35f83b508ae2c7c8ba830a876b2c5c05b8697029a13cc02d832f23022c6c2dc87390f2e213c1da88528937013c01591e70e7a1f2c0a684f306620cbc19a844d09362a2401f817b07fe0384269c68b1da5126e02784458056479c39d84119df20ff60539142838709c45638043009e00ac1ae836b065e0cd46878a89028a380c0538b0f0aaa018c39b873b1c0e3be403c8197038611340c190bc83870cbc19a8d0f151202dc19c90e48227013c0308099155e29c458981c3008609c409d8ac702262a6c1fe84110e6e019c7f9849b21f62c5a208ce070a6d0ff65578a9b16160dfe7f5900b0e6d044e5388043155e018404c91c7032e044c5858f4f1fd5044e557835d06d60cc41978eaf2162044c54480b7020a0ce443241c394e22abc1b3836b213a2a6c0e18333827e066443d430f94ea2acc5ea8b208617460458d404f809e296c23e8a54809f361c02741d986722502027c04f239a0da41b58054809f00ec31c862f06660cc4197804f07fa46bc15386471c362c5c1418a71155e0c3c1858ec3158e076454d91c315123c3c90c837e83b32c5c31c862f06620cbc88f81d906ff1afc1bf80b687fb18e4317832f011e3ddc5798f4904fa361423e8b170d7e2c2c54480b711822b1a13ec08f04f90e7e56e847d15b10dfe14e8a02819b475406642eb8122477a090cac7053e296a066c0cd02420dfc17583331f0a2c5a090c0cd0822185c1758121073e111457b803b009d0e7e06682eb0822185c1cf8ac70c2a2c7c09085bd0be6134c1fe80b689a700bc2dc832f066a361c52d915f07022a246878b0a87fb113415286390c5e0cc419783fd07f6060c35c4445846a2aba208cb1306ff120c175c121019a17cc175837f14e2296c01591af08222c5c15285b91d4602dc58986910c2a2c7a208c33306620a0c1f5c2cd07ab202c758437f86fe0e7e02080cd06660cc41cf90e1061a0a0a1cfc2a301990dfe06686170c22186417581210be60ccc198837f005200fc5938a7d14c62a4c59585b900863ac48af873715e2381c03d82a523950dfe317863d09c50bae06682a7019a0ccc1988e3306220a0a090c121163604840668617165107c62a08530819b033424181f085c73ac47008e10847f05fc83d41f186d20d9c09091da83db0b5470540cd83be2b740908b1b019a09742f9907f14e1077e2448af6819b2b74066826316263b3c56341c99eb21412066cadd047e1b5c09085f306620cbc58d83d5162e16e4066842b03be07240e781ed03e202dc50383ff16161bfc38485cb0fce0b8c1bc82eb13ba27644038ff685d70de4203843d0f661ebc3c68819146a212442589fd0b0619ea171c331065e210c42289c5139a27442c183851fee39d433d41f186620cbc0f883b7131d07c6198832f12ee0ed44bc41ed962e18e4317813b03e202dc17586bf02fa06040f641f1827605fc0bd81ed94b62a240188e92839303345578431016e10dc215823f0dae0cc419781f107fe1abc38787091616152c4e489ef12fa05540e441df819a10ac11f8331065e1a2c17180b707fe077c0f681f186fe062c0f8437f955e18bc1ae863f06d62c2c0f881851512045c25a8107094e24820f8caaf06ba0dac08d80a123a107b6317863f140e05fc73f817b1616296c54484a7235a27ac2ad8b0e83bf03341ea8b1708560cc4197868b05c602dc1ff8121163608fc0f681df02f60624557854b1615077e2158331065e1a2c17180b707fe16e454481df140e05fc5858a5b09f213ec02d87dd108e1f4a0efc35d06d62abc08b81df09b224820f6c42b06620cbc34582e3016e0ffc317835d0c7e0dac73f8aaf03be152c585818b0312045c050885e819b08fc317835d0c7e0dac198832f03da02dc1cf868b019a1c5c38a83ff13c2136427389df03e2247a066c39f016e1b5c317863f06620cbc1f589c713a6279433f837f146a) (ReplayFast.packedGroup 6 0x3cc2528c1df12c528d60ad906c94630acc8c54a2182ee1fc2508c28d1412136a503cef90eea263a502c431221d27564ea8a13086a35220d6c03b0b1206b47484a03853a1a5c0ad872893ff0a941d38eac93fb3b545de49fb82aa12ea4f8c4ad12ca3d4a4f7c9851d21263e01a828f131d27ae009916493d31a5c01d80ed08da127c2bc8f1312c5279e2ff8173013e390a4f2c6971d7d278675b887293bf127c4b1498f82a6263a4eed2191a3d276619c84a713b1276e19c80bc93b3041c05e49d58862451a46dc09f1c291f6e46d87db071642aa4e9c2a522f91dee1d4828685d30e8c174828688ef12bc2c69024802f005c23b877b0465274614b89cc939f109473482ec939b1a5c3e848138c12204a4e4c0810ca1271e3e48ef90179271646c83b493870af450449c182763ef24dfc0371377061c7de449d895212724dcc433060d198e3318cca936f058c7a049a9856a3d5a4d0c169074e339a1fac0ad007e009a0edc1650431075e1fa90aa83a706940a68fb283a307440ed81d703a624024ccc187130a20da4cbc08723ed263e19c911b22c92616056803702663f2c0e5828101e5260e6cc853d1b35030e36e86e311d902f60618003017903ae31e80eb03952606211848b1cb51e0634e85148c9b19343c045998b3203347a984a90a250c6e18d860692fb00c40a2806882630e9c0b48131051524868a58d6090970a2c1ee82848fef0de449044db853a136a1c2c6430709198e76a8334881b05644254385870a198c3fb840c92f737946b485f71bcd25e61b18f0892ef054c0a08c0892cf3cf405b495d82e63a7218cc7110631253e6b091491ba91e7e203879f073924861e390ac86e30d8c1b8827a873b19fc20383b907392476128836d05d919e60c1867892270afc84c48c18aa6429a2f2c3910bc90f7e01888c084030b141ef40c78402031a46dc0372211236600f8e1480af000402b48d380623dd2463c031229923162da8f3a846b073c11a48c18542458a450c02f1dd5223e09e8ef490a7069419a431986321172138c37904e1213e0cb8fb2909706847d9484984aa169222fc38f08bd211e3308352908b004c11748438532019470481a8901705fc839480786c639c2402cb3d166605245b7480382ba283a3fcc169035e428a3f8c3a70566404a3ecc1b3026914de16f85368fa303b471a849f0af2450428247c38bee0a640f682d5000238b235fd2291d151a1634286be81cb039420587928f1b34ac15d8dd488b303a408c4313871e0c4c22d43e7870e0f9c22c437d8f1a0df23cec51502390df61be90ac8a47148c09b478da15e1e2a063c10f018d071e73b81c68e1316542eb470580660a6c03246ff8b1e0d32376c43102ae1f62368c61120691ace162918a8d5b0acc2c4918a8cfb28f451f86ef144519e62b08f6a8caf163c75245179c0e16e43cb800d1c3d08de1598e2a828b04ec0ae814502a20cd433c867d0a2e08dc23e90c9194908de33c813b02ba05140a883350cfa145c11b847d194a325431cc60b0cad08de09d815d028a054419a86790cfa145c0218109006218e411b86ad00b2098c64146ad80621cbc79a903b194d08de2af8ca5046e322a31cc13b02ba05140a883350cf219f423e85178086042401880b70a2e0a9415582b3191a3214659903b04c6284228bcc9f00862a7c54d810900621ab464286390d6632cc7f98cb10e7e1cdc39d8e871c0e1cc402c825d04c632342268487196a16e403d82cd063e17cc2e485cb0a2e15e434584a9095e3e6c8978a048d67462c2c48cb08c73321431c829f196643ec65846ada19232c233ec6ad028a19f2356c145016a45a4341c489193d19f6241847d173d19ee81d8e091c3d19e60a2815f195a11f465046578d6e475a32ac4a90c823d4c7cd4653852237fa31fc6ad0c12177231ec36306be072a31ccc8d05223212317c18520d507e6276868f03f1181e1b68cb88c07021c8ef45ff82e60af474845d1895211a22aac41b039514de0469135035e0084042452589da11ea280c3e10bb513f6160807489f705d47fa44f9853238443f387f11c0e1d0470f8001207513a60b8832d1f96072a271c2a91e3d136e1498d48899305e476544bf8526126e131836a88cf3d1c2ec442782da325a19fc251084e09ea127d0c900823a9419f8e850932093c13d4347808219241a341279476069427a80a7024e1d120eac177026d00a614c8029052233548648d0c837f0ea4518402980520a442ca85891a5500a614685db051a0a4414a8467097e334424d81d50d161a8c35986ad19ae00a41429051066a136c2718c10805312fc148828d052a119c24d86ad19ae1acc351868b19a207540df8c1120120cd463884f309c60a241cd84c909e6000c0148f671c0a11c43e28ed289c72aa400f82210c8212b423841bf8d5a335c34582ef0062057c26d8335074e0a24012821f02721094031873d0f963b5c66981bf05da388466744db82be00c426bc4f30993152481b44bf851a0a4414a849b07bf415c1ef449b8f36332a233c5db23161ac466580411e0a086c8f58f7b048d0f7e827821b0b2a01041ef442786be0bb21dac2b505090dde7f087ec86d717dc83f4335866a31da1b3ce33238a390a19ac47d18e90cc634b903681c702c4071432f884e1a0c2458e50861f0e4c33b430b884a3a22138c64b078e)) (q (ReplayFast.packedGroup 6 0x257c2fc810918690b1e36b8e7b07760e4422d836f02310b160ff81bb1fbe0c4c36b86e30b1231742a1810923ae1adc35880b70bae0b141638f7316ee127c28783b6858b02dc1a9830e83771b5c747839306261b5c0ff86e3058a1b1452085f9133a06ec1468fa71f1a2d5c8d68c34837706ec0ff42c588860e4c18986d703fe1b8c6b281bb0c5a1b5c18982c507de34ec1dd82631c2e0e5c4f64443a3ae07fa1c9cf7f03fd0c3e36b8c5d1a76042419c893d143e286c73d86df143907fe18981ff0dc20e4c362830e83ff1b5c18981ff1cc614441608f77007613f4826813b0886143c07644438dae151c22186c51346279c05b8cfd12a22fb2221c3131b9234045f88951008602dc7e48443020a3172288c1ff0a220e4c362854306261b5c7318b730d6e02dc3cd8d2b05360aa450a451187261b1418986d703fe398c3458dc516e613b429f88e50a2233f40468bed0df200ac65890370e0a04ec3f880b68a2313b40ac9037133e00cc4738d2a87270c4c6eb41ff83fe0b042ec41ff86260e4c36281ff061f150c31441ff83fe1b5c189851083ff0e4c36286d7062607fc747862883ff0e4c36283130b7a37145b984ed0a7e07fc15f878d0d8602da0ffc6d703fe17743228a470b221bac1878a44872719f42a18313072519f618986d70da6144628886750bb2150c33e912b0db51b4e1898b771b92211427685d9057e0aec05b8d3b0d8700cc382462d8c5a3e3481990be876f05741db43938dae18a446886c30db20e4c47186d2932b165410446298dae29048958e630c51234636b88d091c71b5c46f831711a32344314c6290cf91b8e73191d68db7191418b88e50db6238a322c6e30c8a289a369c30f1c1a16442ee459b8b361b4c59b459b828a2df40a48b42876f1b5c4cd83b7132a09b448044b7820a311a239c4b70b3611ca4d1c6f7038a26ca4cecdc90bf235724a8c1a121a6347456c48ef88ba275451148eda26a0512466c26320fd1d367cf879e8e0b1a4c46646fb8e0a389c53f46f994761d344f946f593c626bc4fc46e9813609dc49088b28dc31bd46b043bb8df60eec37086f90dd2292a370c3bb0df628bc3708a2a8deb17e46eb46e582d204d21dbc3b70dea1b944d348459b9214fc6e846d398ca05346064677934621144c846298da61b341af86290ced19361bd864c917f04fc6fe46f3952a33aa371c6f3117d01ce8ef8072870b1b8c1c248e9987e306a18cc3ef0631239e1008e9e8a2f017428b40db807a036a376c2950dd90f961f28f28877f0efc40f437d877a0df2072c38301c9034602e80d0919f46b462348cd82c640da1b9c36506e609ea189c79b0625151e4738547233e33ea37bc853231e2ec236cca3d0db228fa378c6f1119a1bcc37b88ec919b233437588ce91cf470468148e19e5a238468286f911dd151e2a3853f19f123465208a3f0dba288a36cc6d9148122be45780b68de323a447386ef119519f633e86f114861bdc51346f18de61bc43758a24917f1b6c3788a288187234406191ef11990f061e080b6915f22bc5b78161166522be0b1815d18a90f064a88ac316dd0eee37d8e4f147a1b8c51143b7933a1b7c4cf4313862626a457843879e3629d20ebc8b3137a275c036897f07760edc1e089cb13c627dc1c381d68bfb352419c8b8c89a738cc7488167013d0db601b816d00e90c4e18984871a490c4e57885fd09a608dc2438af109a6123c2fe80b715e6353c04d826323ae3d5c7ef86b10d56311c1a98da3067210cc45788bf06da0c4a269caf109a60acc7ab44d3890e2bcc6a78b611b320a44758873d0f962bc42fe80b702c61624269848b09da366a579cf7f15e3121c6ce4aef89163732269c5d509a611a2571c14f14712b7612e8058935b010c206466f833219bc03689ac929b0ce42538107083907c639e87cb1d8e1cdc3df8159034207c487c47bd8ed21d9c3ae8e0712991e0e0048fb28227152c0838112898306843c141f1898207c20dbc1b7207d119e19c815d08cd12960b18a0f1c4e2042250c4a509421ef24d2c4f3029a407a422c6e31349119e42280c080e70ad4233816700e52b662a38c0695af00cc0188c289587053c59e4ab78a7a26b4429c1a110a52ad60a2814b1809130e018915a81ef03dc2614ab382fe02da2a6c4390a9a0792557c03102a23dc47da4aab9f4a47a471d4aa982b235fa553c33707a5009e056802686d31d443b9880c86bb0d741b4827b21c1259612e8ea4843b02b417780cd00820adc1a28965043a161c8014aa585420a646a44a318b1628c2550c15102ae310254fc15902a2318a54bc157152d2a6e0ac815118c925964b284b321b92a5e0a88c44952b05640ab8d9495273d7c020847122523f62548c4f322710eae0b483ab02692a3e15990509513029c0a380c086470aa419140f381e6072a191c08d21e63e1416f80230646021422685d9035e0ec2540c01d200d1e7e19c815d01790ee61dc879e94ff058c8c84a7d8a2a12a48324a7982ce023c721480fa07a42bc4074a7586a626d235dc03b056a3c6c2c484711c4a176c08e86ba94d305fc835480d806a05841478339108a0a3c19c880c94cf05fc8ff48d982fe3a7232fc65f204914060438e3887cb0f942804467856a23642334a6582ce3bb2531c2bd030b06147484a6181023b9a52ac293051e19ca529c69722ce) (ReplayFast.packedGroup 6 0x145e864825d04c616d469e8ac7088514465398bf314e2110e2b087811ea50046076849f1c6a15e4864803b0912110c28884ed1d220a3400885171a76098c53380b707321f343e287c90ef2381c5718ef9101a104c65a8c5d032e391a28bc5170fce3842008cbc100222fc2288c4ed01da127c09d817f02ce02dc14b86970a0a1f443e285f71c0e32d451d8bf0888734cc6e484bf17d10e46076803b07223a3408a8489013e390c7ea850b038a1bdc25b84e710b90e4624385670a2214f41c88489013e420c25b439181da127c71a85792192122404f84431c8638cc021813b051a3f141c84511a19234cc6e4829304c612241b58be88727037475d8392873313b429e869709fd0e4e06e82c307260e6220bc3fd1e9a40521c9c4171a4a0604748828d04ce098c6d18af715f62f6c1b583931b41105e692829304c6105c0bc91e115ee2bec6cc8a6717b613b429e80b706d61a5c6d0859f01da127c25984ff09fa1f145718c9e89fb0ebc40444179b32311c08484a70a7a299c05b869702c20ce44e385068733037416183991d1a105a275c1531a99105e676810b022a00ec076849f188e3c8c64f8fd502ea027c2478da10bee24140a99091016d0e666928ced1b32159c1cc84ed052638d42bc801109fa2f6c2478da08733366408a8ced0a7a3494085886f052624bc036890102aa311a1c8c3911a010e5e146829715663a421c8c4ed1c221fb43e58011185227ec66740118bee098c01780170021037686480dc842713b455440dd872e03741098b5104c613ac2fb907f09122cba109c39101ba0b0c42887371c0e0e6474684890426121c428873b0e622fc469d8d8f18b9084e04d83970bee06a445c8bf304260b2a1ccc8510e6e016c1cb848901360e6420b848710a21cf43e587371c0e37245f884ed0a7a28ec20989b7196a065c89b80b6882f121c20b43999c0e0e640d48be887230374161839101422d445a382630a8a042c23885671d1a045443985f709d7121c5bb447190de22c45a99066872302842388e8d022a2b5c81d873f0e6e3a1c275848715ae40ec39f8e87022a0e446808c5d0af21514085815108d221bc285885a89d70e5c2fb85b91c2220bc45c887300be15e4165810b066a2a0423644718142159c24388510e6e11c439e87cb1a7634046e485450216056486888df0b7e194a238c05b0bee0e6446f854519f10e662fb85b9105e160a1c8c3971c22144468040dda1920372109c56103061144357915904261c8c180c3990231037618082c307223a3401f839716c234946cc898310a213b439f873d0ef21f2c4db80b702f620ec13180050ca60cdc07d918d01ba3e0c64f439186020b0c1c88b610056214439d87311df234946238263021201643298009008615e45ed846908da127c00e88ed0175116e2d888490b6d0046708879900221faa180c2c3014233b4180858f08b63a342b3854511be23742df8d9909da2d84015903888b7045422d85670a8a042c437445b8b1e01042388545021621cc43788710a1216fc43b4301858633b405083970602150427b8567116e237c1658c99091e116c80484b7838a1bdc451445b822a311c083886e86030c047468d9886030e5c05081151b3233b4623810710e62184165830108b616fc43b850f0d5e216c0a88b7888b712dc676430181420b0c6768c47022a14fc234857908b613ac2d68545020e21bc42f8719060221a2275c4eb188e041c26f887489d7235c275886a8a7f045446a84e110e512de5b08d25096e194a22dcb791a0634f422d8c5e8a232ddc69d8c5d08b70414329444397622f045c884430f9a1f143e487791c0a3be4343898f08b513f60d0921918f202da22dc0b71daa2e82221cbb113f62e4220bcdc9235a31721c8c3911b310e5e149829916a10e465b08a33119d0d6e0cc8ef0858f1454254869d1ea5093614b8d7a80930a642fb85b905aa13e43e18e1f10423f5c84985ed049a1674024841706b50b0e6e68d5f1ba6373c16182c700760e4475a818117d63a44021828d072e37442fb81ed04c6432469a439796222c3c1c9c1810ac211dc2cf8a7d0a250e466e782c71abe33ec1c88dd10bee042c1c98d35211e3a346bd8c57022a0a5c0a989e08727042c2fb803b0526098c8488d7b08620c1c3c287870ea21cc411880091d1a46a462b4391891e33ec01d8d5f17d6027c2218e371faa35ec62b9077195d0b1e6af8b710532432469a82c71ba2098c1b58390858737346e7839305860e5c75d8d34872f357c6e78dc314ce35ec14b803b04c60b1c6e891f506d61fac5f58ef90eea47844068c56858b03047a685048587370c6af8cfb058635ec34b82970862056c1628d3504c60e5c2478dd10bee442c8fa43979b8633ec6af843102b60b1469a809f17d633ec6e1815b1c6a03b42bc849f072e315c8418e3f0ace32bc0e2854b0216066448a42c58b1e3a1424f854b0216433a161ccfb1abe110c1618d350526098c2478dd10bee0ac490c89bd18ae40ac16242c399f6370c2c782c30c5e159c08581150a961702221ccfb17d6027c4f38e3d076f32bc8e18c56872f10c419c83d3140e1e921c9c2c71ba2373c6af8b7110a21cdc70381a907232fac187c4891b350b1e2438d9a858b041449841ff89b214120ddc6d7062607fc371839303763f7c16286c523ae1adc16385431482))) (q (q (ReplayFast.packedGroup 6 0xe1449942fb84c626e20f6c26303d9077e76287e903bd092614682fb1d2204ec124478d8c02012a024c04910a11e1e300848b00951e0e0b585d08f033e9c19f4771a1920cfa2c9c10b021230821b0c3610b251d7e02e85b90f7627ca338c7d30ce11d764e48e3a835b0ad40d647559d960ab48bc474d853a0ce4153892889870a8426146f7828a057437b465582d617442c685610ca917462e884691f3611b4257801d1a95051e05380350672051c3f9875f1df2439232fc353095e197a38fc1991e3a3f0a38cc02f005a30ba384c02f005a30c2382c33912511bde36f86728dd7017c3f346e99d6204143a646cb8d961c7a372c29f0542346a371c29f0542348a077d08b200e0b7407746df854a3d2a32ac5150a261a7432a46db853e0a8468f40ef81de072a36cc85308250916324824488a3114475384008da723c409946c390b2398c42b433f808219442ca82af04360cfc12146b99e6a1d748908fe88d6300ec7ed44b782d2113415283a70cb20fec32d84b70d711a1e01f8eff107a265407043c982160f22342cf53075e148a33ec0ad007e3e2c259883c8cdf088414244b9895a12e2186c2a9008216543288709061a1fba32cc169220d023e04791f68a83127c83e43ab854215020d8c2df2001038e16f8f8500460212059c3ab0166192415b81b101c6437a322c2a10b21089688c8f4d044918d60aa89c712c5188e72986950d1a1892093c149024d188615482868bb30acc54783a70512009410f82ed084a04e22e5ca01131201b445e45bb852a0a5c5ba44198832106c19045998b9e172c2bc84791c1d150674d84790b2114ce34b873f0e7a3a1c3e591cf1e610c2e14a82990ce50836185820c89a30ce40ae80b8896f40447c543778d2e0ddc79840658532012403244158c460c4c31040498e7e012439b42c38d4617620fac15f0d1e1f74463873d08f245c2001c14d1cda000c3c141a5a35631320cec0332171021e053814709a1014e5e581a51919012e02580111ac5012e025801108a9012e029808700220b0c0258cdb1796151404f810b1c8604ec0ba8dfd1919012e043805300220b0c56f8adb19b635745e5854109da012c0d080b70ace3b5464681c5096e050c3378a391362170c80d404b8a8213b4821804b0f8a16e4908404b834213b4821815b0f8a1f3c70387bf24221dc47da819d00fa14cc2dd81e50096401420a81f4810f014c0088a13058618d404382b10b3118d67228e431c82357409d8167186a405464684110f91021e0438bcb1d22134c09d8179191a049c61a45998b323522319c49f073116665708e3501da35846a78579093e197475d8581090e344c6b2829d0b7218cc6ae856103021e042cc46338d2e082e789839880a7082c00882c316ae014c66d80a10c663a3461a81511d16041439b8e050d0e3d54646463380a60b0c0088cdb16ae35743198fea80a700441058a1305862d5c01580531aba1abc2b08b4d093e12c48aa8c35191a051408480a71f41014e5ab802b15c203348d58c3502f611545e5804303a632340568e231a9e014c6898ff30e6e381c209862d832e04ca105c01114260b0c3168d4916ae2a941058cdb208218ce39b8e0721a62f2c22ac4891a9d082e5ab8aa51a923ac439b8e071a9e12242b08b571796026c2f68413191a065c0f9816b1e8a082c10784550ea918b65ab8aa51a923574276853d0b2101263c487f51c0e0122314c43102ae3b8a29fc1770a7d189e14c8ce481e703cc19645eda04e1cdc33845c190a601e2238c54508e114fe1968fcb21e243da079c03d02e23f2c079447189ea05043de8ef0888727c465343c98212307a1e3c02b13590e4e313863287230f241e3898c83bf44ec0ef8a5286c30d84176401180220b0c1c8839303ae34e467f803b04c615146cf84431d1a03b462d849f1e461224659809f1fa9110e67f810b0ace14fc238439782da27ba1c9c3910022377416184431b3e2c5c58c8393030215846ea82c79c6a0b1c07643939b8e34e4017826307260a3401d8e350af21224243853d17de376c02181a90e8a1d1c3a487730e621f540028059066e03ec26a81090a62316c0d2839688870b0c0088391055a0e4a1cbd18d19650e4e7198e91010e04ec0bc816717de316c0938cb2872300441c88d9f16ea34e41488eb10e6e381c2448bef0352121c6ed43918022075e8648dd4802300441c881d70726110c90581d70726110c00882c309920e5a0fec2ad1d9607f4719439794d202dc1cb8dc518b213b42dfc69702c21f42221c0111b3a00445b9801110a21cdc7038489090e2fb40d48dd683af00440eb8391888636720ebc011072624841c885bf03ae099c1cb8bed06d6121c6eb41d7802209dc49083930b7e0e5c6e28a67016e1a5c4fb8635204a19640eb45bf8722004424486e88b3b34cc19c8c5483af1a140eb459182c641644db41b183620e943724393802236741c98443890e45221c9c01119fa110c1c985911c6e045408588728b2300446ce853f8912027a1c9c2c300223674244809f0725145e0d08c788727159c1c988de88870044161839108862dca288c10b02123062221ccfd10a21cdc70390d309122fb21c9c5450a7a33e21c8c0111b390376020846a80230b0c06e83931c6a03b41c884870022060413384a91d220a34288851706d62c7458d84431bbd) (ReplayFast.packedGroup 6 0x73c0cc813d11e6273c47c4577805e010c1318f86895f042c257900c89830d4c32d8661222112be26c871e840f073c2578e8d022a15dc0ba84c1040e00ec7468fa708ee42441a9874d0f3a12fc339479d901212fc23e8c4e8e9b352440487c0898300ec2bb8e8d040e3e9c085908d039e0454848847f0e9a13042e5c47d1a35130616a828d0862172c6178c2d0bee13022e5c28d02ea073c0a985cb11fa09fc5a481348e9b35246118d1702a62f522bbc1cf1d1a04542bb820701da3e9c23b849f007642443a68d490ce612fc612900d19011d3601d909106a61e74410828f0e9a12fc42c8c0a8e9b042c3a64821807620846498c011422216640486fd80da1bf2410c49f201a1f0623e8c328f3b1e74085874d08fa320a2bbc0ed007611b423e847f0aed12be01d81cf0f82027c71b8fd5095e208425f91ed0db9208664691c318691f0601d8e130f81202608384ea8f8300ec4e180b71fce11dc0e782a71f7a20dc09d811506a612bc36e829d17aa1bf462b8485188d172e0ba81cf020e054c47c85cb222a41821dec1a1195d08f611e81ef8f8207bc1de87548f8307bc8238bec8e9b10c40cc81411e4a3f5a0f7c74d08fa1f0416a81a90e961e248478d7d03de47cc6db47c1a08e35523a6c1cf0e32390c7f8809e8e3305d40c38718847b08f45f683bd88fa2f8211ec3bd0e9a47b423e8d2b047a35523a6c74d08fa34ac6aa84bf1b6d1e7661191c318fd1d3613b81cf0bbe248430e809f129e22ca1dec3bd0e0a43145f64705858220dc86292050e310ef6382803b1c362fb2094c3bd02511c1631d87048e3331648e18cb08e0b00ec4e180b7039e0a9c41b908d022a197c25786dd053a316437ec1070e091b7662d91c3196512be61491c31909070e0e184af16c50b6e398825d0461070e0e182db0dab11f42d6d0c916cd0e361c685ad1dbd18f6074811a89bf15748d242db8386021c26f81cf05b6025c1c885d18c1612542c490bf0a12175226fc2db09be11f45a78b550b5312fc5b442db89be11f423f81cf1d1a013c5b28bd514ae2cc4404813d1676422c82f90070c7a0b7416d91168807184411b41c3810e2dcc0e190c916ae2cbc5a8823d808606a4085802f04c639f20e1c0871d1a073c04c811502162cbc5b0823d090a0a945978a5f039e2dc40d0854510ba21bc0e2856b0d5e070a11ecb33016e054c5ea848516e1070e1d381772116417c80384030802106c16d80b12289021e11e8013038616a40438bb30c7633747d390c91a0e12fc6684087847a004c0e185a90ba2021c23e8bdc810f024471c9071012200ec8fb847f242e021c23e8fa71aa212fc6d440879a2a30ac69f8d1f010e321a2e8c23d0026070c42485a997d233e43d68d5d0ba2315401b81790b5212fc7d48dc68ba306a43a38731008600b4084805904c616a675d8d328387004c0e184af88fa2dba0e1cb63002708f400981c3095e11f42d48bb119b6027c02181a91c6e1d1c60c8731005a042475d80590b9f098c66745a988fa3e9c01d8e8d08ee3aec67f89c3183204541a98ccf016e04243a644af838612bc5d78fa72192336467a84bf199915de7838497092a184c2d484cc895f070c67682078c2e024c783849483872d1c05fc47d1689004e11e801321763e9c25781811e923a3475d80ed1c6a3a4424f8579051a070c5c88bcb178200b408482630f3202dc19c80050eee1de43608735187a02fa0e1c1811d220a342bc8ebb0086070c16a81a90e8a1d2c3a387e90f121fd439882c70bee0dac2e78821040e0c1413185610dba34f2163cc5b1a721c644ab420783521d143f485f71fca173a0e1c4a91e9239142ef80cd186a2b846b1848502123d4c6af82c70ac2142410382030c3e284c2fa86c512d225244b5877f03850b1e7a48d5f15c2358c0c085df058e1e7430f8a131cc64582257cbdb03023d2475d8e91051a353c24dcd9f09363492009c23d0026157c2bb84af0c1611fc81a847d0b12475c234850f16aa0b5436a45778026137e23e8b2c895f08f4009847d21922d3c5b484df012a12ba26fcb69169e157c24a8617095f12fc5aa401394be2cbc52d8b6121922d4400990c3217e162400f84a9095e15dc32086a123ae176c2f9860d051a23345ab4013a1922d445ba8013097e2d5a009cb6116ea12145b88e8d166604240168013016e19e45bc85430df21b7c59e40139d1a2ccc8648b5110b2051c59e90c916a20a747468b330672296c52f85d10caa15e45bc85f50d221b142a185cf0fd61fb477c87750f82459437e801309be02fa42cc18302d602dc0a38b3c858f060416346d58bbe2d947ca8b6d0bf21b142a18a16847b1b5411e885788fa369a424c0910c8d1b5611e86d50ebf11f467946d5847a42ec11e839188fa2d9a11ecdc519fa3a342ef8b7303023d246b08c5917da0b540d48109005a010c3a2874b0e8e1fa43c4873100b2452c74881ef20d638d4146861d1baa253c05b8579047a0c141c885ce8bd3150c3af45359c9a1b52239cf910bd211cc29a475f89ea1d7a422c4a7236120f619c84f3058b029c162480996b6054c59847f182ea14523f7c19922a1000e0cc80028f9f30ec6bd81511ab51f0e2538339020e18d20b4c1692335196622682a50cb115ce12c8f990ae51eee01f80cf08d51e6653387988f4b29a404f906e8f33027c7954385926e)) (q (ReplayFast.packedGroup 6 0x218439d8229212d01fe60c8cf9094e2d1c0af8033155a2ac405b86a5032a0a6c19c873f0e6e1cec3bc87a91c0e3be423384411512030407f83350146002409b81330736065c1e883cd00fe1a4c125410d803605a4086822d185230d41dccf9d035108b611684a7201e46ac39b873b1c0e3be41a886ad03520ff46af8eab19190d460d48d12845b34cc32a8d5c821b05a456b863900360d4462a8c2900863dfc62d85b9053e3fcc39f87370e761cf43a08e871c0e1cc43e591751eba104c62f82cd05ae065c22b822d054a27fc8be8c0504ba13cc0a6873900b20dec068810d07722132116cc5f0c2a115c1668c291fe61cf43e5873b0e621cfc3d48e87053e010c62a8a8b150e0bbc56b805d115e02dc34b85cd0af207fc602837b04ba08b4113826504560c9418f83d108120e6c0d3810301ce315c00c87d91bf216dc850883086f7010c02c84e109ce141a0ffc697152213cc0ff435182d22b5c31c801b06a20dec7bf878302be0a94203829f0fba1cfc39b873b0e7a3a1c70387311df21f2c8ba83d3008604247ae841300b20b340cb825d13fe45f465b4407a01e46ac39d8dcf1df23aac1fe8cb287a7129c27980a708a50dee00d863902d22b5c1778351008604247bf8dc70b720a7c7f9873f0e6e1cec3bc8e070e623be47ae807900b20b3416b819704ba0dec1d9844d054a27fc18f8145195a17cc05387fd0c9a02e21bdc25d059a0a7c5868b09016e0ce41ef88bd09a2372c2bc80a3014a029c22b86150b6e092c6568325214204cc6fb893a86a30bbc6998ac9158a057c25380430212018c20e87370e76381c3988ef91eba016405d82d705b20dec052877c82d318e400d8b51166605a432a8b5682d33dfc0e18b511666297452c84a702122dd41d0844d0b72017415283d30276201475584b7074e19640b48b710d161aa41a884ed0a7a0e2c23d88330dce12d21e9c3b30212129c52c8a5d05ca2cf4755816916e20cdc4e3881085cb16e425383fd09e61d3c77c875901a21ce417287c908ca118c20786230a090e862dc88af016e110414e83390d2e1d5c77c8e870f521f242e683d307a214142be857b080e13cc27784f10c4a0e8231cc01b0c722dca3c1c4a70d4a1cec77c86ad82121102352c8af141e02da31ccd2b1b8a31642538109201e46ac20e873b1b9a0ce477c80b707fa3aac6584441915e276c05b420395762ae4686806519c1006e746801b04061e7427b80130882170431c8c13012e12fc2e88c1e8c7300ac02187c105aa12fc0d4829104c61d147058f350bf201a409d847d22d6313c3558c528b8311f461344418f3a006c10184f70026042422085770b82175e23e8cd88b8311cc08485771a92060c2e086390abe0e7c572847f1ae2380c6498d5721de3fbc3c186a52391170602180310b720a7c7f9873f0e6e1cec7438e070e623be42098059032e22e42e6868b22d5110627b80130036080c3ce85c1088218e423e8d2c888300c4220860b0b12175c23e828d1a2206a43a28f3522b6346a220cd19103619cc0d4815d08811706018884308fa344200dc2030f3a13dc0098ad70b82006c6678cdb0cab04242bb45c1986a30a402182d5097e0a441318c5b1c1616242fc881318bd006e084801b0aee11cc05b85c10d5a358a2e0c473016e3fcc39b8d4f1c0e12142098d5f032e422c0294473821221c200dcd1315922b140d480650e961d2469c87f50faa34942c490c3003a006c24288131a6a34f470186c50a8617e4642921508e5080e3ce84f70026080c30b91950b8211f460b45c18c2e465432a85c11efe185c8ca847d19e917060218617232a11fc7f988170e6e381c7ae82cd08fa33c482f85c090e30a6c401873f0e761de477c86f6902f042414f8ff30e7e1cec3bc8ef90dee11f4671465588fa3332101c4f700261e741018c2918323dfc62d829f1fe61cfc39b8e871c0e195405b81830dbe301451d8c571182205c4598c5e8cab3dfc62d8a8d18320bbc066917718be311c242865518ae301455a8a3884071e747bf84f700260bbc066879d10e2080c08a809919fe04247f9829f0e7e1cec43087791df20a9405b86f7917a46d43cf4203918e2c6408486f7119a373c7018d9f196605ac32a87830dbe37747c780b70a860ce447d88830406262a466c4851b3d231e56b85b9053e010c0848ff30e7e1cdc39d87791c0e1cc477c8f5d08260164166819704ba22e46bb85f30bea22f405b90fd22e522f64f584d0917315e4116846908da127c00e80bd1e8a0512459c68b224921c617780cd1596333c69c8d25090a34d47018c850dbe195443880b69163308c6178a8515060192438c3df1a791e763ce8d2b10e204242bb8d61104311f46aa479d90421e7460e86d118b11e764108d2b09ee004c3ce86d10ebd1e7667e81090f3a02dc85a8a211b9a380c658479d90061cdc39d8e071df2104c26881970f392086410887198b211f462648219a5613dc00988210ebe21c423e855f089a02540c1820f032e010c03c87451b6e3cd47f9487188fa36dc8ab8d7d07be36ea410c4f7002633f402e8dd5008604247f9829f0e6e1cec70387311df201e411881970f3a134405b81830dbe0a940a2883915cd134601984d08f3b028c0538f4519611b462af86d08e9b0a8403444eb89020c4a260c175016e13042754207810e070c103823c8cb7) (ReplayFast.packedGroup 6 0x3df41ea425785aa010c01583d503a622c414c8295146e4024644425388fa349a116c2d515aa2b4c01583d500ca0a346a285891c3108ae0298221003603040e481f5019a08ac116824b08fa094c861803f235630ca129c0430a7a13b401991ab03a6355c6198c8b0c8a40246a4424b88fa3542116c47d1aa508ae68a8d17158213b429e80430056074c8d58c7f184600fc236846b218627c468c86451a91088602980c103ea088416a8d2b05220f52110c053018220820fac0d10722005c23e81f5218600fc2bb8109166107d623e85a8802f11f45aa4007800e005a0e4c47f00a5069e8738a12809348942ef897b009235a4148907e8093350468a8acf159a0122060c0c105de033402980950036069c01f81f50392185c23e90c308da15648ab846b206a127c29d80430056088411590e71b622c0c37d81d3088619ca115c05d1a5a34a42dc868f0bea13b4417847a84432c1c6df8db51a6213b40e9829f0b2232ac4f88d82839307d42ef847f044211f40e48d2b1b7636bc2a486f90df632948048d7c8393184415481c8844311fc115847d1a5636ec6db85f500660882115c0950bbe158c22b8619039214d4192828d07d508a6390843f0e4508866dd82211b6d07d601f885708fa430c23691570af2349c6d48dad0b720a7c2fa8d76839302542b184570a6a3efa0d3c095039208a430b847d0ab2455c0d3822b006607d462790e718a507d625391ab1b6236d414f85f503e908ae61391ab1a5108a60e4847f034b11f40d242218b720a7c63041a5834a36ba0e4c09510ae185c23e855922ae069c6938c491b4a380c2398ca1096e35e20d3c617217e1d8c0e491d68183014c0d380c1043300fc23e90c316cd030606081c2841313b43f387ed0f7e1f2c29784c703f1030623e803f041211b48ab846b0af2127c5b28b6916da03048b64209812a156430b8b66834f006c02981a70c2211f45b38589217e455c2ea91890393047415f882a834f014c0e1809500ba0e4430b847d206a15648ab8b69034e129c59841a78b7214ec5b6868f0bea177c5b286c50d861492068c47d169d030674b81f880a7014c6678b4701820ee466d40c180a633f47bf80530036333c5a38cfd19f233fc2dc829f01323fcc39f87371d0e381c8ba8f5d1a060b3430a807f230e02da03fcff30e7a1f2c39d87310e7e1ea4743829f0066058c34b837b0b9a3f34115405380fe006c06080cb01a2014a0b4cb09161a35740328dc680a700fc0b48053077201e67c68d6080a707241dc80431ac63fcc0d38737016e381c0bd8079032e12146af908700a507266a78291093505a601980e596122c346ae8dc500ca430c6e340d1819605a4060803300fe07240688f8d0086039410481d3041b12146e640e59f1a010c01980b7090a058c4a98dcd1f661cdc57181970aa232c2068c2192012010c019820d054a010c0bd844d00660a7c7f9873f0e6e1cec3a08e871c0e1cc48ba8f5d00f20b3416b80e504420342072c3b305de20e4426814d06aa32c454c8a9d196e1ebc8be80e515b9088624290f4843302dc0d3c163008600cc7d981970aa2010c01981a7041b32cc0e984851b9d069e0b1804300663ecc4a987371c0e3d7439e87cb0e761cc439f87a91d0e0a6c2dc832b0d2e45d40ff837b0b9a2a7411584850496069c65741c9839205ec6ce91931b3e0a7c7f98741054a402464f84f3029a20e406842099efe402465841c9806602dc0b1829b12a61cfc39b873b0e7a3a1c3d48e070e621f2c57a8d9d15f23dfc6cf80431eba3ecc2dc869722ea07fc1bd85cd0456327c1258e49034e366a0b4c0cb018201fc00d81691b8a464c6e38ff300861cdc7039009195a3e040dbcdc3090a36620b4c0b702d2371c7bf8dc482d3010c7f987371c0e01e40cb8d99090a370c2f68551195904367a9810c8197030403f80cb16ae12fc5ba80ff807e03568618b72819704dc5ba81c300fe006c06080ff02f6296c52f85df20120a9459e80cb16e214f45b08b7301aa2de482d85650bd21b1442a40d5854a00fc0e484ad08d5032e52f9009167a13cc152803f0b7205ec2268a5b02d22dcc5b084b903922de42fa854920fa127c27f87cd1d0e171c2bc810d07520fec14382890682032c06a82dd004606dc12b41c982f608247a98581039108260bd8f9b021a07261d4845082d3297c152817b089a296c345868f1a1210045bc83a90746156c5b0834106920a9401f817b089a12e457686410442094c7cc820d109503fe07f81379efe2dca07fcb75007e296c52f80ff02ca02b47c58b6116e604342c0867d09660824070410d807e3e6c259846e81ff02dc14e869707822cf4279803f039200fc2dc87cd1d0e2512060c07f0036177c6998b5115922b140608d1306a200ac3a280651e6a34e475891e7051a0a5464280b7015a2a3c1d3803f1c46096c17640c19a66030405b80ff005616e480482a5190a05348f387371c0e1ce47ae839b059a0a1a060c2ef018203fe69c8f7f1a550306015816300c61cdc7038f5d05b20b5c39e87cb0e761cc439f87a91d0e010c7d981970d2e0a840ff917506f632141348165224e086203fc01b0bbe04346678ab1155a306467c8b470066057c03f80c119b60274148806519fe0acc2ec91a68183006c0868ccf00fe2d1c67c8c19094e00cc1528099022a010c084900f083a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ada029c05500a63aec67e405380aa3064084811509ee2ab45588077199e03b471a811d00a60cd44f380b70aea3e3c34b81d880a7042401684a70b720174279814900a5009e08a803d0436009c137863c8237087487b837506ca046a027c1bd08fa16b402741bd809e1d4c5b940f99e3a104a027c1bd041201dc0e1801b0216152c0fd80f9008600fc027846d0b0211f401f846b093e01dc0e1801b14ae2cec259847f09fa2d9409d8fc484130e440dec0770386006c085854b03f603e402a8b5116e62d8459e900916ea01dc04c854b021613dc05b815b0d2e2f545b884b9037a185435e41fb82861c7a0dec02f007e297c17780cd02b61c7c59e81bd093e11bc2bc8f5314060ebc3a2875b064106f634b815b0086258c86787c50f9210ac703873100f6426c02c40f981f2010c03b801b021611f403b801b03862cc4904847f16c903e60fd8055022a01dc0e1801b0a96042c27b82ef019a2d4404c8b7514be297452c8b3316c221bc2538155074212bc2b3856d167a0a94227861522f60c9c16e82731bea2bb40de80b101f107ee03b81c30036042c0218b73166a482423f8b7e804f00f4151821b1dbe009c6c9915c83af3b5405b417f8ea608f2039cf65102101560e78077041205fc0eb81cf00ee01cc913805482ff01cc0eb81cf00ee02fc065c0910f6d01ce03981d700ee032c0fd803923c62aac0eb80770bbe07b2065c073039e01dc06581d723f205fa114cd351abe195462b417f83ae0ad4157817f00ee1e6426980c104510b9601d82b50182248413b838680e7073c03b82e500e6411c02a407383ae01cc172c1d7039e01dc17290b700a90b960eb81cf00ee3ddc06540738c2202540e7807700e602fa157c1cf00ee021c104c06100a907b6157904f0ca2086c2d9841f06c1075e0f68077039e07ec030808703ae41c4048803b23ee19cc10482e51d7611f46ab81a90e8a34b4627826306d10b9623e8db683db01dc0e781fb00c2021c0eb9071012205fc01d91f71c8638cc90b813b051a0b9423680ed0af2127c52485b900ba07b47e38811002a1f343e287c91d0e381477c91750fe6044460742e583ae07ec0488e33051a11f41048d5506d638e48a5420983ae21240fd41ed9af61a5c2e687ed0f96141c282854909e6330a0ebc077039e07ec0308087041207b453480b703521d143f491f503ad07b62ef817f041601dc0e781fb00c2021c13581a90e8a1fa402191f51a720a3c0f6420b8be6396400842098412082c8648d608417082403b81cf03f60184043817f1abe299c6898d630b7202dc26d869701da38d424f8579041508a66e68c59024e32c20bfc47f045207ec0bf822903f647e411481fb090a0b660608d9c82ff05fc8fd42d781462992163c161022108a623f8228848b47d434b9220845308a40fd824504d7299c05b424583f601dc0e78061010e06a43a287e923ea09140bc8e91051a0ab4242849a848b06a43a3873100860b1c75d8dd4845311fc13482098f5a07ee0e7807700a907362c58f6e8377184c50941ad839e23ba0d2c16d130904460168fc0821f00cc87340e982c22762060c1ad0d75004617780108157146c0dd4065843e3e62029c05305c9015600d85df018202ac864805500c903865528eb081a74324063c47d1aaa432423e8f030af213e46db406588fa0cfc0158afd160235540328db680ab02ac06080550035031633a8e311d09015606290c90082177c15180c71e0611fc1c6847d0452015429d8579061a36ec6d78db70d8a08248b640c7818a11fc86481a4818b03a4864847d048a369a02ac21b008203dc86482a31e060e3404a80d3099604440878055089a111c06381fb01c23b7c056826b061218c47fe866a80ab043c10d831d00aa0fd4062820f039a2934210866a81a713347cc810f00aa034a122c55f1c95090e1218f79048d03a610d82a321920104781838d08fe11f407b846b048a03a422c905304de3b7a122c4cd0abe369a114c56308ae186411490ea8157030400d80ab048909a62428d4e84af316c12b8c34848b43241224257950e2a2c03242458bbe0cfc110cd6103521d1479a88511ba902ae00d875300360c3417780cd0182006c1108dd505de0334122825704d202ac05b42699b9a096e276853d0c89095e62c91ab1b9902ae58a80ab1b3909162428d9c844337546e28e8d18b20a8c0208031044202dc7fc81bf028a010c08480630e761cc402c825d08d62c54254824484430a841ea81c9859a1d0a060c01b0daa006c5b9858f0ea603043cd8b7481832d5c0d487450fd2070c8fa80b701820d3459940c183521d1c398804300820424016896500b102ce05990de80a71a5c0b085050f8a1f243cb8ef9002a02ea00dc0bf04ae072406080530036096c13482210c16162486190bf007e127c7bf82d723ae3864276853d094a1a2c14682b3149e3052110c01b00a603040e48257017e09a423e822104b50b5e1dc8cde844333c467a853d09da00cc14f91ad008619140e98ce30442305a134c47d19dd096e6688cd304b63354861803f2356304212dccd30a7a13b4021802b0c8a46ac0e98ccb0442304205fc0c1017e014a12bc0c10ebe014a115cf5b055215ca110d0090669069e01984bf034d07d6309849481830304029801b039207d4110822b077208b616a822d04a646ac12b85890c16) (ReplayFast.packedGroup 6 0x42c091810d022a0abc42d8195024a244c2b6895b10dd049610e8d38821b014c03d812320120432091c10b1b8a32c42a581fa821b01ec0278053016e055c064cbd500ff08346ce407b80aa01dc02780610132009417780cd00a6042c7bf8d3900f63a3408a8c5b02a211cc257885b016e05dc659407b9632042c01580431b8e05642a583c703f63ecc6e78cb3032e367c10e8065815a04e425c83af021900960328e8d00ca01ec02a8077009e018401280990b720bbc0668053021600ac0218125059a048c05b815705421d345ea8fb30e7e065c0cc8e8722ee03240bf8d251b32368c30a807e819300ac3a6873f1d0e010c7d98197054200fc2dc846d08d61eec2bc80c90b9a1a5c0998cac82ff216c0c99101075e00fc236846b090a160458884b2824b3d741ea8745053e3cd47f58d3282470a9402a8077009e018404c85b900a645ec804856d12b622dc14f812280cb015403b804f00c2009404c8053021600ac08a8065024a02dc5ff82a10e9a2f5439f873b0ef23be40bf84851a4a1bdc623417f9a6a1bdc62b412582160a94430829f18520544257885b02ee321203dc02500f63a340278053024a0b3402a807700c202642dc817f201202dc6e28d2b0a960afc03f417f8b7232c47998dc4824b0f5414f8d2a80f7015403b804f00c2009404c805302160454695829f18b22184239820880cb00ac0218061055e0b747d9885b059a065c0c789ff0329009617780cd00a6042c027802b008611f418e80251d1a00fc235846d024a019412e80590e5e1cb479a8e071fe63fac7588fc315a2321c4f886da80cb0b3401f846d0b0215e42358e8d0c2e013c2dc82ef019a014c02a85b5096611fc24b817f00ca0a34758873f0e6e3a1c70385cd21a635ec34b8da480cb0b340bf85b900c2177c03b8065050e0c7c46285a50fca0ebc90f8b39032607141a785e300f505fe152877a824b3d741ea8745053e3cd47f58d26804b11f418e8617009e0bbc0668053021600ac021806100aa074423f821f00b209742da812508d611b42548f53062e05fc1d78309059a0a2c34280250276213c4b94317809e00ac021805300aa300c5ea8fb30332328a092c053009e11f40e8847f0249087e397872d1e6a381c7f98e8b21a630b2092c01f0216049418482cd050a0a34758873f0e6e1cec39e87791c0e3be476390d30f9e34a437b8c4a824b007c00e82a5200e395c14482cd07360f54092829f1905074602a811508fa0c7430b804f05de0334029810b0056010c2ef82dd059a0c5c235846d072604747a9849903a2087c12e80590e5e3cd47f99184843f0a9419089d3063e087c22591e511890c5e027805305ba0b3402a8115021600ac021801d003e07441528321050609741d380590fc23cda0e8c055022a013c029810b0056010c030819511d2216c4828bd51f6617d40cb81990dca23dc18b813303a2328c2ab8caa85bb3d7490982dc86430a94141831f074e0f6c1ec87e1121224142e188f6863b013c0298d2b1fe61cdc70390d3062311fc6d743099eba0f543a2829f05423cd47458c2485bb3d741ea8745053e3cd47458c2a85873a346d342bf8be60eaa10ec0331b8e3fa439e8ec70e763be42a5815900c2316c08384a71dfa078c10e8440855f054446142a78e761cf477c8ec70f9609ce2a58107108a3bf40f1826f816e08760518d668433401c05b4209854a02da0bfc2a5074e40448034137857e0b0a091cd331e66321203dc2a11aed014e027806100ee006c02990c900aa1d7a029c05500ee013c030801b0ea633f2027c04f061a014c091804f058243140858f7f0e0a37142a581fb00f60db4658407b80a6013c09190c505823a4409d8bd51efe1c146e2810b0a9622b402a8115026e05fc8cb868b00f631620bfc5df0c1e0c442b68621076a24e4211825912be179c4ac41379a6a12146924123809e0c3402781230432013c09180770386014c3088f7f0552465c3458d2b166a01ee2a5810b0086129c0aa90cf0a0e10ac3e287c91c0e1cc403d90190461048e09b804e80a7013c0298055218a3dfc67e4053809e01dc18680be809f013c01d8e1b009e01540298cff0216048c53180b702fe152c0ad81fb01f232cc0dec1971fd905fe7468dc68247014c027805519fe316c03b86dd13ce02dc0a98bd5119a373a029c04f0b72014c085812314c602dc0bf854b02b607ec07c8197036e06f406b8ff102da32c20decfed190906de2a5829d13d105fe0bf82b901ae20dc6e2417f807601dc1038fbd02762f540db412380a616e4027805500ee048c0bf8ff102762f540de89e7016e1d4c6ce81d9090a315a0ecc6970a96042c2538635219e0f0c4f441bd8216152c0fd8ebb196105fe2a584f700aa045408585b900ee05fc4f380b702b61a5c0768e3513d2127c08e8f8f219e15d41e18940832324bc49a856d0e1e24c20bfc10b0a9607ec0218c05241232bc242810b0a9607ec64f412380aa048c7f8813b17aa05fc0ba81b682ff05fc8478c55238632b20bfcff100ee05fc0c8412380aa04540858077040e34cc62a91c3195a0a9c76a80b70b3a0a74494805d9f1e0d4c330902480a716e4027804300aa01dc04384f700a601746678ff102da0cd467684850ace33ec0e2853d10a62104091405d94c602dc27b805500ee0a743588ced054e12142b38cfb038a)) (q (ReplayFast.packedGroup 6 0x1dc05f90c91695005e024810b004a009c3cd80171f4e039200bc10b0092006c01280170aee0342013c049003601dc02990c9004e07bc36a402780a6031c0d487491d8e1d1c398874500920104235849f1e0615e4864810b00860324013847d189a369c6db802d02aa152c2fb80590492432a013c1a90e961e2416a90c9004a177c31780d3004e25ec7908d9081a718bc0d487491d8e4324085854b146a07ec90d8c9a8193014c02490c900360e42063c0492192009441040538216012400d80c700a615dc06882530192042c2bb81a90e923b1c3a387310e8a1fa4021854b146a07ec6908e350af2042c708824900b200b42e040c983521d2c3c4810b0aee0b540648d410bee3c844ee40c9821615dc0d487491d8e28d490c85ca818f01dc27b820680a70094024801b00aa005c0768e350cba031c0298115019230dc6b58d152386323c76a8d4906a6136c42c40c98216152c0fd80250192346463f8c230b723b540aa81d91a910326085854b03f6010c01280c91802482423f8c908193009476a8d4902b62f54064847f1ae103262dc81b680a70094125810b0a9607ec01292191a92056c5ea80f9037a014a063c0251c8604ec5ea847d08fe354a032c85d08fe0712029cc8b090a3242024c01b004a01540248b4719b633f475d8fa7199e12fc67f40498216009403b8055013e006c029804909ee070c1038e431d761c62029c0250f36014c2bb8b511f4e34aa029cd611f4e2d5a024c10b004a01dc02a809f0036177c024861d129e2dcc091887321060452024c01b2192042c012807700aa027c02481a90aee1d145a88d390fd238cc8828e348093009403b8055013e35746b18d1316ae16e471981b7056202da00dc06100ee012400d802500aa00ac864879b040501260248053004a01dc02a8061012e11fc0858e8d00ca1e6c2e88d2b0aee35bc25e8c3880cb009408580d31d1a11fc015804308fa019433d85771a5901966ab8d111866354c14f8aae80a700ac0308043004a015403b80530036336c33d879b19fd014e024810b004a3a34029879b00ca15dc6928c2902a212145ea822880cb014c3cd8e8d004a358461a8d13218605442578473003a08646464053804a014c864822080a7042c015804300a619ec2bb8d3880a70094746802b04ae05445ea82690451012603080770092006c029879b018d01260858053004a01dc02a8061012e177c0648115009201945bd885b031e17640ca40658f360192024c055022a042c012807700c2025c063810d009234ac2a583c70aee21bc6ba8d6f0aae069a086c0c700cb11fc03240f38c2619b2064c10b004a00fc06490c30f36039669585771041032606480c7a192009406340c988fe00940328d2b08fa0ee46aa406582160094030847d00ca15dc11640659aa60f1c6a84053804a01540298cdb05aa00a41ea405380a6042c012807700aa018404b85df022a0abc42d818f032a176402a8061004a01dc04b82af0216045442d818f0056095c0b4900f0e6e1cec39e8e071df23b1c3e581a904e6358a029c02b004a00fc072810b004a05642a58feb078e07ec07c8737032e381c0d4839f15c2353c6b08d5f00ca3232027c57912e1009e3cd90c91bc900960868027019211f423f804f004a36bc7468ca51c063132012c025004e043423e821b00ee0154064847f00a6013c07980ef026d043601380c900a6013c0218d9d1d1a316435f820c804f009c02a80c9009e0184290802b004a018c39b8e0703923d72013c025061a0324029804f004e11f46db8da71e0605642a58feb0af21cdc4b88e071afa45bc7ae4027804a0c3417780cd0192375402780530192015403b806101320094151810b0056010c6e28b1502b23fac7d98d9d0e6e065c0138e0710c23d7415082cd13fe02da064c753004901fe4388d7a80f7042c2a58f00804b014c027802500f601fc74681d10192100c55e847f0219074603f807b00aa01dc064817f88fe03ba064c07b00fe03247468053009e11fc23e81379b5e2a845ea40c980fe01ec012804f00a6015403b8f7f1d1a11fc06480ef157a04365ea8c67095e32fa077c0ef20bd0326621867317aa319c2398d4480ff01ec01280530216013c03080550bbe01fc08a80c9021a05fc3f0818f08fa36dc308822b1ffe244c09b890512061b3c2f0890a82ff0434064807b004a014c027847d1b6e2a3c1668f5d0e8a46dc6d3410d819201fc03d847d009e014c6d38c4d1afa253469540c980fe01ec0128053009e3dfc54f8bd5019204340bf854b08fe37820bfca9f17aa042c38f847f197d04367bf8a9f074e11f40868197024b049400e8138824b11b4235858d096a126409c410d821603e42a58da88193013c339847d189e11cc696407f85de033401f807f2012009403d80c900a6013c235846d095a11f46db8611026e04342c2813f02b22a8a03fc07b004a032403f847d009e015459c810c80ff0bbc066807b007e0094064847d009e018402a846b095a01fc086813b12de13f48cc410d80a62f54188407f809e014c02a8ce917aa01fa064c03f05de0334027805300aa3dfc236846b019233a40ac8669164627c2064cbd508fa01fe23f8db080f70094029804f00aa01ec0868e8d0192049403f8cb11c063162092ca211ba903265ff80c8821b01ec02a8077009e018404c802500a6) (ReplayFast.packedGroup 6 0x1ca41a1857901be3a0c77b4055816e0bbc5b78dc702ae0384085873d1d8e37147cb87871b95012601e82ef00ee027c08d8e3d041203642a5821d040e00f410480d9043a0154024854b043e066403f8b510086042c13181e30eda08c202ac03d0236082417786ff00a9087e1778b3d0ffe32dc3c38cb0843b402408d4219916a22dc29688ba841b2a443e3835a84133a3408d420796ea01fc65940258dae01dc01281c511461c54387871b0e06229c454889d1156190c218842d09c9046e240811a840707c484a411b8236121c62341fb8f3202da08dc48b023507660aa8031054e189a08dc11b020e00f41778077022a120404f81c38ace1ed4437411b8902046a0d4c85d05de062c03681a3049a243a08dc48b02360454083803d05de01dc04f81d90351046e08a848b007a0bbc03b809f020e070c08d84871b3a18042b581d110dd070e5ba84bd1b9d06a603b8025038a217208dc0110bf621ca037c431226100f6037803d002e046c6b2403d891600f20d1c1a1021a15744ea845d122104362a281a1122900f6037803d0902068a01ec06f007a005c5ac848116ad01be037810d0352070c23f803b137600ec4e180170216045462e91c3196a05d47f881ef898234ea0e1c1a9021a01bc03b81c32446024c08a84fb038a005c721813b17aa069c0cc8cc083b300ec7ea41c3802e374401d89c117a906a6086803d002e036c5bb410d80de04344df81a9021a0454037803b138602dc24581c31e2a2f541db41d18a8a153c6e941c38076270c085908d0572121c62384c11a4906a631d810c834f042c42e410d807a034e240848716c101be037803d01a62d5c08681a39abe01dc04f81a2821b005c2458d6481a701bc00b8481023501be0378017021a18ec037803d002e2e0c2438b6880df034c01e848108fe005c0378b7d1bc6024c0d1c03b1d9a2f52037c017030a411c9118093007601bc038813b057a2f542a58d4718d21f0c6bd4185802e036e23e8b6a81a700f4069848b007a121c6cd8bd502762d846cc803b00ea056c15e80b681a7005c5bb8dc91b4212142a5810b002e01dc6e8800103f631741cb8cb4807b036c01e80d303523a3423f8c4f02a22f546d84137802e0dfc6f440db81a600f406d848701b6122c6d483c71b61036e00b847d1b7900f60698481007901fe09f810b005645fc3f7403d807a034c00b807f0b26036c86481c301f704fc0cc81a281b703ec23f80da81f7005c2a284bd117e303206dc0171a8e31a4660829f02a2066480684d9037901fe0698e8d00c2005c06d81150b262a6c0c7807f197a12bc632407f802e2a6c2a5807f026e24040d383c7181a1cf402784a70f96155c0c240db802e07448648de71fd6152c03087370e7a38143e581c3026e411488c80fb0146127c06d41d1802e069c39b8e0708fe1b6402741c98a8244620e1c017198906167e98cc8809f005c6f1837f198100f601e80d3009e070c8648017039212f423f8dec80ff088c00b818508fa3142027c1c3007a034c00b811b009e01fa0e4c01718d506f6730806682ff005c54d8bd480ff005c2c9807f00ee05fc092c01708fa36aa03fc017152e1b8c03387371c0e11fc8698c6900fe351a027c0170b2613dc2a58159034e1cf40f88ec703c6065c027847f002e37b2027c01709ee069c39e87cb03e20494027419f802e36ca092c3a70249013e0ac854b033e127c2538469009e311201ec1c3002e00f4069811b88fa356201ec0d3037a42cc08d803d2192072423e82c2839305642a5801708da013c6cb401b807e006a0e1c48101a506f60698481002e06a474681a70e7a1f2c6d580d30a9600fc235849f240e40240cf41a988fa034a0d3cff31fd6350a0cfc96321b106160ac854b020e3a2c253841d0e7a3b1c3e581e903c621147e9850706f209c40cf8e5c82d338a405b413783321ae43b487ee81d7402405b40d381a603aa091c4871a9d03a677e80a301d104366ed80f9890e367a075c01701d636842458043188e1afc6cd40eb8086005c2438c5d0d7e0342074c4f70a9606540f183e121d9034e06980e91ac2005c8598dd681d300f475c40d380ee018404c80d301ca03a47468dc481d3042c021854b02b23edc57740e5802e375a069c01701a635946b18d131fe61cdc70390d30916357a069ce8d002e034c6e480d9890e3662069c0d3002e368469282e10c0a010c085807b1fd610ac39d82db0649034e0ac8017090e2f54068c4851ba1031e76c83e701b100062538155020e482400080c68193281487180e8818f041c7dc40bf8c1642fc2c4809708fa17542e884950c5615a4385845a815f4674176836f06be045a02ac03f1ff20aac82e834d037e0d741b883730b0e192474184b3015e036a029d219016d01260a181591679009e03b8567038a228c012c1990779006e804832d1d5e02b40b883ad08fe03aa00bc0270092006c00b80550076430c3af401b802e012402a801b21921d7a00dc02503521d143a887e9004e01dc00d8017010e015402980bf19aa30448fa83fd0cc502fe2bb84bf0791014e01281a90e8a1fa4013803b00ee006c00b808700aa11b42bc805319aa47d47088ccb051a0612029c027004a06a43a487d500ee006c00b808700aa15dc25f84e709aa33d424283971a16214c2984025802e009402a85d70091009e00b801b00aa))) (q (q (ReplayFast.packedGroup 6 0xccc26c80cf113d02be00b87bb022602ba079c0f31bcd044e0cc833310f6050c5be40af998e32f45a181590ffe22342ab8cc880ff01f400180b500ca0ecc013803d05de005c03b81c5018e043404b888916a6228c1768569112e1b5c16880af1156207c44d807f112a0bc4179889d0bca2292057c7070e06227417c88a480ff1f941ee83e307ae22ac44c88a9113a1fdc8ec8ffa80fb4024001c065004e005c03f800318ca30342a5819909e6050c3de859303c5000e032807f004a11fc00b8027015e041c0018025007a01dc0e280c7021a045442e89150926245c47981e300da1d9c4878e0705e601f2057c155027a32f2001c027007a005c0578c6518da2cdc6068299000502be01380170b36063c057803c80ff01fc04ec47f004901fe76a8017004e0194086803d05de01dc03f8107013a044c1f883d907da045404b886f10ee219c43085690e0e1b5c1df8878822700f41778077012e00f4013802500ca045404e807f020e005c1d98869087210b4089811d025a21740d0847d033d04b608f812d0f22219c43c86810d8e3a02089c107002e21ac2538de302fe2df2086c5450a96378a04ec017004e019401e807f013a02be08382ef00ee025c344409d953605545be407f802e31946368b3718d20a64101406580ca41d4012847f013a0094032818b022a005c0138593211e00f41778077038a031c42e88f3015e2444086845f121a01fc2a789150926245c2fd82f718da196c663410d802e1abc2ae8519021a127c634900d198102be21c81dd122a157403fcc6f027a3322032ce8d004e00f400b8065085601fc057819318d902be03f8065085600940138017020e02bc663888f01f711fc6f740af802e009c03f810700ca10ac0128113007901fe0328025007a0bbc26f847f100e01dc2aa908a80cb0094013803d05de005c03b80af18da041c03f8cc70332045404b806480ff31b45c1815109be01fc21c8df2815f009c00b809d028202bc60680fb166d02be27b802508fe005c01380b1020e00f4216843905de01dc0e280c7012e0ecc177807710ba21ec057889705e222541f983e107f2226444d880f1151050604e8027007a005c0a08193981a2cdc0cc813f1d9240720a0c09d004a009c01e8017020e044e23f80b1018e07843b487671e6a189c5a18a391701031e0cc81a1198102c60a8813d16850276012817700ee422c1d39007016211fc0e584250a4501fe0bb82ef012e221a012c027007a0bbc00b8ddb004a10ac04e8dc900fe152c05b806f18ba05040e08037015a10640b68f3e813b0094013803d05de005c03b8113016e11744bc809d032600dc0c38837018e32d40e380df1ba2154c40085130e0214e42428e6a818f02b47e580c68327027400b80271bb600f408980b7052e0094177897918ba4184083815320ee32d40ba88f7055a07ba04ec017004e376c01e8113016e0a5c012842b05de01dc5bb809d02ae064c0d38cb5038e066407041a782e202b47e5887f1db20f9c26e82ca8327005c0138ddb007a044c05b829705de01dc04e802512f23174083906110c20b2c86482ef0c3a45244394113a40200942158017004e376c01e82ef00ee2ddc04e8299022631740c49009196a066409f901d066621fc39e89cf08360f9c1f783d71d8e22044418891110a0784168837c8227005c0138025085600f40838e8b02a21cf47638f9703c2377c0cc81931969009600b80271bb600f401280b708620a5c0898dc90a96056c34b81a7132601bc62e81ad0383083465a41ad82da448c76583af0aea1f6a037c15b0a96041c253806e834f009405b8017004e044c6e4803d0862050603d8b768227005c0138ddb007a009405b829708620bbc08981a70c3e377c2a78e590d2206b44658a0d145a01b4284899102a6050462e909f1969069e089803d004a02dc2188017004e2c6c58e82ef00ee069c65a81990282037c6e8855320ee31740c3896d0a2a144c4e7869d0d4e0ec42558ee8834f044c01e82ef00ee069c04f8e36834f044c0ba8017004e00f401280b70862317408381531e2d044e00b80271bb600f401280b7052e10c4177807716ee02740ab8067110e1cf4763811302e232d40cc8efb06b5044e01e8025016e10c41778077013a005c0138c5d020e08ea012c027007a0bbc00b807700fe009430f8ddf0872396404f88ca80ff005c0138dc9034e32d403f81132432317203fc017004e152c03f8b76834f005c0138dc91daa005c0138ddb007a2ddc80481d918b900960128027002e12146d04025832613dc36b8017004e00f417780771ba200442a2809f0049064e35781771002402400b80271ba2317400b84bd1daa2dda08dc14112da37ec47940e185de227479381a681bf06642384051a12a07c46bd40278902009a024c1430cce1f1c2a64027823600f417780770412027c02480b700a2420c7198967051a03642a58027146a1da446680559d8a1a5c528872880a300f402480b70862082402a805100f62dd2028c049016e00f4104805502b6152c21882ef00ee027c34b80510326223444388910e2615b2028c049007a0bbc03b809f016e10c42dd820900aa152c34b82190a2e046c028807b16c1014617782cb04360fd405b8431007e01ec02880ad05de0b2c05b869702b6152c2dd8a5f14b62dc40858a35038201bc3b48aed093e) (ReplayFast.packedGroup 6 0xac6ed8001016631747468dc9017e02dc0b1874d0e7a1f2c0ff8cb51c92096c6e840bf802e006c5bb802b16362c74000844d017e37447248cb523ce1cf43e5922b1bbe156c6eb8615019e3684068c03f097239ba067c69f0d9502fe01580430036005c0e99009196902ce00b801b16ee00ac00080b5021202cc6e4815f2356129c8078dd11bae1cec77c83fd017632d405190df0f061d4c69d40b38036005c05980b708e634ec8648dd68167005c00d8da101a2006c00b80011c061b7c65a401b89d6120407c84810916006a058c4a706720b1204ec4a71079006e00d8001016205e4748828d0166027405f80d9018e033c05b8af1015e121c7478d9903be1e146d182fb1a49036604e8122817f000400d84c9016302cc04e801b0076010c00080bf0162370c69a8d5f18ae00bc131810900b21cbc1b4826a816302fc059809d0086048c06780b7052e02c44908c59005a042402c872f1d8a3714069c4a70731033e00d8a67000102fe00d80bf1d763732063c5f30bf6012a05fc01b00ee02743d280b7016600ec00080bf02ce031c14b81fd055a3b9c10d8e330be207ac24380f71355031e6ae8c8d024e30d205fcecb003502ce74680b28163121c05780b11a4902ce00d8487000206045338077013a1d5405b803b00ea0a340218d4f1a4a367405780b1988e098c08482311b461cd421985fb15d502be36b878c813b006c3d6800080ff1a4434b8dca80fb311c2228c9e80cb057c25391bf0fb9013e0a6868f09ad00de0d982ef019a02ca012c69705421d34749873d08f21f2c4db401b8916120407c8487003612046cd401b8902034c00d8487004a00dc42887371c0e104c0cb8a3b05320f541668001227e327c57d859f026202dc75483af00ca07cc7a28c4701e211cc0278d2480cb260c6cc84ed0c89013e7af849d0c8100de2408d4e804b121c2408d9c80371204069801b090e366c24384ed0a7a010c01581d30c8a02dc7148c9e8037120406c848700363a34623401b81a62bc424380252192006c6cd4025890e1d4c692847302d1006e6928c9f053e1fea001c9531c4e26da000c0170002000c680847d19ed000e2408001090e33b2000c00100ca000c00d80171f1a11f46dc401b8002006c0018024803701fc032803f0002000c00d807d08fe005c057803717aa013a03fce8d00cb006c000800300ca01fc23e80171f4e36e203fc01718ba470c65a406580fe04ec001801b013a11fc032409d802e31742578cb480ff00047d580170006006c03f80b11ccd01fe00b80030b26045403f801b08fe01dc0e280c711e501fe001801b002e01dc5bb8c5d15d202c4732401b8002006c01d8003004a430c028c47d00a1009600b8fa71bad006e012803f0002000c03e847f003501f600b803da186375a012c01b08fe005c0018593022a0094000807716ee026462e8dc91536216c0158feb0a96065439d873d1bae21bc77c8ec70b1215b4074863e804b3a3400d847f002e000c2c98115000201dc5bb809918ba054442d8177016e11cc4738d3a8037000c00d8037002e000401e8051217e127c0124037830a00da00dc003006e000403b80651f5e006a032c077000600dc000803d00a216247ad80be80a3005c6dc403d800611f401bc01716ee3744021802b17aa10340a88dc9004f3a3462e40259b66481c6d5400389d6000601e8027004a000c03f8001006e11fc218801700a2043406f820d00ca3302024c0171b5500de00b8d95193a050c5ea90d88003009423f8049000200dc0b6807500ee0692037c297146a01543b4400180fa00f4013807f013a10c400b80cf01be01bc00040df802e01946f140cf98ca033c6364001800237ba067c51718d101fe012847f00fe01240018027007a0bbc00b8077038a031c03e8431019e38dc0c3810b00ca046c66040cf80fa00f4013800300fe014400b80c700ee0714024802505de164c08a81a9034625dc479407f804a11fc0248003004a009c01e82ef002e01dc4cc8593022a01f4218807f02a60194634407f82ea23f422e8b490aba1b4c3f8890111fe1c34267890680fb005c0138003004a11f46c0404980fa00f4012800300fe11fc01e843100920bbc03b80970006009c00b81c5018e0382024c03d004e009400182ef00ee025c06780df009210c400b86f30616019c39e8ec7022604742a7854b01e637aa08ec6f300ce1cf47638ee08227005c0868ee080930c2c23f804881bf00f41778077012e000c013801717062df45af854b0d2e042c51a8431052e056c10c90cf0ed20b2c24f87290af23a12067c02508fe01f401e8027004a000c1778077012e01fc0ab84310616005c033873d1d8e033c29d85450a9e37c40fa8dec819f055c63981e9032e0cb42c9407f8ce6214439b8e0721a6436203ec03d00060094013801716be10c4032847f1701019608585450342434c68e81e680a3005c3398cc701be37ba024c01700a23652001c003243200f41778077012e01fc013806500fa005c0578003004a00f40928049019e04dc27982990a822aa2067c54b002e331c3ff810b17aa33244378557198101262a5801717062d0c0cc810b17aa01244378b810aae2e1203fc03d05de01dc04b807e815f02bc0a18159168502be55f8b7c80ff01fc03e800300ca0094013803d002e01dc44490a9015e152c5be8cbd0332)) (q (ReplayFast.packedGroup 6 0x2fc1a2803f037e0d3482e82ab0b1e165c2c3835d06e6190425991bc81ab20ec70840bf817e034e2448da0817f11547e8803f091202fc64f40cb8f2e16e46cf40bf8056479c39e87cb0e7e3a1c0a68d9f146638442bc846f093e20440584057800a015c05f860316661fe41598b3d100a13cc1fe874f1c0a11241cd8289003e035205fc60301fd015e0028201000a015c03c8c35017e057c25383fd1df21f2440880d8817f1fe46464057800a015c05f87f9190a301414891ad091a32ba05fcad723ce1cec77c83fd0ec9015e02b87f91f1a32c202bc14d02f60acc7c68057052234aa02bc92104ee25d2002c00500ae036c05f80cb0a022dda065c0bf01be032c2808b568197032c05b91f50fda1f2c3f58ef901ca3b7459980d3091a2dc2072c0e50a022cf2072c3fd0a022cca065c50116e902fe05b80bf1aca376c42880410e763be40728c5d094e0b1c0658da081cb03943dc8cb481cb214439e87cb02c607fa06cc48d1abd032e0518d8c817f02dc05f8d6300560e042f985f5019502fe18580bf016d015e05b80d900ae036c0728d3b16ee376c62e87091dba1a5c0b0809d1969039605b80e516ae344c61a8d631dba00bc0b08697013a3232072c0b701ca122401d8d251b3e098c8fa87eb1df21dd44068c4681cb02dc5ba8b51166647d408484a70fd63be42204057816e018440d88af00ae039469d878318b9015e56b8d5d1a6631542ce806904c6042439f873b0ef21cc477c805700b1039603088af15ae206c05b80690e7e3a1c07091f51a261e0c61a40e180c2316c3c18d3881b3036406fd1e10e39036605b881b007e03646b28dc91bb621440b186970e7e1cf474387cb1b421664242820a81b3036406dc4891b3103660b1802b00d21cfc74380bf1ac60e044a185f3019709a402540bf82c600ac034873f1d0e47d4059c4891b3d00163cd800509123da45b040778b12182477f91b923ad00162448d251b3202dc4a9873b1df2001403b8c46800b02dc00287b9193d00166a784f304c60014058c48d1b3500164a9873d0f961cdc702873f0ef2052c019829b0a7a129487f849f1dfe15e40028129046501de08484a70f3d014675d861c809f47d434b843100921fb412e87a7154e3b42024c5f723ea10c488540438c92086c1558347069a18aa01ec0b7032a10c44438b3f10b5009e0ab9028804b02dc26d82971a25006e2188697079d005e0638d608003005c00d802500023e34021400180020094013801b002e012423e803d08fe036c628403da192182c2c485d50d6e00f2024c01b002e010e6dc847d004d00f662880df1a5d000601280270002032c05f8027804a006c00b802718ba00fc01e4027802e006c0128001016a009c7bb803b1aca236405b80431a760ce414782e48087006c0008027004a00ec46c8f77016a01dc0f640278036005c0138dc9094e009408480b500022ddc8d5900f1bae374439d90c321923be400e8d3b07fa110486f8cb4804f006c00b8109005a010c0128077004e35940248d3b04c6016439791ed1e6a2ddc4018291016e01a42ec81448093006c013802500ee1dc2013c0250036005c05a8b1b163a00047a48b77004e34ec23980b721f6375a013c0410b2a3dcc15d8f610d66090c2ed82590d422a4a012c01b0002005c012803b004e376c0489071242e39146368cc71bd2049c07d4027804e11fc00d80171b421214013c0250036000400b804f20e211f4628801b004a009c027800108fa00ec839813b242e202c00b802d00a243240248ca909e6049c6a38d7b0d2e02c2028c01b00a2013e013801b002e37246e8853d004a00040278c5d1b0a35941058a67016e077c3a284131476065c7f68cb4809f009c00d80171b9237442768025000201dc0938cb514f2134c6b2828d0416299c2df80b6804f005c00d8025007600040c09073004e005c00d8025007600040c090731e9235941058b1b163a3a441468043005a04240278ebb1a7603b471a8263093e12a47058059059a1cbc53386850ea202dc2d08cb4809f006c012803b0002060483980e48093006c00b8de3197a36540a38d42804b006c00b80491b7a11f40124049804a11fc01280d9219202cc00d80170086012423e80e1009e314407888510e6e381c20981971b66006c00080171476154465440f18036005c6ac40e188fa432400d80171d1a356442887371c0e104c0cb8db30036005c51d8d2f18a232a484580df88e63602027c02b0212013c428873b0e6201641318d472356350a027cd73235635b2024c02b2192006c000801705de185c8ab80cd232a11f406d80df007e11b42358049160a36cc6e08d2f009e1bec4f88d808093006c02440df8036005c62840db8036005c6d591ab1b65013e654804f1b810366012801b00a102fe00d81848167006c00b80db004b006c00080171bb62ddc01580b31aca214439e87cb017e02dc06c8c5d1d1a37240b181ff196a39246e8820b0a7a009206cc8510e761cc400b801b1bae00ac021810900b2098c8648d3a817f005c00d8d6510a21cf43e5873b0e621cdc7038dd70056010c00080bf18ba3a346e486ff1a76098c02c84e109ce03646e88e491fc632d206cc00102f600ac021801b002e074c20990e9196902fe428873b0e62005c00d8dd70056010c084805904ba098c69d80410cad02ce00b801b16ee) (ReplayFast.packedGroup 6 0xc01e8bed17d22cbc5c887830ea62f0201ec05701d6000c5f48b2f00a600fc01e8bef05422ec40ac80e4807b000c01e40578006014c5d08be9165e2ec42a58feb0e7a1f2c0e440538006014c7248beb17d213b429e8b2f0056015c5f780eb02c60cc202bc00317d2014c7248beb02ca02b45978005201202dc343849f094a015a029c003165e00145f88be9174200fc5388a730056014c5f78067016e11340bd8bed20aa01cc5e0849f053e269429d853d0a922fac5f9861517b6033c0684073807e019c05b85b9029a41545e0829f00d21cfc39b8e870ef2381423785790b9a36243458f6707360a9420040678b720534279869705421d3439f873d1d0e1f2c750405380a6464c5f64053a0fa127c0298057861a2f02029c0b717d212945f5848517b500160018be917e22f2c00280531722129c02b8bb10a9601dc0398b9100ae2ec401d8bcb12ba019a03bc003000a014c5c88be900ae006e5d881070a96129c00d8ba080af2e445e58bf100ae2e840b38fab17de07ec253816123ea09143f584ed1df22fac16b811080af2e442538bcb09e6052402b8bef048a07ea02bc03b11b203045f6405397962fa45f880771762152c0298ba1084e2fbc90c80b70bde127c02b405397d201dc5d8854b17962fc4279807917de014c8fa8e9713c901e65f480770076236a03bcbcb17e201dc7248beb0a7a13b42138bef041616e43cc80b70bde127c1bb407782f22f2c5f88ba123f22fbc0fd85f709e63a44146814f139901ce5f7805703ad019e05b806703da2f02033c54b0191015e4b18e9723e90016002800317d22cbc5e58bf11722129c0af803100ae2ec42a58107201e089439d873d17423be47638efd03c62814137405797d22cbc5c8815f094e2f2c084900f23561cfc39d8beb1d0e3be41fe81111742028c86f80b7088247d45e0879b17dd00160018b2f17962fa401f80051762015c5d080ad02b2152c0858feb00f61cf42188ec7016e078c0b7862c80af152c0858feb0e7a1f2c88c8bed093e11bc7ee85790ca62f02002c00317d22cbc5e58bf1000a2e847248beb0a7a13b401e8bef0c8a03aa01ecf8d17d90016015803f23ce1cfc7438bed1f1a2fbc14c80d48007036c0028d87000a000c01e848919da01566d082351b3d00f6001803d09122d84676810b0a9605640158feb0e761cf477c8ec70f96078c0cb8055188e129c77e85071b3a028c345813301d218342c485dc80ab33b40ac802b20fa127c03980b0807b00f4244807d16c101462a58224807b03fc001848919da152c7f5873d0f96072464f40238a963c32001c003007a06c4246802316662cf4402841716e1008e0118489188e366c80a87c90822327a01ec03d000612242468b611ea202dc07082a1119e315c3c18d348047057c0a68c048007023417780cd007a000c2268023091206bc0ed83a5009a2bec0954023807a000c2448b61091236842448023029a327a011c48d21ea122464f808d089a18dc16f8489004606d40dc848905de033457d8df51b39000e3dc848d01be02dc7a884891b3643d429e8d9f00063492011c02b00b60214011828b050a0e6c14680690e6e381406580151ecd00f62448f7f1b39001606d800508a9006e0168224800b001401e80b3003617dc069401b8036015c08a8065021600f405980550562152c033829300de00f408a801b0562019c748803b0436014403b858f106901de4b082470b8a0fdc4b4406f89123492033c92f126206442b685670e361c0c38a851b070a24aa02ac48d00a9015e00d92190036019480480d30e3a123402d80a1007a152c2b390f5105a3fac39b8489019500f6032854b007a006c0858115091a08042b3805500ae162449082771245015e1598e911e563b5417485db0d460f94040828680ab02840e1403d89123e346ce401b80ae006c5ab803d19b601541568a611c6501566b28d630b7202dc2a5802513d1006e01e8057016e006c033854b00de02dc08580b30862056c2a5829700aa3ce2037cb7516ee2ccc8fa8e971089019e67f80bf18321fb425387cb0732123467d4065891233b200dc0b700ae00f4032854b0036122405b815b0a96019c0378dda80cf28d43b487e923ea367a00dc15b16ea2ddc2dd91f50b7217dc3f68e990f4e1f2c5b8801b15220e6c8d98b3c80cb2d1c67680b7017e1fb43e58cff090a03b43198cfa807b00f466d806500ae2d5c08a8c35020e02dc3ae8d130672030402e892104ee246a032c079007b019c03280b702b6042c01e848905b100f6050803c80cf019402b803f00ce02dc2448077051a0a3c0388a611a4901de08580b7146a1dac398876f0f121da43b984311c2a0ad45308d2504c608c4005802f04c608cc2d1830680cf02dc218815b0a96028451a88c90ed23b1403b8b7280cb015c5a38fa719f9015e05b910300ae03640338cdb1ac630d42a58697154a0192033c0b7061603c42a5843100ce1cfc39e8e871d8e443c62e91f518b503c66808c1919fe129c26185f70a65036605b80d919b6358c552803f01cb152c03389710e7a15e43e5850281b30c2c05b80670e7e1cf47438ec7146a02fe68091f519fd015e05b806100ae065488180a1022a144442d4057816e440c22a802b00c61cf47638a351f1a33f2002c0db000a015c4cb871c80af015c00280bf1342122403e40bf82f6)))) (q (q (q (ReplayFast.packedGroup 6 0x1c1778263052601240fd4007800e00f40078293005e098c7398e110fd61cc43ba823300164202007c63b000e013c0048155039e03b424f847f023607043e287c9001e0272027c63b007a001c00485b90a96013c6a484db13d1013e31d9219033d00f602783b301b606d40038009009e036c076849f243205fc01e815e81b74324040c47d01f5013e02780810c76058a040d047219205d2027c04f02c201ce8648126809f002400385f70b72056c14b8e99009e11fc06c4007800e00ec90b807301020382039c0071daa001c01d921700e618ec0a34073800e00ec90b81250012098c8fa87eb0fda3be43ba87cb101a06842f7849f073211fc08b40078012001c03984f701d6024406d91f70122191c6a440eb828e024c911836681b700240a7869709e616e40488e33051a00ec23687d101da15e42f9849f2306074a039c63b031d001e003817b000e01cc07580910012052427980db23ee049a06dc00923760912039c007028241c407540078bee0024864807301b60a4c0038697028605bc279814f0fa105be19a90710345050e00490c900e617dc06d800723ea1fac3ba8ef90076098c4064007852617dc131803b08da15e4003816e81b705fc0b0814f09e62742039d0c90bee0bbc11f9219056203840d081151c663c641498263021224c42d58918801301840438073047a4324004847d01bd01ce030800901b6432403940098c76018404380730286073c004839f034e00ec23684771d1a042c0768581022a067c24f84a90c82062c2fa847f1426046c2ae869d1e461fc40c7418b873e069c01d846d0b0203b425485791d1a064c0c586b51c86124428a4193833e088c0db8d49108e1eac0dd893e801300ec74680ed093e11f40b68009212204a20a1c47d02cd01ce0698073028505be2dc8161024a0a4c90b847f1c22064c3758d7a81a705bc23e80d2801f0054007913283a73c4c27f41c1828e12ec08d406f838204540a9810b076610c447e860711ea098c42d806f013d070608a83b3186a344c0a9805d1ca9022604f811507660d2c18d8089086230d44048d128113042c47e81530ec900461d988470b7a072404480250022074c0a9806480230ecc42385bd039204540448025183230d408582630862075c03681c108ba181c36b891b11ea0f2c4938711091a00420e0c3b3108e23f449d815b079616744a58509091a07044a341d792320c6c49541d38392045404483b30672074c66d82630212246c47d83151251074e19c810b16ba39520e4c13b024603a4068811510120a7437e41c78b723eea0e1c48915f507062a28c56817b055c0ad8b6e806b0a6c37440098672054c01a828f04c6041400480bd045e1b04005873300b1002608287770ef21b0439a91a9001208c20dcc43104c6228418387890ead031e2de80c68063016c03188250fa500060008030836f00042fe41b5800227f20d9c00122d106b60008a768357000453d41a980022f8a0d3c00114d506960008b92834700045c341a180022e220cfc001171906660008be4832b00045ec419380022e720c8c001174d063e0008b9a830b00045cf418180022e820bfc001173105ee0008ba482f300045d1417580022f3a0b7c001165905b60008b8e82d30004536416780022f720b2c00114dd058e0008bba82c300045de415f80022e2a0a3c0011755050e0008bf4828300045ca413d80022e5a09dc001172104de0008bd0826700045dc412d80022fda095c00117e104a60008bd2824f00045eb412580022eb2091c001176104760008bde823700045e6411780022ed2089c00117d504360008bf8820f00045fd40ff80022f2207dc00117c103e60008bae81ef00045f340f380022fb2078c00117f903ae0008bb681d300045e040e580022f1a070c0011751037e0008bbe81b700045e140d980022f1206bc00117d103560008bda81a7000459740d180022fba067c00117e5032e0008bca81930a3c14a8b5081831b841898dd50bf6358205fc0bf168e051460c40bf817e2cf409e8b32817f051409f8c04816700040bb8bb117962e44083815110b6468c08b906107160e54443887d08720bd45f988810d5e1012058c54b020e00d42538224800b000427b85df000902b627b808e814b13dc04780b280473fac39e8ec70045028e0008004813b3be4785408f80020c4c0024081800243245db407d9416453a03ccf8f085e4832039c23d010d019e3e287e722da46d40fc401b8d8a006a02bcfa5056a261c2178f8f0bb5014e337864080a3060c35b916a806f16e41508e1c803744b4475842b1cc61dfc378400580062fa40028031006e298c2ff808f00362e4201ec109005a014201bc031000a000c5f4803700ce02dc5f78697172200b401e8bb10a961f0c5e0875317d900f60b08a7904fa2e8404e8bc0806f00c40018bf1000a2fa401b8bef016e00f45e080d717d900f62dc8d85036e2ec201bc2c10ec62fb2018c0530766000c597803d172200c45f484a7000a0bbc08480371762026408a854b1fd601ec11291ab083a21bc39d873d06f215b477c8ec70dae3bf483480a5035500de001805317d22cbc01e8b9102be129c02d800514e62fc40338bef0b72015c5d08073178200dc5f590151f8e1f2400a80779df20442039c29f235a3aac5f54067800600147bf8bec80af11145c84053800a) (ReplayFast.packedGroup 6 0x216a01fc01901ae048c005812b001e00bc0658099022604ec08281150a8a21bc271856a805f002c095800f0246034c089802f016e0a547779040805f00bc068801901ae288401bc00b0256003c04c812301a600ac089801901ae06040e29031033604fc053887b031204ea017c00b0256048c2dc8113001e034c015903b0e6e169c0c0802f01d21cf476382ef006e18a405b4037801604ac007809901a6006406b853f016500be00780d3053200ac81d873f1d0e38442bc85f705de0264091801901ae098c37680b71e0a02ca011c1f303010066002800b890e0352002c03f0242001427b80a3007e11fc06c90c902190016027802f000a034c0878019007e00bc00280d30056013c0338fe90e7e3a1c021800b006e15e401580671fd21cf43e5805713be11a2005c00501a600fc00c8067005e013c03d80d30b720a7c01580671fd21cfc74380450e761cc43bc800b06b20d5c12f8215008e10ec02c822f0f660414852400b81a6019c0ac800b0816008a022c6950afa1732005c02b1fd21cf4763873b0e621cfc3bc8159053e0114005805904ca10ec3d987b10f2a152c0f180e700e61a34278903680e7016c7f4873713ea056414f8073094240ba039c29f00b611d42778725042e089c3eb869523e1019e0478113020e045c8ab811a8017002c033826506f208ba033d1dd087501161c1810108c1006601f804f005e16e400280d30056214414c85f71d363a8c39f873b0d2a1a343478e870f121de43988ef90b92039400c83292112098c2bd830305a60484022822f0016016408588510e7e1e242fb908904c61cec398802b00b20e0c14c830305a616e43bc832901ca3a8c3478e9b087a1ecc0818794808b00ac1bc804502b202043c9809f0f161f5c19e84a301523c2a022c379087a1ecc3d7878f067a04843ca902301f90066017804f0bee001406982990b72214439f8e870b9215e439b8e050fea1e240158ea30d1e3a6c01f80430242036c23285710ade02d410d8019245a0aac1a68045059a0a0c1cd80eb09e60534224808f034901162fb85b921260c1403385eb0f5e3fda00cc0d310a21cfc14c85f70f1203942dc8e870b9215e439d87f500563a8c347868d1d360bbc02d84f7039e056404b8073059a424c18285eb085a1b2440e8795008a0064073802280e703c40394121811e06aa078d10d05560d348d340678fc6206403340e5859e098418140db81ca036a075c08f1ff205e2072c04f005e16e400280d310a21cdc231805b09de1e5a06dc04f000a00fc069802f053216e42fb88510e7e010c74385c900563a8c34686950e561f7c2bf40b5811e036204fc4370e4e0206080908480cf17dc2dc8305098a0c0a021c08f035900fe27b802f009e019c2fb800501a60a642dc88510e7e3a1c2e4857900b61cdc2c18463001a11943fa86650e761cc43bc878900563a8c347868d0d2a3a6c177803f008609dc8a58d2b105202040e780968087028c23e8e8502d20594094824f037e010a01fd0c908da11a401f849f042602048d5815e810300ac194908904c61cac02c83030f5e0e0c169843c80cf013c017800501a613dc051806708fa03fa033c0b509ee028c03385f5013d019e02d84f70146036c04086c50d1e1b5c28d85b90c2e019c361858281b702d427b80a3013f11f406f80f7053e455c8d680f9013e05b205ac4f701b6028a03cc12902da0f7c07b402f805e11f407d84f7014602d403c800501a63e348d5847d02d901e603c80e1890a11fc06a407980f2044a05ac1a908fa0342002c04f000a003c01c847d0351013e027812a8163431c3fe409fa0fa127c109409d8ea603ca049c10901e6432443880e8811f11fc246808e812305140538110811f121406a408b9efe03ca043c6d7018210544de4061925e24b4267893280af14f4030848300ae01e623e811c80c313dc030806b891e000a030c0570a7a044a02bc4f708fe122c051404f88fa0662024c5cf19b500f601c803d0626028c7d58489030e01241d982d8809300e401d80490592282486d808b011d012601d8039243a02da01ec03b243a00e62758039007a012407290470f01012602b80490592018471940498092088c02780b500f1015e01c805723f6065202bcfa5009e012405a83b300f1013e0248039016a00f40278093012204dc0998087032a054c0358fa500ae0392035c039010e0654024803d009e02440998105012604dc05a806d013a01ac0728339051e24a481589b480d700e401e804f012601ac0438049016a07b204ec25d04c60394120858b01e1021e02791fb00c300e403590c301e1013e01c8049007a38ec072804f032a0bac0909049026604b40b980b10321013e01c804f115a04da027c0391c760394024833905de098c14789c5123a0ad44da40498072012409e8f8d01e1012601c8481007b0c4c0954039801e3e9c040400f8bbe00bc00280d101ae003c7d181231fce08f2007c0d7000a47b40684005800e00e400780e9000a1d5406b4039800e177c0518007001e03a401c8eb30246432411e400f800e003c065803b000a035c4dd8f49024604ec082803b138602dc19c82230cbe16f408a81c910c900160038004801f001c2ef800f005f13dc051400f801e0184043400f852617dc1778007039e027c00780d71c6e41e409d80b7007606e47ea8180801f)) (q (ReplayFast.packedGroup 6 0x187a021c2e7000900fe000845c8073000416540378002353a01ac00104f500ce0008274805f000413b401f835e001200cc083000900267a184cc800721d443784cf10d900060028483000a12340028001004618341918005003212240048002803337347bf8001800a0004009808f061d0006000800f005e004c004c00919d90006002800f0026009c00c8001053e007a000c02f0026003c0198c47014e001c0848019000205146d080a309ea009c015897d0ec21cfc39d839b1d0e3be408880b9093e0cdc06e8d2509a202dc2268183169a0ffc4598da28067004c018c0071d1a028a004c01900560022017c005002600043414027800a12240098d9e803f3d446924019800a120c0028d87002b003c5b04003993e0006002801900021ee40014001802a000400dc01316e5000e0028019035e02340718005005600640d7848f011a01340478015002600c405b80010006186c00d88af05be3d44042827900420a3409c806907361cfc39e87a90f9600dc01a807f1bb20f441ef83391a75006e0028537003300142448005091e00540098ced005e001400c801300660b7c17780cd1f0a43cc154801f075e3c6c75e805280330014009801b0912006200dc0130006006c04785468037004c00080031bb2004c000801500362dcc0098031016e000400a8cfd086a00e401582a10e9a1cfc39e87a91d8e009c0f2839b032e47f200dc0050026006a01cd103017a2d1a01acc5f18ae430462a403183620012000c005002600c42478edd006a000201bcddd1b8e46446e74035800a14dc018c007001e00c4306801319da00540174031800e003c0098003011e15ac6cd8015006100ce0e180048063004c67680031b4602ac0174003800a004c001806a804720d4002400389c6004c0018007004500be02a8004804700146c3848900a9000e002800300260192001c005002602340d78457091e000c0b58561041d006e0528dc6803302b46cc40159b0e0012009c4830009003e2448004800f123c002c0071d1a0012005c29905c5002609f80631cbe3c42003c007000b00140098166800b0014240800a800f002c240800b08fa003c07c80fb001e0454085804f01c213dc005816d000e05440698039001206a2003c00b2192037c08e800708da11a471a801d093e034c7918035030a04a40ea817709be396c7e780f6800f00b400590c901be15e42c481a9000e16e4069829f008621c43fe8185025217d426f80f6801f013c007801301be432407d401388fa002a007c00f001611f427b81cf002600cc00580ff02da03ec1488015093e00640d4805108e604a200cc00b0abe16e42fb903b1d461cec3458ef921de02440c240158016157c7f78469217e05142bc81c70351003e0078f4901a6002c23e80950abe038402781a90032005403c80f7030611341078a0b11c1005604a84570c32005200cc00b012a006430c8f2e80333d24069800b08fa02542af8079030611341c49159060100567b6872106de0d7c21481190421003e368800b81c2006406b8113001604ac007802f0036008c09d8037019e1b1400a809b021200c42a1803f130201f201fc8e510f214241368205018500560458014806f006406b801509c6006406b80150d5600bc2b090ef0063002c095800f0196008c09d8181014e034c0a2801b093e0444360873d033a03a486480f28047006c00c84b101ad006e00a90bf01e50056005812b001e034c068802f0056044c00c80d7002a032c04d820b20760a6439f8e871c2215e4782813b012602dc33c80cf0c3e006a00ac00b025603442dc802f001e034c015801901ae00c405b82a1007e005406785f50d220f7c749813b0296008a00ac01901ae00bc2b08fef0302002c095800f01a600ac0a5874d0e6e044c2dc805f002a1cec77c804502fa04ec08484d1006d01162b08512807f002c095800f01a602dc00c80d7093e12c409d84c302121cec77c879f006f027407440318032035c01786790032035c01786df001604ac08980cf0d8a006406b802f0306003c06980d10b7200ac0c08031093e12c409d81b3014e042405d874f0d82017c39e883f00d20a3482d40318032035c746800b0256003c06980d1019e17d400c80d7005e060c226813b036600c40748fdd056e031430d905b0ced00c600780d30b720a7c058402f8032035c01780cb006202dc01b80ef030100de01880b7023e00da018c02f0196002c095800f0132048c06981130032035c1d98157006206040e284f50336209c43d818d007e03447d780e905360aa444a40438b4e3d8a01fc05b0b7219c2018c123001604ac00780d302ae026401581130032035c01f80d10b720a840348737006204ec0828043022a016c4118797008a444c42e87e50a5621e2022c19701ea06f428e886c8087048c00c80d70226002c095800f01a600ac04c8157007e03442dc80310276041415080690e6e016c08a88230f2e010c0cb81cb037a10a428f88788087048c005812b001e034c0ab803f01a216e4150802b00d2010c00c80d702260264018813b020a1cf476383b3022a34dc294852b10da21e447887e512e5010e091801901ae044c005812b001e034c015809900623ec409d403189d20cb4757817101ea1f94018888b0a4e224a01fc01901ae048c005812b001e034c0ab8099007e13a40b891150216) (ReplayFast.packedGroup 5 0x45401b803b212202dc002805d001a000c008801504c6012400080728023002c00480031c86001401d9091016e00c40318cff199e00440764015816e002448d88f5078a0f2c48f8927007e0c6436b808f0095003601d80750007003c00580090076424400280250062017405b8115006e000c0378ced0862005c02b8e6b01d9000e002800b00620454047800d001200ec84880250062017405b803700de33b421880170006017c01f40038112005402287170e36000c0368060802f24ac49d806d012201ec19c8cce802b02dc01b804b0dae10cc01f8948801b0014004800b0062045401b802f2296005c003804700de2492002c03b055a0014038400b801e01540068037000e004c5b08041002600246cf8da11076002a006c0130036004c01b800d04c6003c692400d821200b4009808f002a019c02a8037001e001c5b0829910a21cec6928d9b1b421cc42398e2f0b72016405b82cd001a007c4698c9e804716bc0174015804e00260098023007a00540188115001201bc0268609011e15ac43781d119f6150c68140158012016c30580150037003c03c401580b6003c00a8051003a430a00ac0090c1600f400a802b028a327c00d8589014e01a4234873b093e01da00dc037007a005414a8291016e28c469240158012006c3058014801308dc00491d700b7004c011400980b61aac00980650e1a00240478dd901563732032c013062602dc01e805b0d561a8404280091cf63e2404781cd00fe2de403e80651a7a04240ae850f1a9901fe1898037015610cc6e8807f1a6a17e450c40858c9e37641dd808f0d99016e355850900b6004c032d0bf1bb1016e02d85090026194401e8037016e023423485890ba600bc8a5806480b7023c00986ab065e143428480b70ad642fc01e8f7300b6193c0468037005e452c03286f512fe09fc0fb8b73026a021201ac2510069002604780090b1216da004c79b0b1211a42ea85b10a1209540198363072a0022048c037086221a2014c029006d00960128036811b032401b408b806202fa02fc31300bd02261058036810f16ec01b408580622ad2033c067006d020e0188c58810300c462d407f8062315a03ec03118bd01ee0188c1880f300c46234073806230a2037c0310a2100de009800f006d007e00f813080d7001c0514017802e3752014c029168d00960128a551a710006000806e80cf0004063404980020122032c001010d018e0008088804b000401240178002005a02fc001015d012e000804a80b70004060400594c2001202bc00112f10156133800480a704bc0024051a26a0012027cec10009013600080a0808f000430e40458002))) (q (q (ReplayFast.packedGroup 3 0xe0058009006e00c408a806f00020134001800d000e023c044887300234324023400d801213dc01c83b307f20fb41f083f310ee21a443388650c9619fc1bc839d0f421e8c3c7881506761a6434d82630bf61bbc42f8873004621d2001c0010016013403780090062045442d808b000600e4803828121160074010801900a5000e0058001009a01bc0188115000608e442f400582a20202001c00b006204540378001009a216c0018005219233f2002c00b000200c408a806f009a216c00180052192020a002c00b000200c408a806f009a216c001815121922dca001c03704c62d44024815100e50006005806f0062) (ReplayFast.packedGroup 2 0x1c006885f04c62d4414c8d38801b0004005804d00de00c408a8037000621840048087016e001c0068873005e16ac2d7800f08d212a4285808f12a9003617e82ff05e6217c4348863071e010c019400790c200dc020804f0436001c43982fd05fe0bcc42f886910c60fa41c782470b1e00d2003c0090021)) (q (ReplayFast.packedGroup 1 0x1ac009800b001200c401b811500de0004026800310c200a4003885b001e2d8414c8004800f0004004800b009a01bc01881150006218404380b7006e) (ReplayFast.packedGroup 0 0x26))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27330 : (runProg 6 (evenMask 217) (s27330,get4 s27330 0) p27330).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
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
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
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
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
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
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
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
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h36 h38 h44 h68 h85 h98 h102 h103 h108
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u100 := (R u36 Z1818 36)
  have u35 := (R u44 (R u36 (R u4 Z1827 4) 36) 44)
  have u40 := (R u44 (R u36 (R u4 Z1836 4) 36) 44)
  have u52 := (R u44 (R u36 (R u4 Z1838 4) 36) 44)
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27330 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3854,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z820,Z5420,Z820,Z820⟩,⟨Z1550,Z7176,Z1550,Z1550⟩,Z2890⟩,⟨⟨(R u103 Z336 103),(R Z4754 u8 8),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u85 Z1073 85),Z6174,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u103 (R u101 Z1987 101) 103),Z7309,(R u103 (R u101 Z1987 101) 103),(R u103 (R u101 Z1987 101) 103)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u4 Z570 4),Z4914,(R u4 Z570 4),(R u4 Z570 4)⟩,⟨Z1219,(R (R Z6587 u35 35) u52 52),Z1219,Z1219⟩,⟨(R Z2351 u38 38),(R Z7466 u40 40),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3294⟩,⟨⟨Z712,Z5085,Z712,Z712⟩,⟨(R u27 Z1399 27),Z7029,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u98 Z2570 98),(R Z7703 u35 35),(R u98 Z2570 98),(R u98 Z2570 98)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3890,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z5731,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1591 91),Z7200,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2910⟩,⟨⟨(R Z405 u68 68),(R Z4776 u8 8),(R Z405 u68 68),(R Z405 u68 68)⟩,⟨Z1115,Z6270,Z1115,Z1115⟩,⟨(R u44 Z2118 44),(R Z7364 u35 35),(R u44 Z2118 44),(R u44 Z2118 44)⟩,Z3192⟩,⟨⟨Z621,Z4943,Z621,Z621⟩,⟨Z1250,Z6654,Z1250,Z1250⟩,⟨Z2388,Z7519,Z2388,Z2388⟩,Z3315⟩,⟨⟨Z733,Z5186,Z733,Z733⟩,⟨(R Z1473 u21 21),(R Z7060 u40 40),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2623,(R (R Z7774 u35 35) u40 40),Z2623,Z2623⟩,Z3593⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4227,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z931,Z5849,Z931,Z931⟩,⟨Z1631,(R Z7244 u52 52),Z1631,Z1631⟩,(R u121 Z2945 121)⟩,⟨⟨Z484,(R Z4836 u8 8),Z484,Z484⟩,⟨Z1137,Z6356,Z1137,Z1137⟩,⟨(R Z2220 u108 108),Z7390,(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3210⟩,⟨⟨Z674,Z4989,Z674,Z674⟩,⟨Z1345,(R Z6928 u52 52),Z1345,Z1345⟩,⟨Z2439,Z7554,Z2439,Z2439⟩,Z3380⟩,⟨⟨Z766,Z5325,Z766,Z766⟩,⟨Z1510,(R Z7087 u40 40),Z1510,Z1510⟩,⟨Z2766,(R Z7796 u35 35),Z2766,Z2766⟩,Z3668⟩⟩,⟨⟨⟨Z247,(R Z4736 u8 8),Z247,Z247⟩,⟨(R u4 Z995 4),Z6080,(R u4 Z995 4),(R u4 Z995 4)⟩,⟨Z1658,(R Z7279 u52 52),Z1658,Z1658⟩,(R u121 Z2982 121)⟩,⟨⟨Z510,(R Z4886 u8 8),Z510,Z510⟩,⟨(R u85 Z1178 85),(R Z6464 u40 40),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u44 (R u36 Z2238 36) 44),(R Z7430 u52 52),(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,Z3270⟩,⟨⟨Z690,Z5043,Z690,Z690⟩,⟨(R u91 Z1380 91),(R (R Z7001 u35 35) u40 40),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2477,(R (R Z7663 u40 40) u52 52),Z2477,Z2477⟩,Z3446⟩,⟨⟨(R Z798 u8 8),Z5366,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1534,(R (R Z7141 u35 35) u52 52),Z1534,Z1534⟩,⟨Z2811,Z7834,Z2811,Z2811⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z824,Z5443,Z824,Z824⟩,⟨(R u27 Z1558 27),Z7183,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2896⟩,⟨⟨Z382,(R Z4759 u8 8),Z382,Z382⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R Z6202 u40 40),(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R u103 (R u101 Z1997 101) 103),Z7317,(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,(R (R Z3155 u109 109) u117 117)⟩,⟨⟨(R u44 (R u4 Z580 4) 44),Z4919,(R u44 (R u4 Z580 4) 44),(R u44 (R u4 Z580 4) 44)⟩,⟨Z1232,(R Z6605 u40 40),Z1232,Z1232⟩,⟨Z2367,Z7477,Z2367,Z2367⟩,Z3301⟩,⟨⟨Z716,Z5104,Z716,Z716⟩,⟨(R u91 Z1422 91),Z7038,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u98 Z2579 98),(R (R Z7708 u40 40) u52 52),(R u98 Z2579 98),(R u98 Z2579 98)⟩,Z3550⟩⟩,⟨⟨⟨Z35,(R Z3987 u8 8),Z35,Z35⟩,⟨Z894,Z5737,Z894,Z894⟩,⟨(R u91 Z1598 91),(R Z7207 u40 40),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u1 Z415 1),(R Z4782 u8 8),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u85 Z1125 85),Z6296,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u98 Z2148 98),(R Z7368 u35 35),(R u98 Z2148 98),(R u98 Z2148 98)⟩,Z3197⟩,⟨⟨Z643,Z4953,Z643,Z643⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6694 u52 52),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2395,(R Z7534 u35 35),Z2395,Z2395⟩,Z3339⟩,⟨⟨Z744,Z5206,Z744,Z744⟩,⟨(R u85 Z1482 85),Z7068,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2684,(R Z7784 u35 35),Z2684,Z2684⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4301,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z935,Z5869,Z935,Z935⟩,⟨Z1642,(R Z7259 u35 35),Z1642,Z1642⟩,(R u57 Z2952 57)⟩,⟨⟨Z489,(R Z4852 u8 8),Z489,Z489⟩,⟨Z1141,(R Z6371 u40 40),Z1141,Z1141⟩,⟨(R u44 Z2226 44),Z7397,(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3234⟩,⟨⟨Z678,Z5008,Z678,Z678⟩,⟨Z1352,Z6940,Z1352,Z1352⟩,⟨(R u44 Z2447 44),(R Z7634 u35 35),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3386⟩,⟨⟨Z774,Z5345,Z774,Z774⟩,⟨Z1516,(R Z7109 u35 35),Z1516,Z1516⟩,⟨(R Z2776 u38 38),(R Z7806 u40 40),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3745⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z4740 u8 8),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1011 u52 52),Z6110,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),Z7285,(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u91 Z541 91),(R Z4899 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u85 Z1188 85),(R Z6502 u40 40),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u44 Z2242 44),Z7441,(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3274⟩,⟨⟨Z700,Z5052,Z700,Z700⟩,⟨(R u91 Z1384 91),(R Z7006 u35 35),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2484 u108 108),(R Z7674 u52 52),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3470⟩,⟨⟨(R Z803 u8 8),Z5372,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1538,(R Z7146 u40 40),Z1538,Z1538⟩,⟨(R Z2827 u39 39),Z7840,(R Z2827 u39 39),(R Z2827 u39 39)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3874,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z828,Z5481,Z828,Z828⟩,⟨(R u27 Z1566 27),Z7188,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2901⟩,⟨⟨Z394,(R Z4766 u8 8),Z394,Z394⟩,⟨Z1107,Z6214,Z1107,Z1107⟩,⟨(R u103 Z2046 103),Z7338,(R u103 Z2046 103),(R u103 Z2046 103)⟩,Z3173⟩,⟨⟨Z603,Z4926,Z603,Z603⟩,⟨Z1237,(R Z6612 u40 40),Z1237,Z1237⟩,⟨(R (R Z2376 u102 102) u109 109),(R Z7503 u35 35),(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,Z3305⟩,⟨⟨Z720,Z5144,Z720,Z720⟩,⟨(R u91 Z1426 91),(R Z7045 u40 40),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u98 Z2584 98),(R Z7719 u52 52),(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4071,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z905,Z5750,Z905,Z905⟩,⟨Z1620,Z7213,Z1620,Z1620⟩,(R u121 Z2935 121)⟩,⟨⟨(R u65 Z443 65),(R Z4792 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1129 85),(R Z6319 u40 40),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u98 Z2161 98),(R (R Z7373 u40 40) u52 52),(R u98 Z2161 98),(R u98 Z2161 98)⟩,Z3201⟩,⟨⟨(R Z665 u69 69),Z4962,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6908 u35 35),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2404 u39 39),(R Z7538 u35 35),(R Z2404 u39 39),(R Z2404 u39 39)⟩,Z3353⟩,⟨⟨Z753,Z5294,Z753,Z753⟩,⟨Z1496,(R Z7074 u40 40),Z1496,Z1496⟩,⟨(R Z2694 u100 100),(R Z7788 u35 35),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4527,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z967 91),Z6044,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1648,(R Z7263 u35 35),Z1648,Z1648⟩,(R u121 Z2974 121)⟩,⟨⟨Z499,(R Z4858 u8 8),Z499,Z499⟩,⟨Z1156,Z6380,Z1156,Z1156⟩,⟨(R u44 Z2230 44),Z7405,(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3260⟩,⟨⟨Z682,Z5026,Z682,Z682⟩,⟨Z1357,(R Z6951 u40 40),Z1357,Z1357⟩,⟨(R Z2459 u40 40),(R Z7654 u35 35),(R Z2459 u40 40),(R Z2459 u40 40)⟩,Z3413⟩,⟨⟨Z778,Z5351,Z778,Z778⟩,⟨Z1525,Z7116,Z1525,Z1525⟩,⟨Z2794,(R Z7810 u40 40),Z2794,Z2794⟩,Z3750⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R Z4745 u8 8),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1028,(R Z6138 u40 40),Z1028,Z1028⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z7293,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,(R Z3074 u52 52)⟩,⟨⟨(R u91 Z554 91),(R Z4903 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1203,(R Z6518 u52 52),Z1203,Z1203⟩,⟨(R u37 Z2284 37),(R Z7456 u35 35),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3278⟩,⟨⟨Z704,Z5066,Z704,Z704⟩,⟨(R u91 Z1390 91),(R Z7011 u40 40),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u57 Z2497 57),Z7679,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3475⟩,⟨⟨Z809,Z5401,Z809,Z809⟩,⟨Z1542,(R Z7150 u40 40),Z1542,Z1542⟩,⟨(R u103 Z2852 103),Z7848,(R u103 Z2852 103),(R u103 Z2852 103)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z859 65),Z5604,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1580 91),(R Z7194 u40 40),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2905⟩,⟨⟨(R Z401 u68 68),(R Z4771 u8 8),(R Z401 u68 68),(R Z401 u68 68)⟩,⟨Z1111,(R Z6261 u40 40),Z1111,Z1111⟩,⟨(R u121 Z2100 121),Z7347,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3181⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z4937,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1242,(R Z6620 u40 40),Z1242,Z1242⟩,⟨(R Z2381 u102 102),Z7509,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3309⟩,⟨⟨Z726,Z5171,Z726,Z726⟩,⟨(R u91 Z1430 91),Z7054,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2589,(R (R Z7770 u35 35) u40 40),Z2589,Z2589⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4131,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z921,Z5799,Z921,Z921⟩,⟨Z1626,(R Z7234 u52 52),Z1626,Z1626⟩,(R u121 Z2941 121)⟩,⟨⟨Z480,(R Z4809 u8 8),Z480,Z480⟩,⟨Z1133,(R Z6333 u52 52),Z1133,Z1133⟩,⟨Z2207,(R Z7384 u52 52),Z2207,Z2207⟩,Z3205⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z4972,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1324,Z6917,Z1324,Z1324⟩,⟨(R Z2431 u109 109),(R Z7543 u40 40),(R Z2431 u109 109),(R Z2431 u109 109)⟩,Z3373⟩,⟨⟨Z758,Z5316,Z758,Z758⟩,⟨Z1504,Z7080,Z1504,Z1504⟩,⟨(R u37 Z2703 37),(R (R Z7792 u35 35) u52 52),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3620⟩⟩,⟨⟨⟨(R (R u4 Z162 4) u8 8),Z4719,(R (R u4 Z162 4) u8 8),(R (R u4 Z162 4) u8 8)⟩,⟨(R u91 Z977 91),(R Z6069 u40 40),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1653,(R (R Z7268 u40 40) u52 52),Z1653,Z1653⟩,(R u121 Z2978 121)⟩,⟨⟨Z506,(R Z4876 u8 8),Z506,Z506⟩,⟨Z1168,(R Z6458 u35 35),Z1168,Z1168⟩,⟨(R u44 (R u36 Z2234 36) 44),(R Z7425 u35 35),(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,Z3265⟩,⟨⟨Z686,Z5037,Z686,Z686⟩,⟨(R u27 Z1371 27),Z6980,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2470,(R Z7658 u35 35),Z2470,Z2470⟩,Z3420⟩,⟨⟨Z784,Z5360,Z784,Z784⟩,⟨Z1529,Z7126,Z1529,Z1529⟩,⟨(R (R Z2803 u102 102) u117 117),(R (R Z7814 u40 40) u52 52),(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩,Z3757⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u39 39),(R Z4750 u8 8),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R Z1039 u68 68),Z6150,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u37 Z1885 37),Z7301,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z3101 u108 108)⟩,⟨⟨Z560,Z4907,Z560,Z560⟩,⟨Z1210,(R (R Z6571 u35 35) u40 40),Z1210,Z1210⟩,⟨Z2332,(R Z7462 u40 40),Z2332,Z2332⟩,Z3283⟩,⟨⟨Z708,Z5076,Z708,Z708⟩,⟨(R u27 Z1395 27),(R Z7015 u40 40),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2541,(R Z7699 u35 35),Z2541,Z2541⟩,Z3495⟩,⟨⟨Z814,Z5414,Z814,Z814⟩,⟨Z1546,(R Z7163 u52 52),Z1546,Z1546⟩,Z2868,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3858,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z821,Z5431,Z821,Z821⟩,⟨Z1551,(R Z7179 u35 35),Z1551,Z1551⟩,Z2891⟩,⟨⟨(R u103 Z346 103),(R Z4755 u8 8),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z6177,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u103 (R u101 Z1988 101) 103),(R Z7311 u35 35),(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u44 (R u4 Z574 4) 44),Z4916,(R u44 (R u4 Z574 4) 44),(R u44 (R u4 Z574 4) 44)⟩,⟨(R Z1224 u8 8),(R Z6592 u35 35),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2353 u38 38),(R Z7467 u40 40),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3298⟩,⟨⟨Z713,Z5086,Z713,Z713⟩,⟨(R u27 Z1400 27),Z7034,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2571,(R Z7704 u35 35),Z2571,Z2571⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3975 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z883,Z5734,Z883,Z883⟩,⟨(R u91 Z1592 91),Z7203,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2911⟩,⟨⟨Z406,(R Z4777 u8 8),Z406,Z406⟩,⟨(R u85 Z1122 85),Z6272,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2124,(R Z7365 u35 35),Z2124,Z2124⟩,Z3193⟩,⟨⟨Z622,Z4945,Z622,Z622⟩,⟨Z1251,Z6664,Z1251,Z1251⟩,⟨Z2389,Z7520,Z2389,Z2389⟩,Z3316⟩,⟨⟨Z735,Z5187,Z735,Z735⟩,⟨(R u85 Z1475 85),Z7063,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2642,(R (R Z7775 u35 35) u40 40),Z2642,Z2642⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4261,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z932,Z5850,Z932,Z932⟩,⟨Z1632,Z7245,Z1632,Z1632⟩,(R u57 Z2947 57)⟩,⟨⟨Z485,(R Z4842 u8 8),Z485,Z485⟩,⟨Z1138,(R Z6366 u35 35),Z1138,Z1138⟩,⟨(R Z2221 u108 108),Z7391,(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3211⟩,⟨⟨Z675,Z4997,Z675,Z675⟩,⟨Z1347,Z6930,Z1347,Z1347⟩,⟨(R u44 Z2441 44),Z7555,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3382⟩,⟨⟨Z771,Z5326,Z771,Z771⟩,⟨Z1511,Z7089,Z1511,Z1511⟩,⟨Z2768,(R Z7803 u40 40),Z2768,Z2768⟩,Z3670⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z4737 u8 8),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u4 Z1001 4),(R Z6086 u52 52),(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7280,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z511,(R Z4887 u8 8),Z511,Z511⟩,⟨Z1180,(R Z6478 u52 52),Z1180,Z1180⟩,⟨(R u44 Z2239 44),(R Z7435 u35 35),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3271⟩,⟨⟨Z691,Z5049,Z691,Z691⟩,⟨(R u91 Z1381 91),(R Z7003 u35 35),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2481,(R Z7664 u40 40),Z2481,Z2481⟩,Z3447⟩,⟨⟨(R Z799 u8 8),Z5369,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1535,(R Z7142 u35 35),Z1535,Z1535⟩,⟨Z2813,Z7835,Z2813,Z2813⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3866,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z825,Z5452,Z825,Z825⟩,⟨(R u27 Z1559 27),Z7185,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2897⟩,⟨⟨Z383,(R Z4760 u8 8),Z383,Z383⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R Z6203 u40 40),(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R u103 (R u101 Z1998 101) 103),(R Z7334 u35 35),(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩,Z3158⟩,⟨⟨(R u44 (R u4 Z583 4) 44),Z4920,(R u44 (R u4 Z583 4) 44),(R u44 (R u4 Z583 4) 44)⟩,⟨Z1233,(R Z6606 u40 40),Z1233,Z1233⟩,⟨Z2368,Z7480,Z2368,Z2368⟩,Z3302⟩,⟨⟨Z717,Z5120,Z717,Z717⟩,⟨(R u91 Z1423 91),Z7039,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2580,(R Z7709 u40 40),Z2580,Z2580⟩,Z3563⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4007 u8 8),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z896,Z5747,Z896,Z896⟩,⟨Z1606,Z7209,Z1606,Z1606⟩,(R u121 Z2932 121)⟩,⟨⟨(R u65 Z434 65),(R Z4783 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 Z1126 85),Z6308,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2150,(R Z7369 u35 35),Z2150,Z2150⟩,Z3198⟩,⟨⟨Z644,Z4955,Z644,Z644⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6698 u52 52),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2398,(R (R Z7535 u35 35) u52 52),Z2398,Z2398⟩,Z3341⟩,⟨⟨Z750,Z5214,Z750,Z750⟩,⟨Z1483,Z7070,Z1483,Z1483⟩,⟨Z2686,(R Z7785 u35 35),Z2686,Z2686⟩,Z3604⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4303,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u27 Z941 27),Z5870,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1643,(R Z7260 u35 35),Z1643,Z1643⟩,(R u57 Z2953 57)⟩,⟨⟨Z495,(R Z4855 u8 8),Z495,Z495⟩,⟨Z1147,(R Z6372 u40 40),Z1147,Z1147⟩,⟨(R u44 Z2227 44),Z7400,(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3240⟩,⟨⟨Z679,Z5010,Z679,Z679⟩,⟨Z1354,(R Z6942 u52 52),Z1354,Z1354⟩,⟨(R u44 Z2448 44),(R Z7635 u40 40),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3388⟩,⟨⟨Z775,Z5348,Z775,Z775⟩,⟨Z1519,(R Z7110 u40 40),Z1519,Z1519⟩,⟨(R Z2777 u38 38),(R Z7807 u40 40),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3746⟩⟩,⟨⟨⟨Z284,(R Z4742 u8 8),Z284,Z284⟩,⟨Z1016,Z6124,Z1016,Z1016⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R Z7288 u52 52),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u91 Z544 91),(R Z4900 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u85 Z1190 85),(R Z6503 u40 40),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u44 (R u36 Z2243 36) 44),Z7442,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,Z3275⟩,⟨⟨Z701,Z5053,Z701,Z701⟩,⟨(R u91 Z1385 91),(R Z7007 u35 35),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2486 u108 108),Z7675,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3471⟩,⟨⟨Z805,Z5383,Z805,Z805⟩,⟨Z1539,(R Z7147 u40 40),Z1539,Z1539⟩,⟨Z2828,Z7842,Z2828,Z2828⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3875,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z829,Z5487,Z829,Z829⟩,⟨(R u27 Z1570 27),Z7190,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2902⟩,⟨⟨Z395,(R Z4767 u8 8),Z395,Z395⟩,⟨Z1108,(R Z6218 u52 52),Z1108,Z1108⟩,⟨Z2057,Z7340,Z2057,Z2057⟩,Z3174⟩,⟨⟨(R Z612 u68 68),Z4929,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1238,(R (R Z6614 u40 40) u52 52),Z1238,Z1238⟩,⟨(R (R Z2377 u102 102) u109 109),(R Z7504 u40 40),(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,Z3306⟩,⟨⟨Z721,Z5146,Z721,Z721⟩,⟨(R u91 Z1427 91),Z7048,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2585,Z7720,Z2585,Z2585⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4087,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z906,Z5751,Z906,Z906⟩,⟨Z1621,(R Z7229 u35 35),Z1621,Z1621⟩,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z450 65),(R Z4795 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1130 85),Z6326,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u98 Z2163 98),(R Z7374 u40 40),(R u98 Z2163 98),(R u98 Z2163 98)⟩,Z3202⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z4963,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6909 u40 40),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2406 u39 39),(R Z7540 u40 40),(R Z2406 u39 39),(R Z2406 u39 39)⟩,Z3355⟩,⟨⟨Z754,Z5297,Z754,Z754⟩,⟨Z1500,Z7076,Z1500,Z1500⟩,⟨(R Z2696 u100 100),(R Z7789 u35 35),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4547,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z970 91),Z6060,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1649,(R Z7264 u35 35),Z1649,Z1649⟩,(R u121 Z2975 121)⟩,⟨⟨Z500,(R Z4868 u8 8),Z500,Z500⟩,⟨Z1157,Z6381,Z1157,Z1157⟩,⟨(R u44 (R u36 Z2231 36) 44),Z7406,(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,Z3262⟩,⟨⟨Z683,Z5029,Z683,Z683⟩,⟨Z1358,Z6971,Z1358,Z1358⟩,⟨Z2464,(R Z7655 u35 35),Z2464,Z2464⟩,Z3415⟩,⟨⟨Z780,Z5352,Z780,Z780⟩,⟨Z1526,(R Z7119 u35 35),Z1526,Z1526⟩,⟨Z2797,(R Z7811 u40 40),Z2797,Z2797⟩,Z3752⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R Z4747 u8 8),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1033,(R Z6140 u40 40),Z1033,Z1033⟩,⟨(R (R Z1815 u97 97) u100 100),Z7296,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,Z3096⟩,⟨⟨(R u91 Z555 91),Z4904,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1205,Z6522,Z1205,Z1205⟩,⟨(R u37 Z2285 37),(R (R Z7457 u35 35) u52 52),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3279⟩,⟨⟨Z705,Z5072,Z705,Z705⟩,⟨(R u91 Z1391 91),(R (R Z7012 u40 40) u52 52),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u121 Z2516 121),Z7680,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3489⟩,⟨⟨Z810,Z5402,Z810,Z810⟩,⟨Z1543,(R Z7151 u40 40),Z1543,Z1543⟩,⟨Z2859,Z7852,Z2859,Z2859⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z5634,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1585 91),Z7196,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2906⟩,⟨⟨(R Z402 u68 68),(R Z4772 u8 8),(R Z402 u68 68),(R Z402 u68 68)⟩,⟨Z1112,(R Z6262 u40 40),Z1112,Z1112⟩,⟨(R u121 Z2106 121),(R Z7349 u52 52),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3183⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z4939,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨Z1244,(R Z6622 u40 40),Z1244,Z1244⟩,⟨Z2382,(R Z7513 u35 35),Z2382,Z2382⟩,Z3310⟩,⟨⟨Z728,Z5174,Z728,Z728⟩,⟨Z1447,Z7056,Z1447,Z1447⟩,⟨Z2594,(R (R Z7771 u35 35) u40 40),Z2594,Z2594⟩,Z3579⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4147,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z922,Z5820,Z922,Z922⟩,⟨Z1628,(R Z7239 u35 35),Z1628,Z1628⟩,(R u121 Z2942 121)⟩,⟨⟨Z481,(R Z4811 u8 8),Z481,Z481⟩,⟨Z1134,(R Z6335 u52 52),Z1134,Z1134⟩,⟨Z2214,Z7385,Z2214,Z2214⟩,Z3207⟩,⟨⟨Z671,Z4980,Z671,Z671⟩,⟨Z1329,(R Z6923 u35 35),Z1329,Z1329⟩,⟨Z2435,(R Z7544 u40 40),Z2435,Z2435⟩,Z3375⟩,⟨⟨Z759,Z5320,Z759,Z759⟩,⟨Z1506,Z7083,Z1506,Z1506⟩,⟨(R u37 Z2708 37),(R (R Z7793 u35 35) u52 52),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3661⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4733 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z979 91),(R Z6070 u40 40),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1654,(R Z7269 u40 40),Z1654,Z1654⟩,(R u121 Z2979 121)⟩,⟨⟨Z507,(R Z4882 u8 8),Z507,Z507⟩,⟨(R u85 Z1175 85),(R Z6461 u40 40),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u44 Z2235 44),(R Z7426 u40 40),(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3266⟩,⟨⟨Z687,Z5038,Z687,Z687⟩,⟨(R u27 Z1377 27),(R Z6983 u35 35),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2471,(R Z7659 u35 35),Z2471,Z2471⟩,Z3441⟩,⟨⟨Z787,Z5361,Z787,Z787⟩,⟨Z1530,(R (R Z7137 u35 35) u40 40),Z1530,Z1530⟩,⟨(R (R Z2804 u102 102) u117 117),(R Z7815 u40 40),(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u39 39),(R Z4751 u8 8),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R Z1040 u68 68),Z6151,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R (R (R u37 Z1888 37) u38 38) u39 39),(R Z7303 u52 52),(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R u37 Z1888 37) u38 38) u39 39)⟩,(R Z3102 u108 108)⟩,⟨⟨Z565,Z4908,Z565,Z565⟩,⟨Z1212,(R (R Z6572 u35 35) u40 40),Z1212,Z1212⟩,⟨Z2341,(R Z7463 u40 40),Z2341,Z2341⟩,Z3284⟩,⟨⟨Z709,Z5077,Z709,Z709⟩,⟨(R u27 Z1396 27),(R Z7023 u52 52),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2548,(R Z7700 u35 35),Z2548,Z2548⟩,Z3496⟩,⟨⟨Z815,Z5415,Z815,Z815⟩,⟨Z1547,Z7166,Z1547,Z1547⟩,Z2874,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3859,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z822,Z5432,Z822,Z822⟩,⟨Z1552,(R Z7180 u40 40),Z1552,Z1552⟩,Z2892⟩,⟨⟨(R Z347 u69 69),(R Z4756 u8 8),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z6179,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R u103 (R u101 Z1995 101) 103),(R Z7312 u40 40),(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u4 Z576 4),Z4917,(R u4 Z576 4),(R u4 Z576 4)⟩,⟨(R Z1225 u8 8),(R Z6596 u35 35),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2354 u38 38),(R Z7475 u52 52),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3299⟩,⟨⟨Z714,Z5087,Z714,Z714⟩,⟨(R u27 Z1401 27),Z7036,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u98 Z2573 98),(R Z7706 u40 40),(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3979 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z885,Z5735,Z885,Z885⟩,⟨(R u91 Z1596 91),Z7204,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u1 Z408 1),(R Z4780 u8 8),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u85 Z1123 85),Z6274,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u44 Z2129 44),(R (R Z7366 u35 35) u52 52),(R u44 Z2129 44),(R u44 Z2129 44)⟩,Z3194⟩,⟨⟨Z639,Z4948,Z639,Z639⟩,⟨Z1252,Z6688,Z1252,Z1252⟩,⟨Z2392,(R (R Z7531 u35 35) u40 40),Z2392,Z2392⟩,Z3317⟩,⟨⟨Z739,Z5189,Z739,Z739⟩,⟨Z1476,(R Z7064 u52 52),Z1476,Z1476⟩,⟨Z2646,(R Z7782 u35 35),Z2646,Z2646⟩,Z3601⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4263,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z933,Z5851,Z933,Z933⟩,⟨Z1635,Z7246,Z1635,Z1635⟩,(R u57 Z2950 57)⟩,⟨⟨Z486,(R Z4846 u8 8),Z486,Z486⟩,⟨Z1139,(R Z6369 u40 40),Z1139,Z1139⟩,⟨(R u44 Z2224 44),(R Z7393 u52 52),(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3219⟩,⟨⟨Z676,Z4998,Z676,Z676⟩,⟨Z1350,(R Z6937 u35 35),Z1350,Z1350⟩,⟨(R u44 Z2442 44),Z7558,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3384⟩,⟨⟨Z772,Z5340,Z772,Z772⟩,⟨Z1512,Z7090,Z1512,Z1512⟩,⟨Z2771,(R (R Z7804 u40 40) u52 52),Z2771,Z2771⟩,Z3742⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z4738 u8 8),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u4 Z1003 4),Z6102,(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7281,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u27 Z518 27),(R Z4888 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1184,Z6484,Z1184,Z1184⟩,⟨(R u44 (R u36 Z2240 36) 44),(R Z7436 u40 40),(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,Z3272⟩,⟨⟨Z698,Z5050,Z698,Z698⟩,⟨(R u91 Z1382 91),(R Z7004 u35 35),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2482 u108 108),(R Z7665 u40 40),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3465⟩,⟨⟨(R Z801 u8 8),Z5370,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1536,(R Z7143 u35 35),Z1536,Z1536⟩,⟨Z2815,(R Z7837 u52 52),Z2815,Z2815⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3868,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z826,Z5460,Z826,Z826⟩,⟨(R u27 Z1560 27),Z7186,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2898⟩,⟨⟨Z387,(R Z4761 u8 8),Z387,Z387⟩,⟨Z1095,(R Z6204 u40 40),Z1095,Z1095⟩,⟨(R u103 (R u101 Z1999 101) 103),(R Z7335 u40 40),(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,Z3166⟩,⟨⟨(R u44 (R u4 Z585 4) 44),Z4921,(R u44 (R u4 Z585 4) 44),(R u44 (R u4 Z585 4) 44)⟩,⟨Z1234,(R Z6607 u40 40),Z1234,Z1234⟩,⟨Z2371,(R Z7483 u52 52),Z2371,Z2371⟩,Z3303⟩,⟨⟨Z718,Z5123,Z718,Z718⟩,⟨(R u91 Z1424 91),Z7041,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u98 Z2581 98),(R Z7710 u40 40),(R u98 Z2581 98),(R u98 Z2581 98)⟩,Z3564⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4023 u8 8),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z898,Z5748,Z898,Z898⟩,⟨Z1614,Z7210,Z1614,Z1614⟩,(R u121 Z2933 121)⟩,⟨⟨(R u65 Z437 65),(R Z4784 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u85 Z1127 85),(R Z6317 u40 40),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u98 Z2152 98),(R Z7371 u40 40),(R u98 Z2152 98),(R u98 Z2152 98)⟩,Z3199⟩,⟨⟨Z647,Z4958,Z647,Z647⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6892 u35 35),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2401,(R Z7536 u35 35),Z2401,Z2401⟩,Z3351⟩,⟨⟨Z751,Z5215,Z751,Z751⟩,⟨(R u85 Z1487 85),Z7071,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2688,(R Z7786 u35 35),Z2688,Z2688⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4327,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z945 27),Z5871,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1646,(R (R Z7261 u35 35) u52 52),Z1646,Z1646⟩,(R u57 Z2955 57)⟩,⟨⟨Z496,(R Z4856 u8 8),Z496,Z496⟩,⟨Z1148,Z6377,Z1148,Z1148⟩,⟨(R u44 (R u36 Z2228 36) 44),(R Z7402 u35 35),(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,Z3258⟩,⟨⟨Z680,Z5021,Z680,Z680⟩,⟨Z1355,Z6948,Z1355,Z1355⟩,⟨Z2451,Z7640,Z2451,Z2451⟩,Z3390⟩,⟨⟨Z776,Z5349,Z776,Z776⟩,⟨Z1521,Z7113,Z1521,Z1521⟩,⟨(R Z2778 u38 38),(R (R Z7808 u40 40) u52 52),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3747⟩⟩,⟨⟨⟨Z287,(R Z4743 u8 8),Z287,Z287⟩,⟨Z1022,(R Z6134 u35 35),Z1022,Z1022⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),Z7290,(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u91 Z546 91),(R Z4901 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1199,(R Z6504 u40 40),Z1199,Z1199⟩,⟨(R u37 Z2278 37),(R (R Z7453 u35 35) u40 40),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3276⟩,⟨⟨Z702,Z5062,Z702,Z702⟩,⟨(R u91 Z1387 91),(R Z7008 u35 35),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2487 u108 108),Z7676,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3472⟩,⟨⟨Z806,Z5399,Z806,Z806⟩,⟨Z1540,(R (R Z7148 u40 40) u52 52),Z1540,Z1540⟩,⟨(R Z2829 u39 39),(R Z7844 u52 52),(R Z2829 u39 39),(R Z2829 u39 39)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3879,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z833 1),Z5493,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u27 Z1571 27),Z7191,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2903⟩,⟨⟨Z399,(R Z4769 u8 8),Z399,Z399⟩,⟨Z1109,Z6230,Z1109,Z1109⟩,⟨(R (R Z2063 u100 100) u102 102),(R Z7344 u35 35),(R (R Z2063 u100 100) u102 102),(R (R Z2063 u100 100) u102 102)⟩,Z3175⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4930,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨Z1239,(R (R Z6616 u40 40) u52 52),Z1239,Z1239⟩,⟨(R (R Z2379 u102 102) u109 109),Z7506,(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,Z3307⟩,⟨⟨Z723,Z5158,Z723,Z723⟩,⟨(R u91 Z1428 91),(R Z7049 u52 52),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u98 Z2586 98),Z7721,(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4107,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z908,Z5789,Z908,Z908⟩,⟨Z1622,(R Z7230 u40 40),Z1622,Z1622⟩,(R u121 Z2939 121)⟩,⟨⟨Z459,(R Z4802 u8 8),Z459,Z459⟩,⟨(R u85 Z1131 85),Z6328,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R Z2166 u108 108),(R Z7375 u40 40),(R Z2166 u108 108),(R Z2166 u108 108)⟩,Z3203⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z4964,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6913 u52 52),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2407 u39 39),(R Z7541 u40 40),(R Z2407 u39 39),(R Z2407 u39 39)⟩,Z3357⟩,⟨⟨Z755,Z5314,Z755,Z755⟩,⟨Z1501,Z7077,Z1501,Z1501⟩,⟨(R Z2698 u100 100),(R Z7790 u35 35),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3618⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4671,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u91 Z971 91),(R Z6066 u35 35),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1651,(R Z7266 u40 40),Z1651,Z1651⟩,(R u121 Z2976 121)⟩,⟨⟨Z501,(R Z4872 u8 8),Z501,Z501⟩,⟨Z1158,Z6383,Z1158,Z1158⟩,⟨(R u44 (R u36 Z2232 36) 44),Z7408,(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,Z3263⟩,⟨⟨Z684,Z5033,Z684,Z684⟩,⟨(R u27 Z1363 27),(R Z6973 u35 35),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2465,(R (R Z7656 u35 35) u52 52),Z2465,Z2465⟩,Z3417⟩,⟨⟨Z781,Z5356,Z781,Z781⟩,⟨Z1527,(R Z7120 u40 40),Z1527,Z1527⟩,⟨(R (R Z2800 u102 102) u117 117),(R (R Z7812 u40 40) u52 52),(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩,Z3754⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R Z4748 u8 8),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R Z1036 u68 68),Z6146,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u37 Z1882 37),(R Z7298 u35 35),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R Z3099 u108 108)⟩,⟨⟨(R u91 Z557 91),Z4905,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1206,(R (R Z6569 u35 35) u40 40),Z1206,Z1206⟩,⟨(R u37 Z2291 37),(R Z7458 u35 35),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3281⟩,⟨⟨Z706,Z5073,Z706,Z706⟩,⟨(R u91 Z1392 91),(R Z7013 u40 40),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u121 Z2529 121),(R Z7682 u52 52),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3491⟩,⟨⟨Z812,Z5412,Z812,Z812⟩,⟨Z1544,(R Z7159 u52 52),Z1544,Z1544⟩,Z2861,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z866 65),Z5635,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1586 91),(R Z7198 u52 52),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2908⟩,⟨⟨Z403,(R Z4773 u8 8),Z403,Z403⟩,⟨Z1113,(R Z6263 u40 40),Z1113,Z1113⟩,⟨(R (R Z2112 u97 97) u109 109),Z7351,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,Z3187⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z4940,(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨Z1248,(R Z6624 u40 40),Z1248,Z1248⟩,⟨Z2383,(R Z7514 u40 40),Z2383,Z2383⟩,Z3312⟩,⟨⟨Z729,Z5175,Z729,Z729⟩,⟨(R Z1469 u21 21),Z7057,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R (R Z2618 u35 35) u52 52),(R (R (R Z7772 u35 35) u40 40) u52 52),(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4175,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z927,Z5847,Z927,Z927⟩,⟨Z1629,(R Z7240 u40 40),Z1629,Z1629⟩,(R u121 Z2943 121)⟩,⟨⟨Z482,(R Z4815 u8 8),Z482,Z482⟩,⟨Z1135,Z6338,Z1135,Z1135⟩,⟨(R Z2217 u108 108),Z7386,(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3208⟩,⟨⟨Z672,Z4984,Z672,Z672⟩,⟨Z1330,(R Z6924 u40 40),Z1330,Z1330⟩,⟨(R u44 Z2436 44),(R Z7545 u40 40),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3376⟩,⟨⟨Z763,Z5323,Z763,Z763⟩,⟨Z1507,Z7084,Z1507,Z1507⟩,⟨Z2753,(R Z7794 u35 35),Z2753,Z2753⟩,Z3663⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4734 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z989,(R Z6071 u40 40),Z989,Z989⟩,⟨Z1656,(R Z7270 u40 40),Z1656,Z1656⟩,(R u121 Z2980 121)⟩,⟨⟨Z508,(R Z4883 u8 8),Z508,Z508⟩,⟨(R u85 Z1176 85),(R Z6462 u40 40),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u44 Z2236 44),Z7428,(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3268⟩,⟨⟨Z688,Z5039,Z688,Z688⟩,⟨(R u91 Z1378 91),(R Z6984 u40 40),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2475,(R Z7661 u40 40),Z2475,Z2475⟩,Z3443⟩,⟨⟨Z793,Z5362,Z793,Z793⟩,⟨Z1531,(R Z7139 u35 35),Z1531,Z1531⟩,⟨(R Z2805 u102 102),(R Z7816 u40 40),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3764⟩⟩,⟨⟨⟨(R (R Z324 u8 8) u39 39),(R Z4752 u8 8),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R Z1041 u68 68),(R Z6154 u52 52),(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u103 (R u101 Z1985 101) 103),Z7304,(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u4 Z567 4),Z4910,(R u4 Z567 4),(R u4 Z567 4)⟩,⟨Z1214,(R (R Z6585 u35 35) u52 52),Z1214,Z1214⟩,⟨Z2345,(R (R Z7464 u40 40) u52 52),Z2345,Z2345⟩,Z3285⟩,⟨⟨Z710,Z5081,Z710,Z710⟩,⟨(R u27 Z1397 27),Z7025,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2559,(R (R Z7701 u35 35) u52 52),Z2559,Z2559⟩,Z3508⟩,⟨⟨Z818,Z5416,Z818,Z818⟩,⟨Z1548,(R Z7168 u52 52),Z1548,Z1548⟩,Z2886,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3860,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z823,Z5441,Z823,Z823⟩,⟨(R u27 Z1554 27),Z7182,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2895⟩,⟨⟨Z381,(R Z4757 u8 8),Z381,Z381⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),(R Z6201 u40 40),(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R u103 (R u101 Z1996 101) 103),Z7314,(R u103 (R u101 Z1996 101) 103),(R u103 (R u101 Z1996 101) 103)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u44 Z578 44),Z4918,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R Z1227 u8 8),(R Z6600 u35 35),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2355 u38 38),Z7476,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3300⟩,⟨⟨Z715,Z5089,Z715,Z715⟩,⟨(R u91 Z1421 91),Z7037,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u98 Z2577 98),(R Z7707 u40 40),(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3547⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z3983 u8 8),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z887,Z5736,Z887,Z887⟩,⟨(R u91 Z1597 91),(R Z7206 u35 35),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u1 Z411 1),(R Z4781 u8 8),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u85 Z1124 85),Z6276,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u44 Z2130 44),(R Z7367 u35 35),(R u44 Z2130 44),(R u44 Z2130 44)⟩,Z3196⟩,⟨⟨Z640,Z4950,Z640,Z640⟩,⟨Z1253,(R Z6690 u52 52),Z1253,Z1253⟩,⟨Z2394,(R Z7533 u35 35),Z2394,Z2394⟩,Z3321⟩,⟨⟨Z742,Z5191,Z742,Z742⟩,⟨(R u85 Z1481 85),Z7066,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2675,(R (R Z7783 u35 35) u52 52),Z2675,Z2675⟩,Z3602⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4279,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z934,Z5852,Z934,Z934⟩,⟨Z1640,(R (R Z7257 u35 35) u40 40),Z1640,Z1640⟩,(R u57 Z2951 57)⟩,⟨⟨Z488,(R Z4847 u8 8),Z488,Z488⟩,⟨Z1140,(R Z6370 u40 40),Z1140,Z1140⟩,⟨(R u44 (R u36 Z2225 36) 44),Z7395,(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,Z3233⟩,⟨⟨Z677,Z5005,Z677,Z677⟩,⟨Z1351,(R Z6938 u40 40),Z1351,Z1351⟩,⟨Z2445,Z7559,Z2445,Z2445⟩,Z3385⟩,⟨⟨Z773,Z5341,Z773,Z773⟩,⟨Z1513,Z7093,Z1513,Z1513⟩,⟨(R Z2774 u38 38),(R Z7805 u40 40),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3743⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R Z4739 u8 8),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u4 Z1006 4),Z6106,(R u4 Z1006 4),(R u4 Z1006 4)⟩,⟨(R u98 Z1758 98),Z7284,(R u98 Z1758 98),(R u98 Z1758 98)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u27 Z524 27),(R Z4898 u8 8),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u85 Z1186 85),(R Z6501 u40 40),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u44 (R u36 Z2241 36) 44),Z7438,(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,Z3273⟩,⟨⟨Z699,Z5051,Z699,Z699⟩,⟨(R u91 Z1383 91),(R (R Z7005 u35 35) u52 52),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2483 u108 108),(R Z7666 u40 40),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3469⟩,⟨⟨(R Z802 u8 8),Z5371,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1537,(R Z7144 u35 35),Z1537,Z1537⟩,⟨Z2824,(R Z7838 u52 52),Z2824,Z2824⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3873,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z827,Z5462,Z827,Z827⟩,⟨(R u27 Z1565 27),Z7187,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2900⟩,⟨⟨Z393,(R Z4765 u8 8),Z393,Z393⟩,⟨Z1106,Z6210,Z1106,Z1106⟩,⟨(R u103 (R u101 Z2000 101) 103),Z7337,(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩,Z3172⟩,⟨⟨Z592,Z4922,Z592,Z592⟩,⟨Z1235,(R Z6610 u40 40),Z1235,Z1235⟩,⟨Z2374,Z7501,Z2374,Z2374⟩,Z3304⟩,⟨⟨Z719,Z5141,Z719,Z719⟩,⟨(R u91 Z1425 91),(R Z7044 u35 35),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u98 Z2583 98),(R Z7711 u40 40),(R u98 Z2583 98),(R u98 Z2583 98)⟩,Z3566⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4035 u8 8),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z904,Z5749,Z904,Z904⟩,⟨Z1618,Z7212,Z1618,Z1618⟩,(R u121 Z2934 121)⟩,⟨⟨(R u65 Z441 65),(R Z4786 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u85 Z1128 85),(R Z6318 u40 40),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u98 Z2160 98),(R Z7372 u40 40),(R u98 Z2160 98),(R u98 Z2160 98)⟩,Z3200⟩,⟨⟨Z656,Z4959,Z656,Z656⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6893 u40 40),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2403 u39 39),(R Z7537 u35 35),(R Z2403 u39 39),(R Z2403 u39 39)⟩,Z3352⟩,⟨⟨Z752,Z5221,Z752,Z752⟩,⟨(R u85 Z1493 85),(R Z7073 u35 35),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2691,(R (R Z7787 u35 35) u52 52),Z2691,Z2691⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4463,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z964 91),Z5872,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1647,(R Z7262 u35 35),Z1647,Z1647⟩,(R u121 Z2973 121)⟩,⟨⟨Z498,(R Z4857 u8 8),Z498,Z498⟩,⟨Z1155,Z6379,Z1155,Z1155⟩,⟨(R u44 Z2229 44),(R Z7403 u40 40),(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3259⟩,⟨⟨Z681,Z5022,Z681,Z681⟩,⟨Z1356,(R Z6950 u35 35),Z1356,Z1356⟩,⟨(R u44 Z2454 44),(R (R Z7652 u35 35) u40 40),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3412⟩,⟨⟨Z777,Z5350,Z777,Z777⟩,⟨Z1524,(R Z7114 u52 52),Z1524,Z1524⟩,⟨(R Z2779 u38 38),(R Z7809 u40 40),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3749⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R Z4744 u8 8),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1026,(R Z6136 u35 35),Z1026,Z1026⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),Z7292,(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u91 Z550 91),(R Z4902 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1201,Z6512,Z1201,Z1201⟩,⟨(R u37 Z2281 37),(R Z7455 u35 35),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3277⟩,⟨⟨Z703,Z5065,Z703,Z703⟩,⟨(R u91 Z1388 91),(R Z7010 u40 40),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u57 Z2490 57),(R Z7678 u52 52),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3473⟩,⟨⟨Z807,Z5400,Z807,Z807⟩,⟨Z1541,(R Z7149 u40 40),Z1541,Z1541⟩,⟨(R Z2830 u39 39),Z7846,(R Z2830 u39 39),(R Z2830 u39 39)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3880,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z840 1),Z5568,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u27 Z1572 27),(R Z7193 u35 35),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2904⟩,⟨⟨(R Z400 u68 68),(R Z4770 u8 8),(R Z400 u68 68),(R Z400 u68 68)⟩,⟨Z1110,Z6234,Z1110,Z1110⟩,⟨(R u121 Z2093 121),(R Z7345 u40 40),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3178⟩,⟨⟨(R Z614 u108 108),Z4933,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1241,(R Z6618 u40 40),Z1241,Z1241⟩,⟨(R (R Z2380 u102 102) u109 109),Z7507,(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,Z3308⟩,⟨⟨Z724,Z5165,Z724,Z724⟩,⟨(R u91 Z1429 91),Z7051,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u98 Z2587 98),(R Z7728 u52 52),(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4123,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z909,Z5793,Z909,Z909⟩,⟨Z1623,Z7232,Z1623,Z1623⟩,(R u121 Z2940 121)⟩,⟨⟨Z469,(R Z4806 u8 8),Z469,Z469⟩,⟨Z1132,Z6330,Z1132,Z1132⟩,⟨Z2170,(R Z7376 u40 40),Z2170,Z2170⟩,Z3204⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z4965,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1307,Z6915,Z1307,Z1307⟩,⟨(R u103 Z2428 103),(R (R Z7542 u40 40) u52 52),(R u103 Z2428 103),(R u103 Z2428 103)⟩,Z3372⟩,⟨⟨Z757,Z5315,Z757,Z757⟩,⟨Z1503,(R Z7078 u52 52),Z1503,Z1503⟩,⟨(R Z2699 u100 100),(R (R Z7791 u35 35) u52 52),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3619⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4715,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u91 Z973 91),(R Z6068 u35 35),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1652,(R Z7267 u40 40),Z1652,Z1652⟩,(R u121 Z2977 121)⟩,⟨⟨Z504,(R Z4873 u8 8),Z504,Z504⟩,⟨Z1167,Z6450,Z1167,Z1167⟩,⟨(R u44 Z2233 44),Z7410,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3264⟩,⟨⟨Z685,Z5036,Z685,Z685⟩,⟨(R u27 Z1364 27),(R Z6974 u40 40),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2469,(R Z7657 u35 35),Z2469,Z2469⟩,Z3418⟩,⟨⟨Z783,Z5359,Z783,Z783⟩,⟨Z1528,(R Z7124 u52 52),Z1528,Z1528⟩,⟨(R (R Z2802 u102 102) u117 117),(R (R Z7813 u40 40) u52 52),(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩,Z3756⟩⟩,⟨⟨⟨Z300,(R Z4749 u8 8),Z300,Z300⟩,⟨(R Z1038 u68 68),Z6149,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u37 Z1883 37),(R Z7299 u40 40),(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z3100⟩,⟨⟨(R u91 Z558 91),Z4906,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1208,(R (R Z6570 u35 35) u40 40),Z1208,Z1208⟩,⟨Z2329,(R Z7459 u35 35),Z2329,Z2329⟩,Z3282⟩,⟨⟨Z707,Z5075,Z707,Z707⟩,⟨(R u91 Z1393 91),(R Z7014 u40 40),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2537 u97 97) u117 117),(R (R Z7697 u35 35) u40 40),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3493⟩,⟨⟨Z813,Z5413,Z813,Z813⟩,⟨Z1545,Z7161,Z1545,Z1545⟩,Z2863,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z5637,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1590 91),Z7199,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2909⟩,⟨⟨(R Z404 u68 68),(R Z4775 u8 8),(R Z404 u68 68),(R Z404 u68 68)⟩,⟨Z1114,(R Z6264 u40 40),Z1114,Z1114⟩,⟨Z2117,(R (R Z7362 u35 35) u40 40),Z2117,Z2117⟩,Z3188⟩,⟨⟨Z618,Z4941,Z618,Z618⟩,⟨Z1249,(R Z6626 u40 40),Z1249,Z1249⟩,⟨Z2385,Z7516,Z2385,Z2385⟩,Z3314⟩,⟨⟨Z732,Z5177,Z732,Z732⟩,⟨Z1470,(R Z7059 u35 35),Z1470,Z1470⟩,⟨Z2621,(R (R Z7773 u35 35) u40 40),Z2621,Z2621⟩,Z3591⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4187,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z930,Z5848,Z930,Z930⟩,⟨Z1630,Z7242,Z1630,Z1630⟩,(R u121 Z2944 121)⟩,⟨⟨Z483,(R Z4827 u8 8),Z483,Z483⟩,⟨Z1136,Z6340,Z1136,Z1136⟩,⟨(R Z2219 u108 108),Z7389,(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3209⟩,⟨⟨Z673,Z4987,Z673,Z673⟩,⟨Z1344,Z6926,Z1344,Z1344⟩,⟨Z2438,Z7552,Z2438,Z2438⟩,Z3378⟩,⟨⟨Z765,Z5324,Z765,Z765⟩,⟨Z1509,(R Z7086 u35 35),Z1509,Z1509⟩,⟨Z2764,(R Z7795 u35 35),Z2764,Z2764⟩,Z3666⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4735 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u4 Z992 4),(R Z6072 u40 40),(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z1657,(R Z7271 u40 40),Z1657,Z1657⟩,(R u121 Z2981 121)⟩,⟨⟨Z509,(R Z4885 u8 8),Z509,Z509⟩,⟨(R u85 Z1177 85),(R Z6463 u40 40),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u44 (R u36 Z2237 36) 44),Z7429,(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,Z3269⟩,⟨⟨Z689,Z5041,Z689,Z689⟩,⟨(R u91 Z1379 91),Z6990,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2476,(R Z7662 u40 40),Z2476,Z2476⟩,Z3445⟩,⟨⟨Z796,Z5364,Z796,Z796⟩,⟨Z1533,(R Z7140 u35 35),Z1533,Z1533⟩,⟨Z2806,(R Z7817 u40 40),Z2806,Z2806⟩,Z3775⟩⟩,⟨⟨⟨(R Z326 u39 39),(R Z4753 u8 8),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u85 Z1070 85),Z6170,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u103 (R u101 Z1986 101) 103),Z7308,(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u44 Z569 44),Z4913,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1216,(R (R Z6586 u35 35) u52 52),Z1216,Z1216⟩,⟨(R Z2350 u38 38),(R Z7465 u40 40),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3292⟩,⟨⟨Z711,Z5084,Z711,Z711⟩,⟨(R u27 Z1398 27),(R Z7027 u52 52),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2565 u34 34) u52 52),(R Z7702 u35 35),(R (R Z2565 u34 34) u52 52),(R (R Z2565 u34 34) u52 52)⟩,Z3510⟩,⟨⟨Z819,Z5417,Z819,Z819⟩,⟨Z1549,Z7173,Z1549,Z1549⟩,Z2888,Z3841⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27330 ok27330)
