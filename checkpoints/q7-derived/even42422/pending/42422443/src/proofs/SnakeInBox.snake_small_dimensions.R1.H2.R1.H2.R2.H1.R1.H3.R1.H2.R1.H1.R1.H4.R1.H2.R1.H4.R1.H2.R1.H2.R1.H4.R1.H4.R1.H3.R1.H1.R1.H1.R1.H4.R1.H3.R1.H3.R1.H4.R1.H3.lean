import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1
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
private def s20423 : Store4 := (node (node (node (node (node (node (lf 1204359) (lf 1144050657881211000) (lf 1204359) (lf 1204359)) (node (lf 12416589993) (lf 792708306576998408) (lf 12416589993) (lf 12416589993)) (node (lf 1679501) (lf 8117459208518689669180) (lf 1679501) (lf 1679501)) (lf 17114816699)) (node (node (lf 97317584773257) (lf 9371846795140289593372) (lf 97317584773257) (lf 97317584773257)) (node (lf 106114751733905) (lf 846753701128798220) (lf 106114751733905) (lf 106114751733905)) (lf 1008923978503880856) (lf 3178785)) (node (node (lf 51129505521691) (lf 882803942382665736) (lf 51129505521691) (lf 51129505521691)) (node (lf 11585104751532957909018) (lf 78073916162062) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 53332555735073) (lf 3408231)) (node (node (lf 10625756967207516225560) (lf 882808893070671932) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 70922862567473) (lf 1071944679627030560) (lf 70922862567473) (lf 70922862567473)) (lf 139654017630414) (lf 878300894926897196))) (node (node (node (lf 13355786375) (lf 864783497096069160) (lf 13355786375) (lf 13355786375)) (node (lf 33538124849165) (lf 8191246156226359771144) (lf 33538124849165) (lf 33538124849165)) (node (lf 16040714383) (lf 8191345268403510935620) (lf 16040714383) (lf 16040714383)) (lf 140204578824415)) (node (node (lf 116558702772370) (lf 9371720695450234617886) (lf 116558702772370) (lf 116558702772370)) (node (lf 103916265447589) (lf 1071933684510752780) (lf 103916265447589) (lf 103916265447589)) (lf 14967070875) (lf 3424567)) (node (node (lf 103914386186381) (lf 882803942651101196) (lf 103914386186381) (lf 103914386186381)) (node (lf 33539064438813) (lf 7231916395095520575514) (lf 33539064438813) (lf 33539064438813)) (lf 1603345245796859940) (lf 3219847)) (node (node (lf 8265006124671624773784) (lf 130853897240686) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1614019) (lf 8191201135623248773156) (lf 1614019) (lf 1614019)) (lf 2007267) (lf 1026927929504596020))) (node (node (node (lf 900812294115631238) (lf 1144024266179592264) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 11611185293) (lf 8117206980551277395980) (lf 11611185293) (lf 11611185293)) (node (lf 1810645) (lf 1071978764487606352) (lf 1810645) (lf 1810645)) (lf 8658067553)) (node (node (lf 1253401) (lf 8265006130714777223212) (lf 1253401) (lf 1253401)) (node (lf 1466535) (lf 8781370833098833657870) (lf 1466535) (lf 1466535)) (lf 9298167940976811344076) (lf 3547567)) (node (node (lf 52229017165839) (lf 806241100657721370) (lf 52229017165839) (lf 52229017165839)) (node (lf 139100906021045) (lf 84670985928730) (lf 139100906021045) (lf 139100906021045)) (lf 9076870067985174806694) (lf 123158389719136)) (node (node (lf 125906229502117) (lf 6051171642093026263048) (lf 125906229502117) (lf 125906229502117)) (node (lf 7896134315035445444742) (lf 7231970450385677025328) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7852433461) (lf 1026927930309902400))) (node (node (node (lf 1216014783430770703) (lf 6862945485923151052828) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 131403384938639) (lf 6493992581253686394892) (lf 131403384938639) (lf 131403384938639)) (lf 16711868629) (lf 3326223)) (node (node (lf 32437673631771) (lf 9371846811632964010042) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825541145) (lf 846754800640425998) (lf 3825541145) (lf 3825541145)) (lf 140202833862815) (lf 3539287)) (node (node (lf 122606218076303) (lf 891811143516471332) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228341807) (lf 792721503937757216) (lf 4228341807) (lf 4228341807)) (lf 8255299691) (lf 878307491057238046)) (node (node (lf 8486285992611741450374) (lf 6493974564656153624584) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490495625) (lf 891809491833110576) (lf 13490495625) (lf 13490495625)) (lf 2023655) (lf 1008923977362178134)))) (node (node (node (node (lf 1597587) (lf 810733704497758236) (lf 1597587) (lf 1597587)) (node (lf 12550791341) (lf 846751502105542664) (lf 12550791341) (lf 12550791341)) (node (lf 7449747535) (lf 8191345264005464424508) (lf 7449747535) (lf 7449747535)) (lf 70926889607261)) (node (node (lf 792721505079378056) (lf 9298167905236374257692) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 864788446778294416) (lf 846753704350023692) (lf 864788446778294416) (lf 864788446778294416)) (lf 1117015867118911640) (lf 3375401)) (node (node (lf 33537319477261) (lf 135798813491208) (lf 33537319477261) (lf 33537319477261)) (node (lf 16845873339) (lf 1071934785230585870) (lf 16845873339) (lf 16845873339)) (lf 123710025212065) (lf 3482023)) (node (node (lf 106113677910169) (lf 1071964475467087940) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691421873) (lf 990879887542419488) (lf 106115691421873) (lf 106115691421873)) (lf 8657952849) (lf 1116999921515298860))) (node (node (node (lf 13355901063) (lf 900818891184865332) (lf 13355901063) (lf 13355901063)) (node (lf 11879686285) (lf 999873890375827464) (lf 11879686285) (lf 11879686285)) (node (lf 5839167571) (lf 999906878006476868) (lf 5839167571) (lf 5839167571)) (lf 1148555360443547838)) (node (node (lf 1237015) (lf 9371954882630858309662) (lf 1237015) (lf 1237015)) (node (lf 16443154597) (lf 990868892426141708) (lf 16443154597) (lf 16443154597)) (lf 68725987057749) (lf 3391803)) (node (node (lf 12684894365) (lf 76971183071244) (lf 12684894365) (lf 12684894365)) (node (lf 68723839311917) (lf 846761397710192666) (lf 68723839311917) (lf 68723839311917)) (lf 2007269) (lf 3383707)) (node (node (lf 1368227) (lf 5903588682303826657288) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 882795695508586532) (lf 1613893) (lf 1613893)) (lf 2056403) (lf 878307492936286266))) (node (node (node (lf 147337511141389) (lf 1135030261064368224) (lf 147337511141389) (lf 147337511141389)) (node (lf 11879702695) (lf 6936669403027247153164) (lf 11879702695) (lf 11879702695)) (node (lf 1761367) (lf 1071977666184069212) (lf 1761367) (lf 1761367)) (lf 8657838145)) (node (node (lf 1261038684137005064) (lf 8486403088396713525292) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 2023615) (lf 7231862345302922264590) (lf 2023615) (lf 2023615)) (lf 9298154428528259072156) (lf 3490121)) (node (node (lf 86441664369572614550798358) (lf 1112492472791433248) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139101174472885) (lf 6493992592248802672672) (lf 139101174472885) (lf 139101174472885)) (lf 16711999657) (lf 138551552508028)) (node (node (lf 1026919682631049378) (lf 8190993954647226564616) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1646665) (lf 8781496952580097933360) (lf 1646665) (lf 1646665)) (lf 16980549861) (lf 1144021520621748288))) (node (node (node (lf 927837190414786694) (lf 8412490002516081475612) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 26941189365801) (lf 8117306059743079727116) (lf 26941189365801) (lf 26941189365801)) (lf 16711868617) (lf 3473689)) (node (node (lf 1270064576834289691) (lf 9371954901322555981888) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12416622761) (lf 882783597659455502) (lf 12416622761) (lf 12416622761)) (lf 9371954918371161194654) (lf 3342685)) (node (node (lf 8191075032088930599054) (lf 1071955128611618852) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575611) (lf 8191201133424225517600) (lf 12953575611) (lf 12953575611)) (lf 16913301708) (lf 1116999920575774750)) (node (node (lf 10920724719606218145828) (lf 8117288043145546956808) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1695949) (lf 8781641067768174051376) (lf 1695949) (lf 1695949)) (lf 13872528070710259515448) (lf 1026943873429831776)))) (node (node (node (node (lf 303113) (lf 1008892088102420508) (lf 303113) (lf 303113)) (node (lf 11678351522) (lf 846751505326768136) (lf 11678351522) (lf 11678351522)) (node (lf 7449862223) (lf 891820483728162884) (lf 7449862223) (lf 7449862223)) (lf 16980598973)) (node (node (lf 1728659) (lf 6420241643651337650206) (lf 1728659) (lf 1728659)) (node (lf 1532083) (lf 8191237151226128269324) (lf 1532083) (lf 1532083)) (lf 6241869851) (lf 3178801)) (node (node (lf 10478164998020239958042) (lf 1112467182681440268) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 9224227824150620029082) (lf 720660608143589402) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 6913040483) (lf 3375481)) (node (node (lf 106113677893777) (lf 108863664291910) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115557105825) (lf 6936768495413189017636) (lf 106115557105825) (lf 106115557105825)) (lf 974965) (lf 900827139535339566))) (node (node (node (lf 40134926082057) (lf 1144013271063314484) (lf 40134926082057) (lf 40134926082057)) (node (lf 1417381) (lf 8781641045777941495816) (lf 1417381) (lf 1417381)) (node (lf 64327672045637) (lf 1071965570347958342) (lf 64327672045637) (lf 64327672045637)) (lf 8658083965)) (node (node (lf 10671562903) (lf 7379481350381815316524) (lf 10671562903) (lf 10671562903)) (node (lf 319511) (lf 6936669404126758780942) (lf 319511) (lf 319511)) (lf 12839366271999406669852) (lf 3178813)) (node (node (lf 14832345229) (lf 990890333708189708) (lf 14832345229) (lf 14832345229)) (node (lf 95509714830349899919687708) (lf 882790194729222170) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 15369543845) (lf 107213659177000)) (node (node (lf 55528357437477) (lf 7305541231908302716936) (lf 55528357437477) (lf 55528357437477)) (node (lf 954875284611965122) (lf 990882084149657636) (lf 954875284611965122) (lf 954875284611965122)) (lf 2007157) (lf 1035935129162006586))) (node (node (node (lf 112160656195725) (lf 7379472332187444281368) (lf 112160656195725) (lf 112160656195725)) (node (lf 97318524477583) (lf 8191048000041778364428) (lf 97318524477583) (lf 97318524477583)) (lf 14967038163) (lf 3178765)) (node (node (lf 1319065) (lf 9371954890327439704108) (lf 1319065) (lf 1319065)) (node (lf 1515577) (lf 6936768483318561112078) (lf 1515577) (lf 1515577)) (lf 53332690001951) (lf 3211601)) (node (node (lf 122606352326811) (lf 135800424103968) (lf 122606352326811) (lf 122606352326811)) (node (lf 103915996946589) (lf 8781388857392947822624) (lf 103915996946589) (lf 103915996946589)) (lf 15369576617) (lf 1116999920173121560)) (node (node (lf 6912598055) (lf 6051225685288554807304) (lf 6912598055) (lf 6912598055)) (node (lf 44535120437257) (lf 8117450194722365145136) (lf 44535120437257) (lf 44535120437257)) (lf 16443547829) (lf 1035937878545055816))) (node (node (node (lf 88520417992845) (lf 7084333436405832597532) (lf 88520417992845) (lf 88520417992845)) (node (lf 4362477613) (lf 6936768482219049484300) (lf 4362477613) (lf 4362477613)) (lf 16711950549) (lf 3195163)) (node (node (lf 837756402579759250) (lf 9371954905720602493000) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953526425) (lf 891790796914212878) (lf 12953526425) (lf 12953526425)) (lf 1843297) (lf 3318163)) (node (node (lf 8191210140077751713934) (lf 882803945067020336) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819325103) (lf 8117450185926272122912) (lf 12819325103) (lf 12819325103)) (lf 138553767592108) (lf 878300894658461736)) (node (node (lf 11342766245) (lf 6493992579054663139336) (lf 11342766245) (lf 11342766245)) (node (lf 1794255) (lf 1071953476928258096) (lf 1794255) (lf 1794255)) (lf 2039993) (lf 1144037463741677664)))) (node (node (node (node (lf 565285) (lf 810734804009386014) (lf 565285) (lf 565285)) (node (lf 1417261) (lf 8191237149027105013768) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 990899676335702084) (lf 16040714439) (lf 16040714439)) (lf 1139548161054572732)) (node (node (lf 12147990675) (lf 7895981169550786134046) (lf 12147990675) (lf 12147990675)) (node (lf 11363464596172608782372) (lf 8781541968785162420236) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 16846135515) (lf 3473717)) (node (node (lf 121506840682651) (lf 806234502648332300) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723839311931) (lf 7231862351899992031258) (lf 68723839311931) (lf 68723839311931)) (lf 1876069) (lf 3473785)) (node (node (lf 123705863905425) (lf 130853897093200) (lf 123705863905425) (lf 123705863905425)) (node (lf 869299194305118368) (lf 8117360116132747804708) (lf 869299194305118368) (lf 869299194305118368)) (lf 1007735) (lf 878307492533633076))) (node (node (node (lf 110511187435657) (lf 1026926277821235264) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879686309) (lf 6051171644292049518604) (lf 11879686309) (lf 11879686309)) (node (lf 14832804051) (lf 1071965571556163654) (lf 14832804051) (lf 14832804051)) (lf 8658083905)) (node (node (lf 10671546503) (lf 7084387488397454164012) (lf 10671546503) (lf 10671546503)) (node (lf 1515687) (lf 6051252710184853962766) (lf 1515687) (lf 1515687)) (lf 139103053766813) (lf 3350935)) (node (node (lf 1302559) (lf 135799082319884) (lf 1302559) (lf 1302559)) (node (lf 106115557187757) (lf 8191246166121964421146) (lf 106115557187757) (lf 106115557187757)) (lf 16040911075) (lf 107215269789760)) (node (node (lf 99517413499043) (lf 8781280757807751200776) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630687899719) (lf 8191345250811324891172) (lf 56630687899719) (lf 56630687899719)) (lf 8389566565) (lf 900827140743299136))) (node (node (node (lf 1171471) (lf 7895918118056491204636) (lf 1171471) (lf 1171471)) (node (lf 16040452263) (lf 720652911562194956) (lf 16040452263) (lf 16040452263)) (lf 14430036119) (lf 3162383)) (node (node (lf 10805780617) (lf 8265006135112823734324) (lf 10805780617) (lf 10805780617)) (node (lf 8120639541) (lf 8191147080333092323342) (lf 8120639541) (lf 8120639541)) (lf 105784551419033653416149022) (lf 3490133)) (node (node (lf 122606352326799) (lf 1071944680231256096) (lf 122606352326799) (lf 122606352326799)) (node (lf 9298023808194401697948) (lf 7305703374689027883040) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 126459139653800) (lf 900827138327379996)) (node (node (lf 15503515811) (lf 8191047997842755108872) (lf 15503515811) (lf 15503515811)) (node (lf 1646791) (lf 891809488611885104) (lf 1646791) (lf 1646791)) (lf 974951) (lf 1008922877850550356))) (node (node (node (lf 97317584773263) (lf 8412553052910864777244) (lf 97317584773263) (lf 97317584773263)) (node (lf 106114751783081) (lf 8117360102938608271372) (lf 106114751783081) (lf 106114751783081)) (lf 16711950537) (lf 3490077)) (node (node (lf 981886983952621714) (lf 9372063005305799114848) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16711622809) (lf 891790800135438350) (lf 16711622809) (lf 16711622809)) (lf 70925010329681) (lf 3391845)) (node (node (lf 53328528793625) (lf 990890336124108848) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114325167) (lf 891800692518862880) (lf 17114325167) (lf 17114325167)) (lf 7449927727) (lf 1116999921246863400)) (node (node (lf 11879653541) (lf 8781388844198808289288) (lf 11879653541) (lf 11879653541)) (node (lf 1679557) (lf 8191237177614407335996) (lf 1679557) (lf 1679557)) (lf 17114833147) (lf 1117019164512288870))))) (node (node (node (node (node (lf 1335431) (lf 1144052856904466556) (lf 1335431) (lf 1335431)) (node (lf 11879653513) (lf 8781442887394336833544) (lf 11879653513) (lf 11879653513)) (node (lf 1695823) (lf 891816088902877244) (lf 1695823) (lf 1695823)) (lf 16846119099)) (node (node (lf 720655664502898824) (lf 9298113862040845713436) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 864788446912544936) (lf 8117414146134136815628) (lf 864788446912544936) (lf 864788446912544936)) (lf 1117015867253227672) (lf 3211553)) (node (node (lf 33537051025421) (lf 1112496869227397128) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819341499) (lf 8781641049076476379150) (lf 12819341499) (lf 12819341499)) (lf 70925010313249) (lf 3457383)) (node (node (lf 10625756967207516209176) (lf 1112496872717058108) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 70922862567457) (lf 87969520812064) (lf 70922862567457) (lf 70922862567457)) (lf 139654017630382) (lf 878307491996762156))) (node (node (node (lf 10134610055) (lf 864786795630952494) (lf 10134610055) (lf 10134610055)) (node (lf 1351112876781576228) (lf 8781541966586139164680) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 1071978770998018190) (lf 8781641078763290329156) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 140203773386943)) (node (node (lf 116560313385106) (lf 7379508364282998194206) (lf 116560313385106) (lf 116560313385106)) (node (lf 12685090997) (lf 76974404534284) (lf 12685090997) (lf 12685090997)) (lf 14698569883) (lf 3473719)) (node (node (lf 121506572230797) (lf 1112496869495832588) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570860077) (lf 7305703371390492999706) (lf 68723570860077) (lf 68723570860077)) (lf 1876195) (lf 3416479)) (node (node (lf 11208532131) (lf 135805658988654) (lf 11208532131) (lf 11208532131)) (node (lf 1630403) (lf 882795692287361060) (lf 1630403) (lf 1630403)) (lf 2007219) (lf 1116999922052169780))) (node (node (node (lf 900812294652502150) (lf 1008922874427998292) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12684992653) (lf 8781289767206029213708) (lf 12684992653) (lf 12684992653)) (node (lf 1745093) (lf 122054381387856) (lf 1745093) (lf 1745093)) (lf 8658067521)) (node (node (lf 1261025489527685128) (lf 8412580083304722071596) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1466519) (lf 720654014295048206) (lf 1466519) (lf 1466519)) (lf 8265136760400524181660) (lf 3195205)) (node (node (lf 52231030448159) (lf 98416626106394) (lf 52231030448159) (lf 52231030448159)) (node (lf 139100906021021) (lf 8191345245313766752282) (lf 139100906021021) (lf 139100906021021)) (lf 16711999717) (lf 125357412974692)) (node (node (lf 810742502202319010) (lf 7231763262812585050120) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 8486430125394151096454) (lf 7305757426680649449520) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16980582645) (lf 1035935129564659776))) (node (node (node (lf 96217938927759) (lf 9297915703657241051164) (lf 96217938927759) (lf 96217938927759)) (node (lf 131404458745999) (lf 7231862344203410636812) (lf 131404458745999) (lf 131404458745999)) (lf 15101255881) (lf 3375385)) (node (node (lf 1270064574955225115) (lf 9298059838636526469184) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 8120639529) (lf 8191201123528620867598) (lf 8120639529) (lf 8120639529)) (lf 140202699579551) (lf 3178845)) (node (node (lf 122606218043535) (lf 98417297195044) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228341791) (lf 7231970441589584003104) (lf 4228341791) (lf 4228341791)) (lf 16980418733) (lf 900827138461597726)) (node (node (lf 1384489) (lf 6936696422425988169736) (lf 1384489) (lf 1384489)) (node (lf 13490495625) (lf 990888681219424304) (lf 13490495625) (lf 13490495625)) (lf 2023639) (lf 1117010368419266646)))) (node (node (node (node (lf 1597603) (lf 837755302262030364) (lf 1597603) (lf 1597603)) (node (lf 12550774947) (lf 8117414143935113560072) (lf 12550774947) (lf 12550774947)) (node (lf 5436465167) (lf 990895280705208380) (lf 5436465167) (lf 5436465167)) (lf 70926889361469)) (node (node (lf 792721505079361672) (lf 9371954881531346681884) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 434227) (lf 7305793435686459179020) (lf 434227) (lf 434227)) (lf 1794139) (lf 3408169)) (node (node (lf 51129505521677) (lf 1071955126732570632) (lf 51129505521677) (lf 51129505521677)) (node (lf 138001394393243) (lf 6493974574551758274586) (lf 138001394393243) (lf 138001394393243)) (lf 15101321377) (lf 3424627)) (node (node (lf 106113677910161) (lf 1112519962998456388) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115691421857) (lf 8781650066171335786528) (lf 106115691421857) (lf 106115691421857)) (lf 8657952817) (lf 1135014320024813612))) (node (node (node (lf 13356032135) (lf 954862086713409588) (lf 13356032135) (lf 13356032135)) (node (lf 1450157) (lf 1071931485487497224) (lf 1450157) (lf 1450157)) (node (lf 8043744303020015894674) (lf 1071964472044535876) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1148553160883421374)) (node (node (lf 2080579607) (lf 9297996775047603634216) (lf 2080579607) (lf 2080579607)) (node (lf 9002857885867424759972) (lf 8781650055176219508748) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 53332555767837) (lf 3440955)) (node (node (lf 14832378013) (lf 98415686582284) (lf 14832378013) (lf 14832378013)) (node (lf 68723570810909) (lf 8117414153830718210074) (lf 68723570810909) (lf 68723570810909)) (lf 1876165) (lf 107212585435160)) (node (node (lf 1859747) (lf 6051162634893771505672) (lf 1859747) (lf 1859747)) (node (lf 55531042054213) (lf 891802891542118436) (lf 55531042054213) (lf 55531042054213)) (lf 2056371) (lf 900827140340645946))) (node (node (node (lf 95118293082253) (lf 1144037460319125600) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819243183) (lf 7231817308207136849932) (lf 12819243183) (lf 12819243183)) (node (lf 12618104422856248672278) (lf 1071978765695696990) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3514795)) (node (node (lf 10268893321) (lf 9371846803936382615596) (lf 10268893321) (lf 10268893321)) (node (lf 1368215) (lf 7305649321597894688782) (lf 1368215) (lf 1368215)) (lf 9298167940976408625308) (lf 3162443)) (node (node (lf 88521357615255) (lf 882803943993278496) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557073053) (lf 7231862355198526914592) (lf 106115557073053) (lf 106115557073053)) (lf 15503794345) (lf 139651064135806)) (node (node (lf 1026919682631073957) (lf 8781289765007005958152) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 44535120453701) (lf 846773495559323696) (lf 44535120453701) (lf 44535120453701)) (lf 16980549845) (lf 963880284506996808))) (node (node (node (lf 927837191354318991) (lf 9150359765465805717532) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3288719401) (lf 8191093036038052151308) (lf 3288719401) (lf 3288719401)) (lf 14430052505) (lf 3490073)) (node (node (lf 102815008792731) (lf 9372062987713613070400) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416622745) (lf 8117450176030667472910) (lf 12416622745) (lf 12416622745)) (lf 9371954918371161129118) (lf 3162463)) (node (node (lf 8191210140627843104918) (lf 846773490995847216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575599) (lf 8781496943784004911136) (lf 12953575599) (lf 12953575599)) (lf 16913301676) (lf 1135014319085289502)) (node (node (lf 10920724715757726105608) (lf 8191075019440519381000) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1679555) (lf 990888683635441712) (lf 1679555) (lf 1679555)) (lf 1693419988264583224) (lf 1035951072684589152)))) (node (node (node (node (lf 565257) (lf 1134992877669023772) (lf 565257) (lf 565257)) (node (lf 12483674284) (lf 7305793433487435923464) (lf 12483674284) (lf 12483674284)) (node (lf 6375989263) (lf 8117459212916736180292) (lf 6375989263) (lf 6375989263)) (lf 16980549853)) (node (node (lf 10403111059) (lf 6641602572536254922782) (lf 10403111059) (lf 10403111059)) (node (lf 1466531) (lf 8781532961585907662860) (lf 1466531) (lf 1466531)) (lf 6376087579) (lf 3309873)) (node (node (lf 10805813403) (lf 806229005090111500) (lf 10805813403) (lf 10805813403)) (node (lf 1548349) (lf 8117288053041151606810) (lf 1548349) (lf 1548349)) (lf 15504023779) (lf 3408249)) (node (node (lf 123705863938193) (lf 135802974240838) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115288670369) (lf 7231916400593078714404) (lf 106115288670369) (lf 106115288670369)) (lf 1007733) (lf 1116999921649516590))) (node (node (node (lf 84122371432583) (lf 864793392700719162) (lf 84122371432583) (lf 84122371432583)) (node (lf 12684992653) (lf 990866693402886152) (lf 12684992653) (lf 12684992653)) (node (lf 1531287651155091538) (lf 108860241739846) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 8658083961)) (node (node (lf 10268893319) (lf 6862999537914772619308) (lf 10268893319) (lf 10268893319)) (node (lf 93696104730989123072213014) (lf 7305604285601620901902) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 12839492374438441861148) (lf 3195197)) (node (node (lf 14832607389) (lf 1112510063635562508) (lf 14832607389) (lf 14832607389)) (node (lf 95509714830349899919622172) (lf 8117450182627737239578) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 1892455) (lf 107213927612460)) (node (node (lf 55528894308389) (lf 630578719991365640) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026932878649893058) (lf 999889283538616356) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 8121131109) (lf 1116999922454822970))) (node (node (node (lf 112161729937549) (lf 7379508360984463310872) (lf 112161729937549) (lf 112161729937549)) (node (lf 105015240155279) (lf 6051252709085342334988) (lf 105015240155279) (lf 105015240155279)) (lf 14430134471) (lf 3195149)) (node (node (lf 12416393353) (lf 9371846805035894243374) (lf 12416393353) (lf 12416393353)) (node (lf 4362543157) (lf 7231916388498450808846) (lf 4362543157) (lf 4362543157)) (lf 69825498701855) (lf 3244369)) (node (node (lf 88521357582479) (lf 1112510064977739808) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100905971885) (lf 738678308409212960) (lf 139100905971885) (lf 139100905971885)) (lf 16711753897) (lf 1135014318682636312)) (node (node (lf 11745435815) (lf 6936669400828223897608) (lf 11745435815) (lf 11745435815)) (node (lf 1477224663142137864) (lf 8191237171017337569328) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 16443416757) (lf 1117002671837872200))) (node (node (node (lf 97316511015053) (lf 9297942725255005323292) (lf 97316511015053) (lf 97316511015053)) (node (lf 4362477609) (lf 7231916387398939181068) (lf 4362477609) (lf 4362477609)) (lf 15101239449) (lf 3277083)) (node (node (lf 981871590655615122) (lf 9371972920119112007752) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16711688377) (lf 8117459183229922230286) (lf 16711688377) (lf 16711688377)) (lf 53332690051153) (lf 3342687)) (node (node (lf 1318945) (lf 1112496871911751728) (lf 1318945) (lf 1318945)) (node (lf 12819325087) (lf 8191237162221244547104) (lf 12819325087) (lf 12819325087)) (lf 8523735147) (lf 878307491728326696)) (node (node (lf 11879653543) (lf 7231862342004387381256) (lf 11879653543) (lf 11879653543)) (node (lf 1794243) (lf 7305793462074738245692) (lf 1794243) (lf 1794243)) (lf 2056315) (lf 1117018065000661092)))) (node (node (node (node (lf 9597689991) (lf 864777999537930270) (lf 9597689991) (lf 9597689991)) (node (lf 33538393350181) (lf 8781532959386884407304) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893165199) (lf 999906875724660804) (lf 13893165199) (lf 13893165199)) (lf 2089087)) (node (node (lf 12147990681) (lf 8264916051025648255006) (lf 12147990681) (lf 12147990681)) (node (lf 93091568025198314593337380) (lf 891789700623810572) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 14832853147) (lf 3506485)) (node (node (lf 10537361549) (lf 1112479277309526028) (lf 10537361549) (lf 10537361549)) (node (lf 33539064504365) (lf 738675006653104154) (lf 33539064504365) (lf 33539064504365)) (lf 1603345245797105732) (lf 3506553)) (node (node (lf 123708011454617) (lf 12013535312) (lf 123708011454617) (lf 123708011454617)) (node (lf 869299194305052832) (lf 8191147092427720228900) (lf 869299194305052832) (lf 869299194305052832)) (lf 1007699) (lf 900827139937992756))) (node (node (node (lf 110512261177481) (lf 1116998270368809024) (lf 110512261177481) (lf 110512261177481)) (node (lf 12685025453) (lf 6936615359831718608908) (lf 12685025453) (lf 12685025453)) (node (lf 14295916741) (lf 999920069864292432) (lf 14295916741) (lf 14295916741)) (lf 70927023611969)) (node (node (lf 14429708439) (lf 9297996777246626889772) (lf 14429708439) (lf 14429708439)) (node (lf 1515671) (lf 6493974567954688507918) (lf 1515671) (lf 1515671)) (lf 139103322218709) (lf 3375425)) (node (node (lf 18144022454287) (lf 1112477078420455438) (lf 18144022454287) (lf 18144022454287)) (node (lf 106115557187741) (lf 990876586591518746) (lf 106115557187741) (lf 106115557187741)) (lf 15504007367) (lf 109964250185800)) (node (node (lf 125906229436579) (lf 630578723212591112) (lf 125906229436579) (lf 125906229436579)) (node (lf 1468220762757857351) (lf 8781641061171104284708) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 8389566549) (lf 954870336271843392))) (node (node (node (lf 148437157003279) (lf 8264852999531353325596) (lf 148437157003279) (lf 148437157003279)) (node (lf 12819226767) (lf 8117288045344570212364) (lf 12819226767) (lf 12819226767)) (lf 9076798001593970114710) (lf 3211535)) (node (node (lf 12416458905) (lf 9298023803242437673012) (lf 12416458905) (lf 12416458905)) (node (lf 4362543145) (lf 8781442890692871716878) (lf 4362543145) (lf 4362543145)) (lf 105785658228184424664121374) (lf 3359063)) (node (node (lf 122608365609119) (lf 98417029152800) (lf 122608365609119) (lf 122608365609119)) (node (lf 1564735) (lf 792721500716531744) (lf 1564735) (lf 1564735)) (lf 136354878521512) (lf 1008913529384468508)) (node (node (lf 11745419399) (lf 8781343808202534502408) (lf 11745419399) (lf 11745419399)) (node (lf 13490512009) (lf 8117459201921619902512) (lf 13490512009) (lf 13490512009)) (lf 974935) (lf 1117009268907638868))) (node (node (node (lf 88520417976457) (lf 9150422815860589019164) (lf 88520417976457) (lf 88520417976457)) (node (lf 106114751783057) (lf 8781442889593360089100) (lf 106114751783057) (lf 106114751783057)) (lf 15101141145) (lf 3359007)) (node (node (lf 1286173) (lf 9372081019704308629600) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 990869989521752078) (lf 1531963) (lf 1531963)) (lf 53332689952801) (lf 3506533)) (node (node (lf 53328528777241) (lf 999897535378866224) (lf 53328528777241) (lf 53328528777241)) (node (lf 17114325151) (lf 8781541979780278698016) (lf 17114325151) (lf 17114325151)) (lf 8523735087) (lf 1135014319756378152)) (node (node (lf 101716168319113) (lf 738665114269679624) (lf 101716168319113) (lf 101716168319113)) (node (lf 13758931085) (lf 8781532987974186729532) (lf 13758931085) (lf 13758931085)) (lf 16980599003) (lf 1135033563021803622))))) (node (node (node (node (node (lf 1597575) (lf 810731505474502680) (lf 1597575) (lf 1597575)) (node (lf 12416524425) (lf 792708309798223880) (lf 12416524425) (lf 12416524425)) (node (lf 5436465223) (lf 990895278289190972) (lf 5436465223) (lf 5436465223)) (lf 1144052860663316666)) (node (node (lf 792713258540826760) (lf 8265105201110486532124) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 797232803100295312) (lf 8191201122429109239820) (lf 797232803100295312) (lf 797232803100295312)) (lf 1117010369560772760) (lf 3277089)) (node (node (lf 51129237069837) (lf 891811141637423112) (lf 51129237069837) (lf 51129237069837)) (node (lf 105016045559963) (lf 990869991937769486) (lf 105016045559963) (lf 105016045559963)) (lf 70925010214945) (lf 3539303)) (node (node (lf 88521357631633) (lf 1112510066856788028) (lf 88521357631633) (lf 88521357631633)) (node (lf 70922862469153) (lf 8191345248612301635616) (lf 70922862469153) (lf 70922862469153)) (lf 131407076245678) (lf 1008913530458210348))) (node (node (node (lf 11208351879) (lf 837768496401563700) (lf 11208351879) (lf 11208351879)) (node (lf 11879686309) (lf 891787501600555016) (lf 11879686309) (lf 11879686309)) (node (lf 6510223433) (lf 990899678751719492) (lf 6510223433) (lf 6510223433)) (lf 1148555360443678942)) (node (node (lf 116560313417874) (lf 8265006123018195828766) (lf 116560313417874) (lf 116560313417874)) (node (lf 12416622757) (lf 8191345237617185357836) (lf 12416622757) (lf 12416622757)) (lf 16846119067) (lf 3522871)) (node (node (lf 121508719730843) (lf 891811141905858572) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860061) (lf 792718205402873882) (lf 68723570860061) (lf 68723570860061)) (lf 15369789605) (lf 3441021)) (node (node (lf 1351843) (lf 5239505895649074839560) (lf 1351843) (lf 1351843)) (node (lf 1728707) (lf 8117450188125295378468) (lf 1728707) (lf 1728707)) (lf 2056439) (lf 1135014320561684532))) (node (node (node (lf 900812294652559497) (lf 1135023663994601556) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1433647) (lf 5903651734897633214476) (lf 1433647) (lf 1433647)) (node (lf 2007253) (lf 130850474541136) (lf 2007253) (lf 2007253)) (lf 8658034785)) (node (node (lf 1261038684137005078) (lf 9298023798844391161900) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1564839) (lf 6493992582353198022670) (lf 1564839) (lf 1564839)) (lf 9298167940976811344028) (lf 3162439)) (node (node (lf 17044242358287) (lf 806241101060374560) (lf 17044242358287) (lf 17044242358287)) (node (lf 106115557138605) (lf 8781650062872800903194) (lf 106115557138605) (lf 106115557138605)) (lf 15504023721) (lf 126456924602470)) (node (node (lf 1026915284316102818) (lf 639585919246123016) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8486466154191170060422) (lf 8117414165925346115632) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16712114405) (lf 1116999922857476160))) (node (node (node (lf 783713206245908614) (lf 7822194192156302082076) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8781505959783715618958) (lf 7305649320498383061004) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 16711950551) (lf 3408153)) (node (node (lf 10404369013426501156891) (lf 9150593972437638709312) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8120639513) (lf 8781496933888400261134) (lf 8120639513) (lf 8120639513)) (lf 9371954918371161194702) (lf 3195229)) (node (node (lf 122608365592719) (lf 135800692539428) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341883) (lf 846764696245076000) (lf 8523341883) (lf 8523341883)) (lf 15369609389) (lf 963877533244899358)) (node (node (lf 26940786647049) (lf 7231844327605877866504) (lf 26940786647049) (lf 26940786647049)) (node (lf 1646729) (lf 999895880608383024) (lf 1646729) (lf 1646729)) (lf 2039929) (lf 1135024766928781398)))) (node (node (node (node (lf 106663500726406) (lf 864776900026302492) (lf 106663500726406) (lf 106663500726406)) (node (lf 12550791331) (lf 8191201120230085984264) (lf 12550791331) (lf 12550791331)) (node (lf 6375989319) (lf 999902479959965756) (lf 6375989319) (lf 6375989319)) (lf 14020102025499227619388)) (node (node (lf 1237139) (lf 9298185919634883772444) (lf 1237139) (lf 1237139)) (node (lf 483379) (lf 882782498147827724) (lf 483379) (lf 483379)) (lf 6376104027) (lf 3457321)) (node (node (lf 51131384602653) (lf 1112519958971924488) (lf 51131384602653) (lf 51131384602653)) (node (lf 12819325083) (lf 6936696432321592819738) (lf 12819325083) (lf 12819325083)) (lf 15101304993) (lf 3539315)) (node (node (lf 123708011454623) (lf 107764153057348) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691323553) (lf 999887086797176864) (lf 106115691323553) (lf 106115691323553)) (lf 7449747505) (lf 1144021519279570988))) (node (node (node (lf 7305658333200028598407) (lf 1008905282241953844) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12684992677) (lf 74775381278728) (lf 12684992677) (lf 12684992677)) (node (lf 1744981) (lf 990900775847329862) (lf 1744981) (lf 1744981)) (lf 9408965512754617893054)) (node (node (lf 5838675991) (lf 9371846801737359360040) (lf 5838675991) (lf 5838675991)) (node (lf 466967) (lf 999876091680899084) (lf 466967) (lf 466967)) (lf 68725987057693) (lf 3506491)) (node (node (lf 121506840682637) (lf 76973800554508) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570745373) (lf 8191201130125690634266) (lf 68723570745373) (lf 68723570745373)) (lf 1876133) (lf 107212853870620)) (node (node (lf 1351717) (lf 6493884492663606050824) (lf 1351717) (lf 1351717)) (node (lf 6778691653) (lf 8781541981979301953572) (lf 6778691653) (lf 6778691653)) (lf 1859763) (lf 963877535123947578))) (node (node (node (lf 112711552966797) (lf 1135043455203901560) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702671) (lf 693631313797922828) (lf 11879702671) (lf 11879702671)) (lf 12618104419007622332438) (lf 3547567)) (node (node (lf 1253527) (lf 8265105209906579554348) (lf 1253527) (lf 1253527)) (node (lf 2023591) (lf 738668409583337486) (lf 2023591) (lf 2023591)) (lf 1826911) (lf 3195211)) (node (node (lf 88521357615247) (lf 1112496870838009888) (lf 88521357615247) (lf 88521357615247)) (node (lf 139101174472877) (lf 738678305187987488) (lf 139101174472877) (lf 139101174472877)) (lf 16711983305) (lf 878307490654584856)) (node (node (lf 3154452519) (lf 639585922467348488) (lf 3154452519) (lf 3154452519)) (node (lf 40136939708425) (lf 7305793455477668479024) (lf 40136939708425) (lf 40136939708425)) (lf 16980549813) (lf 1008916280780783688))) (node (node (node (lf 927837191354310790) (lf 9297933718055750565916) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 4362477615) (lf 8781388846397831544844) (lf 4362477615) (lf 4362477615)) (lf 16711868569) (lf 3522841)) (node (node (lf 120407194837147) (lf 9371900862525073948744) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622837) (lf 8781532962685419290638) (lf 16711622837) (lf 16711622837)) (lf 9371954918370892693662) (lf 3211615)) (node (node (lf 8191210140627843104910) (lf 846775148047990832) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575583) (lf 846764699466301472) (lf 12953575583) (lf 12953575583)) (lf 15302492332) (lf 1144021518340046878)) (node (node (lf 10920724719606218145800) (lf 8781370829800298774536) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1794253) (lf 8781650074967428808752) (lf 1794253) (lf 1794253)) (lf 1693423836756623416) (lf 1117015865977405536)))) (node (node (node (node (lf 303117) (lf 1144000076923781148) (lf 303117) (lf 303117)) (node (lf 12483657890) (lf 882780299124572168) (lf 12483657890) (lf 12483657890)) (node (lf 7449731087) (lf 8781541999571487998020) (lf 7449731087) (lf 7449731087)) (lf 16980549821)) (node (node (lf 14161240211) (lf 6862963501421172195358) (lf 14161240211) (lf 14161240211)) (node (lf 1466515) (lf 882782501369053196) (lf 1466515) (lf 1466515)) (lf 14967087323) (lf 3375413)) (node (node (lf 88521223397517) (lf 1112473779751305228) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738222026805) (lf 720660611364814874) (lf 35738222026805) (lf 35738222026805)) (lf 15504007331) (lf 3424633)) (node (node (lf 123708011454621) (lf 1071965574978715718) (lf 123708011454621) (lf 123708011454621)) (node (lf 7121298999747529801888) (lf 7305703376888051138596) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 958563) (lf 1135014320159031342))) (node (node (node (lf 110510650499207) (lf 1008908580776837178) (lf 110510650499207) (lf 110510650499207)) (node (lf 1548461) (lf 8781650052977196253192) (lf 1548461) (lf 1548461)) (node (lf 14832804051) (lf 8191345269503022563398) (lf 14832804051) (lf 14832804051)) (lf 70927023808577)) (node (node (lf 10671546515) (lf 7084360466799689891884) (lf 10671546515) (lf 10671546515)) (node (lf 1515699) (lf 693632413309550606) (lf 1515699) (lf 1515699)) (lf 12839492372788973043740) (lf 3309885)) (node (node (lf 121508719730829) (lf 1071955127001006092) (lf 121508719730829) (lf 121508719730829)) (node (lf 95509714830349899516968988) (lf 8781532969282489057306) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 13208400242012121219110) (lf 107214061830190)) (node (node (lf 55528894341157) (lf 8117197971152999383048) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026937276964839618) (lf 1071946878650286116) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 8121131093) (lf 1135014320964337722))) (node (node (node (lf 918828892453732493) (lf 9371846792941266337816) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 131403519221903) (lf 6936696424625011425292) (lf 131403519221903) (lf 131403519221903)) (lf 14967038151) (lf 3260685)) (node (node (lf 1253513) (lf 9371954891426951331886) (lf 1253513) (lf 1253513)) (node (lf 3825639465) (lf 7305703364793423233038) (lf 3825639465) (lf 3825639465)) (lf 69825364418591) (lf 3342673)) (node (node (lf 122606352326807) (lf 1071944679626792992) (lf 122606352326807) (lf 122606352326807)) (node (lf 139100905971869) (lf 6936768493214165762080) (lf 139100905971869) (lf 139100905971869)) (lf 136354878750920) (lf 1144021517937393688)) (node (node (lf 15503532199) (lf 693629114774667272) (lf 15503532199) (lf 15503532199)) (node (lf 13490512069) (lf 8781532981377116962864) (lf 13490512069) (lf 13490512069)) (lf 991351) (lf 1135017070347386952))) (node (node (node (lf 88520417992841) (lf 7822257242551085383708) (lf 88520417992841) (lf 88520417992841)) (node (lf 11215908654132681343016) (lf 7305703363693911605260) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 16711852233) (lf 3326235)) (node (node (lf 981886983952629915) (lf 9371981927318366765128) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12416524441) (lf 8191246159524894654478) (lf 12416524441) (lf 12416524441)) (lf 70925010329693) (lf 3514795)) (node (node (lf 18144022470681) (lf 891811144321777712) (lf 18144022470681) (lf 18144022470681)) (node (lf 17114325179) (lf 8781532972581023940640) (lf 17114325179) (lf 17114325179)) (lf 7449960495) (lf 1008913530189774888)) (node (node (lf 11342766217) (lf 7305649318299359805448) (lf 11342766217) (lf 11342766217)) (node (lf 119860593524930) (lf 882808886426894396) (lf 119860593524930) (lf 119860593524930)) (lf 8389615675) (lf 1135032463510175844)))) (node (node (node (node (lf 10134560903) (lf 1008893187614048286) (lf 10134560903) (lf 10134560903)) (node (lf 26941055082509) (lf 882780302345797640) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 1071964470836330564) (lf 16040845519) (lf 16040845519)) (lf 70927023726687)) (node (node (lf 14295670937) (lf 8486276979910565527582) (lf 14295670937) (lf 14295670937)) (node (lf 11363716799950966136882) (lf 990868890010124300) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 14967070931) (lf 3522869)) (node (node (lf 12684861595) (lf 806241099718197260) (lf 12684861595) (lf 12684861595)) (node (lf 33539064504349) (lf 8781388854094412939290) (lf 33539064504349) (lf 33539064504349)) (lf 1603345245797105700) (lf 3539321)) (node (node (lf 123708011454609) (lf 16576938064) (lf 123708011454609) (lf 123708011454609)) (node (lf 869299194036617376) (lf 792723702961012772) (lf 869299194036617376) (lf 869299194036617376)) (lf 111830139851395718072385586) (lf 954870335466537012))) (node (node (node (lf 756688309946753158) (lf 1135012668878323776) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 11879686285) (lf 7231763265011608305676) (lf 11879686285) (lf 11879686285)) (node (lf 14832804037) (lf 1071977664975962192) (lf 14832804037) (lf 14832804037)) (lf 8658067577)) (node (node (lf 14429642887) (lf 7379562415175108132908) (lf 14429642887) (lf 14429642887)) (node (lf 2023609) (lf 7231844330904412749838) (lf 2023609) (lf 2023609)) (lf 139103322218653) (lf 3408193)) (node (node (lf 52229017165851) (lf 806234502782550030) (lf 52229017165851) (lf 52229017165851)) (node (lf 139101174472891) (lf 999883785980477466) (lf 139101174472891) (lf 139101174472891)) (lf 16040911047) (lf 116561319952468)) (node (node (lf 99517413531813) (lf 5682236760618164142088) (lf 99517413531813) (lf 99517413531813)) (node (lf 1468229558850879559) (lf 990882086565675044) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 8389566517) (lf 963877535526600768))) (node (node (node (lf 148439304486927) (lf 9371657643955939688476) (lf 148439304486927) (lf 148439304486927)) (node (lf 16040583343) (lf 8781370831999322030092) (lf 16040583343) (lf 16040583343)) (lf 15101255893) (lf 3244303)) (node (node (lf 12416393353) (lf 9371846808334429126708) (lf 12416393353) (lf 12416393353)) (node (lf 4362543129) (lf 792711608333107214) (lf 4362543129) (lf 4362543129)) (lf 123710025195735) (lf 3424599)) (node (node (lf 87421577519247) (lf 882803944261713956) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592315) (lf 8117360113933724549152) (lf 4362592315) (lf 4362592315)) (lf 136354744303784) (lf 1116999920441557020)) (node (node (lf 15503581351) (lf 693629117995892744) (lf 15503581351) (lf 15503581351)) (node (lf 13490512009) (lf 8191246178216592326704) (lf 13490512009) (lf 13490512009)) (lf 2040055) (lf 1135023667417153620))) (node (node (node (lf 97316510998665) (lf 8265006121918684200988) (lf 97316510998665) (lf 97316510998665)) (node (lf 106114751766697) (lf 792710508821479436) (lf 106114751766697) (lf 106114751766697)) (lf 16711950489) (lf 3408159)) (node (node (lf 18143888236557) (lf 1112466082901360648) (lf 18143888236557) (lf 18143888236557)) (node (lf 11585104751533025091634) (lf 999877188910710798) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 70925010329633) (lf 3539301)) (node (node (lf 10625756950164884652056) (lf 1071955129416925232) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1581121) (lf 990879885126402080) (lf 1581121) (lf 1581121)) (lf 69826438291503) (lf 1144021519011135528)) (node (node (lf 12416524453) (lf 6936768480020026228744) (lf 12416524453) (lf 12416524453)) (node (lf 1810637) (lf 882808889648119868) (lf 1810637) (lf 1810637)) (lf 16980598971) (lf 1144040762276560998))))) (node (node (node (node (node (lf 1335443) (lf 711654512695427100) (lf 1335443) (lf 1335443)) (node (lf 6789194545579406164104) (lf 7231970428395444469768) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 6376005711) (lf 999902477678149692) (lf 6376005711) (lf 6376005711)) (lf 2072701)) (node (node (lf 792721505079378060) (lf 9371909845535072895004) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 864788446912544912) (lf 8781496932788888633356) (lf 864788446912544912) (lf 864788446912544912)) (lf 1117015867253129368) (lf 3326241)) (node (node (lf 51131384569883) (lf 98415418146824) (lf 51131384569883) (lf 51131384569883)) (node (lf 12685107355) (lf 8781650056275731136526) (lf 12685107355) (lf 12685107355)) (lf 15101321437) (lf 3285391)) (node (node (lf 106113677910173) (lf 135802840023108) (lf 106113677910173) (lf 106113677910173)) (node (lf 96718788228421268288241712) (lf 8781641058972081029152) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 139654017433774) (lf 1026927928967725100))) (node (node (node (lf 13355835527) (lf 864790094165835828) (lf 13355835527) (lf 13355835527)) (node (lf 12685025453) (lf 990866690986868744) (lf 12685025453) (lf 12685025453)) (node (lf 1513262256791076936) (lf 8781650085962545086532) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 1148555360443678910)) (node (node (lf 116560313417880) (lf 9371846796239801221150) (lf 116560313417880) (lf 116560313417880)) (node (lf 12685058213) (lf 8781641047976964751372) (lf 12685058213) (lf 12685058213)) (lf 1810525) (lf 3359035)) (node (node (lf 10805813389) (lf 1112497969007476748) (lf 10805813389) (lf 10805813389)) (node (lf 68723839311925) (lf 7305757414586021543962) (lf 68723839311925) (lf 68723839311925)) (lf 15369789605) (lf 3359103)) (node (node (lf 15235063971) (lf 5682227753418909384712) (lf 15235063971) (lf 15235063971)) (node (lf 1859779) (lf 8781532974780047196196) (lf 1859779) (lf 1859779)) (lf 2056419) (lf 1144021519816441908))) (node (node (node (lf 1155085) (lf 1117015862554853472) (lf 1155085) (lf 1155085)) (node (lf 61026184060943) (lf 6051225687487578062860) (lf 61026184060943) (lf 61026184060943)) (node (lf 16443482325) (lf 999920072146010204) (lf 16443482325) (lf 16443482325)) (lf 8658034753)) (node (node (lf 1261038683667218440) (lf 9371810775139363586092) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1564823) (lf 6936714440123032567822) (lf 1564823) (lf 1564823)) (lf 9298167940976811278492) (lf 3227975)) (node (node (lf 52228882915343) (lf 846775146974248992) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557138589) (lf 1071941382300352538) (lf 106115557138589) (lf 106115557138589)) (lf 16711999689) (lf 136352529252472)) (node (node (lf 1026919682362613922) (lf 8117206978352254140424) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 8486466157489704943750) (lf 8191201142220318539824) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16712114357) (lf 1135014321366990912))) (node (node (node (lf 927828394321764486) (lf 8264916049926136627228) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1450033) (lf 738667310071709708) (lf 1450033) (lf 1450033)) (lf 15101255833) (lf 3424537)) (node (node (lf 1270064576834273307) (lf 9298167925027583557696) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12953526453) (lf 846754803861651470) (lf 12953526453) (lf 12953526453)) (lf 8265145767599913156766) (lf 3277149)) (node (node (lf 7010483411371519295630) (lf 999897534573559844) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228243487) (lf 8117414157129253093408) (lf 4228243487) (lf 4228243487)) (lf 16980222125) (lf 1008913529518686238)) (node (node (lf 31339370061833) (lf 720650712538939400) (lf 31339370061833) (lf 31339370061833)) (node (lf 181426532859982) (lf 96765613834288) (lf 181426532859982) (lf 181426532859982)) (lf 1693423836756623476) (lf 1144031966183538774)))) (node (node (node (node (lf 106505) (lf 954848892573876252) (lf 106505) (lf 106505)) (node (lf 102266259734690) (lf 8781496930589865377800) (lf 102266259734690) (lf 102266259734690)) (node (lf 5302181903) (lf 1071960073998024764) (lf 5302181903) (lf 5302181903)) (lf 16980599005)) (node (node (lf 1269907) (lf 9298275991627431346204) (lf 1269907) (lf 1269907)) (node (lf 1482931) (lf 8117450174931155845132) (lf 1482931) (lf 1482931)) (lf 8255152219) (lf 3391789)) (node (node (lf 51131384569869) (lf 806222408020246540) (lf 51131384569869) (lf 51131384569869)) (node (lf 16845856923) (lf 7231844337501482516506) (lf 16845856923) (lf 16845856923)) (lf 123709958095008) (lf 3252619)) (node (node (lf 88521223381137) (lf 135802840416324) (lf 88521223381137) (lf 88521223381137)) (node (lf 106115557171377) (lf 1071944680835235872) (lf 106115557171377) (lf 106115557171377)) (lf 8657707057) (lf 878307492130979886))) (node (node (node (lf 1122313) (lf 1116991673299042356) (lf 1122313) (lf 1122313)) (node (lf 11611185293) (lf 8191345235418162102280) (lf 11611185293) (lf 11611185293)) (node (lf 51132995625029) (lf 999907975236288582) (lf 51132995625029) (lf 51132995625029)) (lf 70927023841401)) (node (node (lf 5838725143) (lf 7084333445201925619756) (lf 5838725143) (lf 5838725143)) (node (lf 516119) (lf 1071933685718958092) (lf 516119) (lf 516119)) (lf 68725718556701) (lf 3522875)) (node (node (lf 12684861581) (lf 135799081926668) (lf 12684861581) (lf 12684861581)) (node (lf 95507501207548606221221916) (lf 846761400931418138) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 16443547813) (lf 107212988088350)) (node (node (lf 29140078370853) (lf 7231754255613330292744) (lf 29140078370853) (lf 29140078370853)) (node (lf 1459221260487163973) (lf 891802894763343908) (lf 1459221260487163973) (lf 1459221260487163973)) (lf 9224480056518695862450) (lf 1008913531397734458))) (node (node (node (lf 94568470151309) (lf 1144050654458658936) (lf 94568470151309) (lf 94568470151309)) (node (lf 16040468655) (lf 8117261023746805940236) (lf 16040468655) (lf 16040468655)) (lf 12618104422856248573974) (lf 3383707)) (node (node (lf 10805780617) (lf 9371909854331165917228) (lf 10805780617) (lf 10805780617)) (node (lf 9076653869361316282518) (lf 8781388847497343172622) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 69825498701911) (lf 3178833)) (node (node (lf 105014166282395) (lf 98417028759584) (lf 105014166282395) (lf 105014166282395)) (node (lf 139101174472861) (lf 8117306070738196004896) (lf 139101174472861) (lf 139101174472861)) (lf 16711983273) (lf 900827138058944536)) (node (node (lf 6912548903) (lf 5903651732698609958920) (lf 6912548903) (lf 6912548903)) (node (lf 44535120453641) (lf 882802289357127728) (lf 44535120453641) (lf 44535120453641)) (lf 16443547861) (lf 1026930679290298440))) (node (node (node (lf 79724190736521) (lf 9371720694350722990108) (lf 79724190736521) (lf 79724190736521)) (node (lf 3288703017) (lf 738667313292935180) (lf 3288703017) (lf 3288703017)) (lf 15101239497) (lf 3162395)) (node (node (lf 120409073901723) (lf 9371909869724328706120) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953526441) (lf 882783600880680974) (lf 12953526441) (lf 12953526441)) (lf 9371950412022486253726) (lf 3277151)) (node (node (lf 8191210140627843072142) (lf 846773494955343920) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114341567) (lf 882793493264105504) (lf 17114341567) (lf 17114341567)) (lf 16913105068) (lf 878296496611885096)) (node (node (lf 92919941079177) (lf 720650715760164872) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695939) (lf 999895882890199088) (lf 1695939) (lf 1695939)) (lf 2040053) (lf 1135030264486920288)))) (node (node (node (node (lf 565261) (lf 783713206245113886) (lf 565261) (lf 565261)) (node (lf 12483674274) (lf 8117450172732132589576) (lf 12483674274) (lf 12483674274)) (node (lf 14966972615) (lf 891820486949388356) (lf 14966972615) (lf 14966972615)) (lf 16980353213)) (node (node (lf 12147957907) (lf 7084324430306089467934) (lf 12147957907) (lf 12147957907)) (node (lf 1482805) (lf 891789697402585100) (lf 1482805) (lf 1482805)) (lf 14832853203) (lf 3391797)) (node (node (lf 103914654638235) (lf 1112477078286237708) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738222026797) (lf 6493992588950267789338) (lf 35738222026797) (lf 35738222026797)) (lf 1035953273856082082) (lf 3449251)) (node (node (lf 106113677861009) (lf 135804450734160) (lf 106113677861009) (lf 106113677861009)) (node (lf 869299194305118384) (lf 792723699739787300) (lf 869299194305118384) (lf 869299194305118384)) (lf 958547) (lf 1144021519413788718))) (node (node (node (lf 110511187370119) (lf 1008911879311720512) (lf 110511187370119) (lf 110511187370119)) (node (lf 1417357) (lf 1071931486695702536) (lf 1417357) (lf 1417357)) (node (lf 1745107) (lf 999907977518104646) (lf 1745107) (lf 1745107)) (lf 8658083937)) (node (node (lf 14429642899) (lf 9297969755648862617644) (lf 14429642899) (lf 14429642899)) (node (lf 1564857) (lf 8781343811501069385742) (lf 1564857) (lf 1564857)) (lf 12839492374438441811996) (lf 3326269)) (node (node (lf 8117414157133615939724) (lf 98415686975500) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557187765) (lf 882790197950447642) (lf 106115557187765) (lf 106115557187765)) (lf 13208400242012120989734) (lf 107214464483380)) (node (node (lf 99517145063587) (lf 8190984947447971807240) (lf 99517145063587) (lf 99517145063587)) (node (lf 1630279) (lf 90168544067620) (lf 1630279) (lf 1630279)) (lf 8121131061) (lf 1144021520219095098))) (node (node (node (lf 112161730035853) (lf 6420178592157042720796) (lf 112161730035853) (lf 112161730035853)) (node (lf 11745419407) (lf 7231844329804901122060) (lf 11745419407) (lf 11745419407)) (lf 14967038103) (lf 3293453)) (node (node (lf 1515673) (lf 7379562419573154644020) (lf 1515673) (lf 1515673)) (node (lf 3825639449) (lf 792711605111881742) (lf 3825639449) (lf 3825639449)) (lf 105785658228184424664186958) (lf 3424597)) (node (node (lf 105014166282383) (lf 1071955128343183392) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100905906333) (lf 7231916398394055458848) (lf 139100905906333) (lf 139100905906333)) (lf 136354878750888) (lf 878307490923020316)) (node (node (lf 11745419427) (lf 8117261021547782684680) (lf 11745419427) (lf 11745419427)) (node (lf 110514274869385) (lf 882802292578353200) (lf 110514274869385) (lf 110514274869385)) (lf 1040503) (lf 1144024269602144328))) (node (node (node (lf 97316511015049) (lf 8264979100320919928860) (lf 97316511015049) (lf 97316511015049)) (node (lf 106114751783085) (lf 792710505600253964) (lf 106114751783085) (lf 106114751783085)) (lf 16711852185) (lf 3391773)) (node (node (lf 981886983818403986) (lf 9372081006510169096264) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16711622825) (lf 8781541969884674048014) (lf 16711622825) (lf 16711622825)) (lf 53332690051105) (lf 3375461)) (node (node (lf 35736342749209) (lf 98418102501424) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819226783) (lf 882793496485330976) (lf 12819226783) (lf 12819226783)) (lf 8523735143) (lf 1026927928699289640)) (node (node (lf 97318121808009) (lf 738665111048454152) (lf 97318121808009) (lf 97318121808009)) (node (lf 14832738501) (lf 8117450201319434911804) (lf 14832738501) (lf 14832738501)) (lf 8523833403) (lf 1144039662764933220)))) (node (node (node (node (lf 11208302727) (lf 1144001176435408926) (lf 11208302727) (lf 11208302727)) (node (lf 33538393350157) (lf 891787498379329544) (lf 33538393350157) (lf 33538393350157)) (node (lf 14966972559) (lf 107760730112068) (lf 14966972559) (lf 14966972559)) (lf 115457138711704186634616894)) (node (node (lf 98966516727954) (lf 9297933719155262193694) (lf 98966516727954) (lf 98966516727954)) (node (lf 11363716797751741530148) (lf 999876089399083020) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 16846151899) (lf 3359031)) (node (node (lf 14832345243) (lf 1112492471449255948) (lf 14832345243) (lf 14832345243)) (node (lf 68723570860085) (lf 6936768489915630878746) (lf 68723570860085) (lf 68723570860085)) (lf 1603336999258325028) (lf 3187075)) (node (node (lf 8264866511433774596240) (lf 135804451029084) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 869298094524989600) (lf 7231970443788607258660) (lf 869298094524989600) (lf 869298094524989600)) (lf 2023669) (lf 1008913530995081268))) (node (node (node (lf 900803498022609030) (lf 1144019868133081152) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12684992677) (lf 639588118269378572) (lf 12684992677) (lf 12684992677)) (node (lf 16443482325) (lf 120954869743696) (lf 16443482325) (lf 16443482325)) (lf 70926889590881)) (node (node (lf 7895918115861830975622) (lf 7822284272944942678060) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564851) (lf 720654011073822734) (lf 1564851) (lf 1564851)) (lf 139103053717661) (lf 3440961)) (node (node (lf 52229017165847) (lf 806241099852414990) (lf 52229017165847) (lf 52229017165847)) (node (lf 103916399665325) (lf 1071941381092147226) (lf 103916399665325) (lf 103916399665325)) (lf 16040911015) (lf 117660831580246)) (node (node (lf 125906229469349) (lf 5903597689503081414664) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466157489772093634) (lf 1071946879858491428) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 7852564533) (lf 1008913531800387648))) (node (node (node (lf 148439304617999) (lf 6346436651858344083484) (lf 148439304617999) (lf 148439304617999)) (node (lf 16040452239) (lf 720652914783420428) (lf 16040452239) (lf 16040452239)) (lf 14430150857) (lf 3260687)) (node (node (lf 1269787) (lf 8265006138411358617658) (lf 1269787) (lf 1269787)) (node (lf 8120705081) (lf 7305757407988951777294) (lf 8120705081) (lf 8120705081)) (lf 140202833862871) (lf 3473751)) (node (node (lf 105014032031887) (lf 1112496871106445348) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592287) (lf 8781442900588476366880) (lf 4362592287) (lf 4362592287)) (lf 7449960547) (lf 1135014318951071772)) (node (node (lf 15503515783) (lf 6051252706886319079432) (lf 15503515783) (lf 15503515783)) (node (lf 1646789) (lf 8781541988576371720240) (lf 1646789) (lf 1646789)) (lf 2089207) (lf 1144030866671910996))) (node (node (node (lf 97317584773261) (lf 8265042150715703230492) (lf 97317584773261) (lf 97317584773261)) (node (lf 106114751766673) (lf 7231970430594467725324) (lf 106114751766673) (lf 106114751766673)) (lf 16711753881) (lf 3440927)) (node (node (lf 33537319477275) (lf 806241099449761800) (lf 33537319477275) (lf 33537319477275)) (node (lf 94905178124558541550665754) (lf 1071934784022380558) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 70925010313297) (lf 3359079)) (node (node (lf 10625756967207516225564) (lf 98418102894640) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738221944865) (lf 999887084515360800) (lf 35738221944865) (lf 35738221944865)) (lf 140203773452463) (lf 878297596391964716)) (node (node (lf 11342749833) (lf 7231916385199915925512) (lf 11342749833) (lf 11342749833)) (node (lf 14832738445) (lf 891816085681651772) (lf 14832738445) (lf 14832738445)) (lf 17114816731) (lf 1135043458626453624))))))
set_option maxRecDepth 524288 in
private def p20423 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34c603d8c749a5f14f41df4c5d883a3172696c443076134ae1f083b09a5300840064cf988aa0efa639c6e30961319e689803c98b308a40274c4f87f60142292c1a70a4931360898c788e53124407240e78922039a391c00f14111c8620c8cd08e3f092416745258a4a14e428b47178836009c0364715811e02820f0c53f03c11c3e0ff80428e1b14f41e1470b8836009c03346f98036319a37ac5b70e291bc62ec8c4c8c3f105c63945378bb214da29ac5d90a690c0614683008897176c22545ed8bb631622eac5d50bd917a62ea85e88bd717542f5444d8bb611322ebc5d70c3d0a66145829885370a2c14d429f85160a7a36bc35d189d1b062108cf88d5f1b04357466d8d8219b2365c7170d951a8638b86a08d731c5c36b46b78d721ada33ac6b90ce9198635c866087cf1c841f346d98dea1b62364c6f50d9119e637a86788dd71c8c37c46a98e461aa2347c7230d1d19de39186768cf71ca433d46b58de21ad2363c70f0d8d1a8e38f86a28d9b1c7c375459d8e1a1672365c70b0b390f9e36683e68d471b2c1f342b38d460aca350c6a1056531fe207805e98f7177c63f4c778bbe31da1e3c3a3078d0efe1d183be8c5b177c31646278bbe189a215c3a508550ec61d083b08c57177c31545418bc215021e2c3a307890f061d183c08a2f0e9c28b43b587420ed222dc5e308b52d9e2108b668e0f08c463d46ef8e0e1bba105c007041603da693c22518f5349601080cf07b600fa691c2250389126620c83f4892f126424b4cb387460f546594d2187d20fc4261425184a20b3a68fc225049a31ea68ec4211a3709542c24d1987420f7c6594ccf8842333a68bc0811a030f946804d158bfa0852689c01d1a25015611480549a27007c16743e387c627f2688c3a11965340606c82030089326e127821083fb07f41674b67804a09840344b2b85d2027a0aec15d059d125e24b85ae961b0f9401f4a83840a0b3a081c10302123402081ca5902062c42352c2b30d821a92338c7210ce1295652a8107021a2c4252acb7d01fe2cea524c00701451b9664d86e48a2715742ad85130a8104160828a55149204045414105820a03f40858b2a820b2d9c0828b0c8ca71c843294d0f874a0fd21d9c3a1076531561488c54968700040334a5196862a940838a509687040c0878b429a1b17fc3144b1384b60b3a52dc01b00790c4614883730621293e52d810901fe04345274a5b94b6043c0838a4494b7296c0818b129a170a441884d09834a0852152c2a5038533862838ce09a0f046c04780a49a0b000c0e24d0387022e0a680c0ff149933fe33786b099fb0e841f18cb299f7338c3684cd582c2335236ec7170db933e612f85868d0f1ae43434cf786fe05fa67ac49f07e933ce00483f499e30e9c2d74cef834a083a359c7210d6533b627a84b299d70bbc1cb44b5885a12d2674c4a101f1339e001806899cb08bc02b46858e0e1a12671c7210dc9338622084c299bf12542754cdd8036022a66dc01b00de019a66cc0af0d390e7e047839e99af006c03a806699ab023c25080f299a70ffc038812d00a1334629e8584999f09540344ccd81420d1c05146738e0e19ca665c1a50389332614a829300191a4e3788692998f100402b4cc5998607d41674cc3840a034c0214cb387ee32ca0abc3fd07e9054e0a98157059d31360e78c4c89db0fec02b44e989da0fc4274469f8bbe0dd434f46298bbe18a20b8c2bb056e05c2660c36f072d1af635e829c85ff0a3407082fe997f0a3417f4cbd85760adc0b347278e521c9a65dc493028e038a65cc2c7073932de0ca839a996b06441cd46c38e421b0a659c43d076132c61658166995f1b1c387865c995b1bac38f86ce995717646264ca981aa00fa353c7290d4d329e29185ae994b0d5c2b64c8f991e0a72651c0d9007d327621a85ae8e2b175416c8c9c8e13034404f46db86f2161234ec5d50b6a31642f587090db51936326869c853b0a2c14e46258bbe17e431247098e521c42346c7090d191afe35f87170e2932862e486188e331a343848718993f0b8c2ea828b0b6e06bc64ec5eb05361a5c389416d888202920b4c169058e05b264dc7210d05326622280a2992f173430c4c958b9a17e430c4c9386de0e72333c7170ccd324636f87038e121c0a647cc890189323633180c4991732043314c898d2e199235ec6bd0d2f1c8c34b469f8c0218a2327c64f0d3e0aca37fc7290dfd321e2d582ce8cd31a343848668920b0f9406c80428cd70f2c482464b8c9619aa642c2910bbe18042d742ab851e0aaa641c0d500850d861b085f505fb0a3417e4c818e521b6a63fc5f90c4d31f64d989af079626c263dc1a504210e7e24d80f287370e7c15b839a82a3054463cc08f01e531de1b7862898eb049c0284c7388aa0f02638c24118df10040294c6d858a0e5a227c5db089d31ae1ff813100a10f0e1d183c298d30fec0294c6780ce01a4020803f01760ddc17a81d498cb1954373c7070dcd318e0d585ae98c317ec30c4305893a16ba0a7c305029e03c262fc24700bd317625083f498b70bc41ce46c58e3e1b1262bc37b0bf2315a32cc71f0cb119be38f866e98b310a42254c578bbe138431441d58bc207541674c5586ea18041884c53884201b22bfc5df0afe07742a04c51840207cc1674c4f85a60c541c34c4d8a2214d22f3c5d50bcd) (ReplayFast.packedGroup 6 0x387608d805099f3105c67c4e1b8182060a67dccfb09652fd61148bf49c3303540224e178de6198402e4e15892204ec072405b827605fc340865900b5384e049814b01e538460868cf69c1f0a9c0e141ef804e1c320d1c1ef0346070a632c4b318ca0122706c52f0a4e16ba705c2d9053d1a9614683630d4933ce1838212861712941858cf29a1308c46844d0d87fa376c68683f49af714b420082410ad931be32c86c51af6017a5fac07300a60fa45fa48c3845231ba1c7c4910202038a156c52d0ad503261c78282818702bc2f6402b81920ab40614029805200aa1d8c3fb076122fe45f83ab118533ae1408cea8e3307a438c85ea886710a42194e0986da05ac15d83988783009c20d83c09a5f10646974e0785e20e62702c1b103660cd2679ccf301ed23161e88426917709fc1cd43f787ee0ed245cc40f077522de2058426916b04cc053413587fe04d402b416d851e0a540b648b39166231445b8315117522ce45988b9063e22d2459c319064e22ca701c40b00bd380614782950149097612c825d059d37fe3378cba892f148c24b40b7816e00326fec2930356125a6fdc43f092d37e620580609bef0fc46fac5e10bbe1602265c49109650f9e246840707cd131626283ed099537ce30e84da9be308dc10a46b78d6e1ba26f7c3cb1b9137b6151809e9bd70fb418380f7000e08526d8c08f060e03da644c4011b61179e14f8c89018d16ce2d985e69bd317e463bc4df18ed165e05682d7018a198c3328c810d2e112c2cb829c9aaf003466481d7059d17ee2fd83f487ab0f546ab4de787ba00843864de58796109a6f1c3a107ee0fd26f0c5b70bd5377e1b48d0a9bbb06541a383988c6b009c20d80688bd317342fe8d0b056e0dc438382aa8b6b16d431a85e8995b32b426b4ced8bf218a2347c48d19d9088e0f482230d1e1a2a6edc495083a0fd26dfc6070add31e634686988d7f36fc63c45e98bd21afc1c34dd98262015a6ebc11b18f1054608981509bab17742ab4dd3883e05640334dd18a0204ec2058d37084d373e33086d49b9701fc63a4d379a6e1b3a6e4c501084d1b4e36386d29b0f33ec25b4d5d89220f9a6a5c1591a951a4632c86909a9300040214d2b894205ba504c3fb1a551c8e39184010e46282407d8d489aa301bc673c40100a12c3606a8b0c95c317f46854a0995c228243918c0780de30162008d5c97eb01cc1148ce694132fd45044bff82c6019a5fac72316cb0fec6964b29881e0172570c72308022b845fa8b6516521c8c08d8d8696cb2ffc6038dcb1aa22d945ff8d97180d2ffe30f8bff081e37246028d511a6a2d926e6c3e50089372e32d8671197536e608d8db897eb34b4504cbf5002628226e4c72319c312540988ce09a5b0f7c6964db5888636d26e3c24700c11be61ed841b00421be230fc02107460f6c30f4dc587b21c326e1c0271b830e8c1ec861e86eb18041ba86269b7f0dcc07b4db980a236e402b4d9d828213dc6ce4dbd9a8e365c6ddc6610dd136e611480889b6f04ec02e4db587aa0ec26d9c22900ad36c603e8daf8452014a21ec3fb087a0f7c1d84dad8a0e13026ccc3fd0ad92a0e0fa8a8281bb03746cc407780ee36b2639c4911b4a13dc3378c729b5b09346ad4dab892a055a128c06704a201a26d4c3ab0f8109861308263059d2c4e12b8b129b4f058c0b282ce84a30ddc1284d4789ee351a357c11f011e03da0ddc1bb00191676357859c9b4b04f424980e282bf008c01282ce82bb057c0ae4da387f234aa69ac491027634d40714da1861a0c3c3134499874612626cfc13900b936766cb817d1b371a1432f471581aa1c526ccc0cb059d00ae01582ce9b2f104c0a0805c9b2b023c6c9c4411b230354050442b88a210aa691c1a51a45363e21c842a888f0ff43098447099135ce6b985ae9b1b084410a81d306e209926c5c4011a9136260388c749aa3354439184011b0f015c11b87229b0b10046724d49846e015a02ac40100fe0152540c53b0356145a391c7231502355c6a4472387ca1c8a6c1c249042106de047809f036e00322e9c09f0ba60282188c5fd062136061b5839699af056420f8cd682a701d42108b6702a6335a6bfc441014d35f604f80a10ba60aaa6bdc3bd048a14cc2c24d6f8a5a35ba6bcc5c30c313286650856e9aef129418780f69aeb08ac2b643b387f20eca6b0c4131ac135ce048842a9ae30ff46a0c2391a8132be1de8caf18fd35be2928d649adb09146b5c22b042135a624b83f49acf097c383451d8e021bac28e4d6587fa15a46b1c6131a1f183c24b8d0f0b5d339e1268ce7042132761fe85290a46125c26384c30c1e32726b0c14700b93556118856c9aa335446aa8d5f880234c26aec23700a5336e2108cda8e1b106438646f987861be41e04d5b8456080c1424d59846206940ff8d429aab35545fa80171501355e1fc8d2c9aab0fe469683e11aa1354e1158d3a87af0fe41eb83b38a620eca6a8c1270e45353e29883b499a310641278cd08e471c8c540462d86ea18043164ca78a52329a6a6c3e90ad90ace38182b298bf105462f4d4b883e13aa6a4c01717e9351e24684b09a8b0f246514d438a5a07126a0c52d0ad934fe1b88d0a9a57110c6954d3d8b96186269dc3f90a5615b269cc603062102e616780b5816a02e40064d378cb2017269ac6730cbe0172699c001007d)) (q (ReplayFast.packedGroup 6 0x88e0d882229cab345469f4d73852e2922264c3d91ca9111e1fe84470992183c6b94eef845615ba144c20304760a22605c4950256302a347c60b0d1d39562858e549ddb04f455a4eeb88122c1a774c1a9042d3b9e30584b69dcb044c04f4db1885a3642633c24b06051c7e2508db08197319c065871e9dc707e42968d229dc30ff46ba4b05960616245824edf8b1228ca6f9c4150926051c6f94edd82822ca2648cc911c8d3b6e112824b05093b661b785869c330f9470c4ed7927a31fc4b04c6f881e10746374ed58bc217742ad4ed38406174a768c24f050936b663f85791b593b3e62882849d9b37540e38eb9851e3ae2765c24f0b0d3b2664d800318a51c5e126871698673b2461983cd14593b261e583d114493b1e4c883cd120d1c6617187189d8b01e41268e509d87104c3514ccb844a332a0adc15b09cd0d061a082149d83177c2c14ea981a204ac2208ea91d793afe112821483fb03f409e81fc9cc713dc7314ebd8a1a11042624ebb81a2143409584c5034233840534eaf81a211047574e9781aa3a5a75cc2e7059d3ade1488293042d3ad620f815900d90aa622282a901453ace2048a349d63178c2ef84e89d5f04ac05045ed815a17b2754ce35014d10de21b8ea89d2f110474b46b78d6e0cd243fc10d10fd114622885ae9d5b04f424984da9d5716345a84ea9812210aa710c08d1c411b8635286e09cc3108412f86c11cc201b2753cb1304213a962c689ec8a6b13cc4f5451d8a22147429a435186a2071a387c3e50e1d024e049800c9d470a5414780a29d43032c04680a0916b2a0c74d40d381a60a8c45a40dd87ca037274fc01b1d39383e0d28e0e9d3b07fc74dc3e519053a66006808d162502fe065808d017d383e1168e0e854b04f474a41fb83f60a920e1c00703853a5e15388b49d2b03fc67b4e8588363a125a1c41f02c22d0c07c4e2b89223a52117cd0702360ffc24d8d771c5608ba74ac1010961048e1ff812284c7098c0b28c5283c306a40f041fd870a13f40bf41f183e207f26f5c49b099108ce00d8b0c824308cc0908deb00ad3a4e047811b0141395e2508e569d230db41ca4dfb8236393a263c4c71bf61312747c10902fd1abe24d86ae9d1b140c745c38302fd3a2600d8cc884a7094c035836d050d3a1e72b813697ff008c5ff425187da15ba012c02504a13a162f085e3004e0f1a741c491091a276252dc0cf14b5120e4f6858913dd115e27084e30905058e011816308ae023406680be971b13cc27f8b8c9d0308ec0ea4d6987fa35a273fc3e90add39f6248848d16790396249813d01c939ee126821299e709346794e79852a0a4407b4e7789f614146234e698b1e2842730c1390c36136a69fc2151a7e0842183c11d060d394620f815900d5391620f806c9c6f17441554e298bc602ec1674dd58bc2375270ac2e71c61382e29e8d1c8bcf151414145b585ae179a16fc2df0b6934d60808d349bdf17047224ded880a37ba639c10118e537860808e149bbb0b9c6ee46f585161bd2181c235060537661b68e509b5b103c1de4d958b6e382a2f4c3410bd1364e16c8de0885712742154d7787fe3762670c3491c6d0a260408391051133161b8826503e20712601c11f1b29174e0108c028af7105c1d18daa89b30dac13241d587fa38a20dbc48d09b1053e2bd84da829700841ed8c830746035404781130ba606dc04f8cc30556053c0ea8459029602fa0eac021198633140ea85e30789328e2ba8060981f13d46f940d781ae37b2606c24f19e51b6e36d85809817142426143079bd6023c6d883070ade15b46bb84a3042a17246314c0387b6320a5fec4431a9d0e7e08f839e979710141e783bc96db12546d6414f822e053a181c3030425037606e804295cf03546c94a89803601d46514a1195ce2a247348a111b46005c5fe4ae795ce39a41f28a1095cf30147348a1100f62db43918ae709f614046068c0b165f0ffc6704ae79cd22844391806f15ce102c7398b2f00f62db409d8bcb1a6e39825e5ce6914221c8c73b807d1796300c5048bfc980739a450883cb18060084386858d181d39de3918e69142228245fe83cb180639d60108b0c9ce7046c6c54e71882e0fd2737c3ed0ae1332e0fc8cca9cdb025c0064e6b880e13cc2134e699cbe004c5fe4e6788aa0f646974e65804e371272cc4071cb1398e24684b299e30e94678422f87fe3764098808f0936341c05084c90b9a0bac11782aa9cc3109c2058407080a2b9c6068dc31805335608d8cd49cbf14ac72ec4431cb9054625081509cbb0fe41da4d4f87f2353a72dc40b1a6e372269cc1271b1503be0778d389cb313ec2134e178282104c27b848d1c2d395e04780f89cab11542404e5388163722728c1891c0d393e04780f09c9b115c2734e4b849e349a724c5bf053939062df831b1c81041652781049c8f13440614e45895610ca721c1d10af232aa720c1b5053538fe05680c49c7b00c40f64e3b839a07a271cc5bd053938de1738e358b9a0aaa65fc5f5197d38ce1bc862a9c630db41cc4e2f85da171c1554e2d881e31ba715c353099138a630b856e9c4f1d040064cc185e6330270bce1709b11bce33086f285eb0bd41674e2586960e6a6c9cd491b25388e085804885430a840fd81c2826b08cc09a41238246015a710c2cf16260c0c1074db1823a36c270fc0270019) (q (ReplayFast.packedGroup 6 0x99c15f82b5072a205c2d682c10c0e158c2b3825f0a82198402486570d261ad413a858d03c619d44b48e050ab21f0401a88388cc319ac019858d1269159e335803304ce0a3c04388271072159c0248919121e06cc63f869104e9159e32b86510d261ad432c82751c0a3b5a25cc16d006620141bf82930522085c12283591a12099c15f82b5072a205c335828f124a258408480490cae1a4c13a858d03c6265412f80870d7a19842b1883882db00cc402837f06b2099c15f82b5072a19ac40c84b902da022a25cc41b07460a4414786bd104e20cc3858567063a0fd440584b901da04da40cc3a306b20a4c14882171a120afc15a839505820a3c04382650d7a209c41984190ac6159c18e83f51072202c25c813702da317407682071036198449e814112cd205e10c8358901308d41ac48058066163c4ad46d790ae012c40b46bd85220a3c4138833063e20f233ac90b03ca25a2335c293052237c2330c8210366209a1d8c4430761185e1fd8db48b5708a46bb45a3857e0b0c148829501e234ac73c403388ba00ca283c3d9005911761498291062f08ac10a42d388863a8a0bbc3d10cd504ce30384b2824b143c240403380660e8c6648945006605b447f812512f6101c09984f1004e24fc6cb86590d9e23144b88d2d001e0fec48e416d87460a4c14a8d28806725d401983cf079621f447f4033824a25ec4a2828f052a00cc47f816d12f239ac36b80d50da210b404f8ce301f6351a0b6c4410dad00ce092897b128a16ac15f82b505860a44017803312f21abc4a0816b027a11041ce897f0c5205b4045881b0c72207a0b6c1311c0100ce092897b006625141478e6b001e1b4448e8ce30ce23c544b6810d1cc6351c18f842d01ca341c4a04125806604cc2788945024a25e40b688ff05a625d420283cf02ee003c6e4891d0da21b5467186871e2a33544b68941021a124425884b3085a0c9c70d8ea285a725140b688ff024a25e418b8027127e0b4c148800f1cb6247409c813b1bf62502169c97f079233e429e82d2862f0e8c664416d9e3205b446f817700362ffc4b880171aa224720bbc405024a25e44a2893f1b921b54148829502ed0b7e2508b4282ef198433a838f1652250409c8ce882db04944bc8133128a16ac2d182bf056a0e744bf861f0dae25d4237844312e20f2c00b891d025e25b430c83830c16238a092c507026500ce18b897f057e0ad41ce8133128a0a441478033104a209c414835d070611ec237847912da2014415882f024a05dc16f850f1032115c418403380660afc15a839d02662514045816d0a0e3c544bc897f0b56168c147896d0c320e0c30588da82db022c287813102d90c5e01988ff02660f241e78975062e022404583c11b86117430b4317806623fc1e7897512fe0afc15a839d026625141478827070625b4092850f1cce0b4e2c4897c824b141c09282d2806725fc15f82b5073a251414788090066209c414838312da368c4b883cb12ea187c1698317024b049446c403390121af415f82b5073a04cc278894505260a3c14a88530066003446b802111be25d2429c8090d7a3a2404340338d7a0a4c147829500de003449f8021006625d4451885311bf0f2c43e48a38d7a0a4c14a800d004225d4205817700ba19643678de510fb368c4b84809826611bc36b461791fe0a3c1d8897107a2341c30b46d781aa3a8a35ec28f07460e843cd8975079625c230bc97b128a0afc161828f128205ac09e88a2806b00d4664431792f20a3c1488825026613c44a282bf056a25ec169848d0c2e341c48e810b101204741ca896d104e0c5c18c8c648c2f0a3c2378443105225c41e583d112ea23fc1fbc02119510b4e4bd8945057e0b0c147894102d604f440c4133857e0ad41ce894511be24741fb8f1712da3c6c09989790a02042c40882d310920d5c1acc29305220852169c28f105a0b4c148883506b2190c36b43598b7a1af2099c94507ee3c5c4b68291051e21f430b860702660d6230bc61710913c5e4a283f71e2e3c6e43e88369e33187c4ba4f17928a0e0c4bf48df87ee3012405c291051e202c404831510190fde1fb88df1e2b04bc789c243198d237e043891d0116006c5ff8f1291b3126c73c43f7928a0fdc43ec50512fd0fde4b682bf056a0e544a285ab0b460a44147897f0706236446f831d06360c7c43e88c111ce012c30c84bf0ac624741fb8f13802e25c2788c23b03f214b41568355039535a62948d689e1f0ae416283989e1b17442d74c43988613dc61f409588a6025277dc00f0026295a6c7cbf51aa63bec03b8d1f1b1e26bc00a89f29b1f005c03b8efb1b1e3c2e2c489ba892f14a424b4d8f9df6347c6c74efb97ea354c77d4f098b12309277dcefb0026003c783c58915293bee0098d531df53c062c48aa89b1f01dc78089f6812b02546c74f0589d61174277442b812a10aa25bc607096d36ae20f8daa81f30bec07c4f038b122872780c0191df72fd477d4eff942a003c5464efb9df62a3277ec1611cad3bee03b8e7b801e2852679c23b19e5313e08d8c4e97ff0e846644787845639ea3c0c78103661e1a48ac41f17fd244e48a8913059d3be61268d6a9cef140473b4c878a0630ea21cc5a5190d024621c809101413af609486171d793bde69580f6871f04ec1c74ef5880a3792779c1ab0a813bc66ab81db059d) (ReplayFast.packedGroup 6 0x20b61fe8856903b004c4fe452f8db633b2293c2311a1206942b6856f0a5e149c72a85fd19e216bc25183f4900b103c41c42f580de014a033c141106100fe210801b16ce00fc020880500ce0bd233ac69f0b0517de1278212899306f448744a181f6362a22ac1d304c9111621083f487f714046c38dc882570364220812b0cea122457381ff1c5d0f5e3018d3e870f13840b543658772288a194cd7b16a505f65f380cf86520f240be80cf17de2464492432997ce0ca45eb8b6502f90ca60be8d8b02fa0ca456e85ad16c224fc5f58501019e2fbc66a8b25020212441c38be11bda1b4467184b30c0e10041b2804b0add0e1e0678bef0652370c56e432982fa033c5f78329165e2faa194c38706522d821c3c17d019e2fbc2808e530da21b3c3388659071e2c942508dd7027222cc594891314090ca669c817c82b7115420b80d10a1610dc1ec8dc1099233e424384450a7617c42d78029093e056a0bec92114f904762208c0a819f17dc5f0893517d62f9c279817d15ba0ca40678b25028e047450288b310fd0476194811d16c217dc5f0807b1a49033e08e8b61065217dc5f080cf07da34c45028db5070d033e194811d16c205f456e893517d62f9c27985f717c2313409c80cf1a6228144598db517ad033e08e8b61189a04e4194817d15ba24d45f58be709e617dc5f083fb17ae22cc0678a0486530f5c53e411d82fa2b7449a8beb17ce13cc20385f717c213340b981410a1e0ca459288df14fa021c085800f1a6e20744088a051b9204740758021079228441cd8835007e20dc18a809b1059237e49a8beb17ce13cc0be8add099a05cc2878329164a237c086891c91bf24d45f58be709e605f456e84cd02e6143c1948b250236023c408808911be36c46a348df82e605f40448add02822f9c49a8beb09e6101c24685f717c21b8c32c86cd11be018426d8bf1048a186c20c8586865305040b984cd01be04046ff81690d021b8c40e885b02fe398c043804b025e226c1948a1082fb17dc5f083d714fa05f443fc61717ad05f61eb8a7d17ce17dc5f0893517d60a4c50284cd0b5a143c5b084f3080e0f4446286d10d9e1b5467186710d0e05f4592811b1e260f6443f8a1082fb1b34246817c852701bc14943d7801e28142fb8be1002e2f5c00a83d7173905f6080817d1cc524d62fb8be1126a32cc5eb4935802e24d249fc921126b29f435dc2371aed08be220822e8bef1aec1f285f68d7724d435d8bd6927b10042b6493587be17de4908a7d0bee24961d88bd68bef17dc49285f715ba248453e8be707961be45b08931824e339a492cadd17ce248453e83cb0df22d8403d86bb802628122fbc92114fa0d940378a0507620e1e0098bd686cb24846028a7c82fb04f407284db02fa05fc1b2831905ba0e1c35d86a70bed24864908da3001e2812490c01717ad237e32c8407091a01bc46f8adc92330f4448c8a04923b048450849198796244a21fc43f16d9244e30f8be0921f0ba471a48cf837a38ba466c899119a226c26a88d09133233c44c84cf1141233e26884d3119d1be672c8dcf1b2d04b609680888c6b009c31a8eb501150a4e14986f89217097c76448ff88823aea0f0c25903c1052e2808b8c819f033c0a546bf811e1afa2fbc3650bed0256251809491f3069475f40bf803a02fa475c07514b5239611c82ac91c700cc4a748df8282328c761446788ce13ba46dc13b11652366250813901e522ce2058d37118921f603f812718b1214e26883e09073161c2c082450a6632ba276c0451a6635f40de809e87c313b41f08da317f10f8641c801715090ece1f083b2907335ec41c42df85be1b4241ccba1107200645fc48399b4613b642984ed15c621f4542807310722f1a451c5231ad113b62768a8510fb003c5064857993a15b2276c4ed10a601fc5b48a0d047a215c3918cc7023635dc5968dd1181113b602c8853010a21f45fc823709d921f60098a0c84a7333c011825504a63b3a42bc72307a234ec5fc4853941a214c0078a8490a720e44618bc6907339a43914833870a2842418c4151b8d089e1138c0c86a30d440e2482f86e20852415c27905de3602261c49b023e130a414c6f309ad209e25083a31ce10b7e338838e8413107c0b082df041201aa412c01b1c89208609d8b289033069474c41eb853631e40f5421d9032087c10e8b9e90332f041108b92901739fc2c340b38166202c472863911f1205e10d88b2901718dc32488ea8167191c322863311d102c615381c880cf02c40598066900b01a41bb80668bef17dc17e44ed98d213b4385c12701111af61b786af86d218121e1c02708360f0a33ac12b01a235fa067c28f052a033c77244b985223424335895d002a2482169c4b905a619d433589208ceb12e416982911a1219d2348c28f052a1c2233ac01512b919861ec853d0ab516b62008d8885270a4c14a83a31c3d159e1fe8dda897319ac1488d09002e006448c42d380660344169411785220a5408b43f9848a3ada161c2651d6d045e08b80f080672024019416d8842314c66e806a806b0fe42958568806700cc73488050cd60b0415f82b505860a4401a810901fe043448986af126100d6019880506fe0a4c148821704ce0afc15a83950cd600d435e808704be00cc2c7858d134100d625c816d006620141bf82930522085c12283591a12)))) (q (q (ReplayFast.packedGroup 6 0x6da142c381070a251a05dc4e306f602ec31485a908b508e61b380ab0c9d025e27f850316dd00961758025012e08e4142819705920e7211cc09704f608e204bc2ff058a025c01283470692034404e809b0606177c4a9899f132e141442388490c5e212a181c025050b0d1419b8303050a3ae217fc2c505fd0b8e3028cf0858b00941a4834503360bac17181d504a239fc19b82c5073a09e410942e388f60bac0cd80251daa0b8c0128349068a0e2475c83df0956025c2ad43e386d609ec1ce4097812e08e60128345066e084a04bc02506920d142ee809707be0bac1b582391aad0f7e1f5856e829313d40a443b5815e13440a4867f0cfa1b74354844b0b3606e2162c36d06de0b12181c1a904290bfe01283470692027426242e3850a0e72162c4670a1d0a161b583028137026c171424987d615c2119c19b0739077639a826b0e6106e61b182fe834f1d6400641898e46281c1e78bf282cf001c10b415d880215a2095c1a70b5d009601280d10735026e07d843d046500de1f483ed09d500b652883e0804b0bac2e8815d07d6025c23f8025025600b413c81670aad00b601682c507cd00b61fb802d04fa084a016c63f02ba0fa42c380970ba20fac1758025025611fc73685570a2a0f642a0402587ee23e40ee85d1006e11fc38c809b005a009413383f7013a0bac71b82ab19c203442cf85b10472092413f81b9031201cc283424981a206e417582ab0b3e08e42e8803702ba0fa46ec806b0a0d08e61b581db1d71077600183f709d906262628dd908d60344703836f0e1a1474409860d0312077443b832310cd0626447886d10e606c40c441dd89d20f7c2b084a903b907061248ee882bb027417581c11c6e0ed46708e2f0136057401285d11bb211ec23580d11c0e0dbc40783df09d22ab400b8c2883830fdc40883e683730b14703415d80a209fc02b402d87ee026c6ec8e4e804b0094175802d0a5a38da027c1011561009601280fb0ba20fdc04e82eb051e0a040fc890f055611ec2cf84c5009e1b2c628402d8ba200b423f8556805b375401280fb0ba20fdc0b38285032e00e41ec81b902ba015c03983e907d612ac31f802d0b0e3bcc736415d812e03ec175828f020a020c72780f702ba0fcc25541b9832e0bac2e8803908f6009407d809d1a4213143928e35010634146ec806c804b034407d83f7004a0fb40dc809701ed06e60dc8229020906e601283eb07d209dc13e827f01f6174404e82eb0e32131471a81c1037239b401b847f07b2155c2558ecd005a0db4035402584fe03ec11c802500a2041411c80fb0ba2027423d84c4804b03ec04e8deb01f60fdc175828f012e014436583e3004a3ae211cc2eb047238d238cc47b0ba106260e68718804b393c07b8189004a03c2409c86510ea0c8c441410382061c8a392cc6b04fe35da2e8c7250ba2171c2e6855d04fa15aa392c0d10e4920461b5822519dd203e40786410c62222a407c88f0c8a2222392c2eb101e381c1b583f705561c9476d480f9c0e0dac1fb82eb055609f4677402587e20092392c27f19dd03c61b680f08e1b13a41ef83e08c7f177c1b78eb883bb18fc623416786d617840ee8eb881e303c40b346cb86da0e3472781048c1b183443088630646217a306c4e914a2233419683211155158627483df10d621ec19183e081e33bdc078451d949e223443c832310d112ae0ec84aa89db09e410b44b18016085a255c1df1cd910f625784ad10850fde1b483e781a2381a1f1c3e3122e24cc086891e87c70f8c4c2810912a50f8e085810f12910f7e1ef83e3110a135444543e389a6134444343df90b62164267885c876317f46ef42e384662044254880e8467204c42284ab109106ee171869c829f15e428e412b837638da022c43d008a053c5aa812b01b23732022c1ff008a29c400a8b90808b053c5aa812b01b2049c02783e5008a34cc59584ec829f04ac0a78bc5046620e41ef814f1a222f12119cc6b14e1053e391812b029e27f40078c0514e1053e0a78ad1025608ca0a7c12b029e2f041d883c91ba22c7c6278a71001e0f8a1d8c14f17820f9c4fe800f076229c21f3c14f178204ac06a80451a6608140ff84431cba38dc051414f88160f9c5e1814f1bd90f9e20585010256053c4628e5313fa0f241fb414f82561b4436786710cb2005c1c78a71163e38741f68d9f1bad04ae21e812b17860f6c095814f178504ae21e883714e21c8c0378ad100f62d540958bc5106a2f041e58ded1ba21b3c37c8b1f0cb20f8408d808f11b22ca20a7c43d106e29c40378ad100f62d54391812b178a00843868bc910ae010c0ff82050c3e0f84030881d07cd01860a0848d0816140432d86ed029e01821f3c43d106e29c403d8b5500de2b440a0812b178a1234391840b0a0220d45e0896f12d6338c1f384b1096615842af8575085a10c421786cb00c23a4c392865f163e18343778df2903b10f441b8a7100f62d540958bc501f6040440e8d7c90af035421e4837907220d66d1843c903b023c58f443d90fe20d441b83b0825704ac5e08857087a29c2095c85714e22cbc42b8a71103a01bc56883e102561c8a43fca71001e27f242bcd191073005c5e0483787be20d640e8bc0825720d41f28bc307961be40958b54906b016400989fd004220d458686bb010d20d61ec812b8a1a04aa418c2410389) (ReplayFast.packedGroup 6 0x17b2062c5510aa6152c3a187470e8a16cc172858d0e221c6c37f864b19560ac406240a98e560e9400483a3055207743a385d50e221c4c38d87270d2e192c6ca8e3f018a1cdc39f80a9055e02ac14785e308be116c3978cf1099a115c2f985d70e950a6613e800f145907763988267001600242f884750a9a02840ee835104e6360439c427d84d20f9439d4269800a3512128c2bb197108e6206814100ba083e6cd8cf683d3043434741bd893e38320b3c16701ed05ee25f8d3c829f17e41a7845c8293069411682a081270074049411181560d7c327402585e604440a7802511a60dac13b839c804b053c0a48111004a2154179817b115a0734135884305c20d341a58339068a23dc44088e111ba207434a86990d4e1a3428481e9114e0db44208849073905ee0a78111004a2154179827d0a9e15241cd839d11e623d419c834506da17640e88e4311c22374453870505ae18420a7c1490222009442a82f3119606f40bd854f0a9223cc47a81d311a6390c0a7870111ee1a5c1a4833d11ba238416b8e4083a70dac13c839c829f16e40e88e43029e1c040da86a911ba0d84107417b804a215445682e105e604440a481bd119609bc42083e302f6234c1ce817d039a08e41ad836d06d223dc45388e10c8202ac146836111e21aac23286a10bb623ba0bdc02510aa22b417082f3022205240de88cb07c6234c11c88f703a6088c46e8347066e2204470817b06c223c4355847108ca1ae447688ef0b7612bc21942238b7a06bc111829a84730b841a488dd035e0a64111cc7904d1074e45682f302220f8c46981cd119609bc012885505c205240e9822311e5083e19b88e083a723dc179811107c6234c0de83890bba150c47a85830af22e3c4ab864104a2239429188f116a211c4232884911da23746ee8881088e12bc5c341bd8d5a0e620a4c20f108209fc46581d306260444012885505e617bc7188399114e0da40ba817911c22204478832311ee052425e81bc841f0c4c088839a83a70c4c088802510aa0bcc1cd8e310732099c453836b0156234c0e988dd1c5e06b40fc88ad05c20734062866903d1074e179831302220e641b488e10636210c46541bd86260e6c09b8401047a35044658ce1063623720a4c11f023631847434111804a215417985ef0bba05cc420819103160674192811106260524470829106d217f41cb8619045620b20a4c313114e02ac440828d063a0c841b180e111ba232c264827f115a360417088d3018a073433186a7047216641804111864a009442a88410316229c055819d11e206444408173065a28440e988dd19c20a74470836301c20ed408888ef018a118417080a1115a001c0de882b041d044633186650cf619dc0a48110853b17f42f4839f192d074e012885502e621040c888810316229c192832d01560bcc14582d7018a198c3328697053a0a647248591109223cc0e98838865b02ac1a4833d11ba238416b80c50cc6199435386970b250c9601288551082062c45380ab033a23c40c8888102e60bcc47b84ad06562374192832d066e23841b180e10cf10cb617988410322220447b8325033a23c43208a10864b0c4c19683251196238413f8369072d0cae16b85bd0656323a0e9c3971b020d6c46981cd0c9d033613c81d2804b211c25488dd019a0092254c6e1106e22b416a847d11e20bcc23b839908da23b418988ef0b820a7434d86d91bde10cc44084a9069e23da370c837115a0b5423e88f106d60db41b488d3114e23840e6847708da211447688ef1c8e176c370483788fa23c417984770a9e152423688ed11e623d44778857106e0e7242bc36b06da234c4538c911c852126140827f115a06bc4654847832e2102422c0ab015e215423688ee81d703ac1b983ec89930d4c2644593853a164c0dc48439176210241cc54f115920de14088408d5b0dac1b4821284d309a471d4679997e1ab433c811082bf057c0364835817e22d240ec2d71c711a960cb8c5a8c2302ac3524597863a165a2cac009013d12261738345072d120665e8e9088a3122424085ef08a114c60028c828a43140c77341e183c2037228fc51f0b2a1482159c2d7056510ee40784448257184430a8d4f0a6210ec09580b0819f16240674813846a07521dfc5e30bc20efa408c2bb056e05ba407c3f111451d6617382ef038d1cd6005872586d20dac10b47198d96090c1ef42498d9608fc12440b1847e02c2386c6cb0add1b7631e87c48d97184430a8cf08cff08dc210825f0422084c001800b00da03bc28a467d846e10042b88d850e0e342412d811b07d918fe2008db88c6b10141e78dc88c5f13f46f9460d83a215f465545d199c616c66df84b28b5308f4663459f883a0f822cdc02107ba010a2b0c12719c9156e12f86348a3b39542b7451588020fd2284c5f50371074e17781d3040d141e05b80be89db17f464b44e383ae0992262c237042112ae58884c509562c2a129c42104a5131626289cf1aa6004c58744c5991229146a98017161d12ae2c78b1488d718442d7446786d20cf41cc445d897634f207ac3991c620da407a40b986ee02e2225c1c51c5d0d561aa8c96817b0d1c70a40b7817a02da21ec349072d0fde0568429089a322c06343ed86862b821f3c6250add0d9e22e82fe860719646db42ff85a625da162c41f0a12056466f41b789ee)) (q (ReplayFast.packedGroup 6 0x15dc2328c1507721ef225fc433084a1dcc26487990ac61f042df826d074e0e841d185df0afe17e43e185110a361bac3898d930f8a170c25c8cf0884b10cc0158425097e0aa2260c3a107462f341c08bf2884b10cc01584c10ee509b6219826d0ee600ac0058eb7042e109428484ad0c8e1de2284c02b0983190c3bd44ad8bba0fac1d383ef0bfa358c6bc426d874e002c1f78eb7042e109413685dd0a9e12fc6b285fd1af109b6212800b042e1c1c219802b074e0e9413687c50562315434f8c851b421334256890f0b9619143cc87bb0f7e0b6462b84df0ec233643de426d8866130401582b1084a002c10b82df005631546d084ad07e60e84323864904da1fb45e08c57189a12a2260c4250016085c01583ef0f1e18e43cb8c551b42161432385490f2512fe1f5854f0ad112be1c28b6289530e041c18b5688670b7c005843305de1034254823507bd12b61f583ef0b0a15142b444a988660bbc16f800b0e6a127e1cb8469867a117e1a6821488bb0fac2a7856c8867117c3be845d086600ac00586330ef2177439282df07420e5c25c86ca88bf117421982df0bbe0dbc1cb86cb069a0d6222ec43305be00ac15e82b5056e0bcc3658779073618cc322877d0eea142c676443385be00ac3bd863d0c6219043bc877d0eea0bcc2198c92876b0ed43bd4457801610366c0840d072d111e11a8396886706743984425801608d4108440d86d2085a1dac63d0ef10e2615c8c6c86c7177c2fc8cf0843b087453f8a730436298a01ec47f00790d863c9863d0f290b7e01583a107de0b7c4c38df50b12262a1afc02b192e38bc2fc82b0862f0fac1d2856d062e17e46534097812e30642828b7086a30fcc1f5847708fa13021a3c3f305e61af41cc432587420c9450b432386461fb431e87ee85bf0fac16f8eee865b18f43ae432587420e8c60c83cf18250c8e32086450ffd0c863e686410fa90c763eb86310fa90b7e1d084b905bd0c6e3cf863b0f4d0c5e3c686330f110b7e16f800b062d0ac615882e58c72191c40042df87d60e942fe8ca71ae90aee31c864310050ac63e486330f890abe018875285530aa436e87c68553191c32187fe83bb191c3f6407f8e8e18f43a4402b87d60e8400583a5005601fc4c6898f03b901fe00b802b00fe0fac00583a5126e24e40ee42998d960f7a0e9c2ef03a500ae11a802a82f319643628dac80731d142bb874a805700e401582af045605f2015c07f00560e840bc8a5e807300ac1d08299007205e600b8b7680730aa414c802b00fe284410c83a30212012432a86530d0a1b44158817d07360dfc39c808b05be163415d80630ec200e477a825f187100e621281790f7200e43a642bb86fe1ce400283ef05750b7e1d082a9053200ac03f82191422042402482b102fa0e6c1bf873901161954342800507de1634615825f057701b43c7813904d633dc3b9842500761ee2158c2190092194436283a107de0e8c03b8017182e28746c78bcb185614cc68d429980fe0e8454a82b100ee0a62158c3a100fe2a5415483a315360f2c0158a5f142205f41cd837f0e721ee41f2808a855f284403f802b04ce0dfc1cd80870e710aa603f8aa307420a8600b8c1e80ff01fc150823d1e2a266c4ce83eb074e002c1f7856d0ade17246878d150c310a8611b807f133a0fbc1f58f15142205f40158b8306fe0e6c3c1821b176e266c293429b87d6014c02888c31c4909266d487ba80ff00ac1d083a300fe05f446185a9191208f40398249182e2ddc50e8aef079e35dc08d8c251ba22cda124c07f02fa230c0398c89049201fc0be8c8907460a6c0098a24853701fc0be8c89047a0a6c2d480131aee046c51989dd05be37b214dc02b002627ba0f3c31b063e1e2a03fc2370b1a01fc015803303cd09f671686ce83cf0fac00583a503bb15b42b78d15194d02a6653860f0add01fe1f781dc80570e8c01580a904fa0a6c03f81e700e201ec124c0131399079e13e89371272079c296824907d60fbc29341e7815209f40f3429b986601ec55183cb153501fe13e80a90542079c1d1827d05422a6c14d8aaf00b201fc0158085127224dc0ff83eb00160fbc29682491ade071c4028c950ad10a86054802b00f60a840098d7b13f50a8600c80a8853702a4009829a853b002c2968830853701fc0be827d00561634516807b154501fe13e80a9005601fc0408299802626ea13ec01701530e8460f80a902fa09f414c8aef0b1a359c6154299853202a40158059010a09f406c80050e1d0a6613e83eb0ac109f61d0802b175209f454a807b0022287213ec3a104d102a61d0802b00fe2a540548269802a2ea2054c3eb1a8100ae1d0826907d600ac0be80a91a822ea2054c3a104d202a454a898f00560d9c0be80c514220884115873284d300ac0be83eb002e230c6a081e7803229ba062c3eb04761c32054c02b02fa0fac6d7402b87d600ac0548c75154502a61f58c75005602a40028b0d137502a6134873b005605cc05481e714de07940688731018a1caa0f3c3eb18e902a60d682690e7605cc068872b018a1cc40f380a884d30e841d18269053500ae1d083a304fa0a64015829b9866305c1e78a1c83bb37d44d1402b84fa0a6439d8173001600140048eaf01a21cac0628731001e0b840158a330cc619b4640871d0baa1d1c23c846908ea389c39f873d09e6) (q (ReplayFast.packedGroup 6 0x240528477013d0c6e321831a81ef0fcc00480f7031a03ca0ccc1990e710cb632486390fe1077632481dc865718dc3e443258c8600aa190c64900550c6e32487ee862f11f4004830b88e20282172c02b0012027c052819b08ee0c8a16fc00b08d10af61f7836b1db10aae0058c9a843b09fc06841e58f1618f43c441b380121c220c6c4e10d3d0626004809f08e60292068c3e30421030e005809b846a085204bc3370429015e1d084b907d6015c2b4852901a2025c179854d0bba15bc06181e305be00ac1f983a719e206341a2834b0672181464984a903120c8426383250b2a065c23b809a83130d1423e8188831b0bcc1f98cc10d5e0e5a0c4c2f307e60d2c19c8605192605cc0ce818d0e921cdc395872d03661cba068c3eb00ae15a4294852d0ade025c16f83a5031208740688ca70592111a068c02b064607941cd82ab0336034210ec3a1097107961f5856f067200ac19183f30c0a0dbc172839c836702ac195418987d615bc04b82df00120bc417380d10696027a068c02b0646002465b809e80af025c06181e305be00ac1f583a103120c2c0d980d1057a0ad436583170736087402b819100a5034604b80d1018600ac137826b0f121dfc399864507c606743c241b387d606242b680c303c60c2c04b80d105be00141f782f30a861534137826b03661dfc39986db1b021a9402181e48367025c17985dd01a2030c16f802b074209bc135858b0efe26243658d808313025c16f800b069a0624179840c83130b7c04b834d0712030c0f1856300560e9c1f783a30aae06242a0858706d6360424482d1063606cc3fb86330fe50c6e3d186330f4d062606181e30ac6375404b834d05be0fac1d383ef00120dbc2fc8489072e0ad41788d631a7a028a04bc189046a025a0c4c189012f025c3c180c304de0342185c00b1a850a7e154802a831300ac14f8189046238bc154429f8312034404b80c300560e9c1d185630f8209ac2c5858f06161e3c0d6851f0dee1bec37f86c90de21f0c2bf82b10f92151c31b87b90f7e0f4c23e80310e99062604b80c30f320b540c485630f8206ce0d985bf0a3e1bf4326829e83130fac2b480970f8e030c0f1802b074200141d182a90c821efc23e81890a9a1d3418e80430062284a185c02b074e0fbc1478e2f05520ac42b1835f0bbe3592068c3eb061615a418583a105be25cc4b880970186078c1f583a7000a0fbc6b186cb01a21f0418d8b93053a29cc74e800f13fd0c6e0d681b306be1e620d8c781035e06c43d040d187420b7c4b889730d960e6c18584570742002c173875901a10c2e1d082df12e625c400583a5194e0c2c2b18d1486170e8416f897112e60e9465383a3179a025c185831b063b1f1c01582a90a8619043e187bf077211943de431b85be030c0f183a106360f241d18bcd07e600145e783cf13fe010402182f10d4a324c357430b8056025c16f83a103120cb44b88973074a329c1f580090ade0c74190830b198211c423e834b01410cb61d082df12e225cc1d28ca700560fac2a6856f06460c2e16f802b07d60e841f782e5073638945ab8243061629cc59080fd065a1d7a172c19d00fd06263dc854d0551025e06181e305be00ac1be818905ca025c1a0831b0552190c2a687d486370e845e783a107462f341e7831a868306241f58568863712a44ff409783120fac2b482df07420b940c4837d0186078c01580050552153404b804313fe190c157c2af0fa9025e015818906fa0aa41d0847d06a2025c32187ee85cb09cc061418985be00ac1d0818906360a3c2e6834106a633c42fc82e486a725cc1c089828683002c1a983408637030c0f182df00560e840e3831b03ca109421986cb12e20e144a5443392e60e144a6442583c612a20f2c3a108661b2c4b9890303ca257a18dc0c303c6071c16f802b07420c6c2128bc1070a2d8c254c00512090c6e06181e3038e0b7c01583a109520e04068cb9307420024068809f024e005453941898bba062414786cb095a342471741898012062418d847f01450c6e0c4800904da0c6a219c971120207944ae44259782281c0f28b9e838f002c29681c68637170c2ee80c303c60b7c01583a1000a12e43658cf1095a17e418d86490f5e109418a80431782036425741898b86177406181e300560e8400283a308e211dc23a804309721b2c67884ad0bf20c6c212863b0f6e06243eb442587420e8c3e687af03130c540c440c385be00ac1d08425097e030c2ee85c3099210cc238846108ea12e43658cf1095a17e418d84c10c921dd2260c3a107de15242c084c10a3510ce21984c98b86177414786cb19e217e422e86390ef91176467845c886717742e183a107de10cc2a484c90a1233c42fc85810a22146e5fd858b178114461d08381179e16245ea450992e20e044c044c990121b2a260c313062a13043d587b107721eb2219c0090c921dd4136c47d0145030e25f842504da00ac1f583a707461424219857f06f215b42ab855519da132432384cd0fe61fe43d186490a2216fc3f6851b18ae137c37b87690fc6320423780c30fb510ce21982b100551426219802b056210942b18529074e002c1d28c85042912fe212843300560fac1d28773097e117415885df0bf215b41ac8ca6897f10cc3b9802b07420fbc1d184bf05621f242a985490c6e1ee42c087c30f7e) (ReplayFast.packedGroup 6 0xf43e980ad0fae18cc01540ad83ba00f43e9802d0056191c3dc8281033a0bbc649403d807a1f5c01284710faa11f40f1403d83ba15243e885d905ee00b401287d508fa1d3c015854f08ca18e43e787cb0f7202b4140819d03a600f41ce87910f360d6c0e8860d05160aca0eec1dd046700943ea41dd83ba1f4c016800b08fa00ac23881e30fae18e43dc819d05e60f8c233821683c7170c751836283bb17942ae802d0056009432386330faa1ee43eb85c9033a0dbc1b182b500ff0d9c133839c80631f6c3e983ab0fe500b60158031005a002403f87390c8e1d1c238826c836b32940c4407f80fe0a3c2e68363005600b439c86390e9506ce14785cd0b5d06c62fc8d78806300c4015417583ba1efc32287c4806300c43a0409d836a0cb43df4031805a192439c402d83c609ac0d982e7072e078c03f81b305ce06c43a5826b00621cf404e823302ea1cb41f5805107e60e941f783a3058e0db435f8f05033e1cbc22d84bb005a1cfa0d9c23302ea06ca135c2df00fd08ce03f81e3001611a41cd41ed8c6e18cc3f641e383c607b401586370e81078e133836700fe078c2e583630e9507b60ba807f07d606246a08ce082eb01fc004834f02ea08cc133802b06ce07b414d82231bba381c1cc80a305e6053c3a586330e8d07b60f68740846705d403f834f0735088e1a783f307d60e9c1f782c906d20db46b18e8683db066c03f834f00621d2c2fc817b0e79078e018873c8383172c1b141bb879a28a20bac07f069e03ec018873d06be00ac31b817b0bf21d2a01ec3eb0692338418b8d41196d00e631986450fe100c60ba807f074e002c1d28005001200ac01885df0bf20dbc01e8e27007219142d785c30e8d00f603f803118ae1cbc6f4873f015e0dbc67684cd0bf2177c0ba83a7074a00e42d785c303761d1a01cc07f056a0d9c133826f072e0d34399403180ae00ac0ba81e3085a0fbc1d1874b03361d04319874708fa00f423c84650e56070439d873f0062150c2c0874500720d920cdc637005505d6216807f0e62066c0ba874b0056015c31987470aa6153c0e0419b8e6210b415e819b05de01fc005849e83370fbc13c85850a8a152c0cd41eb874e0e941478f0c805b135401641e586e234220e7c5f506ba0c6417e41cd84e600943e34041804a0aa4401403d800a00f402041b989a21f9a0dac4f1065506c61b7843c830f0bc411940bd830e02f20d7c2f3192505d61b78c7a804b181c01241559daa144a04bc10d1d1901fe3a48025805618f4012406382ea0384255402582aa00ac1548025036a0dbc04b806306c206bc1cd839d06260b4417782e7076a1e8c0d88223005e079403f8243011506be012874700c60554078c00b04ed018e012815500c609ec3a34063804a055401582a9036a0dbc2ef809707360e7415a8063005e01fc38c808a80c700940aa802b055206d41b78097073a0b9c3d185bd07460e9c2bf87f905de0ed40e782f10ea20b441cd831304a200240f581af03ca389419c875d0f6617d440e86950d4e06e43b4807f00c603c20d8c02502aa00ac15481b506de025c1ce82e70f460bc43a882ef076a0b441cd831304d607340f681b10d1509de13f8210836b18f440041b18d2e20720cdc1c100ad00960cd847102aa0bcc2ee80970552015c012834707320afc1b78cf10b8a11e41a94025833611e401240c583621ddc3b881b50edd00960cd847102aa0aa402b80c5055e00941a987df0f4e153c2a1846508fa1df43fe87e70eaa0b5418d40c582aa0bcc2ee8097018a324a0e0c7430e760eac39e419b8056025c0aa82f305520e1464985dd06de0e64062c26706ce03120ccc3510fb106560a384aa82ab0a7c1398057005619043df847108ca11f423c87bb0f7a1d343dc83ab085202b43e0854f0a860c743b987c3089a0b840e786df0e061a3429b858b1c79025e139802b012e0d0413980970702025c13982bb08e2066417140978576025c0ca800908e2066c050409785760aa41f983a507de0e8c04b82c7057e0dbc1b6836905b60e2c3f887b70eda13ac2e3845b0f4e1f9c18f8852812f055415d82f3072e002c0e082150676002c04b82e48383055415d82f3072e0d2c24482e482ab0e2401582a9070a0e3415d82f304ee189c3158155038210e20aac3f307de05547264277855609dc258838980560aa41c2800b06ea093c6b543858c821fc21c0c1930e710aee15d863d00550d7e1af8195033a1cb21afc00b000a00243ad81911c4d0cde1b482e7066e0e5a192c32300550aee01582730f8a0c9419142a980560aa415d4325833a1d1a171c00901410b6e1f982c906d20b8a16bc19d07390aee31986310ffd0aa630d802b05520aec23882db055e0c943d2805708ca11e423e87e50faa1d4c1d582d70fea153c2a1877b06361fea157c471051e0aba192c63100550c6e01883b907ed0b6e31887dc857718c431b87ee855f17741f9800908fa171c678860506d2377405042a984e600ac31887c684e700ac139861b05750a363ee83ab0fe909ce015837d05520c94401802b074e0e941af854f0b8a150c3bd8c850ff60c6c16d8273039e1ed42ec846508fa0a341ae87e50ea602b4327868903da11e4157435f864a015c01587f5063611e43ea83ab08e21f721a9c7d70fee0eac3ef435187561fa2195c32d06550d0632087be814b))))) (q (q (q (ReplayFast.packedGroup 6 0x82c05a4039881e34d2018c2e9037e38da016c00503b2077c006402b800a0de4778402585ba04446464009842e0cfc108400580ae001400481cc8017101477a86d3077900260128009000a002c3ff8475000a0292005c5e500160024238846f00610026002802d00720dbc00480ad0082067401d82d7073600ac012878b05ce0bbc1da83130ffe327c3d240418012002e0028324801300e4016800b03a60dbc0168cc10d4a002201dc063073500e600280408013002466640058076010c002809d00550016002834f005a0644056839a800b010c01d8005001200ac01c847508fe028203acd8f1541010e0048043000a11ec23780a0808700ec0158005097a00b40c9847900860fcc1f784630a1e13bc05e82b08087001423d800908de028a01ec47b014500ee1f5803b04ce0d9c0708d748077001401e8553007601d4021403b800a00f41f585510ada00b401d81c1002e0ad416082d312560904103403d80fe07042ef85f901ee071c00c803c80ff0014021847f00eb11ec016802b02ea0dbc35240438012177c2fc80f7014500f61698962800b02ec018800508fa0024068830b006100160048031074600f400280d1186601fc0168043030e02740cb818b018611840504043805a0fcc1f784eb03160272002c07f0062001408b80430a9e01d40158031005a11c40ce817680eb00c4002811700860fbc2a48581005a01fc04080750b8617740788cf10bfa002c0fa802b013a136410b411781b201fa078c07f006200f401683a306ce045c03a80d904ce0b0415f800507de010c2a48581058502ee0688031014a170c03f85dd007a0e9c1d283a30bf20d8c64280f7057e0d9c08b8ced04ce036425484cd0a1615241ac80bb069a330205dc02b02e60e8c0d080bb01e21f843f582d307722642078c6490eae1d343cc87a90b2e1ef2068c031014a170c03f803d005a00141d18191031e064c01580d10a9e010c04e811706c5034603f802d032606140c880a5005600c42e1803d07e60fbc04e8363057e33b42738461033102960e683f300fe00b40c8818b033a065c01885dd007a00141f783a3004a01043f7876b06de165414782e308c220d43f284e709a2061a03fc03107d601fc0c6856e80ff0294018802d001603c403f82f301a101fe05280f107d615b405280f100fe00ac01880050a9e010c0c4809d08e2053a0c4c5c306b20d8a0a7c009029e028a078c031005a0d5c45d81890ac603c20c4c357005611c40bd85f9013903c60168357117600c42e1802b007a0924078836302ed03c6142836680ff009401580a5006200f417c847701e2062423e846d031a158c03f819983321924124418d805a01040e6827f035d0626018803d0b86171414640f180620fac07885c30b8a15c2078c0f100620be4052803d07d611f4236856f00ff01fc1f983ef07460d3c1b183991c620e6c2728223018632240c3c18707960f445104187837630ba078c031005607342e1847d06b20d8c04e40a581e202940184177807a092431c835281e300c4016800b05da03c402081cd043a06ba078c03101e2053e14785dd005a0fac3658e2f08ba0a746a0808a81e300c4078814f08ba14c20a7c0310bba0a3c14c40f180621774147814f0d9603c20a7c005119e320a078c3450399031652a8722806300c4016802b00820ac401c819d00fe031414082ef05ae0e6c16486ca818b00c401582b1007200b40ce807f005600e401682b1033a01041f783a31daa1b2c1cd827b0b0e3c3c0aa407f856a0afc03f403983da00e440040c381861fc40dc876c8187030c3b384cf0ec9030e26984d50fc100c607880c30062157401681cd018a0dbc14082d6822f05dc76340f180620c92062c1cd05de1572057ca830ab900c606185df07d617e407b80c50062172c25d81b50c3100c601580af0186191c01840c5815e0df40ba802a815f177c2fc80f7018600f406280af0f421e641d5879d022e03c401541178bbe17e407b814f031103de1d383a5036503c6322879e818b030c1f580310f8a07041b782b506ce099c1cb834d0ad902be2fc80c3007a02bc0e0824906de00ac322819918ee00b40ce8297090a381c0c38313069a0a0406286f4815f0b642db836704ce0afc15a8291007a002c01580af08be0e5a061c0f70186191c01540c3818600f407b80f101c2177c2fc81eb0f3216dc16c802b015f0afc2fc81750c52315c26f84cd0ec21ef405785eb0d3a1c4438d87bb1902192c2278473079a031c3a640c381e203841b38267057e0ad41cb80c3005503de07880e106ce099c15f82b5005603dc3e2839701870c4c06140f784e2158c3c440c386ce163c14880c30e4503c608b8325039a00b41b7819d004a1ffc16c80f70f6a063445d8ceb0f16079c078418d87d6018c2b740f7804a0e9c1d28601190a1a7c0c68c770b9e13343b587e519b21f72031c025005a06741b7827f1c4a0ce435282510ebe03dc3da875300c60e1c3b54117804a1e940e682e706de00b40158323033a0e641a283de81e3327c3bd40e18b920d8a01ec0e10f7200f419087cc81c300f43e6802d001600140048233015a066c1b7802b01e20a4415a83670f560e741cb858f0316064408b89430ec603840d3419b8fae00f40cd87cc815b02b401641d384f609da078c3630056170c32287d2815b09ec078802c807b) (ReplayFast.packedGroup 6 0x5e60128bf502f1079e00c8bb883bf004c4e34179960a05e477a850500322ef20bcc6cf00320f2c0bc8bba83bb043429041978df238b420e8aa481270dfc419403f8126065c01281dd007e368c539858f152900fe1f28da3006600fc0ef81e715a6087478a8044843b043410e8bd30447385c6ce8dbd089210b40608124843b10040aa8b2102fa208409d820b9b36025a103c41d1bea0c1408b41eb821a1adc73141e783be368c0f581e71ce6163c59b41eb8066368c1f2803f03d507b634182370ba107ae2c78aee83cf101469a41e38b1e2ea20efc03307ca00fc6d181e315d62f442008f150942077c5fb41e38a0a30920efc2391842055459988210276083a0eec1b303b3397c4d7801114c5065e04981971b46071c6d1858d03af163c61541d18b122bba0cbc093032e07420e9c58d135907460e88e5f14e507460e680110b1a26e20e6ce5f14c507067808aa6832f00945b280ab038218d40cb89fe83832d9405581c1038f033c5ea41c1804a0704008819683831b44671850108023c545cf810d046e39cc2b78b190c0e132a0cbc58d143502ae7848c22812700940cb81c1015600641e58a690a0237b43678093032328e437c8e2d083a29aa049c6cd12360f94202801b1d36330c0fa8093032229aa049c03302c6024a055c0190155013e086804e807f10846fa803e81570f2c0e38ded0d9e02ac6038ac50df238b420e8b9a815737b436786c5079610141dd84490daa1a1c36886c319c614041f2802f01aa3c5460380ab158e1be42cf8e2c81570dfc0868e11030602ac0e683af085a10c424285b51c5e0e6c46b41cd8a320eb425b815c838f2e642c78bbc807f01bc01f41c1832e06cc0dcc019037106fe2c789ba837729e42c78aa88373004c4d541b5821a04044e941b3822206be0448c0483373a4c68382eb1c69065e012819b0032065c0d78a6d0b1a29820d7c3cb180e06bc5628dd11ce62c5a0d7c3cb0b1a2b3c6e88e731639069e53d858f155d06862828aa88337004c00c819a833b033c501419b93e216344fc4199846e24f20cbcbbb0b1a2e62057c41d086e161c2c286210c4614e465385af0bde02ba0c9c41d02ad06462468e6082270c2410a409384c2044a002c005012502e600280b8831f001477840b7800a02da0c6c0050a29062e0028444831300146d54187800a20620c2c005114505de0028e8882eb0014686416f800a33220b6c0050bf5057e0028dda82af001467a4155800a31720a2c00502ad045e00283f4801b001400640259cbe0092089c0331b4e05b207bc1ff1d3e021c70c409d82962e2203ec23f0559009604e807d004a35644f24025802e01f404e80251ab226a2079c0fb0ba103b6002801b034a08c438381fb1031015e00283fd088a015c40785a10a7237f428b40a584560292056c0050acd01f6012807d14ae00545a5407d80fa08ac00b807d004a02744d489170066029610183e51906000c00f82111936092c0aa85f11a2501fe27f800a80fb009403e807e811b001c0468ea680fb006400a8a56804b30140128d53004a01f404e89e5016a03da012c6bb1e2a0092021c11b011e03546618d7c804b39cc0768089141212ac076802516b22aec5ae804516ae124408383cb02fa182c27f8cfb116d009601280ed0112010c0528d8b01f6001411b8401095600cc056856d003225340798b73083a145467a849d194d03ce24884f301df3584075c5d10cb5029655e893b006608dc0508019157102860028707034a07ec12c825d0172141a021cb711ab200645a7402581da022450480a5008600cc07682371b16028401280f2814300143838d09034a07ec1b88d0b04ca169416581a301323bc2012c00501da044c11b8033022e03ac09c815f0a2a108c0128245028a0de407780a11c06197432c86c70d9e22e445b844909e213a20a2c26503ae395473f402581da045c2558d8b046e131410981a9035615040b7836901de0514050858d12aa256406a83e510a222f446488b103a200920b7c3ed1cfd057e09c84ab02be06a40b7824504ca0de407781470142380c32e86590d8e1b3c45c88b70b1a112427884e9171505be0af81ab000e12ac10986031a160b2415b80ef028e05bc71b8e351cdd02861e580a082df00cc2c68b8b093a035464c85ae81df163456040eb800a362c07d823701de1454075814f02ea0adc1b58371112e05bc44a4175800a053c13282cb059a0ae40eb8ef1072a395404c8897113e0c9c449414f86ee32c413240eb9b1603ec11b8213029e03ac73f40ef846e03bc0a7815f0352083426c8265112a225c15b816f86320c5444f8e351125057e1eb8214829f08dc25584c5042622440d481ab05f631542a0872911422274339857d0cbe2ca456041178226086c75541138b1a2daa077c0ef042608541bb84e281e716345c340ed97ea03ca028c00519b6100422280ed00a103ce07981119e2a19fa07bc01913bd03ce603809d1d4a2782078c52f0b0103862f08ec081a310840398df504a502ee0988db2813b004404e8d530175030e2c48b76817b369c0af40bb9df6027405a8013169502d62008d40815b163c194409d9cbe027477d40a5819e2d7a050c58d16e902760088d7b00ff2d242c78b5280c714b433e4057800a10841fe843b1ac9010e2c68b7a8083044c727403b800a023c07986bf02de)) (q (ReplayFast.packedGroup 6 0x307c0af8c1b03c6197c3428c0303fa2cc2087c0af003a005c67e84b900ad035e00580af002e2f3c67e801c8163140c30484b2815f397c00b800b1cf5007600e800b1b4601fe00b8bce8093388c00b8b6e803b005405f8da30222002c06a81ff0002000c00e81f90092086410f8723025201fc34880d712ca097410840499b46002c10680490ca2196463f824507f20384328865918fe09141f280af03c1012600b8049037e2e8c08780b083c3002c32886550cb21b9c63f8245014208445db8bb3046a0782106cda30016081600b8ae883f3011c00580f703f107fe00a8da300163a740fcc0171745078e5b78d97183507860f18722817f006c0b784211bea02fc06a83e51d36078466181f504be16142c3806d0a920dec714850f090d078600d816f04c60782088c00b03f22a740888153001635ec5d88da3003230620fcc00b03f2003c51341f98016368c00b8c1883c3006c74d81631505037654180dc837f14b42958ba280df186469e85a108a1014603780508377003c4fb403980162d3401c8b1a835f005c50a40b181621c8a0d3c69f1a110646047800c813f1c8c10e8d0316b500d620082f48017078401a8205013e287400585891435002e102809f0016064472589fe8323027c10281ae806b003c01a409f802e00d203fc2a70252027a016c02d0a8100d601a800b1c96069a01ac035001614b41fe8d54806b078401a807f0322078403f80350b1e004c54a407f806a06ec0f0800b006a06fc4d68a730a5a07fc1f283cb0ab201fc0be41bf801600d46ac81be80ff14cc03f40a1846202820e9c1ff01b20f946a48eae834f07e40e98035034d08166ac800a840314b40d282310e0e331468441d383a607e6771800a83a7074c01a81e10b1a06420e9c00b0a5a074c0fc8d230015074e0058d59006a074a0f0cbfd0015077e4dc80771485073677e820d104906861fe844109860472019c24f0bee077c33a400b8016004c01a8033039a0044005c3b70066002c0d0803503c2345c4d541e1803207820f9cc631ca90196115806483e3093c6ad41e1834200cc1db800b006a345c6a989ae8067005c00a81a103c2397c0078032814b05cc2668222806727cc4af817300660edc05241e19cbe0edc01280150342003c68b89f2829b0bbc1cc4079883e07cc10080bc80d3080c115824f1ad617dc141800306d20782032c0790f0e3be41268003050e01a403283911cfe053418841e7830a36620d0c035034207c40f3801914c107c601a81e703e2163c53741f1803206820f3c017034107161f28c0307fa3af4544811c835f163c50e41a1838a06bc0d08da3002a2e4a0f1c10f0d1d07160d781a11b4600540f141af834200d40d78da314e506be0d0858f006a368c54a41a1834206bc72f89fe835f06bc0d0858f002a27ea0d7c1a1006a06fc4d641a1801e00d40d0801114c10686008858f006a29ba00fc00d003e09920b8c2fb042504c60d2851c806b00d4117803507fe04c40b8803502620ffc672803519a606820b8cce502e106861ff8135023905c61db80470015047608e88ff02e23aa20cbc58f146d061e12785f718aa160a0a9cd8b024e06ba095c1930c3102fe0a9820511d500d602383b71a7200d205acaaf00c716340be4035806a35640054035804a061c01a800b016a35ec5fe8063135e31f46e886f9134e26dc05f815480c70f3c31a86f90d9e31bc1194035830e002c6bd8405004a00cc0318911134a0f3c0098a3d006a353c303812b085a0fec0868a3a830f002c05a8d7b004a018c5208187136a368c0d08a8f07963bd40cb86ce830f002c6bd801303cd02fe1f483cb04fa37b205bc0b7017d02d60058bfd0016018c05a8d590a5a061c2c68ccb135a06460098a72830f2a4c00989b8816b356463880b50111018e0c8800b00c600cc29681871ab223f401141878016018c019852d0026248c011c1a51a121c1c11881c906e2071417481f10046061a119c013152106465fe800b804a002c1198253032200cc02b8249015a346454a8a910a0a050476e865f0d0a09644d78261102629fa130c38302fe03fc6018a4a84b30f3c37c4191806600640c84057884237d402b41918796246c53785051dea1b3c02b819084a7002c119825904a63464783425984660064536858914dd094e68c8a9284a300444dc42499a3228f2048c44107ca03547508d7f0122116c717848484671aec005421d812605f41c1804483b305a445241c18a0a13ec62541b98c2610fa055cdbb1c5500fe09e889a801700fc00580ab004a06e40e0412581aa04920e0c0331b46322449180a4837337b436786590032080c03b8c8914723a6c63f80031ad902ae01f800b01560764005803f037202ae012821d080208f42b6856f0b9200cc068850116ca02ac29181df0382270c50c848d1dba196c2e880fb0b51070601980d1038108760128b6517ea02ac0e082079e06286a0e0c3cf00222b246e8863f163102ae1e58013003227046e8863f13a1002e01f8025015632246d18a8f0796002c0e040ab807e02ac0bc8a6883cf397c547400b801629040cb86cf03423bd2005cd1d0a6606840054179802226d2055c025006602ac068817916ca2e940088a1683bf10740b6820682f30f2c0ef86f902f23bd42828013146505e63678e2d083a079a068c23d01a102ae0bc8b650155) (q (ReplayFast.packedGroup 6 0x74037802713ea010401f806f004e005c4d5404187aa27ca013c06f004e003c534402780de00740078a65004e28e4048841900820f54531404189e6133420583d100ae22cc46286f9148e04e43678a530cb2380c12280410d3e161a048c01d14ca399c5354027803a01bc0078a65004e01bc00e800f14ca00fc5358e0b0ab501be00a806e804f12342798407004e106429e81ef0b020f1c1e4861b089232b4213406f807e05e40488e6500dd0246037809f07aa004c048409f807e01bc20c89a508161c8429e82450b02186c73383d9136e34bc279848d1c0611244144091947a02447338a908123102c20c84f3091a1c8429e82450b02017c30d865f0cb21bbc36784d71cd611241e48d2e80df00fc00e8015002226c202bc14709e622ca01fcde700de00fc00e899100ae02fc01f406f807e0b4c02b80be80d31a1c152403f9bce00fa02ac6830ce2038a01fc055003a00fc5d58af116f201bc6448bd900d204d40568723185e086c0a08237013e048c0b44079902238c2034c401025600746448bd900d23c543914069985a2de461784f70282043470886830d02338c366806880df00746d180bc80d330b45bc8c2f0282104c6a381b7085a11241f28124807f015400e802500d21004644807915962b540378af509f608dc6c5856f01f602445798135024612f456f8ab302d2086c01f4091880208dc2b786071cc61ba43438f151ce62b7c1528ab280df0b4c037407980d2322400e809100aa0b4c034806f19121004012801d046e362c2b780a1026a048c25e80e1073608740b4807911490286034840100aa0b4c03782370ade181c6c580fb1912009400e81110142048406440a1804a181c0888237022630d41f08501014204ec7398b38822708dc0a084fb0142300473186e31bfe39cc593411197ba2f6c73186e31bfe39cc591406f880210740568df5022e1274096824301aa01ba064c50f1cee05a41a78079113609c445240a184360dfc67b86830d021acc32c8333019237e2034c01d05a601a4050809080d3005403440798276050459c4069803a0b4c4938069003a01e2070c50509f630da06bc37f1d1d034615c839480ab357c6f38054819309140b84055803a368c02a80bd952e005c6084091972a163c5d74055803a368c02a8079002e2f342c78c1680f329d42c78a9a80ab02040f84039846a044a019c107197500760198f1500660074133836701a2322401c863f006100e6019801d00aa04540184033803a392c00e8033001608ec69d811d003a00cc113801d006608ec69d826706ce002c01c8091083a37d410282551a3a161c29f862300f2032405e4091803a08ec69d800b01c100e6048801d00663a0406b80150071035e00580151761024600e8033047634ec0058289001e06ba019c01d001600cc5338d530016035a019c01d1aa6002c0198091003a044410281610456242a088c00b00660074070c205045617dc34f86c08143080c1f28ed500d100ce01980910142007402c826706ce093c11580e10bee01a418680831da2053414340a182a2007411585f7061e02841f4869f1d9502861158ca11ae900ce00583fd0122126c0c580a1147e057c54f8723003a00cc52c8d970282197c3428aa309fa0e0c052818101f60304770839f102238dc6bf40a589fa3a2a050c00b00a100ce00e826706ce00ca028cd1900a100ce24d81191c260ff4127822b1b3235ac0b3856f0a52148c0d4830d006617842a282cf07260a0a048c01d0063093c11581870bee3154765880b00623532028c017007700545d140318762179a00ec0311af600c400e800b007626cc5fe8013151900ee00e800b125624bc0508031807634e401881b3007700740058a67025200c604880310016007453b8f150e4604442008d3116b6043417f83e501aa301c56b80a517ca10dc0374031812206542008f151a6200c4028811b02aa168c663803b094a128c6fb8ca702ba34f40cd412b883a045c24e81be806306540188437037d01be200841d022e37d40c983e5194e01bc0ae84dd025634f42f78484837f10746fa84010cd608dc0964031832a0244603800b080234c478a80c50e46044473e8031156a2afc57e813d09ee07b4708410f8ba21a0a018c1950122301c2008d3102d2002c0888e7d1e2a0314391803117662cf45bf821b0276043a018c4011a6202bc594865b19c603542008f15046e066428e856f0006181c74d8031096a29220cac01d0016299c6d180d6825b064c653856c80df064c653806f0ad1024600e80910d76002c51f892b00ad02460058091003a1aec53b4091812208bc68c801d0016047653380d780322a3204fc0d71b15024602c83fd003a002c0568091013e08640ea87230436299c6c5812d00a5027e05680911a32002c04f8a290026306a04fc059003a02b4048809f032a04d402c83fd023906560058a67025300444d9409180160714048821903aa1c8c10d8b4d17662c6c5db80ff09fa08e2048c01d038a002c1db812900b22dfc59e8a9f027604d4048412980b2071404fc169001602bc094409182d2027c1cd881b112e021c02580908253204c087c09f0736206c44b8237010d035e11b8c05196a027c44b40af8282065200ec0af021e035c0e9801c821f02bc06b81c50039035e087801701ae02bc00e83fd001633f45748cfd16de) (ReplayFast.packedGroup 6 0x100411e83e7022230f430e88e917ea2bec08bc14100f222a2088c23d003a10041f38723070613f4246810d0d1e1b8c088861d082223a4351857511aa09ec4254111821a007403d8bf515fd03ce0208095008a00ec39180f3002e2a72079c0cd0822187427e801d091a043434786e30d9a136c0a080f300eb005c03a40f3802e28fa020c095008a00ec391801d18320244086804100f62fd4574407b8282365c6cd80a4808330640868a8d0d1e1ba4343801500822e8c68f8ae880773c54022803b003a0244079858b00f503ce00e8f1501d902465e7858b183900ee78a803b0072143c04a84fd008a007405f80f302222a746338cf30f0e18ac52681010121044627e801d0222319c67987870c562cec07e8090822313f400e810b18ce1e1c31580918122222a079c26706ce08ec28784fd003a319c3158017125e28fc0a088a9060e05a2066c01d01d902fe30e80ec807700e404a80451e2a007460e861d1832143c27e8a8d0216319c315888b1e2200ea048c33b0686024447d4095808a00e400e8b81019a00e40228b6f017e16ac05f801d1702204c30e8a59022203cc3248d8f0129044e29d81851ac9025605f8813045600745c0861d07fa00741f3872312a2238c6cc81e71a8215bc291852908462d3430785af0442025422988c71c122262088c01d1702363c11583fd003a0f9c52c872307fa2544471801d1b32079c6a0856f0a4614a42118b4d0c1e12f42d7822110de025408140f38e4608ac52c83fd003a0f9c46882211ae22d3205fc01d170202fc066c58b16b502fe01880bf1912230c0398abf003a2e04066863f095502fe00b8a58808b163c02280bf007200742c480f302221aec53d41118b1204445fa8059003a004c0ef41118b56007427c85890222290c0058141153222cc76989b8822316ac52e40f3952616ac5ea40458072143c05f84f9003a1624079811102262fa453d8b5f08023c54022839b043a182c47386250166170c30c816d0836002c5ef41138b1201640098bf503bd0446079858915262fd45ea40f38b12044c0798be914f62b6c5af81411e2a044402240f38b1213e4079858909f2045c08e811919122a9c5218a87028204460868111012d047620384f9118a1b443678ce30cb2365c58181e915c9046627c8a0f137228c44e58383021a100411e848d0282043e087817e822f002c08c811719123b4c54c4119880e231436786591b2e3c5452141179e2a26e2079c40714ba2e1c2008c89047a12342418011118a2d4436880f31b09044e2038aed1526308c5ba814100ba197c34280971e2a2fea05fc0170b1202fc00e8bd5002a35c45d340bf8b1202fc00e801717aa01dc0078a1a817f00e405f41118dca1a3a05fc01d002e2dd45768bd51846002c0858c15001e286c1018d9d0182166a032c589184d00e605f858b022200e408980650b5a29da089c017022200e40328bce8223162405fc039003a02fc60e80170b5a2a82078ccff065d03b600b8aa0817f163c01c801d017e019400b85ad14f502fe0328bd480ff31042c58be4807334e405f858b007101ee00b8a76807300e403d807e817f01ec00e8aa1007e00545da407b807202fc11b893100f6014a02bc81300ad03862c4858f17d902fe01c80bf0b12007400b858f14f502fe01c801d0b12163c5ea403990fa345c01c40bd8c5a38cc1094039817e02f401c40cd9ac21bcc6f94039807e006401c40bf9dfe02f605e8589007e007405f801704a102fe00b8a6c817b007401f8589143600445d3403f9dc60074100402783ca115200ec0bd004e00fc00e852d019a038468482310e0e0cdc41581ca8163123c05840ad846204c204ec17701d9024632180be810b0ff40dc407d87fa358a00ec0271ab20274056807d004e35ec01f8085003a045c29680f102260244088409d803a045c0138d7b007e0464042809c823301f4089c0270462009c29682ad0ada35341fe81b10b0215240e581a5089501f6013823f0a4a14b400e8117023235340898437004e007408b8d7b007e021403e809d81e2069c04e40f19536003c512407d804e01f4296823f1a9a03c42a48e0f004d046e2d085a70c31024668484ed012104661698990822f033473384190a7a03c2066c02704620ab2064c2c90b4a342c6844031806203240668c8716fd04560578eed157d044e6fa856b0c2a11aa088c1110c86191c4264111907618f441e40f9893a06f2070c33d1a1100c60188c431705033627e84f516f90326282814b09f22e1204cc0990385027604e86470c72213a03fc07f14ed02fe318864111d102f66b38026813b20ec319883e8123069411881c8807f392c01340319cee0272013c0271e2a02440188027007e054a018c031004e028611e809e80a71004663870b00a5027e08d8cc6812319fc01340298a0214d2013c03f004e00a401cc1bb14cd00a600e8027005200fc0088a1e8053009c01f80151256106429e86db1bea334453b8dc507b2000c0148d2f012217c422987230aaa00e46534091883214f436d85811bea1c846e283d9005234bc2f884530cc2155465380cd05d217fc2fc86010932159440b406f8c16025c1c1813901f20cca013c03f003a01bc0138a65001e27d2037c03f003a004401380151361015e28681a08083050408480a4804f009c20c853d0b021b6c0ba4027807e)))) (q (q (ReplayFast.packedGroup 6 0x3940548031003a024409a80511422312c0a080451ce62d1a048c0bb01b202a4018809081cb02a406c8031012a05f206cc0950176002c00e80290c3e01d45ef409581520254018801d0176002c01482030ba630e204ac0950176002c00e80290c3e00545d640958052322405d801d015202640148c890176007404a40bb816a005c05a8589015209a205ac58d0b1205f42c4800b005232247698a9a80a300740e04025816a018c0288025005200841ee8059008e021c6544063803a02a405a80bb00622e3c01480d9191202a405d803100c5036605480bb006202d452f40cd8b122be2028c0cd00a200a2066cd17005102ee05a80290c3e009204ac61f012902d60148039010200a468080388153368c01440a19a2e00e203fc0290042080c74d802880fb01c46e940299cbe0074014807f03ae00a42c6807e80d3370c5764029803a004c01480a9019900a60508f150052099c0348153014101a60508f15014239cc0548013003a028420d818d121a0b4c034849700f901a605080a9003a004c50785ad13da276c0148a310a02370c05a8a3500d21ba2054c58d015102d620d8401046e06346c5848b01f616c2054c0a11e2a00a2050c01d0142004c0cb80f281431634079407d88363a141fe82370ae22a0403e4091803a2aba03ac58f1871018600e858f161100a605d80290b5603ca014c0bb005202840794029815202d405d807f021201d41148bf5022a0074088801d080200a474180eb012227644ed89bd0ba20182048ce830052100400e809101b20392048c401005203ac741801d012215bc2e886070dda12cc371866f0d460e3c2b98ead139103ae74189bf095603bc4f540e58ade1b8c0994075822a04dc072808302d2201c03a89eb13b204ec4e440e5822a00743c382fb001603941e480eb0e2e0f041b9845902d5039607286d1022e27a472c8a2e822f00a47358eb3084d03963388017134e26dc07289a8822b038450589e901fe275a070c0e1036a278a084c0bb01e608a405a80a900fe0074200800b0a3a000c0848dc1186616245114109803a2fd408881090b12272c4ed8dd113d9044676f8a30821327bc4e68dd113b903ce05480f300fd03b630781f2816b02ec43e807f01520ea405a801701d903ce00e80171e1626e2076c031137503664e58dff146902d6054800b003a02d406c8a2281d7005c4d840bb815200740ce40b586ce02d2015c5df005502a6009807e813300c4557407f803a026403f81c68133346403f80a900160f545ed407f80fe354c04c800b142502666a9807f0152285c2bd8031143901fe054809900fe334404c8bf5013202a405d807f96ca16ac03f40bb813202a420080bb0802185c5758c231b9618fc6e58b7108162ccc6db865f0dde03ac610862f184903ae11e8dc10006331c097851c8133354c054800f151e002c545857b013101e62f18078815302a4075801d0016033c5ef40eb803a02a41ea8bd50152033a070c10d020e12aa06cc589144903360058a2280eb02bc03a40a99aa602a2061c01d156d02fe00e8af6815302a443e80a917ea02fc06180a9017e033420481d11a6a162459b40cd97ea18fa05fc0a910fa02a45fa800b003a2dd45768c150a02102c0598401047a2bb45ba85a901f602fc2008826817f2cd424880eb1b6d02a60548f0701522a4c0058cd1151502d620b83d9077e056a059c031185502a6007801d040d02660188a94809722bc438804b1045019e00d8161039a0642013c10d09ee019a00fc2411b0a1c1c0d2802703ca026400f40678282083c0334091880e024203fc00b182500e66d180391abe01fa04ac00b153102462058eea80ff368c03f817d003a024405a8aa28123008406c870f003a02442c68015177d024601080d90e1e00545db407f82fa01fc00e800b0b1a30e203fc2a11545010e74e804280f317841e2400d854e006c0d2822d029200340d18e2080eb26fc09e89bc80e702bc02e4045892603fc02a8e948077397c018c0310076007403f8031007600740704031806216ac0224065882a36da020c22b01523662018c03b007200740188045047a01040328c3b013e00746208e7d167a040478a83e11186182c03984b315fa1b8c20a830280cb08f404f8c89118601cc0328589168a28d446d8b06808300e401d801d008101467698024808b007401d80451836005c54f40458b12309c00b8aaa80832e2c2c48b7e807700ec35d80450082014406680750b1629da03ac01700a30104022801d0121010601d85ab008a0104028801d00e9014602280950076010401c822b00a202cc00e88130e4603b430e838307fa0f9c05f8a3f0282300c041883f00f2207a05fc01d0e4603b430e81091806047c04188148167007440980ed0c3a040c08a816904560ff41f3885d097a15ba028c22b003a204c39180ed0c3a0e0c1fe84fd07ce23a402880b3022e28fa059c4fd0212047c4454051822a05a44544041807616ac022803b151a35c4028403b812a13f40228039003a143c01d872307060104079839b0222043430580bf0d1e239c20086e30dd21894362868711d202cc30e85c30c3205b4201811915fe106c618811d180e28aa08ec3cd07761354052411982820292088cc3d0b162f8a05fc38309fa182c4738625017e23a2079c095008a00ec39183830072143c27e801d01e6) (q (ReplayFast.packedGroup 6 0x6ac02382130ade19ac1f685fd059216bc2e48198808f00b40328185082a091402f865f0d0a2d94023808100260424095813b012d0206008807e80b7011c016804900ba019411b801d00b202040448c8900b613146c6882f04ca076c74d405b808e00b403280891912016c088858b0225016e644839b0006001c25380591b1603546d180c5030a08dc200801d043a06641f28cc31c6e028c2b7817b0bfa084c122814f00b605f404880d90436042a02dc50300b603bc00c81088113129c0628185016a033c248813b00aa025c05d40819ce600b2037c1dd0121019678a802c80bb00b478a802d048231c42008047003a016404f81a500ca03fc0444049805a3c5400e804702da01740168237080201640c2809f00a603cc09d80ff0006370402480cc80cb322400f405d805a3c5400e861f019a011c0b6802d046e061404f80f3027601260a08114805b001400e8175008e057c0aa802d00921c7c032815a8093011c0028e5f00c600740ba815f0cbe1a1432d867119c6140c20a800502f205c438f815b0202124409d8e2b1bc23574058817f096610c4217855f0b3a073a016c005008e057c0aa8503003a05d40c2810d0c1600b432d8ce3096612440ad80c3011e001405c84a71cbe0124031402d800a05540c2860b008e057c1c1810d0156140c00e8175082a020401686810d621b8c259848b0922056c047805d030601bc02f8139018208641228e5705f608446b9833081030074002817518be0182016c66f000a02e472f8063094e08ac040815b011e00b2055c0b9008e00140af8155094e397c031801d02ea10b4055818503ba1b8c337808102b6023c0758049845600b6024801d0c3e0f9410185590ad6046c01640eb800a038e0aa80c38b160182055c42d008e00140af81550a0600740ba871f02b602ac03240b9800a397c031852d016f006403a4081800a011c1c7815e808f001469c8081008e345c0b040478026011a040c0051a72011c01c804980260582023ce5f000a34e40314005832a00146d180ea800b011c024826706ce0ecc00b8123000a0422024c047044a069406f819b04ce0d9c02c81fb01860124693808101ee02e412580b7059d030e02381f70ba6061c061849101c6345c0a9419b83363a5c60183fd0159066e67e80eb802a005c0544047802e368c023801501d602a2096c017025906560078194832f12346074195802a021c5fe80170261064e21a842a831f005c0944177803a0482002c08f045634240d28707061a00140fd818e81fb01dc6c78118806b090c01a40e382762ca432d867101fa038a0a0c20b165102e665e80b8819722fc45e40af819602ba082c137020a2032085c13b112d0406080810b02b5032e09d80ca809307dc02440ff84561472039c41300e500360bb800c81ef06a46c1406f821a01ba075c03901ed023614a808c815f02bc09a40d189b20dac068404b862605cc09d80ff01d6120402540cb82820392024c1a5044a07ec693824b0195002e0058048818b002c06241038016040a0c6c00b120d062e0058908830f002c4cb418580161c8a0c0c00b125505e6005892882eb002c5504171801624b20b6c00b170105ae005899a82cf002c4cc4161801626ca0afc00b14b1056e0058a4c82ab002c5514153801625420a8c00b179d05360058be28297002c54e4149801630fa0a3c00b153d04d60058b7e8267002c514413180162852097c00b183104b60058c1a8257002c60f412980162dba092c00b15d1048e00589868243002c60e411d8016310208cc00b1455045e0058c3c822b002c622411380162d6a088c00b170504260058b3081e7002c59f40ef80162c6a072c00b167903660058b40819f002c4ea40cd801630c2061c00b132502fe0058a268177002c51640b58016279a059c00b140102a60058ba28133002c5d9409580162e5a048c00b176d021e00589f680ff002c5a6407980162ec203ac00b14cd01a60058bb480c7002c5464061801629da028c00b125d013e0058afe808b002c566404380162bea01dc00b138900a60058a3e804b002c580402195ae002e0108017008a007400580250152305403480b28043011400e80a90052008401d82930c3e026201dc00b00520084022801d180e2a62010c02907ca018c01d8045004a0074521807916061004280800b017e008430f8b07091a3c540218ae50186013c0f682a480770b4c0308051008a007401d800b00e9018601d8045004a018201dc02900fe01dc0c4803a80ff002c0228025003a02a401480bf0c3e00c45844079808a009400e80291486322456d403b807605f2028c41b00520f9400d8079012101162c6802900a200a404a8021016a011c022817300fe021c00584cd0052080c01d85d3004a2be2022c04500ff16340058025005201fc56a861f15b101fe03f8094808b02ec2c680448177133401280290076345c561409580160094066409182260f0a043c0871619014603b80ce808b00940148039157500960148d5900b202540128173008a011c04380bb0016007401480e50b1e39d461c4045812a00940b980590052036402284a70a020244028802107b603bc0a0850f1e2a010c1cd821d03b103be00e80bb01b202a40188c4a81d71b5c4484051803a002c05480d9006202ec61c404581520364018801d0176312401280bb01b2) (ReplayFast.packedGroup 6 0x532008c011031200640974011803a00341ba81891a1201e2006c00d058a3b1466b801702b2142c75880371a96008c00d8011012900360ac850b1a9600dc758801700360074285800d02b200dc03480191a5a048200dc0f91aa9003616281590a1600dc66b80230b1636240064017803a0d9c0b3858b02d5003600781548017189c0b2801680130084005800d001e002200ac01b001a16b40248113002a00bc11b8d770079006e5fa800c802f0de4035400d846e00340108052801b21f4010863f1e2a005c023800c802f0084008800a800f00540c2801b004200d400d8041030201440038015030a08d41834007803a006c00380170882009a00bc01b002e009400b815b0036001c2168c72802f00a400b80048053368c00dc023002a204c0c24015803600a40598015010e347c00540298036007408c858b0175006e00d8441000d006e0108015003601e40148c0700e900a60108077012a001c216821f0052388a00dc3130042006c0d2819101920272014c6550dce01ba00ac0290882001c019801502c100ce35d80298052008a012c025028d00a6003844300320012012c02100360f94641805102de058c66181f51b4e0152002c00502a200740194005800a363c0bb4005800a0492006c0050089002e002803a801300140144007803a009401080770072368c0c780210036010c003800d00ee00e4004813700ce06140278025043e023c06a80a3052e00bc0138da301f60dfc00586570caa1a4c35a8685065e0cd42fa812d05f60dfc10f813701be03ec27b80d7030604e40a1813f1d0e0c041f886ab00da199c12280c705c209d2012c043000e003401080770072002409b808f01aa028c14b802f004e0614027815f06fe019c02d814703d6182c0aa40098086368c010807700720024094801702bd00260038009004a013c08f8056804b047c0794009808600340c28007004a002407d80590d02005c0a3813d00b9016e010821b043e01d4028809c80b319bc0218007004a03ec0208da5028d010600b8008804b0624010400d804a368c01080410246003400a80a88083005c012c0430042014400680431b4601040314007800e00266d180210246002404e80a88013368c021801500c5001e6c880070e2a008400d816f1d42013c0218077007200bc02c802701aa029c14b801702be01440ad8101013a01d4004818504360dfc01280f101cd00261518b130011009617d8025042d0166010804300ee00e402c815302be027400a807e80b3008403b803900861c546c88189000e005c028814702b60164337868100b60614081813d00860176052815480b708d4069808c80b304f42498da501d2040c17d809a80af162c06c4055804a2092027c02100ee368c0a88043002e0182021cc070041009600d825b04ae0372010c0050086008400e804f0b160092021cda3000a322401480170249009e01381168083005c05b403f80ee129c01ec0130046397c01e815117ea003c031403d8026007472f80338242162c09540138026008a016c00f0047397c0988023000a00ec2d680328047001405a803b005a04cc01f80b3004608d411b818501160dfc104839b0209008e011803d010d008e002818b007606342968022807b001472f8131005a04cc01d8437083e062c0c6803d194e055c2008032807b001401d802d026600fc0598e5f026202d420f804108023c546c5815d007a055c0c2817b01260e6c10d80ca8083397c0198130807b001401d802d026600fc05980bf016a107c66a84011e2a362c0ae8157030a39540bd80bb01260e6c1aa821b000e140c01e88c0807f007407e402d800a007472f8131007602fc07e80b3005a00ce00b8160805b0014246803b080216b478a8e73046e02d40c280cf01c213dc1bf813d021d009e01f814d000a02fc03b8042803f009c0ba400580660154002801d02ea038c002801f029600b40af81ad00b2015a016c00502aa00b4002822b0082007c0a583fd00a20604042805b088210dc0768b6c8083007c002814b09360174028801d030201640a2842303260ff4020405d82e6007c002814b003a05d402c805b030a017424d805f028e08ac05e815507061874601839f023e020c40880f5107d017e1fe882680bb016c0c28173000a007c0a581030af600140aa800500f6051a02dc01f000a3a040a54055803e1aec02a8c89017e2d94009812e80ab1aec00f814d003a012e08b803f8b160522019c033007d012678a8184808f1004056403f803e01e400286bb00e900ce02c803e805b354c01840278b16055200fc01f000a055401680490b1600c46a98060803f007c43e801f0b5203ec11e809f1e2a061420080ff034a009c01980ef092204ec02a8097012100ce00f8c891e2a08f404f80110111009e0248415008e04d405780730cbe1bbc0cb8110803f39cc0238f15030a009c024805d048e007402c80e5046e362c0298127003e02bc0b4813500b60dfc10d889701a2012a013c04900ba317c02e80491e2a0614013865b0ce200cc69c84aa80bb007402c823700a6007c6d180950032054202dc04900fe009c02380988093007402480f3000a39cc0ba4049803a011c08e800502ea3c540c28107009205b403d8114809300740028d3902e9011e016804900ba016c739802f005a019411b840100b2362c21b805301fe))) (q (ReplayFast.packedGroup 2 0x184001c01d0016000c00481891a3200c2005c0091b1e0452001c01d001200fc0048d8f022d00060048017003a056420f800d06ea142c008807100fa2454728800b0002000c0158157042a036c026819e8023004400e81751d8a038a008ccd70022129c0164011883e004400c84951bc5006600e8ec50096) (q (ReplayFast.packedGroup 1 0x2c00e801e800f001c017801280170004001800f000d000600080a10329000672f8d39000200c40aa4003803a05b4001858b0221000e00181128013) (ReplayFast.packedGroup 0 0x58001002a0022000ce5f0002000c00280070d76))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20423 : (runProg 6 (evenMask 217) (s20423,get4 s20423 0) p20423).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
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
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h2 h8 h38 h56 h74 h85 h104 h108 h116 h118 h128
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u117 := (R u118 (R u101 (R u85 Z2736 85) 101) 118)
  have u54 := (R u118 Z2753 118)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s20423 := ⟨⟨⟨⟨⟨⟨(R u65 Z25 65),Z4728,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 Z1033 116),(R Z6821 u104 104),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u118 (R u101 Z1941 101) 118),Z7699,(R u118 (R u101 Z1941 101) 118),(R u118 (R u101 Z1941 101) 118)⟩,(R u121 Z3144 121)⟩,⟨⟨Z396,Z5156,Z396,Z396⟩,⟨Z1244,(R Z6984 u104 104),Z1244,Z1244⟩,(R u108 Z2271 108),Z3469⟩,⟨⟨Z675,Z5990,Z675,Z675⟩,⟨(R Z1473 u21 21),(R (R Z7151 u104 104) u128 128),(R Z1473 u21 21),(R Z1473 u21 21)⟩,Z2450,Z3786⟩,⟨⟨(R Z802 u8 8),Z6494,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1621,(R Z7466 u104 104),Z1621,Z1621⟩,(R (R Z2853 u117 117) u120 120),Z4320⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4788 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1112,Z6851,Z1112,Z1112⟩,⟨(R u101 Z2000 101),Z7754,(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z3251⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z5221,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨Z1344,(R Z7014 u104 104),Z1344,Z1344⟩,(R u101 Z2317 101),Z3575⟩,⟨⟨Z705,Z6062,Z705,Z705⟩,⟨Z1508,Z7333,Z1508,Z1508⟩,(R (R Z2567 u52 52) u54 54),Z3868⟩,⟨⟨Z826,(R Z6710 u128 128),Z826,Z826⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7517,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u121 Z2932 121),Z4448⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4867 u8 8),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u118 Z1140 118),Z6895,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u108 (R u74 Z2156 74) 108),(R Z7810 u104 104),(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,(R u56 Z3278 56)⟩,⟨⟨Z565,Z5457,Z565,Z565⟩,⟨(R u91 Z1384 91),Z7080,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2376,Z3620⟩,⟨⟨Z733,Z6246,Z733,Z733⟩,⟨Z1533,(R (R Z7376 u104 104) u128 128),Z1533,Z1533⟩,Z2646,(R Z4024 u8 8)⟩,⟨⟨Z927,Z6734,Z927,Z927⟩,⟨Z1813,Z7633,Z1813,Z1813⟩,(R u57 Z2956 57),Z4532⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z5076,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1193,Z6947,Z1193,Z1193⟩,(R u108 Z2252 108),Z3390⟩,⟨⟨Z621,Z5671,Z621,Z621⟩,⟨(R u27 Z1402 27),(R Z7120 u104 104),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2418,Z3724⟩,⟨⟨Z765,Z6366,Z765,Z765⟩,⟨(R u27 Z1564 27),(R Z7433 u128 128),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u37 Z2714 37),Z4212⟩,⟨⟨Z985,Z6781,Z985,Z985⟩,⟨(R u108 Z1859 108),(R Z7659 u128 128),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 (R u91 Z3040 91) 121),Z4624⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4755 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1070 85),(R Z6831 u104 104),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1961 37),Z7718,(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z3161⟩,⟨⟨(R Z404 u104 104),Z5176,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R Z1253 u120 120),(R Z6991 u128 128),(R Z1253 u120 120),(R Z1253 u120 120)⟩,(R u108 Z2275 108),Z3508⟩,⟨⟨Z685,(R Z6000 u104 104),Z685,Z685⟩,⟨(R u85 Z1482 85),(R Z7172 u128 128),(R u85 Z1482 85),(R u85 Z1482 85)⟩,Z2465,Z3830⟩,⟨⟨Z809,Z6562,Z809,Z809⟩,⟨Z1634,(R Z7478 u128 128),Z1634,Z1634⟩,(R u56 Z2867 56),Z4360⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4828 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1124 85),(R Z6858 u104 104),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u57 Z2067 57),(R Z7762 u128 128),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R Z3260 u128 128)⟩,⟨⟨Z512,Z5297,Z512,Z512⟩,⟨(R u74 Z1353 74),(R Z7026 u128 128),(R u74 Z1353 74),(R u74 Z1353 74)⟩,Z2341,Z3591⟩,⟨⟨(R u74 Z709 74),(R Z6069 u104 104),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1515,(R Z7345 u104 104),Z1515,Z1515⟩,(R u118 (R u116 Z2578 116) 118),Z3881⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z6716,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1712,(R Z7530 u128 128),Z1712,Z1712⟩,(R u121 Z2940 121),Z4472⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z4887 u8 8),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u85 Z1175 85),Z6921,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2170,(R Z7842 u128 128),Z2170,Z2170⟩,(R u56 Z3284 56)⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z5468,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u91 Z1389 91),Z7085,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2380,Z3658⟩,⟨⟨Z747,Z6308,Z747,Z747⟩,⟨Z1539,Z7399,Z1539,Z1539⟩,(R u116 Z2682 116),(R Z4044 u8 8)⟩,⟨⟨(R Z934 u66 66),Z6743,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1818,Z7641,Z1818,Z1818⟩,(R u121 Z2977 121),Z4552⟩⟩,⟨⟨⟨(R Z349 u69 69),Z5096,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1202,Z6953,Z1202,Z1202⟩,(R u108 Z2257 108),Z3436⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5737,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u91 Z1422 91),(R Z7129 u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2431,Z3749⟩,⟨⟨Z772,Z6394,Z772,Z772⟩,⟨(R u91 Z1580 91),Z7439,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R (R u118 (R Z2800 u117 117) 118) u120 120),Z4244⟩,⟨⟨(R Z1011 u52 52),Z6787,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1889 101),Z7676,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R Z3074 u52 52),Z4652⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),(R Z4761 u8 8),(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),(R Z6838 u128 128),(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R u37 Z1972 37),(R Z7733 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u118 Z3193 118)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5208,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6996,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u37 Z2285 37),Z3545⟩,⟨⟨(R Z694 u10 10),Z6032,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1496,(R Z7299 u104 104),Z1496,Z1496⟩,(R u57 Z2490 57),Z3858⟩,⟨⟨Z817,(R Z6570 u104 104),Z817,Z817⟩,⟨Z1646,Z7501,Z1646,Z1646⟩,(R u57 Z2914 57),Z4384⟩⟩,⟨⟨⟨Z161,(R Z4837 u8 8),Z161,Z161⟩,⟨(R u118 (R u85 Z1128 85) 118),Z6872,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨Z2134,(R Z7774 u104 104),Z2134,Z2134⟩,(R u56 Z3266 56)⟩,⟨⟨(R u91 Z544 91),Z5421,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1374 27),Z7057,(R u27 Z1374 27),(R u27 Z1374 27)⟩,(R Z2351 u38 38),Z3598⟩,⟨⟨(R u74 Z715 74),Z6078,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1523,(R Z7354 u104 104),Z1523,Z1523⟩,(R u118 Z2586 118),(R Z3988 u8 8)⟩,⟨⟨Z896,Z6722,Z896,Z896⟩,⟨(R Z1760 u66 66),(R Z7540 u104 104),(R Z1760 u66 66),(R Z1760 u66 66)⟩,Z2946,Z4496⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4956,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1180,Z6927,Z1180,Z1180⟩,(R u108 Z2197 108),Z3372⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z5493,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨Z1394,Z7107,Z1394,Z1394⟩,Z2389,Z3690⟩,⟨⟨Z754,(R Z6320 u104 104),Z754,Z754⟩,⟨Z1543,Z7409,Z1543,Z1543⟩,(R u116 Z2689 116),Z4112⟩,⟨⟨(R u27 Z954 27),Z6765,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1831,Z7646,Z1831,Z1831⟩,(R u121 Z2981 121),Z4572⟩⟩,⟨⟨⟨Z381,Z5104,Z381,Z381⟩,⟨(R u56 Z1216 56),Z6971,(R u56 Z1216 56),(R u56 Z1216 56)⟩,(R u108 Z2261 108),Z3443⟩,⟨⟨(R Z665 u69 69),Z5773,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1426 91),(R Z7137 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2435,Z3756⟩,⟨⟨Z776,Z6454,Z776,Z776⟩,⟨(R u91 Z1590 91),Z7447,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u118 (R Z2804 u117 117) 118),Z4264⟩,⟨⟨(R u116 Z1019 116),Z6794,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1895 101),(R Z7687 u128 128),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u116 (R u108 Z3098 108) 116),Z4672⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),(R Z4771 u8 8),(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨Z1095,Z6843,Z1095,Z1095⟩,⟨(R u101 Z1996 101),(R Z7742 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u74 Z491 74),Z5214,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R Z1328 u10 10),Z7007,(R Z1328 u10 10),(R Z1328 u10 10)⟩,(R u101 Z2310 101),Z3568⟩,⟨⟨Z701,Z6046,Z701,Z701⟩,⟨Z1504,Z7310,Z1504,Z1504⟩,Z2541,Z3862⟩,⟨⟨Z821,(R Z6622 u104 104),Z821,Z821⟩,⟨(R Z1655 u128 128),Z7506,(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R u57 Z2919 57),Z4428⟩⟩,⟨⟨⟨Z185,(R Z4853 u8 8),Z185,Z185⟩,⟨(R u118 Z1134 118),Z6887,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u74 Z2150 74),(R Z7796 u128 128),(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u56 Z3273 56)⟩,⟨⟨(R u91 Z555 91),Z5443,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1380 91),Z7068,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2365,Z3613⟩,⟨⟨Z724,(R Z6100 u128 128),Z724,Z724⟩,⟨Z1528,Z7365,Z1528,Z1528⟩,(R u116 Z2621 116),(R Z4008 u8 8)⟩,⟨⟨Z914,Z6729,Z914,Z914⟩,⟨Z1773,Z7552,Z1773,Z1773⟩,(R u57 Z2951 57),Z4516⟩⟩,⟨⟨⟨Z300,Z5065,Z300,Z300⟩,⟨(R u85 Z1187 85),(R Z6938 u104 104),(R u85 Z1187 85),(R u85 Z1187 85)⟩,(R u108 Z2205 108),Z3382⟩,⟨⟨(R u108 Z609 108),Z5601,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1398 27),Z7113,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2404,Z3713⟩,⟨⟨Z759,Z6343,Z759,Z759⟩,⟨Z1549,Z7425,Z1549,Z1549⟩,(R (R u116 Z2696 116) u120 120),Z4152⟩,⟨⟨(R u91 Z977 91),Z6774,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z7652 u104 104),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u57 (R u27 Z3014 27) 57),Z4596⟩⟩,⟨⟨⟨Z387,Z5132,Z387,Z387⟩,⟨Z1232,Z6976,Z1232,Z1232⟩,(R u108 Z2266 108),Z3456⟩,⟨⟨(R Z670 u69 69),Z5851,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1430 91),(R Z7144 u128 128),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2443,Z3776⟩,⟨⟨Z784,Z6470,Z784,Z784⟩,⟨(R u91 Z1597 91),(R Z7453 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u56 Z2813 56),Z4304⟩,⟨⟨(R u116 Z1028 116),Z6804,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u118 (R u101 Z1937 101) 118),Z7692,(R u118 (R u101 Z1937 101) 118),(R u118 (R u101 Z1937 101) 118)⟩,(R u121 Z3132 121),Z4700⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4732,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 Z1034 116),Z6827,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1958,(R Z7704 u128 128),Z1958,Z1958⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z401 u104 104),Z5163,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1249 u120 120),Z6986,(R Z1249 u120 120),(R Z1249 u120 120)⟩,(R u108 Z2272 108),Z3470⟩,⟨⟨Z679,Z5992,Z679,Z679⟩,⟨(R u85 Z1475 85),Z7161,(R u85 Z1475 85),(R u85 Z1475 85)⟩,Z2451,Z3789⟩,⟨⟨(R Z803 u8 8),Z6496,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1622,(R (R Z7467 u104 104) u128 128),Z1622,Z1622⟩,(R (R Z2854 u117 117) u120 120),Z4328⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4815 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1117 u21 21) u54 54),Z6854,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨(R Z2009 u104 104),Z7757,(R Z2009 u104 104),(R Z2009 u104 104)⟩,Z3257⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z5237,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u74 Z1345 74),(R (R Z7015 u104 104) u128 128),(R u74 Z1345 74),(R u74 Z1345 74)⟩,(R u101 Z2320 101),Z3577⟩,⟨⟨Z706,Z6064,Z706,Z706⟩,⟨Z1509,Z7334,Z1509,Z1509⟩,(R u118 (R u116 Z2568 116) 118),Z3875⟩,⟨⟨(R u65 Z859 65),(R Z6712 u128 128),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z7523 u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u121 Z2934 121),Z4460⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4869 u8 8),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u118 Z1141 118),Z6899,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u108 (R u74 Z2158 74) 108),(R (R Z7811 u104 104) u128 128),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,(R u56 Z3279 56)⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z5458,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R u91 Z1385 91),(R Z7081 u128 128),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2377,Z3633⟩,⟨⟨Z734,(R Z6262 u104 104),Z734,Z734⟩,⟨Z1536,Z7383,Z1536,Z1536⟩,(R u116 Z2675 116),(R Z4028 u8 8)⟩,⟨⟨(R Z930 u66 66),Z6738,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1814,Z7634,Z1814,Z1814⟩,(R u121 Z2973 121),Z4536⟩⟩,⟨⟨⟨Z334,Z5086,Z334,Z334⟩,⟨Z1194,Z6949,Z1194,Z1194⟩,(R u108 Z2254 108),Z3432⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5715,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u27 Z1403 27),Z7123,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2427,Z3742⟩,⟨⟨Z768,(R Z6370 u104 104),Z768,Z768⟩,⟨(R u27 Z1565 27),Z7434,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u118 Z2797 118),Z4216⟩,⟨⟨Z989,Z6782,Z989,Z989⟩,⟨(R u116 Z1860 116),(R Z7661 u104 104),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u121 (R u91 Z3041 91) 121),Z4640⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4756 u8 8),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 Z1073 85),Z6833,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1962 37),(R Z7722 u128 128),(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z3174⟩,⟨⟨(R Z405 u104 104),Z5177,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6992,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2276,Z3509⟩,⟨⟨Z686,Z6022,Z686,Z686⟩,⟨Z1483,Z7295,Z1483,Z1483⟩,(R u108 Z2468 108),Z3837⟩,⟨⟨Z811,Z6564,Z811,Z811⟩,⟨Z1635,Z7481,Z1635,Z1635⟩,(R u56 Z2868 56),Z4364⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4829 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u118 (R u85 Z1125 85) 118),(R Z6861 u104 104),(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z2112,(R Z7768 u128 128),Z2112,Z2112⟩,(R Z3262 u128 128)⟩,⟨⟨(R u27 Z518 27),Z5361,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1355,Z7029,Z1355,Z1355⟩,Z2342,Z3593⟩,⟨⟨(R u74 Z710 74),(R Z6070 u104 104),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1519,Z7347,Z1519,Z1519⟩,(R u118 (R u116 Z2579 116) 118),(R Z3976 u8 8)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z6717,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1726,(R Z7531 u104 104),Z1726,Z1726⟩,(R u121 Z2941 121),Z4476⟩⟩,⟨⟨⟨Z287,(R Z4888 u8 8),Z287,Z287⟩,⟨(R u85 Z1176 85),Z6922,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R Z2193 u44 44),(R Z7848 u128 128),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3337⟩,⟨⟨(R u74 Z593 74),Z5472,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1390 91),Z7086,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2381,Z3661⟩,⟨⟨Z751,Z6310,Z751,Z751⟩,⟨Z1540,Z7401,Z1540,Z1540⟩,(R u116 Z2683 116),(R Z4048 u8 8)⟩,⟨⟨(R Z935 u66 66),Z6746,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨Z1819,(R Z7642 u128 128),Z1819,Z1819⟩,(R u121 Z2978 121),Z4560⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5099,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u56 Z1208 56),Z6954,(R u56 Z1208 56),(R u56 Z1208 56)⟩,(R u108 Z2258 108),Z3437⟩,⟨⟨Z647,Z5751,Z647,Z647⟩,⟨(R u91 Z1423 91),Z7131,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2432,Z3750⟩,⟨⟨Z773,Z6449,Z773,Z773⟩,⟨(R u91 Z1584 91),Z7442,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R (R u118 (R Z2801 u117 117) 118) u120 120),Z4248⟩,⟨⟨(R Z1013 u52 52),Z6788,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1890 101),(R Z7677 u128 128),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R (R Z3076 u44 44) u52 52),Z4656⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),(R Z4766 u8 8),(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z6839,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R u37 Z1973 37),Z7735,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u118 Z3201 118)⟩,⟨⟨(R u65 Z443 65),Z5209,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6999,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u37 Z2291 37),Z3550⟩,⟨⟨(R u74 Z698 74),Z6038,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1500,Z7301,Z1500,Z1500⟩,(R u121 Z2516 121),Z3859⟩,⟨⟨Z818,(R Z6572 u104 104),Z818,Z818⟩,⟨Z1649,Z7502,Z1649,Z1649⟩,(R u57 Z2915 57),Z4412⟩⟩,⟨⟨⟨Z172,(R Z4838 u8 8),Z172,Z172⟩,⟨(R u85 Z1129 85),(R Z6873 u128 128),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R Z2140 u10 10) u44 44),(R (R Z7775 u104 104) u128 128),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,(R u56 Z3269 56)⟩,⟨⟨(R u91 Z546 91),Z5431,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1377 27),Z7059,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R Z2353 u38 38),Z3599⟩,⟨⟨(R u74 Z716 74),Z6080,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1524,Z7356,Z1524,Z1524⟩,Z2594,(R Z3992 u8 8)⟩,⟨⟨Z898,(R Z6723 u104 104),Z898,Z898⟩,⟨(R Z1761 u66 66),(R Z7541 u104 104),(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u57 Z2948 57),Z4504⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4981,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1182,Z6932,Z1182,Z1182⟩,(R u108 Z2198 108),Z3373⟩,⟨⟨(R u74 Z605 74),Z5550,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u27 Z1395 27),Z7108,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2392,Z3691⟩,⟨⟨Z755,Z6328,Z755,Z755⟩,⟨Z1544,(R Z7410 u128 128),Z1544,Z1544⟩,(R u116 Z2693 116),Z4116⟩,⟨⟨(R u91 Z967 91),Z6768,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1844 u44 44) u52 52),Z7647,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R u121 Z2982 121),Z4580⟩⟩,⟨⟨⟨Z382,Z5113,Z382,Z382⟩,⟨(R u56 Z1219 56),Z6972,(R u56 Z1219 56),(R u56 Z1219 56)⟩,(R u108 Z2262 108),Z3446⟩,⟨⟨(R Z666 u69 69),Z5778,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1427 91),Z7139,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2437,Z3757⟩,⟨⟨Z777,Z6456,Z777,Z777⟩,⟨(R u91 Z1591 91),Z7448,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u56 Z2808 56),Z4272⟩,⟨⟨(R u116 Z1022 116),Z6796,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 Z1898 101),Z7688,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z3105,Z4684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z4773 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1106,Z6846,Z1106,Z1106⟩,⟨(R u101 Z1997 101),(R Z7743 u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z3211⟩,⟨⟨(R u74 Z497 74),Z5215,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1329,(R Z7008 u128 128),Z1329,Z1329⟩,(R u101 Z2311 101),Z3569⟩,⟨⟨(R u74 Z702 74),Z6048,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1505,(R Z7312 u104 104),Z1505,Z1505⟩,(R (R Z2562 u52 52) u54 54),Z3863⟩,⟨⟨Z822,(R (R Z6626 u104 104) u128 128),Z822,Z822⟩,⟨(R Z1656 u128 128),Z7507,(R Z1656 u128 128),(R Z1656 u128 128)⟩,(R u57 Z2924 57),Z4432⟩⟩,⟨⟨⟨Z186,(R Z4856 u8 8),Z186,Z186⟩,⟨(R u118 Z1136 118),Z6890,(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨(R u74 Z2152 74),(R Z7803 u104 104),(R u74 Z2152 74),(R u74 Z2152 74)⟩,Z3274⟩,⟨⟨(R u91 Z557 91),Z5452,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1381 91),Z7070,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2367,Z3614⟩,⟨⟨Z726,Z6112,Z726,Z726⟩,⟨Z1529,(R Z7371 u104 104),Z1529,Z1529⟩,(R u116 Z2623 116),(R Z4012 u8 8)⟩,⟨⟨Z918,(R Z6730 u128 128),Z918,Z918⟩,⟨(R (R Z1787 u3 3) u33 33),Z7555,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R u57 Z2952 57),Z4520⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u8 8),Z5066,(R (R (R Z321 u3 3) u5 5) u8 8),(R (R (R Z321 u3 3) u5 5) u8 8)⟩,⟨(R u85 Z1188 85),Z6940,(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2222,Z3384⟩,⟨⟨(R u108 Z610 108),Z5606,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1399 27),Z7116,(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2406,Z3716⟩,⟨⟨Z760,(R Z6346 u128 128),Z760,Z760⟩,⟨Z1553,(R Z7426 u104 104),Z1553,Z1553⟩,(R (R u116 Z2698 116) u120 120),Z4164⟩,⟨⟨(R u91 Z979 91),Z6777,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u108 Z1853 108),Z7654,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u57 (R u27 Z3015 27) 57),Z4612⟩⟩,⟨⟨⟨Z390,Z5135,Z390,Z390⟩,⟨Z1235,Z6980,Z1235,Z1235⟩,(R u108 Z2267 108),Z3460⟩,⟨⟨Z671,Z5852,Z671,Z671⟩,⟨Z1447,(R Z7146 u104 104),Z1447,Z1447⟩,Z2444,Z3782⟩,⟨⟨Z790,Z6474,Z790,Z790⟩,⟨(R u91 Z1598 91),Z7459,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u56 Z2815 56),Z4308⟩,⟨⟨Z1029,(R Z6805 u128 128),Z1029,Z1029⟩,⟨(R u101 Z1938 101),Z7695,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u121 Z3137 121),Z4704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R Z4738 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 Z1035 116),(R Z6828 u128 128),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u37 Z1959 37),(R Z7706 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R Z3155 u117 117)⟩,⟨⟨(R Z402 u104 104),Z5165,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R Z1250 u120 120),Z6987,(R Z1250 u120 120),(R Z1250 u120 120)⟩,(R u108 Z2273 108),Z3472⟩,⟨⟨Z680,Z5994,Z680,Z680⟩,⟨Z1476,(R Z7162 u128 128),Z1476,Z1476⟩,Z2455,Z3792⟩,⟨⟨Z805,Z6512,Z805,Z805⟩,⟨Z1626,Z7474,Z1626,Z1626⟩,(R (R Z2855 u117 117) u120 120),Z4344⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4826 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1122 85),(R Z6855 u128 128),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u56 Z2028 56),(R Z7758 u128 128),(R u56 Z2028 56),(R u56 Z2028 56)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z5261,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u74 Z1347 74),Z7022,(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u101 Z2322 101),Z3579⟩,⟨⟨Z707,Z6066,Z707,Z707⟩,⟨Z1510,(R Z7342 u128 128),Z1510,Z1510⟩,(R u116 Z2571 116),Z3876⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z6713,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7525,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u121 Z2935 121),Z4464⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z4874 u8 8),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1148,Z6917,Z1148,Z1148⟩,⟨(R u108 (R u74 Z2159 74) 108),(R (R Z7817 u104 104) u128 128),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,(R u56 Z3281 56)⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z5462,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u91 Z1387 91),Z7083,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2378,Z3642⟩,⟨⟨Z735,Z6302,Z735,Z735⟩,⟨Z1537,Z7390,Z1537,Z1537⟩,(R u116 Z2677 116),(R Z4032 u8 8)⟩,⟨⟨(R Z932 u66 66),(R Z6740 u104 104),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1815,Z7637,Z1815,Z1815⟩,(R u121 Z2974 121),Z4544⟩⟩,⟨⟨⟨(R Z347 u69 69),Z5093,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1199,Z6950,Z1199,Z1199⟩,(R u108 Z2255 108),Z3433⟩,⟨⟨(R Z642 u5 5),Z5735,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1404 27),Z7126,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2429,Z3743⟩,⟨⟨Z770,(R Z6372 u104 104),Z770,Z770⟩,⟨(R u27 Z1566 27),(R Z7436 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u118 Z2798 118),Z4224⟩,⟨⟨Z1001,Z6783,Z1001,Z1001⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z7662 u104 104),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,Z3052,Z4644⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z4757 u8 8),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u85 Z1079 85),Z6834,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u37 Z1969 37),(R Z7726 u128 128),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R Z3180 u54 54)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5181,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6993 u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u37 Z2278 37),Z3512⟩,⟨⟨Z687,Z6024,Z687,Z687⟩,⟨(R u85 Z1487 85),Z7296,(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u108 Z2474 108),Z3841⟩,⟨⟨Z813,(R Z6566 u128 128),Z813,Z813⟩,⟨Z1640,(R Z7482 u128 128),Z1640,Z1640⟩,(R u56 Z2869 56),Z4368⟩⟩,⟨⟨⟨Z139,(R Z4831 u8 8),Z139,Z139⟩,⟨(R u85 Z1126 85),(R (R Z6862 u104 104) u128 128),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2117,(R Z7770 u104 104),Z2117,Z2117⟩,Z3263⟩,⟨⟨(R u27 Z522 27),Z5381,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1365 27),(R Z7030 u128 128),(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2345,Z3595⟩,⟨⟨Z712,(R Z6071 u104 104),Z712,Z712⟩,⟨Z1520,Z7348,Z1520,Z1520⟩,(R u118 (R u116 Z2580 116) 118),(R Z3980 u8 8)⟩,⟨⟨Z883,Z6719,Z883,Z883⟩,⟨(R u2 Z1732 2),Z7537,(R u2 Z1732 2),(R u2 Z1732 2)⟩,(R u121 Z2943 121),Z4484⟩⟩,⟨⟨⟨Z293,(R Z4901 u8 8),Z293,Z293⟩,⟨(R u85 Z1177 85),(R Z6924 u104 104),(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R Z2194 u44 44),Z3339⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z5481,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u91 Z1391 91),(R Z7087 u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2382,Z3663⟩,⟨⟨Z752,Z6312,Z752,Z752⟩,⟨Z1541,(R Z7403 u104 104),Z1541,Z1541⟩,(R u116 Z2687 116),Z4080⟩,⟨⟨(R u27 Z941 27),(R Z6747 u128 128),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1822,Z7643,Z1822,Z1822⟩,(R u121 Z2979 121),Z4564⟩⟩,⟨⟨⟨(R Z352 u69 69),Z5100,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u56 Z1210 56),Z6957,(R u56 Z1210 56),(R u56 Z1210 56)⟩,(R u108 Z2259 108),Z3439⟩,⟨⟨Z648,Z5760,Z648,Z648⟩,⟨(R u91 Z1424 91),Z7135,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2433,Z3752⟩,⟨⟨Z774,Z6450,Z774,Z774⟩,⟨(R u91 Z1585 91),(R Z7443 u128 128),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R (R u118 (R Z2802 u117 117) 118) u120 120),Z4252⟩,⟨⟨(R Z1014 u52 52),Z6791,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 Z1891 101),Z7680,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R (R Z3077 u44 44) u52 52),Z4664⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),(R Z4767 u8 8),(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R Z6840 u104 104),(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R u37 Z1974 37),Z7739,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u118 Z3202 118)⟩,⟨⟨(R u65 Z450 65),Z5210,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z7000 u128 128),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u101 Z2304 101),Z3563⟩,⟨⟨Z699,Z6040,Z699,Z699⟩,⟨Z1501,(R Z7306 u128 128),Z1501,Z1501⟩,(R u121 Z2529 121),Z3860⟩,⟨⟨Z819,Z6594,Z819,Z819⟩,⟨Z1653,Z7503,Z1653,Z1653⟩,(R u57 Z2916 57),Z4416⟩⟩,⟨⟨⟨Z174,(R Z4842 u8 8),Z174,Z174⟩,⟨(R u118 (R u85 Z1130 85) 118),Z6876,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u108 Z2144 108),Z7782,(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z3271⟩,⟨⟨(R u91 Z550 91),Z5432,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1378 91),(R Z7060 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R Z2354 u38 38),Z3603⟩,⟨⟨Z717,Z6094,Z717,Z717⟩,⟨Z1526,Z7360,Z1526,Z1526⟩,(R Z2616 u52 52),(R Z3996 u8 8)⟩,⟨⟨Z901,Z6725,Z901,Z901⟩,⟨(R Z1763 u66 66),(R Z7544 u104 104),(R Z1763 u66 66),(R Z1763 u66 66)⟩,(R u57 Z2949 57),Z4508⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5020,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1184,Z6935,Z1184,Z1184⟩,(R u108 Z2201 108),Z3376⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z5571,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u27 Z1396 27),Z7109,(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2401,Z3696⟩,⟨⟨Z757,Z6341,Z757,Z757⟩,⟨Z1545,Z7423,Z1545,Z1545⟩,(R (R u116 Z2694 116) u120 120),Z4120⟩,⟨⟨(R u91 Z971 91),(R Z6771 u104 104),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u108 Z1846 108),Z7650,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u57 (R u27 Z3003 27) 57),Z4584⟩⟩,⟨⟨⟨Z384,Z5129,Z384,Z384⟩,⟨(R Z1222 u8 8),Z6973,(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R u108 Z2263 108),Z3449⟩,⟨⟨(R Z668 u69 69),Z5782,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1428 91),Z7140,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2438,Z3763⟩,⟨⟨Z778,Z6458,Z778,Z778⟩,⟨(R u91 Z1592 91),Z7451,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u56 Z2810 56),Z4288⟩,⟨⟨(R u116 Z1025 116),Z6797,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u117 117),(R Z7689 u104 104),(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R u101 (R Z1904 u69 69) 101) u117 117)⟩,(R u57 Z3112 57),Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R Z4777 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1107,(R Z6847 u128 128),Z1107,Z1107⟩,⟨(R u101 Z1998 101),(R Z7746 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z3219⟩,⟨⟨(R u74 Z501 74),Z5217,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R Z1330 u10 10),(R Z7010 u104 104),(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R u101 Z2313 101),Z3570⟩,⟨⟨(R u74 Z703 74),Z6054,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1506,Z7318,Z1506,Z1506⟩,(R (R Z2563 u52 52) u54 54),Z3864⟩,⟨⟨Z823,(R (R Z6628 u104 104) u128 128),Z823,Z823⟩,⟨(R Z1657 u128 128),(R Z7511 u128 128),(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R u57 Z2929 57),Z4436⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4857 u8 8),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u118 Z1137 118),Z6891,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u108 Z2154 108),(R Z7806 u104 104),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u56 Z3275 56)⟩,⟨⟨(R u91 Z558 91),Z5454,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1382 91),Z7072,(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2371,Z3615⟩,⟨⟨Z728,Z6114,Z728,Z728⟩,⟨Z1530,(R Z7372 u104 104),Z1530,Z1530⟩,(R u116 Z2626 116),(R Z4016 u8 8)⟩,⟨⟨Z920,Z6732,Z920,Z920⟩,⟨(R (R Z1788 u3 3) u33 33),(R Z7556 u128 128),(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,(R u57 Z2953 57),Z4524⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u8 8),Z5072,(R (R (R Z322 u3 3) u5 5) u8 8),(R (R (R Z322 u3 3) u5 5) u8 8)⟩,⟨(R u85 Z1189 85),Z6944,(R u85 Z1189 85),(R u85 Z1189 85)⟩,(R u108 Z2250 108),Z3385⟩,⟨⟨(R u108 Z611 108),Z5616,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1400 27),(R Z7117 u128 128),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2409,Z3719⟩,⟨⟨Z761,Z6362,Z761,Z761⟩,⟨(R u27 Z1554 27),Z7428,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R (R u116 Z2699 116) u120 120),Z4180⟩,⟨⟨(R u91 Z980 91),(R Z6778 u128 128),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u116 Z1854 116),Z7655,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u121 (R u91 Z3029 91) 121),Z4616⟩⟩,⟨⟨⟨Z391,Z5141,Z391,Z391⟩,⟨Z1238,(R Z6981 u128 128),Z1238,Z1238⟩,(R u108 Z2268 108),Z3462⟩,⟨⟨Z673,Z5956,Z673,Z673⟩,⟨(R Z1469 u21 21),(R Z7147 u104 104),(R Z1469 u21 21),(R Z1469 u21 21)⟩,Z2445,Z3783⟩,⟨⟨(R Z799 u8 8),Z6486,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1606,(R Z7462 u104 104),Z1606,Z1606⟩,Z2824,Z4312⟩,⟨⟨(R u116 Z1030 116),Z6818,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u118 (R u101 Z1939 101) 118),(R Z7696 u128 128),(R u118 (R u101 Z1939 101) 118),(R u118 (R u101 Z1939 101) 118)⟩,(R u121 Z3138 121),Z4708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R Z4751 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1036,Z6829,Z1036,Z1036⟩,⟨(R u37 Z1960 37),(R Z7707 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z3158⟩,⟨⟨(R Z403 u104 104),Z5171,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R Z1251 u120 120),Z6990,(R Z1251 u120 120),(R Z1251 u120 120)⟩,(R u108 Z2274 108),Z3475⟩,⟨⟨Z681,(R Z5998 u104 104),Z681,Z681⟩,⟨(R u85 Z1481 85),Z7165,(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R u108 Z2462 108),Z3823⟩,⟨⟨Z806,(R Z6540 u104 104),Z806,Z806⟩,⟨Z1628,Z7477,Z1628,Z1628⟩,(R (R Z2856 u117 117) u120 120),Z4348⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4827 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1123 85),(R Z6857 u104 104),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R (R Z2033 u8 8) u38 38),Z7761,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5276,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u74 Z1350 74),Z7025,(R u74 Z1350 74),(R u74 Z1350 74)⟩,Z2329,Z3589⟩,⟨⟨(R u74 Z708 74),Z6068,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1513,Z7344,Z1513,Z1513⟩,(R u118 Z2574 118),Z3880⟩,⟨⟨(R u65 Z866 65),Z6715,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7529,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u121 Z2939 121),Z4468⟩⟩,⟨⟨⟨Z247,(R Z4886 u8 8),Z247,Z247⟩,⟨Z1158,Z6918,Z1158,Z1158⟩,⟨(R u74 Z2162 74),(R Z7836 u128 128),(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u56 Z3282 56)⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z5463,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u91 Z1388 91),Z7084,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2379,Z3645⟩,⟨⟨Z739,Z6306,Z739,Z739⟩,⟨Z1538,(R Z7397 u128 128),Z1538,Z1538⟩,(R u116 Z2681 116),(R Z4040 u8 8)⟩,⟨⟨(R Z933 u66 66),Z6742,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1817,Z7638,Z1817,Z1817⟩,(R u121 Z2976 121),Z4548⟩⟩,⟨⟨⟨(R Z348 u69 69),Z5095,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1201,(R Z6951 u104 104),Z1201,Z1201⟩,(R u108 Z2256 108),Z3434⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5736,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u91 Z1421 91),(R Z7127 u128 128),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2430,Z3746⟩,⟨⟨Z771,Z6382,Z771,Z771⟩,⟨(R u27 Z1570 27),Z7438,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u118 Z2799 118),Z4228⟩,⟨⟨Z1006,(R Z6785 u104 104),Z1006,Z1006⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R Z7666 u104 104) u128 128),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,(R (R Z3073 u44 44) u52 52),Z4648⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),(R Z4759 u8 8),(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z6837,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1971 37),(R Z7732 u128 128),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u118 Z3192 118)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z5190,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6995,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u37 Z2284 37),Z3528⟩,⟨⟨Z691,Z6030,Z691,Z691⟩,⟨(R u85 Z1493 85),Z7297,(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R (R Z2485 u104 104) u128 128),Z3854⟩,⟨⟨Z814,(R Z6568 u128 128),Z814,Z814⟩,⟨Z1643,(R Z7488 u128 128),Z1643,Z1643⟩,(R u56 Z2879 56),Z4380⟩⟩,⟨⟨⟨Z141,(R Z4835 u8 8),Z141,Z141⟩,⟨(R u85 Z1127 85),Z6869,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2122,(R Z7771 u104 104),Z2122,Z2122⟩,Z3265⟩,⟨⟨(R u27 Z531 27),Z5420,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1372 27),(R Z7036 u128 128),(R u27 Z1372 27),(R u27 Z1372 27)⟩,Z2348,Z3596⟩,⟨⟨(R u74 Z714 74),(R Z6072 u104 104),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1521,(R Z7352 u128 128),Z1521,Z1521⟩,(R u118 Z2585 118),(R Z3984 u8 8)⟩,⟨⟨Z894,Z6721,Z894,Z894⟩,⟨(R (R Z1733 u33 33) u38 38),(R Z7538 u128 128),(R (R Z1733 u33 33) u38 38),(R (R Z1733 u33 33) u38 38)⟩,(R u121 Z2945 121),Z4488⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z4902 u8 8),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u85 Z1178 85),Z6926,(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R Z2195 u44 44),Z3341⟩,⟨⟨(R u74 Z602 74),Z5487,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1393 91),Z7093,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2388,Z3689⟩,⟨⟨Z753,(R Z6318 u104 104),Z753,Z753⟩,⟨Z1542,Z7405,Z1542,Z1542⟩,(R u116 Z2688 116),Z4084⟩,⟨⟨(R u27 Z945 27),Z6764,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1825,(R Z7644 u104 104),Z1825,Z1825⟩,(R u121 Z2980 121),Z4568⟩⟩,⟨⟨⟨Z380,Z5101,Z380,Z380⟩,⟨(R u56 Z1214 56),(R Z6958 u128 128),(R u56 Z1214 56),(R u56 Z1214 56)⟩,(R u108 Z2260 108),Z3441⟩,⟨⟨Z660,Z5767,Z660,Z660⟩,⟨(R u91 Z1425 91),(R Z7136 u128 128),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2434,Z3754⟩,⟨⟨Z775,Z6451,Z775,Z775⟩,⟨(R u91 Z1586 91),(R Z7445 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R (R u118 (R Z2803 u117 117) 118) u120 120),Z4256⟩,⟨⟨Z1018,(R Z6792 u128 128),Z1018,Z1018⟩,⟨(R u101 Z1894 101),(R Z7681 u128 128),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u116 (R u108 Z3092 108) 116),Z4668⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),(R Z4770 u8 8),(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z6842,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R u101 Z1995 101),(R Z7740 u128 128),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u118 Z3204 118)⟩,⟨⟨(R u74 Z488 74),Z5211,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1307,(R Z7001 u104 104),Z1307,Z1307⟩,(R u101 Z2307 101),Z3564⟩,⟨⟨Z700,Z6044,Z700,Z700⟩,⟨Z1502,Z7308,Z1502,Z1502⟩,(R Z2537 u117 117),Z3861⟩,⟨⟨Z820,(R Z6608 u104 104),Z820,Z820⟩,⟨(R Z1654 u128 128),(R Z7504 u104 104),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u57 Z2917 57),Z4420⟩⟩,⟨⟨⟨Z176,(R Z4852 u8 8),Z176,Z176⟩,⟨(R u118 (R u85 Z1131 85) 118),(R Z6883 u128 128),(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R u108 (R u74 Z2147 74) 108),(R Z7790 u128 128),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,(R u56 Z3272 56)⟩,⟨⟨(R u91 Z554 91),Z5441,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1379 91),Z7066,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R Z2355 u38 38),Z3604⟩,⟨⟨Z721,(R Z6098 u128 128),Z721,Z721⟩,⟨Z1527,(R Z7361 u128 128),Z1527,Z1527⟩,(R Z2619 u52 52),(R Z4000 u8 8)⟩,⟨⟨Z911,Z6726,Z911,Z911⟩,⟨Z1765,(R (R Z7545 u104 104) u128 128),Z1765,Z1765⟩,(R u57 Z2950 57),Z4512⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5059,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u85 Z1186 85),Z6936,(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u108 Z2203 108),Z3378⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z5598,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u27 Z1397 27),(R Z7110 u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2403,Z3710⟩,⟨⟨Z758,Z6342,Z758,Z758⟩,⟨Z1546,Z7424,Z1546,Z1546⟩,(R (R u116 Z2695 116) u120 120),Z4148⟩,⟨⟨(R u91 Z973 91),Z6773,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1848,(R Z7651 u128 128),Z1848,Z1848⟩,(R u57 (R u27 Z3012 27) 57),Z4588⟩⟩,⟨⟨⟨Z385,Z5131,Z385,Z385⟩,⟨Z1229,(R Z6974 u104 104),Z1229,Z1229⟩,(R u108 Z2265 108),Z3452⟩,⟨⟨(R Z669 u69 69),Z5788,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1429 91),Z7143,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2439,Z3775⟩,⟨⟨Z783,(R Z6462 u104 104),Z783,Z783⟩,⟨(R u91 Z1596 91),(R Z7452 u128 128),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u56 Z2811 56),Z4292⟩,⟨⟨Z1027,(R Z6798 u104 104),Z1027,Z1027⟩,⟨(R u101 Z1936 101),Z7691,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u57 Z3118 57),Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z4783 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1109,(R Z6848 u104 104),Z1109,Z1109⟩,⟨(R u101 Z1999 101),(R (R Z7747 u104 104) u128 128),(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z3234⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z5220,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R Z1331 u10 10),(R Z7011 u104 104),(R Z1331 u10 10),(R Z1331 u10 10)⟩,(R u101 Z2316 101),Z3572⟩,⟨⟨(R u74 Z704 74),Z6060,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1507,Z7332,Z1507,Z1507⟩,(R (R Z2564 u52 52) u54 54),Z3866⟩,⟨⟨Z825,(R Z6672 u128 128),Z825,Z825⟩,⟨(R Z1658 u128 128),Z7512,(R Z1658 u128 128),(R Z1658 u128 128)⟩,(R u121 Z2930 121),Z4444⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4858 u8 8),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u118 Z1139 118),(R Z6893 u104 104),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u108 Z2155 108),(R (R Z7807 u104 104) u128 128),(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3276⟩,⟨⟨Z560,Z5455,Z560,Z560⟩,⟨(R u91 Z1383 91),(R Z7074 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2374,Z3616⟩,⟨⟨Z731,Z6122,Z731,Z731⟩,⟨Z1531,(R Z7375 u104 104),Z1531,Z1531⟩,(R u116 Z2627 116),(R Z4020 u8 8)⟩,⟨⟨Z924,Z6733,Z924,Z924⟩,⟨Z1812,(R Z7566 u128 128),Z1812,Z1812⟩,(R u57 Z2955 57),Z4528⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u8 8),Z5073,(R (R (R Z323 u3 3) u5 5) u8 8),(R (R (R Z323 u3 3) u5 5) u8 8)⟩,⟨(R u85 Z1190 85),(R Z6945 u128 128),(R u85 Z1190 85),(R u85 Z1190 85)⟩,(R u108 Z2251 108),Z3386⟩,⟨⟨Z618,Z5656,Z618,Z618⟩,⟨(R u27 Z1401 27),Z7119,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2414,Z3721⟩,⟨⟨Z764,Z6364,Z764,Z764⟩,⟨(R u27 Z1559 27),Z7432,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u37 Z2712 37),Z4184⟩,⟨⟨(R u91 Z982 91),Z6779,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z7658,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u121 (R u91 Z3038 91) 121),Z4620⟩⟩,⟨⟨⟨Z393,Z5150,Z393,Z393⟩,⟨Z1241,Z6982,Z1241,Z1241⟩,(R u108 Z2269 108),Z3463⟩,⟨⟨Z674,Z5982,Z674,Z674⟩,⟨Z1470,(R Z7150 u104 104),Z1470,Z1470⟩,Z2449,Z3784⟩,⟨⟨(R Z801 u8 8),(R Z6490 u128 128),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1620,(R Z7463 u104 104),Z1620,Z1620⟩,Z2850,Z4316⟩,⟨⟨(R u116 Z1031 116),Z6819,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1940 101),(R Z7697 u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z3143 121),Z4724⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20423 ok20423)
