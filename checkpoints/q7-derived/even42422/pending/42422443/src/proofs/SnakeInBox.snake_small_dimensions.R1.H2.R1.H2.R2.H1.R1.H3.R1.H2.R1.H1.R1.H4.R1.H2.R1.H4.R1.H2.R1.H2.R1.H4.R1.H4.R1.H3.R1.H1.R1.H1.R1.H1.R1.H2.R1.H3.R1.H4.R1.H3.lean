import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s23776 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 837756401438113822) (lf 57349) (lf 57349)) (node (lf 828755251310133384) (lf 135803645526096) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5436465167) (lf 7674728324857902694426) (lf 5436465167) (lf 5436465167)) (lf 1153054011731837136)) (node (node (lf 25840603750407) (lf 1008911878976176192) (lf 25840603750407) (lf 25840603750407)) (node (lf 1482805) (lf 882780300735184904) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029675162) (lf 130852890460196) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 68727732019293)) (node (node (lf 101715094446217) (lf 6862963501421172195358) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738222026797) (lf 9445471633052583362572) (lf 35738222026797) (lf 35738222026797)) (node (lf 1013431976714698912) (lf 122060555403356) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 141304359002305)) (node (node (lf 2214846489) (lf 806234502648332300) (lf 2214846489) (lf 2214846489)) (node (lf 581699) (lf 129751902421006) (lf 581699) (lf 581699)) (lf 16846266603) (lf 3260747))) (node (node (node (lf 1204363) (lf 1035935127954047016) (lf 1204363) (lf 1204363)) (node (lf 59926403915789) (lf 129754385449064) (lf 59926403915789) (lf 59926403915789)) (node (lf 1513271053890756686) (lf 8707854079378573721626) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 1728691)) (node (node (lf 1712265) (lf 1144030866671910996) (lf 1712265) (lf 1712265)) (node (lf 516119) (lf 140746616209416) (lf 516119) (lf 516119)) (node (lf 9298167940976811344076) (lf 122058407919676) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304224653501)) (node (node (lf 981886983952621706) (lf 7084333445201925619756) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 8389107757) (lf 114358605185036) (lf 8389107757) (lf 8389107757)) (node (lf 59930162274341) (lf 1071977664976060508) (lf 59930162274341) (lf 59930162274341)) (lf 3252619)) (node (node (lf 15100813465) (lf 936847138313863182) (lf 15100813465) (lf 15100813465)) (node (lf 6912925767) (lf 8117288049742616723476) (lf 6912925767) (lf 6912925767)) (lf 132507057823917) (lf 3457381))) (node (node (node (lf 11074084997) (lf 1080971124496269356) (lf 11074084997) (lf 11074084997)) (node (lf 11745419407) (lf 7231790284410349322248) (lf 11745419407) (lf 11745419407)) (node (lf 121510330671253) (lf 114359947362336) (lf 121510330671253) (lf 121510330671253)) (lf 16443416757)) (node (node (lf 117110136283283) (lf 1080990367493259366) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543157) (lf 5682263784414951669772) (lf 4362543157) (lf 4362543157)) (node (lf 140202833862815) (lf 8191291225207982391364) (lf 140202833862815) (lf 140202833862815)) (lf 141304358887647)) (node (node (lf 4093911053) (lf 9371981913024715604014) (lf 4093911053) (lf 4093911053)) (node (lf 4362592303) (lf 1062926485121990668) (lf 4362592303) (lf 4362592303)) (lf 108203214782563847118798886) (lf 3424537)) (node (node (lf 125905692565667) (lf 990890334647713818) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436383241) (lf 8707745989688981749780) (lf 5436383241) (lf 5436383241)) (lf 110620845065368920025317422) (lf 3252619))) (node (node (node (lf 10134610055) (lf 1116999922052169780) (lf 10134610055) (lf 10134610055)) (node (lf 16174653609) (lf 8117288043145546956808) (lf 16174653609) (lf 16174653609)) (node (lf 1108003719927611542) (lf 8781713116566119088160) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2056315)) (node (node (lf 14429659287) (lf 8855148807692109463576) (lf 14429659287) (lf 14429659287)) (node (lf 16711622809) (lf 8707556834106585333772) (lf 16711622809) (lf 16711622809)) (node (lf 70925010313297) (lf 122059079008326) (lf 70925010313297) (lf 70925010313297)) (lf 70927023808577)) (node (node (lf 88521357615255) (lf 806221308240166920) (lf 88521357615255) (lf 88521357615255)) (node (lf 11806208975238779568160) (lf 8117306060842591354894) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 7047274537) (lf 3391803)) (node (node (lf 6912598055) (lf 936856486645727300) (lf 6912598055) (lf 6912598055)) (node (lf 1925315) (lf 8707854076080038838292) (lf 1925315) (lf 1925315)) (lf 62129856913489) (lf 711652313336627224)))) (node (node (node (node (lf 548871) (lf 1008893187278503966) (lf 548871) (lf 548871)) (node (lf 1342130966160048162) (lf 14764703795) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 6375989263) (lf 108861986488346) (lf 6375989263) (lf 6375989263)) (lf 2007267)) (node (node (lf 1216014783430770703) (lf 1080969473014235200) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 103916265447589) (lf 8191246156226359771144) (lf 103916265447589) (lf 103916265447589)) (node (lf 68725718605909) (lf 8781641061171104284708) (lf 68725718605909) (lf 68725718605909)) (lf 68727329366109)) (node (node (lf 828750302635278484) (lf 8486276985408123666472) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 68723570860085) (lf 8117414146134136815628) (lf 68723570860085) (lf 68723570860085)) (node (lf 1153045214430625952) (lf 140752253354076) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 141304224555201)) (node (node (lf 53328528793625) (lf 1112496869495832588) (lf 53328528793625) (lf 53328528793625)) (node (lf 1630403) (lf 8781641049076476379150) (lf 1630403) (lf 1630403)) (lf 1941613) (lf 3293521))) (node (node (node (lf 1597587) (lf 1144021519011135528) (lf 1597587) (lf 1597587)) (node (lf 12684992653) (lf 7674476113383164837896) (lf 12684992653) (lf 12684992653)) (node (lf 14698586323) (lf 8707601881097975398432) (lf 14698586323) (lf 14698586323)) (lf 8121131061)) (node (node (lf 10134659219) (lf 1080987068958376032) (lf 10134659219) (lf 10134659219)) (node (lf 1515687) (lf 9445732839631948070920) (lf 1515687) (lf 1515687)) (node (lf 1135028616763703500) (lf 140750105870396) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 139104664395965)) (node (node (lf 2214813709) (lf 7084360466799689891884) (lf 2214813709) (lf 2214813709)) (node (lf 139100906021045) (lf 120955675049996) (lf 139100906021045) (lf 139100906021045)) (lf 125909316706469) (lf 3178765)) (node (node (lf 303139) (lf 882803943187972116) (lf 303139) (lf 303139)) (node (lf 1035945575865442498) (lf 7674584206371291693076) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 9298240007368016167116) (lf 3195245))) (node (node (node (lf 13221601413) (lf 1135014320024813612) (lf 13221601413) (lf 13221601413)) (node (lf 131404458745999) (lf 666607518621007880) (lf 131404458745999) (lf 131404458745999)) (node (lf 990909030104334484) (lf 10738270240) (lf 990909030104334484) (lf 990909030104334484)) (lf 2040055)) (node (node (lf 810731505810817156) (lf 1117024658312331376) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362543129) (lf 7674512144379207122956) (lf 4362543129) (lf 4362543129)) (node (lf 140202699579551) (lf 122058944790596) (lf 140202699579551) (lf 140202699579551)) (lf 140204578824383)) (node (node (lf 6241296397) (lf 9298023803242437673012) (lf 6241296397) (lf 6241296397)) (node (lf 8523341883) (lf 5903624714399380570126) (lf 8523341883) (lf 8523341883)) (lf 1108016365720846534) (lf 3309861)) (node (node (lf 125905424130181) (lf 12013797408) (lf 125905424130181) (lf 125905424130181)) (node (lf 876611) (lf 8117504222524730900500) (lf 876611) (lf 876611)) (lf 131407411994799) (lf 3187075))) (node (node (node (lf 13356032135) (lf 878307492936286266) (lf 13356032135) (lf 13356032135)) (node (lf 1581225) (lf 90169080578056) (lf 1581225) (lf 1581225)) (node (lf 6376104027) (lf 8707709969688055742500) (lf 6376104027) (lf 6376104027)) (lf 17114833147)) (node (node (lf 14429708439) (lf 8412471985918548705304) (lf 14429708439) (lf 14429708439)) (node (lf 4228341787) (lf 7674566187574735667212) (lf 4228341787) (lf 4228341787)) (node (lf 12987084341976450695200) (lf 140750776959046) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 70926889590897)) (node (node (lf 122608365609119) (lf 846775145363636232) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953575613) (lf 107761669537806) (lf 12953575613) (lf 12953575613)) (lf 8121032805) (lf 3375425)) (node (node (lf 8486285992611741450374) (lf 1112510067393658948) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8634058124478226382986) (lf 7674566195271317061658) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 70926084186193) (lf 864774700667502616)))) (node (node (node (node (lf 1138821) (lf 1134993976845107230) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 16577708126) (lf 1417261) (lf 1417261)) (node (lf 16040730831) (lf 936833391868379162) (lf 16040730831) (lf 16040730831)) (lf 2023651)) (node (node (lf 1171597) (lf 1135012668542779456) (lf 1171597) (lf 1171597)) (node (lf 134702859460773) (lf 114358336749576) (lf 134702859460773) (lf 134702859460773)) (node (lf 8389369941) (lf 882808888037507132) (lf 8389369941) (lf 8389369941)) (lf 141304224768221)) (node (node (lf 2080595987) (lf 9297942731852075089960) (lf 2080595987) (lf 2080595987)) (node (lf 35738221977645) (lf 107761535320076) (lf 35738221977645) (lf 35738221977645)) (node (lf 15369789603) (lf 15838576744) (lf 15369789603) (lf 15369789603)) (lf 9482770506747171700928)) (node (node (lf 53330676293657) (lf 9396215820) (lf 53330676293657) (lf 53330676293657)) (node (lf 11953940565910645915652) (lf 7231817312605183361044) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 13429788193594314407980) (lf 3162463))) (node (node (node (lf 2483101701) (lf 878307491996762156) (lf 2483101701) (lf 2483101701)) (node (lf 130304812884133) (lf 5460875831733246869512) (lf 130304812884133) (lf 130304812884133)) (node (lf 8043744303020015894674) (lf 8117414157129253093408) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16712114405)) (node (node (lf 14161240211) (lf 1135030264486920288) (lf 14161240211) (lf 14161240211)) (node (lf 1466535) (lf 6936615359831718608908) (lf 1466535) (lf 1466535)) (node (lf 105785658228184424664186910) (lf 7674737355146901635140) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 9445872513900345000124)) (node (node (lf 4093861909) (lf 8855446056262632734764) (lf 4093861909) (lf 4093861909)) (node (lf 139100905971885) (lf 130851279847436) (lf 139100905971885) (lf 139100905971885)) (lf 134705543946405) (lf 3293453)) (node (node (lf 1351717) (lf 16577101844) (lf 1351717) (lf 1351717)) (node (lf 8486466157489704943750) (lf 8117414150532183326740) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 9298226494919463764140) (lf 3285391))) (node (node (node (lf 1105927) (lf 878307492130979886) (lf 1105927) (lf 1105927)) (node (lf 16174669997) (lf 7305604282303086018568) (lf 16174669997) (lf 16174669997)) (node (lf 1098999269653250196) (lf 990879885931806752) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 13872528070710259515448)) (node (node (lf 954862087049461892) (lf 1144046256076603504) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953526453) (lf 5903651734897633214476) (lf 12953526453) (lf 12953526453)) (node (lf 9371950412022486253726) (lf 140750642741316) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9445881521099733975230)) (node (node (lf 10478164998020239933452) (lf 9150666047623862812768) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 12953575583) (lf 7231844330904412749838) (lf 12953575583) (lf 12953575583)) (lf 66527500755045) (lf 3195179)) (node (node (lf 6641602578041397330052) (lf 1112510064977739808) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1794253) (lf 9445669795834234535956) (lf 1794253) (lf 1794253)) (lf 8855513644349823500462) (lf 3441021))) (node (node (node (lf 756688309476966532) (lf 1080971125435793466) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1080969475363537064) (lf 7231970428395444469768) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 14832853203) (lf 108862657576996) (lf 14832853203) (lf 14832853203)) (lf 17114816747)) (node (node (lf 10330320810210796666888) (lf 8264916047727113371672) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 138001394393243) (lf 720652913172807692) (lf 138001394393243) (lf 138001394393243)) (node (lf 141302345490641) (lf 122059750096976) (lf 141302345490641) (lf 141302345490641)) (lf 70926889525313)) (node (node (lf 122606218076303) (lf 16577003528) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953559201) (lf 8191246159524894654478) (lf 12953559201) (lf 12953559201)) (lf 66528037642281) (lf 3522881)) (node (node (lf 10920940896786378440712) (lf 1112519962998456388) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 14832738501) (lf 8707583863400931000346) (lf 14832738501) (lf 14832738501)) (lf 16175194349) (lf 1116976279800709144)))) (node (node (node (node (lf 1138823) (lf 878296496611885096) (lf 1138823) (lf 1138823)) (node (lf 4094009357) (lf 16577822828) (lf 4094009357) (lf 4094009357)) (node (lf 16040845519) (lf 129752707727386) (lf 16040845519) (lf 16040845519)) (lf 2056403)) (node (node (lf 1155209) (lf 1008922874092453972) (lf 1155209) (lf 1155209)) (node (lf 9002857885867424759956) (lf 122054918258696) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 139103053766869) (lf 108864268189756) (lf 139103053766869) (lf 139103053766869)) (lf 139105067049149)) (node (node (lf 6107389979) (lf 8855473075661373751336) (lf 6107389979) (lf 6107389979)) (node (lf 8389140541) (lf 7674737324360576057356) (lf 8389140541) (lf 8389140541)) (node (lf 1876069) (lf 140753327095916) (lf 1876069) (lf 1876069)) (lf 9482761497348356702400)) (node (node (lf 12953329823) (lf 135799082123276) (lf 12953329823) (lf 12953329823)) (node (lf 1026932878448541828) (lf 6936696429023057936404) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 139104127639781) (lf 3440993))) (node (node (node (lf 2483200005) (lf 1026927928967725100) (lf 2483200005) (lf 2483200005)) (node (lf 1433647) (lf 639585920856735752) (lf 1433647) (lf 1433647)) (node (lf 121510330785989) (lf 107762877497376) (lf 121510330785989) (lf 121510330785989)) (lf 16980549845)) (node (node (lf 5704458261) (lf 1080989267981631588) (lf 5704458261) (lf 5704458261)) (node (lf 2023615) (lf 639588119879991308) (lf 2023615) (lf 2023615)) (node (lf 140202833862871) (lf 8781541999571487998020) (lf 140202833862871) (lf 140202833862871)) (lf 70927023726687)) (node (node (lf 6241624091) (lf 9297969756748374245422) (lf 6241624091) (lf 6241624091)) (node (lf 1135012671898730668) (lf 8781641047976964751372) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 1099004218327990436) (lf 3244303)) (node (node (lf 88255274378863047984037892) (lf 10335182874) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047094343) (lf 107762072190996) (lf 7047094343) (lf 7047094343)) (lf 69826572574823) (lf 3391859))) (node (node (node (lf 4764852231) (lf 1135014320159031342) (lf 4764852231) (lf 4764852231)) (node (lf 1581231) (lf 693629116385280008) (lf 1581231) (lf 1581231)) (node (lf 118211661586583) (lf 8781650066171335786528) (lf 118211661586583) (lf 118211661586583)) (lf 1153058410315284664)) (node (node (lf 5838675991) (lf 1144050654123114616) (lf 5838675991) (lf 5838675991)) (node (lf 12953526425) (lf 7674539165976971395084) (lf 12953526425) (lf 12953526425)) (node (lf 53332690051105) (lf 1062957271447568452) (lf 53332690051105) (lf 53332690051105)) (lf 70927023841401)) (node (node (lf 52229017165839) (lf 9150666049822886068324) (lf 52229017165839) (lf 52229017165839)) (node (lf 12819226783) (lf 720654012684435470) (lf 12819226783) (lf 12819226783)) (lf 7584161895) (lf 3391797)) (node (node (lf 8412526040113556504708) (lf 882808893070671932) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1794255) (lf 129752305074196) (lf 1794255) (lf 1794255)) (lf 62129856946281) (lf 3441023))) (node (node (node (lf 1155085) (lf 1135014320964337722) (lf 1155085) (lf 1155085)) (node (lf 1482931) (lf 7305793433487435923464) (lf 1482931) (lf 1482931)) (node (lf 16846151899) (lf 120957285662756) (lf 16846151899) (lf 16846151899)) (lf 16846119099)) (node (node (lf 84122774184073) (lf 7822284261949826400280) (lf 84122774184073) (lf 84122774184073)) (node (lf 1126003273486450842) (lf 6936714439023520940044) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123709890896033) (lf 140751448047696) (lf 123709890896033) (lf 123709890896033)) (lf 70926620958785)) (node (node (lf 8191210140627843104910) (lf 1112518859460280328) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17248559289) (lf 936826794798612494) (lf 17248559289) (lf 17248559289)) (lf 893035) (lf 3227973)) (node (node (lf 12416524453) (lf 13960110160) (lf 12416524453) (lf 12416524453)) (node (lf 14832738445) (lf 7231970438291049119770) (lf 14832738445) (lf 14832738445)) (lf 141303419347153) (lf 1143997877564981272))))) (node (node (node (node (node (lf 286725) (lf 864777999202385950) (lf 286725) (lf 286725)) (node (lf 3959808045) (lf 1062963873282097232) (lf 3959808045) (lf 3959808045)) (node (lf 7449731143) (lf 107762474844186) (lf 7449731143) (lf 7449731143)) (lf 111830139851395718072385586)) (node (node (lf 43433863667727) (lf 1008913531800387648) (lf 43433863667727) (lf 43433863667727)) (node (lf 33538661720085) (lf 8781532959386884407304) (lf 33538661720085) (lf 33538661720085)) (node (lf 1810525) (lf 140748495257636) (lf 1810525) (lf 1810525)) (lf 70926889492573)) (node (node (lf 101715631349897) (lf 8855446048566051340318) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362575931) (lf 7231970430594467725324) (lf 4362575931) (lf 4362575931)) (node (lf 1153045214564941984) (lf 14764802140) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141304358904033)) (node (node (lf 4362346527) (lf 846775145632071692) (lf 4362346527) (lf 4362346527)) (node (lf 680003) (lf 8191345238716696985614) (lf 680003) (lf 680003)) (lf 16040943843) (lf 3342667))) (node (node (node (lf 1335435) (lf 1080971124227833896) (lf 1335435) (lf 1335435)) (node (lf 12684992677) (lf 130853897093224) (lf 12684992677) (lf 12684992677)) (node (lf 1080987069898670284) (lf 90170691190816) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 9224480056518695862450)) (node (node (lf 1712289) (lf 1008923973604081750) (lf 1712289) (lf 1712289)) (node (lf 93696104730989123072213014) (lf 990866691792273416) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1008927827197329612) (lf 12617318460) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 141304224522429)) (node (node (lf 981886983751221386) (lf 9150368781461153497132) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 106115557187765) (lf 8117504218126684389388) (lf 106115557187765) (lf 106115557187765)) (node (lf 107598678058756990325784612) (lf 1153042459476688988) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3318163)) (node (node (lf 15101075617) (lf 98415820996622) (lf 15101075617) (lf 15101075617)) (node (lf 6912794631) (lf 720657311219318804) (lf 6912794631) (lf 6912794631)) (lf 139104396091565) (lf 3408231))) (node (node (node (lf 13221568645) (lf 1116987274916986924) (lf 13221568645) (lf 13221568645)) (node (lf 16040452263) (lf 7305577260705321746440) (lf 16040452263) (lf 16040452263)) (node (lf 134705007206549) (lf 936836690403262496) (lf 134705007206549) (lf 134705007206549)) (lf 991351)) (node (node (lf 99516071190661) (lf 1117019164512288870) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825639465) (lf 5903624713299868942348) (lf 3825639465) (lf 3825639465)) (node (lf 140202699612375) (lf 936856481612562500) (lf 140202699612375) (lf 140202699612375)) (lf 141304358887615)) (node (node (lf 6241394701) (lf 9298276001523035996206) (lf 6241394701) (lf 6241394701)) (node (lf 4362592287) (lf 1071933684510949388) (lf 4362592287) (lf 4362592287)) (lf 108203214755541699262988326) (lf 3490077)) (node (node (lf 125906229436579) (lf 1112492472791433248) (lf 125906229436579) (lf 125906229436579)) (node (lf 7046995977) (lf 108861583835156) (lf 7046995977) (lf 7046995977)) (lf 110621361578709332567638062) (lf 3408249))) (node (node (node (lf 11208351879) (lf 1135014320561684532) (lf 11208351879) (lf 11208351879)) (node (lf 1581229) (lf 6936714436824497684488) (lf 1581229) (lf 1581229)) (node (lf 1108007568553853078) (lf 7231970443788607258660) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8523849851)) (node (node (lf 10671546515) (lf 6420223625954293252120) (lf 10671546515) (lf 10671546515)) (node (lf 9150449853405299277976) (lf 6051252709085342334988) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332555735073) (lf 13288407110) (lf 53332555735073) (lf 53332555735073)) (lf 70927023743073)) (node (node (lf 105014166282395) (lf 806222407751811080) (lf 105014166282395) (lf 105014166282395)) (node (lf 96718788228421268288241696) (lf 103363622961166) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 66528037642341) (lf 3506491)) (node (node (lf 15503532199) (lf 13154803780) (lf 15503532199) (lf 15503532199)) (node (lf 1925339) (lf 6051252716781923729434) (lf 1925339) (lf 1925339)) (lf 70926084202577) (lf 774702708119928856)))) (node (node (node (node (lf 548899) (lf 1080971123556745246) (lf 548899) (lf 548899)) (node (lf 1342130966965370924) (lf 14765416540) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 7449731087) (lf 891797395594592282) (lf 7449731087) (lf 7449731087)) (lf 2007251)) (node (node (lf 9961593105864873598982) (lf 1080971125838446656) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 103916265447573) (lf 891787499989942280) (lf 103916265447573) (lf 103916265447573)) (node (lf 8389369947) (lf 7305793462074738245692) (lf 8389369947) (lf 8389369947)) (lf 68726792364093)) (node (node (lf 828746454143238280) (lf 8855211866882985787432) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4094124077) (lf 846753702739410956) (lf 4094124077) (lf 4094124077)) (node (lf 6913040483) (lf 14899019870) (lf 6913040483) (lf 6913040483)) (lf 141303956250849)) (node (node (lf 53330676293663) (lf 936847138179645452) (lf 53330676293663) (lf 53330676293663)) (node (lf 1728707) (lf 8781650056275731136526) (lf 1728707) (lf 1728707)) (lf 68726792429613) (lf 3342673))) (node (node (node (lf 1597603) (lf 878297596391964716) (lf 1597603) (lf 1597603)) (node (lf 15906349229) (lf 76974940848136) (lf 15906349229) (lf 15906349229)) (node (lf 14295916691) (lf 8781388857392947822624) (lf 14295916691) (lf 14295916691)) (lf 8389566517)) (node (node (lf 10403094675) (lf 1117015862219309152) (lf 10403094675) (lf 10403094675)) (node (lf 1515671) (lf 5460875833932270125068) (lf 1515671) (lf 1515671)) (node (lf 1135030266232471756) (lf 990895279094595644) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 139104127525053)) (node (node (lf 4093911067) (lf 9297969755648862617644) (lf 4093911067) (lf 4093911067)) (node (lf 139100906021037) (lf 122055186694156) (lf 139100906021037) (lf 139100906021037)) (lf 134706081079493) (lf 3195149)) (node (node (lf 11208532131) (lf 1112496870032703508) (lf 11208532131) (lf 11208532131)) (node (lf 963883583311200390) (lf 90169885884436) (lf 963883583311200390) (lf 963883583311200390)) (lf 9298240007368016167084) (lf 3309933))) (node (node (node (lf 11074183301) (lf 1144008872681259052) (lf 11074183301) (lf 11074183301)) (node (lf 1071961176664227982) (lf 5903651732698609958920) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1098999269653364884) (lf 129753110380576) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2089207)) (node (node (lf 954846693886673028) (lf 1117024662070427760) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8120705081) (lf 81373255860236) (lf 8120705081) (lf 8120705081)) (node (lf 9371954918371161194702) (lf 13154189380) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 140203773386943)) (node (node (lf 6241624085) (lf 8855446067257749012544) (lf 6241624085) (lf 6241624085)) (node (lf 8523341871) (lf 81373390077966) (lf 8523341871) (lf 8523341871)) (lf 1108016365720846502) (lf 3326245)) (node (node (lf 99517413499013) (lf 10738393120) (lf 99517413499013) (lf 99517413499013)) (node (lf 1486246157188972610) (lf 8191291198819703324692) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 140203773452463) (lf 3219847))) (node (node (node (lf 1122313) (lf 954870335869190202) (lf 1122313) (lf 1122313)) (node (lf 16174817449) (lf 8117306057544056471560) (lf 16174817449) (lf 16174817449)) (node (lf 6241869851) (lf 7305793448880598712356) (lf 6241869851) (lf 6241869851)) (lf 16980599019)) (node (node (lf 14429642887) (lf 8486258962213521129496) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 87970325725196) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025212113) (lf 990900776652734534) (lf 123710025212113) (lf 123710025212113)) (lf 70926889590881)) (node (node (lf 87421577519247) (lf 882803942382665736) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575585) (lf 8117450176030667472910) (lf 12953575585) (lf 12953575585)) (lf 66527500738601) (lf 3408193)) (node (node (lf 1384489) (lf 1112511166905303108) (lf 1384489) (lf 1384489)) (node (lf 14027432133) (lf 87971265249306) (lf 14027432133) (lf 14027432133)) (lf 70926084153425) (lf 878307490654584856)))) (node (node (node (node (lf 1204357) (lf 1135014319085289502) (lf 1204357) (lf 1204357)) (node (lf 4094009381) (lf 1466472) (lf 4094009381) (lf 4094009381)) (node (lf 14966972615) (lf 120956614574106) (lf 14966972615) (lf 14966972615)) (lf 2023635)) (node (node (lf 1171593) (lf 1135014321366990912) (lf 1171593) (lf 1171593)) (node (lf 134702859460757) (lf 8117504215927661133832) (lf 134702859460757) (lf 134702859460757)) (node (lf 12839492374438441861204) (lf 8707746011679214305340) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304224768189)) (node (node (lf 3959676955) (lf 8486529186987256873000) (lf 3959676955) (lf 3959676955)) (node (lf 4362575925) (lf 8117450174931155845132) (lf 4362575925) (lf 4362575925)) (node (lf 15772475619) (lf 15972810856) (lf 15772475619) (lf 15772475619)) (lf 9482770506747171569856)) (node (node (lf 10805829785) (lf 16577036300) (lf 10805829785) (lf 10805829785)) (node (lf 125908377182341) (lf 7674539170375017906196) (lf 125908377182341) (lf 125908377182341)) (lf 13429788191944845590572) (lf 3318163))) (node (node (node (lf 1409392645) (lf 954857688331354156) (lf 1409392645) (lf 1409392645)) (node (lf 130303739076749) (lf 7305550239107557474312) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 846764697855688736) (lf 1744981) (lf 1744981)) (lf 16712114389)) (node (node (lf 1220629) (lf 1144037459983581280) (lf 1220629) (lf 1220629)) (node (lf 1466519) (lf 7231763265011608305676) (lf 1466519) (lf 1466519)) (node (lf 105785658228184424664121374) (lf 108864805060676) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 9445872513899808129212)) (node (node (lf 6241345557) (lf 9298167914032467279916) (lf 6241345557) (lf 6241345557)) (node (lf 864795044787683500) (lf 140746884644876) (lf 864795044787683500) (lf 864795044787683500)) (lf 1099008066820260036) (lf 3326221)) (node (node (lf 55528894308389) (lf 806232304564568090) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436399685) (lf 846758100785922068) (lf 5436399685) (lf 5436399685)) (lf 9298240007367613317292) (lf 3309935))) (node (node (node (lf 1006706695) (lf 1008901983371526190) (lf 1006706695) (lf 1006706695)) (node (lf 12953444521) (lf 7674539163777948139528) (lf 12953444521) (lf 12953444521)) (node (lf 1761367) (lf 8707854082677108604960) (lf 1761367) (lf 1761367)) (lf 13872496543863466164280)) (node (node (lf 954862087250813060) (lf 1144046259834699888) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12416622761) (lf 6051225687487578062860) (lf 12416622761) (lf 12416622761)) (node (lf 1843297) (lf 990899677141106756) (lf 1843297) (lf 1843297)) (lf 9445881518900173848766)) (node (node (lf 1302559) (lf 9298240000213807661152) (lf 1302559) (lf 1302559)) (node (lf 17114341567) (lf 87970459942926) (lf 17114341567) (lf 17114341567)) (lf 7047274597) (lf 3244331)) (node (node (lf 8412526040113757855906) (lf 936847139790258212) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1925325) (lf 120956211920916) (lf 1925325) (lf 1925325)) (lf 9372026984762365821102) (lf 3359103))) (node (node (node (lf 1155211) (lf 1116994971498381370) (lf 1155211) (lf 1155211)) (node (lf 434227) (lf 7305757404690416893960) (lf 434227) (lf 434227)) (node (lf 16846135515) (lf 8117459195324550135844) (lf 16846135515) (lf 16846135515)) (lf 17114816731)) (node (node (lf 10330428900450345598996) (lf 8855211858086892765208) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 855787295844221082) (lf 8707583855704349605900) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123710025113761) (lf 13959495760) (lf 123710025113761) (lf 123710025113761)) (lf 70926889394241)) (node (node (lf 7010483411371519295630) (lf 98415418343432) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17248559293) (lf 891790798524825614) (lf 17248559293) (lf 17248559293)) (lf 7584161833) (lf 3547567)) (node (node (lf 11342766245) (lf 13289021510) (lf 11342766245) (lf 11342766245)) (node (lf 15906480325) (lf 7674584209669826576410) (lf 15906480325) (lf 15906480325)) (lf 141303419363537) (lf 1116999920173121560)))) (node (node (node (node (lf 1204359) (lf 837761898996252712) (lf 1204359) (lf 1204359)) (node (lf 7315365933) (lf 15973376110) (lf 7315365933) (lf 7315365933)) (node (lf 14966972559) (lf 130852219371546) (lf 14966972559) (lf 14966972559)) (lf 2056371)) (node (node (lf 1319053) (lf 1117009268907638868) (lf 1319053) (lf 1319053)) (node (lf 9002839869819446395028) (lf 9127657480) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709890928845) (lf 891816087292264508) (lf 123709890928845) (lf 123709890928845)) (lf 141304224719085)) (node (node (lf 102815008776339) (lf 9150620980841263448104) (lf 102815008776339) (lf 102815008776339)) (node (lf 4094074925) (lf 108861046964236) (lf 4094074925) (lf 4094074925)) (node (lf 59930430971973) (lf 140753461313646) (lf 59930430971973) (lf 59930430971973)) (lf 3162371)) (node (node (lf 15100813471) (lf 1062947927746248716) (lf 15100813471) (lf 15100813471)) (node (lf 1026937276495052932) (lf 7231844334202947633172) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 130307900350637) (lf 3490145))) (node (node (node (lf 4630683653) (lf 1035935128222482476) (lf 4630683653) (lf 4630683653)) (node (lf 3154436111) (lf 5682263782215928414216) (lf 3154436111) (lf 3154436111)) (node (lf 121510330785941) (lf 8117450185926272122912) (lf 121510330785941) (lf 121510330785941)) (lf 16980549813)) (node (node (lf 5704687637) (lf 1117018065000661092) (lf 5704687637) (lf 5704687637)) (node (lf 1368215) (lf 8707502790911056789516) (lf 1368215) (lf 1368215)) (node (lf 123710025162911) (lf 9445624786226239815748) (lf 123710025162911) (lf 123710025162911)) (lf 115457138711704186634616894)) (node (node (lf 2214764557) (lf 9297996778346138517550) (lf 2214764557) (lf 2214764557)) (node (lf 1135011022429913260) (lf 999876090070286348) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 1099008066820014244) (lf 3293455)) (node (node (lf 88255274414894044026257412) (lf 12013748250) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5436399625) (lf 8117450179329202356244) (lf 5436399625) (lf 5436399625)) (lf 69826438324271) (lf 3424627))) (node (node (node (lf 10134560903) (lf 878304193998700596) (lf 10134560903) (lf 10134560903)) (node (lf 16174817455) (lf 6936696422425988169736) (lf 16174817455) (lf 16174817455)) (node (lf 122609976533143) (lf 1062937480238268448) (lf 122609976533143) (lf 122609976533143)) (lf 1153058410315284664)) (node (node (lf 10268893331) (lf 1144050657881211000) (lf 10268893331) (lf 10268893331)) (node (lf 16711688377) (lf 84671790792716) (lf 16711688377) (lf 16711688377)) (node (lf 70925010329681) (lf 1071964470836527172) (lf 70925010329681) (lf 70925010329681)) (lf 70927023841345)) (node (node (lf 52228882915343) (lf 9150666050922397696102) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325167) (lf 8707583856803861233678) (lf 17114325167) (lf 17114325167)) (lf 62129454243881) (lf 3473717)) (node (node (lf 8412526040113757855876) (lf 16577429564) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1925327) (lf 130851816718356) (lf 1925327) (lf 1925327)) (lf 70926084202605) (lf 94567328669740))) (node (node (node (lf 147337511018500) (lf 1144021520219095098) (lf 147337511018500) (lf 147337511018500)) (node (lf 1532083) (lf 7674728314962298044424) (lf 1532083) (lf 1532083)) (node (lf 14967070875) (lf 122056797306916) (lf 14967070875) (lf 14967070875)) (lf 9372081034554964132026)) (node (node (lf 88520954929289) (lf 8855301930079440338968) (lf 88520954929289) (lf 88520954929289)) (node (lf 1126004372998078618) (lf 7231862344203410636812) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 141302345474209) (lf 8191345275000580702288) (lf 141302345474209) (lf 141302345474209)) (lf 70926084087873)) (node (node (lf 8191210140627843072142) (lf 1153019920025387016) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17248559265) (lf 120955809267726) (lf 17248559265) (lf 17248559265)) (lf 909419) (lf 3260741)) (node (node (lf 11342749833) (lf 13959618640) (lf 11342749833) (lf 11342749833)) (node (lf 15906480269) (lf 103364428267546) (lf 15906480269) (lf 15906480269)) (lf 17248952557) (lf 774706006654812190))))) (node (node (node (node (node (lf 548869) (lf 878307491057238046) (lf 548869) (lf 548869)) (node (lf 7181033507) (lf 1071971072536854608) (lf 7181033507) (lf 7181033507)) (node (lf 5302181903) (lf 8117450182627737239578) (lf 5302181903) (lf 5302181903)) (lf 2023669)) (node (node (lf 1216014782356905990) (lf 1026927930309902400) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 93091568025198314593337380) (lf 9445615746041636225032) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 68725987057755) (lf 8191345250811324891172) (lf 68725987057755) (lf 68725987057755)) (lf 70926889492541)) (node (node (lf 6789122479188201341064) (lf 6420241649148895789096) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 68723839311931) (lf 7305757406889440149516) (lf 68723839311931) (lf 68723839311931)) (node (lf 9445746397716005126304) (lf 129757136912476) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 141304224751841)) (node (node (lf 6509830175) (lf 1112492471449255948) (lf 6509830175) (lf 6509830175)) (node (lf 811075) (lf 990869990327156750) (lf 811075) (lf 811075)) (lf 16846282987) (lf 3178833))) (node (node (node (lf 1597579) (lf 1116999921246863400) (lf 1597579) (lf 1597579)) (node (lf 11611185293) (lf 7231754255613330292744) (lf 11611185293) (lf 11611185293)) (node (lf 5839167571) (lf 8117306070738196004896) (lf 5839167571) (lf 5839167571)) (lf 8389599349)) (node (node (lf 936836692953890952) (lf 1135024766928781398) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 1515699) (lf 999873891047030792) (lf 1515699) (lf 1515699)) (node (lf 1135030266232520916) (lf 129754989428796) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 139104664527069)) (node (node (lf 8043618172539877081226) (lf 9371729710346070769708) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139101174472891) (lf 936825695286984716) (lf 139101174472891) (lf 139101174472891)) (lf 130307497681093) (lf 3547567)) (node (node (lf 1008911880453079192) (lf 806229005626982420) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 127008023109831) (lf 7231862348601457147924) (lf 127008023109831) (lf 127008023109831)) (lf 139104127590605) (lf 3457383))) (node (node (node (lf 10000375941) (lf 1116999921515298860) (lf 10000375941) (lf 10000375941)) (node (lf 16040583343) (lf 7674512142180183867400) (lf 16040583343) (lf 16040583343)) (node (lf 134704470204565) (lf 120957017227296) (lf 134704470204565) (lf 134704470204565)) (lf 1040503)) (node (node (lf 117108257235077) (lf 1135033563021803622) (lf 117108257235077) (lf 117108257235077)) (node (lf 8120639541) (lf 6936642381429482881036) (lf 8120639541) (lf 8120639541)) (node (lf 122610245099679) (lf 8707800059272789360708) (lf 122610245099679) (lf 122610245099679)) (lf 141304358756543)) (node (node (lf 6241624097) (lf 7084387492795500675124) (lf 6241624097) (lf 6241624097)) (node (lf 8523358271) (lf 1152998479011577868) (lf 8523358271) (lf 8523358271)) (lf 131407143526599) (lf 3195173)) (node (node (lf 99517413531813) (lf 936847139521822752) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047094281) (lf 891794097059708948) (lf 7047094281) (lf 7047094281)) (lf 140203907735783) (lf 3424633))) (node (node (node (lf 13355835527) (lf 1144021519816441908) (lf 13355835527) (lf 13355835527)) (node (lf 16174817453) (lf 7231862342004387381256) (lf 16174817453) (lf 16174817453)) (node (lf 9076798001593970114710) (lf 7305757420083579682852) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8389615675)) (node (node (lf 14429642899) (lf 7084306412609045069848) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 6936696424625011425292) (lf 1531963) (lf 1531963)) (node (lf 70925010313249) (lf 129755660517446) (lf 70925010313249) (lf 70925010313249)) (lf 70927023743041)) (node (node (lf 122606352326811) (lf 806225706286743560) (lf 122606352326811) (lf 122606352326811)) (node (lf 11806492703664705601568) (lf 8117414147233648443406) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 7584161893) (lf 3522875)) (node (node (lf 15503515811) (lf 16577495108) (lf 15503515811) (lf 15503515811)) (node (lf 1794187) (lf 6936696432321592819738) (lf 1794187) (lf 1794187)) (lf 70926084186217) (lf 837753102903230488)))) (node (node (node (node (lf 9518817198302440767492) (lf 1116979578335592478) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1342130966965354530) (lf 14764925020) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14027448519) (lf 114359544709146) (lf 14027448519) (lf 14027448519)) (lf 2007219)) (node (node (lf 13892837519) (lf 1116998270033264704) (lf 13892837519) (lf 13892837519)) (node (lf 101716973625493) (lf 8781541966586139164680) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510321749) (lf 107764756545596) (lf 6510321749) (lf 6510321749)) (lf 114852675792889672658288700)) (node (node (lf 828750302635278472) (lf 9150359772062875484200) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723570860077) (lf 7305793435686459179020) (lf 68723570860077) (lf 68723570860077)) (node (lf 15504023779) (lf 130856782774366) (lf 15504023779) (lf 15504023779)) (lf 141303956119745)) (node (node (lf 4362346521) (lf 9395658764) (lf 4362346521) (lf 4362346521)) (node (lf 1859779) (lf 5903651739295679725588) (lf 1859779) (lf 1859779)) (lf 13429788193594314408036) (lf 3391829))) (node (node (node (lf 7158066364012550996100) (lf 837764098019508268) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15906218125) (lf 630578721601978376) (lf 15906218125) (lf 15906218125)) (node (lf 14698602707) (lf 7231970441589584003104) (lf 14698602707) (lf 14698602707)) (lf 7852564533)) (node (node (lf 14161191059) (lf 1117015865977405536) (lf 14161191059) (lf 14161191059)) (node (lf 2023609) (lf 5682236762817187397644) (lf 2023609) (lf 2023609)) (node (lf 1826911) (lf 8707854098070271393852) (lf 1826911) (lf 1826911)) (lf 9445872513900345131228)) (node (node (lf 6241394715) (lf 7084387488397454164012) (lf 6241394715) (lf 6241394715)) (node (lf 106115557138605) (lf 9396092940) (lf 106115557138605) (lf 106115557138605)) (lf 134706081079461) (lf 3244301)) (node (node (lf 15235063971) (lf 936847138716516372) (lf 15235063971) (lf 15235063971)) (node (lf 1035941177349128326) (lf 7231970434992514236436) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 8855504637150434525356) (lf 3342701))) (node (node (node (lf 13221666949) (lf 1144021519279570988) (lf 13221666949) (lf 13221666949)) (node (lf 11745468585) (lf 6936669400828223897608) (lf 11745468585) (lf 11745468585)) (node (lf 1098995421161226388) (lf 130852622024736) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2023655)) (node (node (lf 954862087250813074) (lf 1135039056821846128) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3825541145) (lf 8117234002149041668108) (lf 3825541145) (lf 3825541145)) (node (lf 8265145767599913156766) (lf 129755526299716) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9445881521099734106334)) (node (node (lf 6241624077) (lf 9150593972437638709312) (lf 6241624077) (lf 6241624077)) (node (lf 12953575611) (lf 84671925010446) (lf 12953575611) (lf 12953575611)) (lf 1108012517094375590) (lf 3424553)) (node (node (lf 125906229502117) (lf 16577200160) (lf 125906229502117) (lf 125906229502117)) (node (lf 1695949) (lf 936830093333495828) (lf 1695949) (lf 1695949)) (lf 9372026984762366017742) (lf 3391869))) (node (node (node (lf 2751668233) (lf 1008908580441292858) (lf 2751668233) (lf 2751668233)) (node (lf 1974441) (lf 738665112659066888) (lf 1974441) (lf 1974441)) (node (lf 6376087579) (lf 7674728330355460833316) (lf 6376087579) (lf 6376087579)) (lf 16980599003)) (node (node (lf 7895918115861830975622) (lf 9150341748868272947224) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105016045559963) (lf 8117288045344570212364) (lf 105016045559963) (lf 105016045559963)) (node (lf 141302345490653) (lf 9445723866517553774662) (lf 141302345490653) (lf 141302345490653)) (lf 70926889590849)) (node (node (lf 122606218076311) (lf 936847137911209992) (lf 122606218076311) (lf 122606218076311)) (node (lf 17248559295) (lf 882783599270068238) (lf 17248559295) (lf 17248559295)) (lf 7047258153) (lf 3440961)) (node (node (lf 57727112224777) (lf 107764152860740) (lf 57727112224777) (lf 57727112224777)) (node (lf 14832771277) (lf 8117288053041151606810) (lf 14832771277) (lf 14832771277)) (lf 141303419363565) (lf 1008889888743620632)))) (node (node (node (node (lf 1335429) (lf 1144001176099864606) (lf 1335429) (lf 1335429)) (node (lf 3020201997) (lf 2023528) (lf 3020201997) (lf 3020201997)) (node (lf 16040714439) (lf 122056126218266) (lf 16040714439) (lf 16040714439)) (lf 2023603)) (node (node (lf 1319055) (lf 1144019867797536832) (lf 1319055) (lf 1319055)) (node (lf 134702322458773) (lf 936823496263729160) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709890978005) (lf 8781532987974186729532) (lf 123709890978005) (lf 123709890978005)) (lf 139105067180253)) (node (node (lf 6107160603) (lf 8855464068462118993960) (lf 6107160603) (lf 6107160603)) (node (lf 4362575917) (lf 882782499758440460) (lf 4362575917) (lf 4362575917)) (node (lf 15504007331) (lf 17180917864) (lf 15504007331) (lf 15504007331)) (lf 9482770506746634698944)) (node (node (lf 106113677910169) (lf 1112510063635562508) (lf 106113677910169) (lf 106113677910169)) (node (lf 1026937276964839618) (lf 84672327663636) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 13429788193594314358828) (lf 3342687))) (node (node (node (lf 2483134469) (lf 963864887586111532) (lf 2483134469) (lf 2483134469)) (node (lf 130304812884109) (lf 7674485120582419595272) (lf 130304812884109) (lf 130304812884109)) (node (lf 51132995510293) (lf 8707709967489032486944) (lf 51132995510293) (lf 51132995510293)) (lf 16712114357)) (node (node (lf 46732801122323) (lf 1144037463741677664) (lf 46732801122323) (lf 46732801122323)) (node (lf 1564839) (lf 78074720927756) (lf 1564839) (lf 1564839)) (node (lf 123710025195735) (lf 8191246189211708604484) (lf 123710025195735) (lf 123710025195735)) (lf 9445872510601273245884)) (node (node (lf 4093861901) (lf 8486529189186280128556) (lf 4093861901) (lf 4093861901)) (node (lf 9298023808194401697964) (lf 8191345237617185357836) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1099008066820260004) (lf 3162383)) (node (node (lf 55528894341157) (lf 882803943590625306) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047012421) (lf 7305793440084505690132) (lf 7047012421) (lf 7047012421)) (lf 1957999) (lf 3342703))) (node (node (node (lf 1543626759) (lf 1080971124630487086) (lf 1543626759) (lf 1543626759)) (node (lf 1433769) (lf 84671522357256) (lf 1433769) (lf 1433769)) (node (lf 52232641470535) (lf 8781641058972081029152) (lf 52232641470535) (lf 52232641470535)) (lf 13872528070710259417144)) (node (node (lf 1237015) (lf 1135043454868357240) (lf 1237015) (lf 1237015)) (node (lf 12416622745) (lf 6936669403027247153164) (lf 12416622745) (lf 12416622745)) (node (lf 53332690051153) (lf 8707854102468317904964) (lf 53332690051153) (lf 53332690051153)) (lf 9408965512754617893054)) (node (node (lf 18144022454287) (lf 9298276029010826690656) (lf 18144022454287) (lf 18144022454287)) (node (lf 12819325087) (lf 8117288046444081840142) (lf 12819325087) (lf 12819325087)) (lf 57731273498665) (lf 3309867)) (node (node (lf 8412490009117514285188) (lf 98417297391652) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1679499) (lf 122055723565076) (lf 1679499) (lf 1679499)) (lf 9372026984762097385646) (lf 3383707))) (node (node (node (lf 1171595) (lf 1116999922454822970) (lf 1171595) (lf 1171595)) (node (lf 483379) (lf 103363220307976) (lf 483379) (lf 483379)) (node (lf 14832853147) (lf 8707755005684329529380) (lf 14832853147) (lf 14832853147)) (lf 17114816699)) (node (node (lf 10330428900450345582600) (lf 9150368770466037219352) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1126004373065261234) (lf 8781370831999322030092) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 141302345490593) (lf 129756331606096) (lf 141302345490593) (lf 141302345490593)) (lf 70926621089889)) (node (node (lf 8191075032088930599054) (lf 135798813687816) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 141300197728417) (lf 114358739402766) (lf 141300197728417) (lf 141300197728417)) (lf 8121032745) (lf 3178821)) (node (node (lf 92919941079177) (lf 16577511494) (lf 92919941079177) (lf 92919941079177)) (node (lf 13758931085) (lf 90170288537626) (lf 13758931085) (lf 13758931085)) (lf 17248952559) (lf 1134990678310223896)))) (node (node (node (node (lf 1335431) (lf 878307491728326696) (lf 1335431) (lf 1335431)) (node (lf 7315234829) (lf 16577839214) (lf 7315234829) (lf 7315234829)) (node (lf 16040714383) (lf 140747824168986) (lf 16040714383) (lf 16040714383)) (lf 1859795)) (node (node (lf 1712269) (lf 1135023663659057236) (lf 1712269) (lf 1712269)) (node (lf 516153) (lf 129751499767816) (lf 516153) (lf 516153)) (node (lf 139103322218709) (lf 114361826410556) (lf 139103322218709) (lf 139103322218709)) (lf 141304224719037)) (node (node (lf 837756402512576650) (lf 9150666016837537234984) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 68723570810925) (lf 891789699013197836) (lf 68723570810925) (lf 68723570810925)) (node (lf 59930430971941) (lf 999920070535397468) (lf 59930430971941) (lf 59930430971941)) (lf 3195139)) (node (node (lf 123708011454623) (lf 1153019920293822476) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412670172895966150788) (lf 7674566191972782178324) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 139104396091621) (lf 3514795))) (node (node (node (lf 4630814725) (lf 1080958477897957420) (lf 4630814725) (lf 4630814725)) (node (lf 7449468967) (lf 5903624711100845686792) (lf 7449468967) (lf 7449468967)) (node (lf 117112149942421) (lf 882793494874718240) (lf 117112149942421) (lf 117112149942421)) (lf 16443547861)) (node (node (lf 99516071190675) (lf 1135032463510175844) (lf 99516071190675) (lf 99516071190675)) (node (lf 2023575) (lf 8781289767206029213708) (lf 2023575) (lf 2023575)) (node (lf 140202833862863) (lf 114362363281476) (lf 140202833862863) (lf 140202833862863)) (lf 141304358985967)) (node (node (lf 4093911061) (lf 9298023799943902789678) (lf 4093911061) (lf 4093911061)) (node (lf 1135012671898681516) (lf 8707863078881247084556) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 1892455) (lf 3326223)) (node (node (lf 99517145063587) (lf 10335739930) (lf 99517145063587) (lf 99517145063587)) (node (lf 7047012361) (lf 8191237155624174780436) (lf 7047012361) (lf 7047012361)) (lf 69826438291503) (lf 3473779))) (node (node (node (lf 11208302727) (lf 878307492533633076) (lf 11208302727) (lf 11208302727)) (node (lf 1974447) (lf 7231844327605877866504) (lf 1974447) (lf 1974447)) (node (lf 1108007568553951430) (lf 1071944679627227168) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 136905708437688)) (node (node (lf 10671562903) (lf 1144052853146370172) (lf 10671562903) (lf 10671562903)) (node (lf 12416524441) (lf 8117261023746805940236) (lf 12416524441) (lf 12416524441)) (node (lf 53332689952801) (lf 114362497499206) (lf 53332689952801) (lf 53332689952801)) (lf 70927023808625)) (node (node (lf 52228882882575) (lf 9372026979807314968678) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114325151) (lf 8781370833098833657870) (lf 17114325151) (lf 17114325151)) (lf 8121032807) (lf 3359031)) (node (node (lf 1368103) (lf 1112510066856788028) (lf 1368103) (lf 1368103)) (node (lf 1695883) (lf 140747421515796) (lf 1695883) (lf 1695883)) (lf 62129856946257) (lf 105562444947520))) (node (node (node (lf 918828891447050372) (lf 954870336271843392) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1466531) (lf 107761266884616) (lf 1466531) (lf 1466531)) (node (lf 14698569883) (lf 11006705700) (lf 14698569883) (lf 14698569883)) (lf 2072701)) (node (node (lf 88520954912905) (lf 8855446045267516456984) (lf 88520954912905) (lf 88520954912905)) (node (lf 1548349) (lf 7305649320498383061004) (lf 1548349) (lf 1548349)) (node (lf 141302345375905) (lf 990906274210873424) (lf 141302345375905) (lf 141302345375905)) (lf 141304359002361)) (node (node (lf 8191210140077751713934) (lf 806222408020246540) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9445602264933595545760) (lf 122055320911886) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16040960235) (lf 3162443)) (node (node (lf 101716168319113) (lf 16577593424) (lf 101716168319113) (lf 101716168319113)) (node (lf 6376005711) (lf 8117414153830718210074) (lf 6376005711) (lf 6376005711)) (lf 16175177937) (lf 783713205909569566))))) (node (node (node (node (node (lf 286727) (lf 954870333990141982) (lf 286727) (lf 286727)) (node (lf 1342104577880981538) (lf 1153035865829670992) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 7449862223) (lf 882790196339834906) (lf 7449862223) (lf 7449862223)) (lf 2056437)) (node (node (lf 1216014783430647814) (lf 1035935129564659776) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 93091568025198314593337364) (lf 108860778528776) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510321755) (lf 8707854084876131860516) (lf 6510321755) (lf 6510321755)) (lf 70926889361469)) (node (node (lf 720660063086346376) (lf 7084324435803647606824) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4094124085) (lf 103363488743436) (lf 4094124085) (lf 4094124085)) (node (lf 1153045214564843680) (lf 130856648556636) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 141304224686305)) (node (node (lf 35736342749209) (lf 882803942651101196) (lf 35736342749209) (lf 35736342749209)) (node (lf 1614019) (lf 8707854072781503954958) (lf 1614019) (lf 1614019)) (lf 1126030764565946594) (lf 3211601))) (node (node (node (lf 1335443) (lf 1135014319756378152) (lf 1335443) (lf 1335443)) (node (lf 15906218149) (lf 7305541231908302716936) (lf 15906218149) (lf 15906218149)) (node (lf 14430150867) (lf 8191093047033168429088) (lf 14430150867) (lf 14430150867)) (lf 8121131093)) (node (node (lf 1204243) (lf 1080987065200279648) (lf 1204243) (lf 1204243)) (node (lf 1564857) (lf 8707863076682223829000) (lf 1564857) (lf 1564857)) (node (lf 1135030266232520908) (lf 130854501072956) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 139104664527037)) (node (node (lf 2214813717) (lf 6862999537914772619308) (lf 2214813717) (lf 2214813717)) (node (lf 103916399665325) (lf 9445669791436188024844) (lf 103916399665325) (lf 103916399665325)) (lf 130307497681061) (lf 3227913)) (node (node (lf 1335331) (lf 846775146168942612) (lf 1335331) (lf 1335331)) (node (lf 127008023044231) (lf 7305649324896429572116) (lf 127008023044231) (lf 127008023044231)) (lf 139104127590573) (lf 3178861))) (node (node (node (lf 11074117765) (lf 1135001673426501676) (lf 11074117765) (lf 11074117765)) (node (lf 16040452239) (lf 81372987424776) (lf 16040452239) (lf 16040452239)) (node (lf 1098999269653364932) (lf 122056528871456) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 974951)) (node (node (lf 117110136316053) (lf 1144040762276560998) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362543145) (lf 7231790286609372577804) (lf 4362543145) (lf 4362543145)) (node (lf 140202699612319) (lf 120959433146436) (lf 140202699612319) (lf 140202699612319)) (lf 140204578824415)) (node (node (lf 4093812749) (lf 7822284277342989189172) (lf 4093812749) (lf 4093812749)) (node (lf 4228341791) (lf 9445795892225754628108) (lf 4228341791) (lf 4228341791)) (lf 131407143297191) (lf 3227941)) (node (node (lf 125906229469349) (lf 10737836064) (lf 125906229469349) (lf 125906229469349)) (node (lf 876623) (lf 114359142055956) (lf 876623) (lf 876623)) (lf 140203907735727) (lf 3449251))) (node (node (node (lf 13355901063) (lf 864793392365174842) (lf 13355901063) (lf 13355901063)) (node (lf 1974445) (lf 7305649318299359805448) (lf 1974445) (lf 1974445)) (node (lf 1794139) (lf 103365099356196) (lf 1794139) (lf 1794139)) (lf 8523833403)) (node (node (lf 10671546503) (lf 8264898033328603856920) (lf 10671546503) (lf 10671546503)) (node (lf 4094124059) (lf 7231844329804901122060) (lf 4094124059) (lf 4094124059)) (node (lf 70925010214945) (lf 130855172161606) (lf 70925010214945) (lf 70925010214945)) (lf 70927023611969)) (node (node (lf 122606352326807) (lf 1112477078017802248) (lf 122606352326807) (lf 122606352326807)) (node (lf 11806492703664705568800) (lf 7674728318260832927758) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 62129454227497) (lf 3350935)) (node (node (lf 15503581351) (lf 990899682174271556) (lf 15503581351) (lf 15503581351)) (node (lf 1925259) (lf 7231844337501482516506) (lf 1925259) (lf 1925259)) (lf 62129722695761) (lf 878304192119652376)))) (node (node (node (node (lf 1106053) (lf 1116999920575774750) (lf 1106053) (lf 1106053)) (node (lf 1342130966965370914) (lf 16577691740) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14966989007) (lf 8117504225823265783834) (lf 14966989007) (lf 14966989007)) (lf 2056439)) (node (node (lf 7600842271574514024582) (lf 1116999922857476160) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 103915996881045) (lf 9445624753240890982408) (lf 103915996881045) (lf 103915996881045)) (node (lf 8389402717) (lf 8117450201319434911804) (lf 8389402717) (lf 8389402717)) (lf 141304224768237)) (node (node (lf 828750302635262088) (lf 9371720700947792756776) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 8389107771) (lf 7674728317161321299980) (lf 8389107771) (lf 8389107771)) (node (lf 15772459235) (lf 140752387571806) (lf 15772459235) (lf 15772459235)) (lf 9482770506747171700960)) (node (node (lf 6510092321) (lf 12013633548) (lf 6510092321) (lf 6510092321)) (node (lf 1613893) (lf 6936669407425293664276) (lf 1613893) (lf 1613893)) (lf 13429734148749317144620) (lf 3277149))) (node (node (node (lf 872488965) (lf 864785695783780396) (lf 872488965) (lf 872488965)) (node (lf 103915460010125) (lf 8781280757807751200776) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430134419) (lf 103364830920736) (lf 14430134419) (lf 14430134419)) (lf 16980582645)) (node (node (lf 10403111059) (lf 1135030260728823904) (lf 10403111059) (lf 10403111059)) (node (lf 1564851) (lf 5903597691702104670220) (lf 1564851) (lf 1564851)) (node (lf 105784551419033653416149022) (lf 1062952873401057340) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 9445872513900345131196)) (node (node (lf 1812111373) (lf 9298023798844391161900) (lf 1812111373) (lf 1812111373)) (node (lf 139101174472885) (lf 129751768203276) (lf 139101174472885) (lf 139101174472885)) (lf 130307497435301) (lf 3260685)) (node (node (lf 1017911383462019235) (lf 12013699092) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1035945575395639430) (lf 103364025614356) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 9298240007368015970476) (lf 3211631))) (node (node (node (lf 13221798021) (lf 837765197531136046) (lf 13221798021) (lf 13221798021)) (node (lf 1433773) (lf 7231817306008113594376) (lf 1433773) (lf 1433773)) (node (lf 9003002017000365523092) (lf 140748226822176) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2023639)) (node (node (lf 7822230218758660702340) (lf 1135039060579942512) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8120639513) (lf 666609717644263436) (lf 8120639513) (lf 8120639513)) (node (lf 9371954918371161129118) (lf 130855037943876) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9445881521099734106302)) (node (node (lf 10478164998020239933460) (lf 9298167925027583557696) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 12953575599) (lf 6936696425724523053070) (lf 12953575599) (lf 12953575599)) (lf 62129454243941) (lf 3162411)) (node (node (lf 125906229436549) (lf 990890335050367008) (lf 125906229436549) (lf 125906229436549)) (node (lf 1679555) (lf 8707800032884510294036) (lf 1679555) (lf 1679555)) (lf 9372026984762366017710) (lf 3416479))) (node (node (node (lf 9740061028098481635332) (lf 1080966174479351866) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1974465) (lf 8707601867903835865096) (lf 1974465) (lf 1974465)) (node (lf 14967087323) (lf 107763145932836) (lf 14967087323) (lf 14967087323)) (lf 16980598971)) (node (node (lf 18143619751945) (lf 9371702677753190219800) (lf 18143619751945) (lf 18143619751945)) (node (lf 138001528627387) (lf 8191075021639542636556) (lf 138001528627387) (lf 138001528627387)) (node (lf 123710025212065) (lf 120960238452816) (lf 123710025212065) (lf 123710025212065)) (lf 70926889525345)) (node (node (lf 105014032031887) (lf 12013600776) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953559225) (lf 108861181181966) (lf 12953559225) (lf 12953559225)) (lf 8121098345) (lf 3506497)) (node (node (lf 10920940896786378440740) (lf 135802840219716) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 15906513101) (lf 720660609754202138) (lf 15906513101) (lf 15906513101)) (lf 132507192107217) (lf 1008913529116033048)))) (node (node (node (node (lf 1597573) (lf 1144021518340046878) (lf 1597573) (lf 1597573)) (node (lf 7315234853) (lf 15839158380) (lf 7315234853) (lf 7315234853)) (node (lf 13893165199) (lf 10335617050) (lf 13893165199) (lf 13893165199)) (lf 2056419)) (node (node (lf 1712271) (lf 1144021520621748288) (lf 1712271) (lf 1712271)) (node (lf 9002857885867424759972) (lf 120955406614536) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 139103322218715) (lf 9445615774628938547260) (lf 139103322218715) (lf 139103322218715)) (lf 139105067180221)) (node (node (lf 3959644179) (lf 9150611973642008690728) (lf 3959644179) (lf 3959644179)) (node (lf 68723839311917) (lf 8707745985290935238668) (lf 68723839311917) (lf 68723839311917)) (node (lf 8634112179769926238370) (lf 130857722298476) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 9482770504547611443392)) (node (node (lf 123705863954585) (lf 98415686778892) (lf 123705863954585) (lf 123705863954585)) (node (lf 954875284410613892) (lf 8117261028144852451348) (lf 954875284410613892) (lf 954875284410613892)) (lf 139104396091627) (lf 3375457))) (node (node (node (lf 4630618117) (lf 1008900883859898412) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877763625100) (lf 78074452492296) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12544308438262509879316) (lf 7674728328156437577760) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16980549861)) (node (node (lf 3556974613) (lf 1035953271707844708) (lf 3556974613) (lf 3556974613)) (node (lf 1564823) (lf 8117206980551277395980) (lf 1564823) (lf 1564823)) (node (lf 140202833862875) (lf 891820485338775620) (lf 140202833862875) (lf 140202833862875)) (lf 2089087)) (node (node (lf 6241345549) (lf 9150611975841031946284) (lf 6241345549) (lf 6241345549)) (node (lf 1135012671898730676) (lf 990868890815528972) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 1062975421309026468) (lf 3211535)) (node (node (lf 88253503491431971867082756) (lf 1112496870435356698) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4765294601) (lf 7674728321559367811092) (lf 4765294601) (lf 4765294601)) (lf 62129856929839) (lf 3482023))) (node (node (node (lf 2617368583) (lf 1116999921649516590) (lf 2617368583) (lf 2617368583)) (node (lf 16174669993) (lf 8117261021547782684680) (lf 16174669993) (lf 16174669993)) (node (lf 122609976631495) (lf 8707863089876363362336) (lf 122609976631495) (lf 122609976631495)) (lf 140754200477940)) (node (node (lf 2080579607) (lf 1135043458626453624) (lf 2080579607) (lf 2080579607)) (node (lf 16711622837) (lf 7231817308207136849932) (lf 16711622837) (lf 16711622837)) (node (lf 70925010329693) (lf 999906876395864132) (lf 70925010329693) (lf 70925010329693)) (lf 2105473)) (node (node (lf 52229017165851) (lf 9150621013826612281444) (lf 52229017165851) (lf 52229017165851)) (node (lf 17114325179) (lf 8191075022739054264334) (lf 17114325179) (lf 17114325179)) (lf 66528037642343) (lf 3326251)) (node (node (lf 8412526037914533249156) (lf 1062947929356861476) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1695939) (lf 9932963860) (lf 1695939) (lf 1695939)) (lf 1974385) (lf 3408255))) (node (node (node (lf 1269899) (lf 1135009370007896122) (lf 1269899) (lf 1269899)) (node (lf 417827) (lf 846751503716155400) (lf 417827) (lf 417827)) (node (lf 14967070931) (lf 114360215797796) (lf 14967070931) (lf 14967070931)) (lf 16846250171)) (node (node (lf 88520954929301) (lf 7084360455804573614104) (lf 88520954929301) (lf 88520954929301)) (node (lf 9224227824150620029082) (lf 9445453618654073847820) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345474257) (lf 130855843250256) (lf 141302345474257) (lf 141302345474257)) (lf 70926621089857)) (node (node (lf 8191210140627843104918) (lf 1062947927477813256) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953526433) (lf 8117504219226196017166) (lf 12953526433) (lf 12953526433)) (lf 7449976939) (lf 3195205)) (node (node (lf 11342766217) (lf 13959299123) (lf 11342766217) (lf 11342766217)) (node (lf 15906611405) (lf 8117306067439661121562) (lf 15906611405) (lf 15906611405)) (lf 16175194321) (lf 1135014318682636312)))) (node (node (node (node (lf 1597575) (lf 1026927928699289640) (lf 1597575) (lf 1597575)) (node (lf 33538124849165) (lf 135804450832476) (lf 33538124849165) (lf 33538124849165)) (node (lf 1712209) (lf 990876587396923418) (lf 1712209) (lf 1712209)) (lf 1859763)) (node (node (lf 1319049) (lf 1135023667417153620) (lf 1319049) (lf 1319049)) (node (lf 466967) (lf 130851011411976) (lf 466967) (lf 466967)) (node (lf 139103322218701) (lf 120958896275516) (lf 139103322218701) (lf 139103322218701)) (lf 141304224653533)) (node (node (lf 981871590588432522) (lf 9372026945722454507560) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8389107765) (lf 9445624755439914237964) (lf 8389107765) (lf 8389107765)) (node (lf 57731139018789) (lf 8781650099156684619868) (lf 57731139018789) (lf 57731139018789)) (lf 3227907)) (node (node (lf 12953329817) (lf 882803942785318926) (lf 12953329817) (lf 12953329817)) (node (lf 1630279) (lf 87970862596116) (lf 1630279) (lf 1630279)) (lf 132507057823949) (lf 3539297))) (node (node (node (lf 10000343173) (lf 1080958476085649452) (lf 10000343173) (lf 10000343173)) (node (lf 7449468943) (lf 6936642379230459625480) (lf 7449468943) (lf 7449468943)) (node (lf 134705007206597) (lf 108862389141536) (lf 134705007206597) (lf 134705007206597)) (lf 16443547829)) (node (node (lf 117108257235091) (lf 1144039662764933220) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653869361316282518) (lf 9445372553860781031436) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123710025097375) (lf 8117504248913009967172) (lf 123710025097375) (lf 123710025097375)) (lf 141304358985951)) (node (node (lf 6241394709) (lf 9150620984139798331438) (lf 6241394709) (lf 6241394709)) (node (lf 4362592315) (lf 8781650055176219508748) (lf 4362592315) (lf 4362592315)) (lf 61029942616135) (lf 3408153)) (node (node (lf 99517413499043) (lf 16577151002) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047094341) (lf 882786897804951572) (lf 7047094341) (lf 7047094341)) (lf 110621361578709332567834702) (lf 3539315))) (node (node (node (lf 13355786375) (lf 1008913530995081268) (lf 13355786375) (lf 13355786375)) (node (lf 1417385) (lf 87970057289736) (lf 1417385) (lf 1417385)) (node (lf 1108007568553951382) (lf 1153009474127855648) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 140754200477880)) (node (node (lf 10268893319) (lf 1144052856904466556) (lf 10268893319) (lf 10268893319)) (node (lf 16711622825) (lf 693631315408535564) (lf 16711622825) (lf 16711622825)) (node (lf 70925010329633) (lf 120959567364166) (lf 70925010329633) (lf 70925010329633)) (lf 70927023808609)) (node (node (lf 52231030431759) (lf 9372063014101892137072) (lf 52231030431759) (lf 52231030431759)) (node (lf 70922862567457) (lf 90169483231246) (lf 70922862567457) (lf 70922862567457)) (lf 66527500754985) (lf 3424567)) (node (node (lf 3154452519) (lf 1112497972765573188) (lf 3154452519) (lf 3154452519)) (node (lf 1794243) (lf 990873288862040084) (lf 1794243) (lf 1794243)) (lf 70926084202601) (lf 131950724382787))) (node (node (node (lf 1171471) (lf 963877535526600768) (lf 1171471) (lf 1171471)) (node (lf 1466515) (lf 8191237149027105013768) (lf 1466515) (lf 1466515)) (node (lf 16846119067) (lf 129753378816036) (lf 16846119067) (lf 16846119067)) (lf 70926889607277)) (node (node (lf 101715631349909) (lf 9298239960631389061144) (lf 101715631349909) (lf 101715631349909)) (node (lf 35738222026805) (lf 90169349013516) (lf 35738222026805) (lf 35738222026805)) (node (lf 1153045214564942032) (lf 9445723872015111913552) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 141304359002337)) (node (node (lf 1318945) (lf 1112477078286237708) (lf 1318945) (lf 1318945)) (node (lf 565315) (lf 9530310670) (lf 565315) (lf 565315)) (lf 15906726115) (lf 3195211)) (node (node (lf 12416524425) (lf 114361222627408) (lf 12416524425) (lf 12416524425)) (node (lf 7449747535) (lf 846761399320805402) (lf 7449747535) (lf 7449747535)) (lf 17248952529) (lf 878300893987373086))))))
set_option maxRecDepth 524288 in
private def p23776 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34a61c38d2883d3151c0f44e09809e0fc421f8531073935ee20a83e897d311cc5f447b3848235ea3c9c7930f650e661f881db870e0e6202ec05b00ba0afa0e9c1db002a074a6fcc16b057d2fa6238862295d32ba40a08df895d32ba409a8be89c0f0e1c1f5839697cb2f945728ad5025a2c225f2cbe50252050c5fe4be5986204dc5f2472b8f961caa702c38b07d137761c3804f0731325e6478683192d1ec603b8ddc85ef09ec17b478f9106225c36f888e8ef71e3c3d8877a9c0711bc2514e018ce61b423bac68b0b211d3e3ba874e95a32b440a0812b028a2b72568ce01029a04e45684e0195da04d45f64dff8c461e341c683e89bfb109c31147b98f72180a6fdc01d03a937e60958ad88f531ea43e587869beb0fc41c38df5094137de21f84390f19065606e81949beb10fc21c8df08eeb1f243ba42f584f60bd26f9c2e1057d370e2378dc29be30fa43c6c5850b06188a39fc73f0f1937be01483e89ba313d46e84ded8d82174a6b6c3f11ad937ae33782f49bd30e343114de78882032a6f2cd530f4d378e08082be91bb0e1c46e47338ece1cca230c64f08c1378623784ed099d377e03b80ab0d693776055847b023d376e017807a9bb3193c32584d09baf193c32584ca9bab0ac430f854a9ba707f40384dd18d82133a34ec04300e11a4e349869d0c45373e02f83ac9b9b17d42e94dc79b8e01ea6e5c3cf07aa372613f827d0059371e69985909b3334042718c469b230ecc6744d858042004c1fd807c91bb01341f88441072d1eae3c987aa91ab0fd403e48cd81ca117a464c64b06ae3642368c64b0da1225643b86ed10e522466c288c911221b6444a48c98dc21bb446e488d919a223446a86f11191360e0d48d309157371c32cc6591b32360c4554dc78336371640188110dda20326e1c4ef094d1e0e3c183ca9b831ddc3c34dbf8e661d9c3c54d43905a044c3fd47278f821c9a3fec7fd0ff6080c40041918f961ea20c5c6d71b3a11420c4c2e11a85061e0c48881030e1fb20c4c18903161fa20c4c1910311357e0128023002200641ee80e11abd0bae13a811305d536f613a82ea9b7701dc03a881585560a9c0b947d5867e0d144008da710291f4e3ea87d28cb3366444642df8c920b7c32c465b8cb611423bbc7cb0eed36e63c887c90f09062e0c587e0830f061c0c8880886830cfc1a0884e9b4b36944254db7826e2e426dac077065235da525c1371495369641786e11085078e0f1854c8ed7071c2d643618ed60d826cfc6490cb136763248d4291b3232446c86e31155363631b859d0d59229e32482df1a8522261ad85d08deb1bd445388c90df2222237acd8d1b3a1bd44404d9d8dee1be445344519b3a1142468cd9f0dea1b7c4684d9d9b3a36926d9c14b15b9368e6d182be9b631ba441e4da786ae369a143c273050d36be32586690d9936b60998be69b5709e419782d10c760a62466c8cd0dda1ba444448cd919a1bdc4484da980ee01d426081749b4f01dc13d867505f5369644a86f91165228e3b687c58f8e1f1206bc0d901ae228c60f88089b47008c00c85c50b8e07a26d0c6370d61367e45386dd116506260c488029b3b1b7c370888085e701dc13d82f29b2f36746cb4b8f82522e3a6cec6f50dbe1be444a882f111219a42d186ae9b370cbc198882f0df220da6cccd97115e1bb44404d978dd61be44484179906e1bac423417582ea0adc0bc4d8982662b4260fc35d1b111dc65c7813717611c9639287708e83307c59b812918a10d363e3874085e70d341794d8980ee01d40748d888f4b1edc3d24d958c9218d416b86588e7f1f3c39f4d938a1a15323aec2a30eba0d823acc7cf0eb1364633a86d09b1f1db43a6c7c70e992e360a18b8c9b1b223437d88aa9b1704dc0948ba09b1313240be4d2d84f634b26c3c27b0c9619d4311429784f20a5a14dc2790535361646a88d90db62232696c6751a59360e37988d49b0308742bc85909aff19a43674d7d81c2042a6bdc1ab03d135e6213844c8d6b11d408f46b38d6a181c3594d7784f619bc17c4d758c9e0384213845e9ae719243188d609ae309ec1794d6f86820d9c151875d8eba1da26acc6491ab114ee32681e50a2a152a29bc6070c32112a087c5370c1214ea083c10f0556041a6b6c441094535ae31e85329ad304340b482be832b0b640ca810c86db0de41b682be8ef31f043bc4d29809234a21d6c3890759197e32482df0cbd114646c88ab0dce2232224c4490c1611426b3c6070c32111a6b2c2dd1ac703840864d6185be19726afc0dd01b613341f2802c9abb031c2264d5b85c2197a6acc2e10cb9355e0f3850d0a95355631886569aa71f243a74d518a36163a3aac7b10f1d1c8e39187549a9f15f41f447218e421de23a4c7930e91353623b86229a9734d410447518f961d426a4c0871a6b34d43a84d4788f60fa2698c0351a6201ea6a2c4110ba1350e317865a8e431c84396807a8ebb1f543ae4d41876e33a269fc74f0f921ca269ec059010d34be1ae86691a5d34ee1e382089a73021c69bc7290e6b1f2439a40fb81f60afa69ac7cb0e6d34ce3d587930e6134c60dc872d0e8f1f043a3479b8a3a163a150c29f05420d8a3b7c76f0f3a1e6a697c64b09821bfc3684d2d86ae0bea17bc3570cea0bda695c41d011d34a61fa83989a4f078c2a54d2581c2117a2a0c50b0a81) (q (ReplayFast.packedGroup 6 0x17cc2114ef78aee0ffc38e4dcd8d82373277ac375034912ae23483fd0ebd129625283d1095536fe6df84209de71cc439d807b00020212778c579041916ce6ca81d08b5716ac1e985b29ddf0ecc1db8a909ddb079c2a54eeb85761532774c1ad06a61b3c12c826f04d2174428681d49b1f11ec09043679b1e0d9a335c66b0cda0fa2773c00f003a0762772c093012a297a771c38707e20fa26b0c7170e2a18bc6b04ee1806a147469946538c52194a76fcc5b18be1a0c6284edd87d63752451c6ed0596194445183629db715f42d74ed98cd21b4276bc3ef08453a9e0ad846d1d4e021276ac46f1da710641f44ed1806a088403d47d1844a01f20f8c1f10fa13a467488d5c9d9f11d42514ecd89da388a765c04500f9382e2228e0a9d930124116807c9d8f0b94762c4750245388e20c8e229cbf1d443958579043a1d7c03d84670006397c09141198ea21cac2bc821d0ebe01ec08c800304190f2e1e5875509253b0e0b28d5c9c9716cc2d6866b1c951c7e38f872c9d832fec0978bae9d7f16042bf843f0872188a75ecd371c5100360d4800c8f171cf43c5474b8e961eb275dc2151b053ae60f682151a613ade34f84a0837306a40dc4eb5805e34ce2c78d3300f53ace019807a8a230e24288850d005a0ebc1d684131199374e0808dd29d6313b42534eaf882635d274ac3891d293ab620983ac9d5711ec0bd4ea98afa174a753c73d0f053a960b887b0811b0f640468d5c9d4702a415f4ea18a3234a2720c4031c813a7e28686229d3b11e423b8e889d3700f429083909d3315e438e41e580b2101404241c18a1a07940e081ae9d2f12bc22983aa9d2b10546f84e938af2082272fc2e5041934f60918e5f023d1d3611f8d3c83e31d340f84e9186aa048a747c23f1a923842746c42708953a2e23f847d1d13149429586229d0f1e4c39d451583ca14540d74e85807e110469c80cb01a218fc08082969d0703a42314407880e1c72740c2d5053139fe21d8e4c9cfb02ac0914e7b87d2048c33b82f49cf302b43b2c4570861180e0e1802c80c71d94301406180c2018c15f4e5d87e639726fcc16f1bf1398e0558e631ab939de72683e89cc7048c0b78e629ceb1e346a34e739a6a022272bc3891cad39c60a980849cdf01040fd80709cdb03e415f4e6b80d20afa734c40902b20212733c3f70d4a110c2544e658afa351e03b8d469cc71dcc2544e618952048c72fc3550ee5397629781029cb714bc69c4e5987f608cc023807c9caf15f46bd4e55819219040654e5389f6129a728c7371c9f1cac03d4e4d8b02392e2bf86229c9303240658641052d391e0e881d50a5a0a62722c2151c2315ec0d48e109c872fa4311858107d139062bd875e9c7f0e1c1f983e881a70fcc0694e35881238d271ec2d71b3d38ee01381d481a714bc6ee40cd81a6004c0664e3988fa188a71bc3f70b523816352869517d2381431141038afa089c0814e3582b60212719c3f70d3e16a23e0c7310e521c8c39a87c09c630fcc2978dd49c5f013c297839c9c5b19a436a4e2b8a1a152a69dcd3b0f9538a6205823f0f9534fe69f82089c4f109c22f4e258afa040e2f885ac81f7040c07d4de58a4206a42c98de50411388e36084ca9c43038c073802c9a97352c0454e1f835208226a3c4191a8d38761cb8e1b8c7a14d270cc05f00591e761f1879c9c2f35d41d54e158412384e3ab87829c2308fc1044e0f88d21e0a706c1ab0059382e21e86229bd701341ce4dd18a5214c43114d9788f61e726c5c435072135a636087149abb02ac08f4d3987e20134220839c8f9f014c04240f781ee03fc15f47cd882a0eaa3e5c053010d1f2620b8065011d19d605580ca86af01ec000808683ff19d41ab82f483ef07dc0ff82be8f8f014c69c47c1810e001c10447bf87e2375232dc6d70cb51ef606e8d688f771b5c6cb47b78dae367a3cec4191ba11dfe0978d8a8d7719046ae45418c8e15022a1c6470a850e461bf83908ca3190c32846558c861952329c6430ca50a1632286ba84e709cc142477384f637aa3b2c7730ec91d9e3e3877e85471f1c15147578ece1d5a3a5c7670e951cf63b3873c8ebf1f2c3af400d8f9600323a2c7cb0e891d0e3ce87428f431edc3d047b98f9e1ee23c8c7cf0f991d863e787608e3f1f0438f471d8f921c7238dc7c90e351e063e487908c071efc301477f8f76180a3bec7bd0c050f2e3c083ca8ebf1dfc1e5471d8efa0f2a151c75f0545003638e800c8e3f1c7c006471b8e360032704c07700ea05d269ec4051a79375602181da831319240c448d580e623520f1c64d03c5233621788cc9aff192c6bf4d938c9a364a35ac0770d69356e3248d5a9aab19246aa4d618c9235826abc64d1aad048603b8120823b01dc08e412380ee048a092c07702490ec61c483b087530e241d44d2b80ea34aa047c075011d1b3632586cc85f709ec17d42f984f60be236ac64b0da91b3e32586ce823f01dc08f4431871610c203ec07300f91976324865c8caf192432b4397870e0e5a369c64b0da50a6613c82988a9b19342a645498c9a1522693c64d1a4d152e326854a875f0e241d743ab87120eaa28bc38d0a2d0e561c38394873b0e1c1ce439b870e0e6a0d7c27d035d34963278d2488bb193c22e44658c9e119222fc64f08bd118e32784628fab0e1c70446158c2a37521a1c3430fa9) (ReplayFast.packedGroup 6 0x5045f5429386460bca0c9c193025204bc5cf4193972a04ec5f5410b9ebe042c06383e507aa01dc0398f6515b62bac14981930342128c5948139160e123c6da83311a85123e24788af09222262149c2111eca042c7af807315d601dc56d8f691642031c16a83e507aa064c0cf81a109462ca409c8b0705260a3c57f8217165e3de45998d9f09c211444048da7022621b27bcc3e707aa3dce2fd86a10b5d3d967b98f5f1ed2042c06383d500ee00446068beb01fa29541e08f649eeb085410c8bf5051e2fea7b9cf5f021604d409b8f73042a3ddc7ba8c9f051e31e27bbcc2f051e308a7bac3e50216031c1ea81a109453dce09b81351ebe3da408580c707ca0f547ba84a31ee60a3c0d08c2e9eeb33bc62280fd152e0f5400883c1072e331a7b9cf5f0216031c16a83e507aa128c254863b1b6a0a5c351832f0662367c41681130ff634bc0cb8da5189d3dbe3d485909ebf05fc7b4810b018e0f941ea807700e6004400c83dd072e3d7c5908adb162204ac09683b3160e2ca458d828f094612a41d58aff0d561a8c0c4832f06622cbc2838b33042e3dba7afc10b018e0f54008839702fe3da416a83e500ee00641ee81290282050c6068c0317f6304c1d9828f1ebe12a46048bf50d4606241978331075608542838c1d1edf12e46d24f6985aa3da406e8f6f03263da27b7c0a102193da608580c707ca0f5403980751ed23dbc7b98ab502aa04ac0968b0716520a3c2548aff0d560cc459782170ff53dce7b781291ed13dbe0518f691ede042c06383e507aa01cc03a8aeb026a04dc6178c45051e13ac2548c2302ae0cc410a87fa9edf042c06383e507aa01cc2518f6f15d63dc609b8c449edf0f941ea84a300e604a47b6c12d16513da6051810b018e0f941ea807700e62b6c5f58f6909463daa7b4c07700e62b6c0518beb1ed205045fd4f6980ee01cc56d80a317d63da47b5c14318253da603b807315b6042c1478bf5042a028c5f58075169a031c1f283d509d612a460a833102b21fea6bec215043235f41478b6302b632826becb5f02b631ea6afcc9f051e2df610a8c788ffb04bc09b8bd282171ff4051810a8ffb1ff408541579abe2d4c0ab8b7c9abf056c0aa8c468ffb0284083418b80e601dc56d8075156a2cac76c815b06ba1ff2085c07700e6357c5658adb021604c4583410b9ed201cc03b8d5f15b62b2c1f283d502662ca408581a1094d042e0398d5f159601dc56d813316523da416a8dab0d462ccc1f283dd0326068404f818b1afa042c26682b71db13da603980771abe2b6c5658f61824e2baa6afc0771abe3d845ca4f678d5616ba7b2c39718053d8616a8077027605240a38beb18262fec0d08f5f80ee0f941ea84a70c761aac19886a3183230746cf821d1eb7366c4214d5f9eb60b540978bc7080204a409b8b9f17a63d8439487351abe02140298f5e9abf056c5ea84ef1abe027c0854f638112021c0038113040d3d8609b8bd3026a2ebc0948b9f07ce0f541b88f6100f6084410a821d17562f6414886ab0cba0ce42d78da70bf622445ee4f61805e3d7e04f8a469ebb00240434f5b80ee01cc03a8b4b156a04bc5a6489d82662b6a247c48d091e22727acc6331ab13d5e3628169099d3d3e7a784ae9eab010414481fd03a13ca635486229bf71024794422f808e08ba6e9c4e3084108be117807c992701046e947578af606a410a85c10eae08222e1c5c3010d2c5e58b821919251ed672a844701951cee0078dfa8b871cec3c985c2803b007429d83ac8eaf1d5c3da4f53881a373a7a8c50d0a913d3e3ca873d010905860578161023d3d3614781d09e9707d40d581d09e9302a407c80ce9e8f14b429386229e8b13547a1c3fd08410e6e021839a9e830ffc2ee84209bdf01dc23f82f11bdd37761f58ddc9e7f07540e981ad0522188a79ec7a90b1d3cee1f583949d2f11a43c0873509b239a40ac80511d2d3ce61fb83e30b2e12a279bc67d0b191dee3bd84929e6b03a422f4f33816210c275bc63908950a7e35085aa81eb11bc2768eb681e303d414f80f09cd7019c7354d7b87ea0e5a47ec027002a033a478c8fd04ce23c221bc09d165d10962128436928f0bd409148f791ee02e405b894691f30e246bd48f791ee02ec47c4f3180ca105c1d54f2f85b20df2796c0e108c137be6f781229e57009c0eb4f2982b61f3a793c3f107293c9635586a90a653c8e24e86390d591b4e260835d0da53ab61fc807c818b1184756845e817f031405f802c9e433744027839c928b0c5418d830b1289249e4938303060e24a2657c2271db524b610e8219195d249e493831312593c7e78e8cdd078232ca78ec3b7077632f26b7cccd19ca0edc54e40df818e35ba06dc0df01b600b278dc441009a034278cc03700f53c5e20080869e2b3c541df83c512d53c564b98f13878227b22b7c56f1e0e29ea788c5ed1db53c3e072802c9e1b15141d84d6f8c820a6a0efc1df1add3c2e20080889e130164202808a9e0f0f0c1de8cb08adf0efc1dc83c514f115662ac856f0ae6246a782c3e307b23c0e326864b0b993c061dc83b519793bfe03383ac9dfb012c0644efb87762a6a77ccef91df60ef45484efb99ba3be61dc83c5150d3a8e02580cd019609e47514959877e0ee46594915922a25642b98565122d256648a891d0ada256248ac56f0aea15a448a45f38822))) (q (ReplayFast.packedGroup 6 0x1b40858279004600440108d9501ae04bc09a81110102084408b80cb087607744ed82cd042a08746338ca503aa1a547a341dd8d560a3c0aec215043a31fa08bcbaf043a1aac5ec411182fe0f941ea84a70336068c4088803101a0d0c078c6251145020606b8135025e020c33e80f10222020408b85d71b01020604180d7025e04d46ca848300da07ac085801100421eb43d587331de601ec204803701022ebc6f38c8c810305fc198832f0ff6210c0cd8d9b0101045e04180d7025e04d407881110af236d431d8d95090605fc03681eb0216045c198832f0fb61fec3f18843105a20f4417819b0c860b3c13a82e90dee0d8c040876d0812015475341178022008465486af175e19a4065849d11a103c631d80d7026a04bc6ca808300da042c00880210d5603c46548baf0196127471e82d103320a5c11387fa8223365408580110042329468c8bd906621a6406588431e46366a078c6ab0b4632a43fd8843033606643dd883681af3654041806d03d60f941ea807700320f740ae8c1d033606642538e3d08a219f42eb8c1f06ba19a436785c50762302402c8405010a1cdc0c88d810be23062041c06d00ee020c6ca80d702ba304c60e819b033205240a688ab172a2fec1988f751eb5035e0418d9500da04d409b87fd193e34241478b7d058e22ac19887fb1086066c6cd408380da07ac04180d7026a04dc3fe8c9f1a020a3c2048b7d18f200d403d81370e521cd40428053013e2a5a06bc08300da07ac03b8c13182a05240a68409172a2fec7ba828f17ea00d403d87290e6a02140298b80810707ac085828104f20f9c1f28077004600441ee802109ea3d5c04189bf182605240a68b9517f639540658f7506ea0a2c14781a517ea059c01a81a9057e01ec39887490e4606ec70885191836388c360842708c2151c16b85170d261c4a041c3dd09ea0f947ab84ad0dae05fc0f5810b04f204bc09a81370ffa327c5078a09141a0dd4145828f034a2df463c8167006a06a415f808101060c9c06b87e90fba220443384e9022e1e641a680f100a61c7c03d40d783ba0444274886d0fda0ba416483650eda1da415187d301ae199c45941118f321e7c1a6872505420d9414e833f01e61f92041c077106e20bc19c84e91b4e0bec3cb884b0cc21f4c1a28284810336d419888370fc620bc41684e905920cfc3b7836280db07ac085815300da04d409b815b03be02040418d01193e13d477a408387ca0f541ee84fb034a129c1ba87011bc23282040c1df03d601b40ad8137026a04bc0a9810b00ea020410880830222357c3fe411187ba0f946ec827907ce0f54008802109de370c0d284cf099a128c31d82d1065e36ac33484271c923ba431140839afa2f52040cd9503be07ac036815b026a04bc0a9810b01021ff45d78bdd040a2f52040c1eb00da020c0ef815b022a04440898137026a054c1058c9f051e31e401a81a900f61cc43948723040e08341e48080858f068c0bc420b8042004408580cb1b2a11046468cd11992081627782c681070454088811306fe00dc03d87310e521c8c39a80811ec60f1c10540818102020c38d82050e39077e0368111022604d409481eb021601dc008802103263d7c06584411eee30e401a821503520dfc03d87310e521c8c38d8081040d01b60a9810b00ee01b40ae819311322fac7ba818103061f8c19687e882bb01dc60e815d182a028c60684db03be0a4c0d1826304b2214a0efc0770146303404f8a5502ba365460e810b002200840d284ff03be2fec0a38b95019611041e08c0283bf042c0ef8267066222320efc1df137322446d3833883bf01dc00880210d56127460c80cb043a2e543f180b9106505760ef815c858f06940bcc32d065e05e20efc07702160a0404f837114aa069401784ef182605245ca828f1eea2fd46ed81a90e621d240db81ed182d057603b89bf021609e41f383e507aa00441ee802117f6051c0a68b9518263954065843b09de370c0d284cf05a219a472486af04c609bc7a385ac80db07ac7be817f0dae01dc4de89b902a6042c140837b013e069452a84fb09ea00bc6098c15029205340ae8b9517f60a3c7ba8bf51bb606a43988d3b0e9206dc16381df00da1fa27bec07711323d7c5f58f7111b13dee254851908660e427b8c3e507aa1a8c7584f69843232a434f821d1949199e333828491b3056460a4853906e214c101886c91a3234446c4caf84ce38f23b5c5f1195d0b361f383d5043a085410c826d194a1dac63342c7859a0b1c3f44e3d8dae365437a46358c6a0b5a02bc6d70de61be442388430c7638f202ac05500ae0a8a7b2c35106f934ee39487350e621c8c69d4b81813e29520c3c17f1c12061a1b3c2d7122907be11d82c706ce07ba16bc2d70cb92d7e24e80ca83d701dc03a8b4d03d604d45b1477984ce16a20f5c0751eca2d7c01a81a91ed201dc5a6810b05020044010812f026e2d2c5bd80cb088210cc5b4807b0e621cb43a48779036e3a6c0f58b8104561f8a0f5c1eb0022006403a806d00e228da7b2c07500ee2d347b88f6516c53dc603a8077026a2d320bcc17910853dae1e28b7e9ed301d403b8b4d043208545b18b5f1ecb0a3c0978b4a838b0f9c1ea807305a6071411b829704c218fc31d85a89ebf3d7c7b88bea9ebf04a47b548af842a3dda44cc2f317f604a461742f3826a) (q (ReplayFast.packedGroup 6 0x81e0218396840b056420484d908d23d3a0f7c409010907ae20984190a91077e2ea83db0b9d07361fd807c838b0e240348e0c836f038408441a58cca1a320cfc62d050d067603b8073031f2b445f2417d8eb20d820bcc6350e21045e3148272822336ec06e810c8217085c57940ff83f60752078cb47042e2c0206ac6651b79022e33182848103008c0088d950cbe075a036c05507ca0f5403b8073002200845988c1b025204bc09a8137189a2f6c6538d0701923c6c07f8ccf006e06840cf84a70cfa1a8c6ce86ab1a36345c37a821d00f6175c39887ab1b01015e1e18cce80ab0204039807700da2b6c02a8db500ae0cbc58382e704c620b202bc08b00aa36d4040807300ee01b456d805705fa04ac09c82e7165220b44338caf1b6a020441681c5103601b4039863b00ea2ad4599869f046e099c12781b1039a213c1a0836703dd015e6da808100e601dc0368adb02162c1c19887e3106e20bc41682c9031e015c089833f16660d8c3fd86a30eda1da4594834d0fa604cc24680f31066035406c8835183e109c425845f095a199a045c055010201b408580730116044458380f106622bac3f1818d105d044602a807300ee01b456d810b00220084098813915962d7c59440f182fe36d4040807300ee01b456d810b160e0cc43f1882f105a0b24089833f0ff634bc0788b3306c61a84383870509fa1db4597883d10862c843e285e70ca903c636b8d951b49022e02a807300ee01b456d810b002200841978dab160e032c09c849d16510156039807700da2b6c03a8ab507aa044402a86d71b2a022c095813905ce2bac5948dc31656056c4558293033a2002045c0550dae365408b811100e601dc0368adb00ea2ad40458aeb02aa09bc4488da91b89022e039806d160e0444040807715b6022c149832d033a350a045c17f00e601b458380550dae365408b811100ee2b6c08588911b4e0ce412880f1068222540898dc501160b2416587f081171adc269807300ee2b6c03a8ab5131a264400c83dd02a61b4c2608c1f06ba1714595817d0762102423684b301aa2c6c3ca80590e7a022c11d875c81e31b5c6ca88911b4e01cc03b806d15b6219c08988aa80ab045c08884d300e601dc0368adb00ea2ad44c6899102162ccc0d287030e1605e458381b702fe13ec27a8b29165604cc235815b00aa1fd43f487f90fe20d140784117822201cc03b806d15b601d455a810b022e2ccc0bc8b07034a06dc27d84f516522cac099815b03be066c3f041df80e601d40368ab500ee2b6c08b8b3309ea2cac0ad84fb165211ac269898d132201560cd840902fe200c1a182c906c61db41a6805501e603647a741b780e601dc0368adb00ea2ad40858aeb025a05545948f711c12200c0c687e0834b01cc036807715b62ccc0bc8b070102042c149870d065a0dd442387e3108620b457582cf0c4a199409686510d1a1e443e14179825604e457584fb1651045e040807300ee01b456d86d71b2a22341498117065a2c1c173886f10e61ba443b4117908e36c44214111810201cc03b806d15b60f941ea84a7165204cc09c812d091e2b2c5838aeb0c820a2c1478111022e2ccc6ca81791c79045e039806d00ee2b6c1f283d5094e2ca409c8b07025a2bac247864102662b2c145828f02220dd432e8718822301b40398aff010201d455a810b0222045c5998375034a054c2fa8b310317102c7398e10822f1edc0bc8658822301cc03a806d156a08fc59883710bea2ccc6ca8658810301cc03b806d15b60f941ea80811596044409981df094e2ca2088c111010236ac6da811700da01cc0db8b2f042e2bfc14482911596084403b8adb1326042c13c812702662bac59486a31666077c32d81a504ba09b41ae818b1afe059c6d141df80e601b40408acb00ee2b6c0998b29024e2bac08b85d7036e2cbc2bc8075156a134c27c84ef16422cac0ad846d080210843c387850ebe1cd40048084822f01b403981b7165e15e40408acb00ee2b6c03a8ab5022e2ccc0ef8dab1c7a049c0998aeb1652027c27c84ef14562c845958053080217a43ef8ea683bf045c6ca806d00e62ccc0888081159601dc56d888d06e23d8208bc06d00e60204565807715b60f941ea8117024e04cc5758e531651077620585c2822f0444039806d00ee2b6c0408acb0d46045a0dbc11100da01cc0408acb042201dc56d8f79166636540db812715d60dc44dc41b780e601b40888081159601dc56d86ab022f04cc5944111810201cc036807715b62c1c0988aca81af0f0c515408180da01cc0408aeb00da01cc04f80a314562c84041c3c51659020601080110216032c219821100e601dc0368adb00ea2ad41f383e507aa04b40958b29160e11041478b1115fe00f410b8b2f0d5616c42d785fd094e14642eb8b2109a610041c88dc1084101b603b806d03260bcc04088af02523dd2040c0210022042c03b806d0326032c44c828f1ebe11041798281010204a47bb8035035201ec3988749036e06ec2b68c48810301dc6018bf5006e06a403d87310e9206dc0dd856d182d01b61f283d500ee020c03686d709f6129c351869f1ed202047608135028e2e52040c3e507aa128c253867d00ee110404081351832300c2bc803700f61cc43d58d810b26159460b4081994a32342bc803700f61cc43d58d810b261594651406d8106) (ReplayFast.packedGroup 6 0x31c26dfc13b178d318e10c821518c50a0e14181ba98eb1ea45c74611871a0f3c1f085af0c2216b25f6c0411be12c161098b0490cf084c583484390ce210a423cbed077e211a634c4e309aa2bba610cb0b02562bc25fec12f17f92e5e0a18c208f23050c3c84b6581ba39223b8c771026a05345cb49d7842a275a34cc6991e51296e10e8c7494af050c5e44a4d9b7e01ea525c21d18d128f66f38a5b14791f863f08b5502822d9251fca4b028604a452b47e58fca29340978a3e9d2f07cc4064cad9d56048a634c21918d107ce0fc81f3057d30d661a8141029a314a61acc35028632b2531c21914c5296e6f3814714b5393e13882a91c9d39f610c8c9c9ce7014c6248e691a1539862738ce89ca704d452a4e4f854e092a5a7c22b0b561a9c725436788de0d9a3f0c143029a2d3a1aac3f71036377c1aa87e105ea1dcc2c085a8853f08ac14f4e4387c612a25c5c3ff17152e362bd8b8c9c0713ac7014c21825230825f8cc53026e2fc271ec32901a131d610a8c749c77027c6174c29842a30a2531c21514c531a610a8c6894c31aac1fb85b08c27184c2234a4b949629823f8c6ab0fe138e60ac81e49c5f36546cf863103ad388e1a985d29c1b00dc7274de986aa05ea408c8111939090e1218de8971b00dc5c64df184f209f40e84de9848a0afa6f3c13b028228fa41ec28f107937960f681b89bc336746cf863309511ece03281f30a8e1eca6b5c04b051e30c41b28027035a35ac0684dc586e609c2607c14d026a303a6e0c467024936e633e83349b6b3bbc1c78db19e3e2a1a6d5cd1507862a826a0cd41154136a668183b519bd369e1e18d029b4b36946d383b5150d369e54d8da587860edc6714da388121c724a2c6831289366e11182709b2f18fc7404d8b80be0eba6bec01b075535ee35c81dc9ac717946a8497392ea25cc15f4d5f9cd6116c1d84d43813e2a6a2edc5770bb6163269dc64b03bd124e23484929a33148428d8c7c941b0a3c5064015804e00540684caf9bb629a2506ca0d06c931fe0a68cee928b176c4a24c318446125260fc09f17c5211e4238bec983b2e3c6894bed99e60ed466e4be59d7a376a5f1c83301461e7a5d1c21d1e312e8610e807a97330efc5bf45918aee17742c84b8f8aee17742c74b8d88162e0611f87c18f8201ea5bec77303fe1c525afc3ed09ee17ca323c0650755191632286470b7d213e147884e937b02a44de4b47871a06b40164b198cfa360239fc3ff163110962e584ca81e703cc39f8424963315dc2e04af39ace0bea257c45302a612ba554c28d019928ee0778bc6941b009c77e4a098a8e0ec24edcc450d1630ba4dec0ab02ed26e62fc80d101960b546b14991835a145a4c6c46f1d6125162bb8590924f13b4250488d8d8e19ea080c10111191c2e2bc870a91ab1b04276871691a31d4474948cd815e00b2459c27904fa075a457c57b0b8122ae01f80f90152032a451c2b502ed22560fe81f5057d22462218622911b0a3477e48898af2085c70f488189ba3662429c04103fa214a43bc02703a11fd620b87f490e717e4016486f851e0cd2436c7891ba5219e1d98b1a90a70a340e8484f81563bf2425c4750241211e1d98ce290872c941da8b18907b0b9419d48379e7a1da241ac79f10670f04417c3bf153520b61df8b2c903711d473e48118282051c5ce477f8efe204409d814917d920463bf8b8d172d180e0e78602901b004c71d480384f209f40ec480183f20a340e947fd828204ec5c747fb86e20cf23fcc3d107c616ba3fac64d0c9e01941d847f187ee16ac79c85b08fdb1fb40a6814917311fb6618814717411fa621384468fcb04d40a38a3a8fc713542708aa88fc308ac35585aa8fbf31440a48ba28fbb19341d847db973e051c61747d3845616ea3e2c3f71c851eee1fb85a907c612822e7c3cd0b9d1ede10c8a768f6b29140938a528f3f33cc1e18a90880f11a42bd84068f3309e413d833a8f2f09fc13d812281c7038c06e8efc8f23309409b8be28edf02ac025828f01a11db623f8e388ed313747a1475d87a20f8c2d847538f0e3d123a3c28903a51c961e683db0b611c7e30386170a711c4e3508ed886db0db4138470d87ee1aac6e146118c6e14e224ac28f03a5123e1e3849481cb039424745118c221442385c2171bc90d5e2008356831708fc0c54707928a249a381c2211dc102066aa80808d1b0ee477d4667878a3c1a332c3fb1d91198e01d8d8a8cc300fc7a44117858a045a32dc0411e950d261a486668cb310547864653858a194a32ac1651b2d19461fc8eca83131c140c4462d809235ea06fc2d501bd17e632788cc8bab18c416f45cf87b616ba13bc27504ee170e2bd820c8b770fdc7b345b7843220b227dc0dd02f513a63558340895f11a4257449588d213542db85bb1e8a36e4259448f81c211643da446d8c7e14ca230c3ef1c490f9e44485cc81ff010407f43c98a1a349a1b3c4ef09450d960258f4c86c7138421043618bf216ba1a6c04911a90d0e2398e88868311d4254433f85da058c08e432f82ca0cb623d811e85d30b846cf42d781c20eaa166c41307d10b2e3a3875285930fdc25140bd817a00b2163c49707d10a8e0298e68854306a428f8eb8853b0e2c6f44293815611d47308d5c85170e1c21c84951be10a1602681da850311ec761427388123a5a105c3f31c5d)))) (q (q (ReplayFast.packedGroup 6 0x1842440c17f110139061c08e408a2f149c28b4e9181563a424d7c13b135d39e61fd8f66940711dc73c429f8bf60a7a4e2c8fb1389126e7838a028517126c1454e7b80ee39ea79fc8b31e7d35b60558e9100b919d623a804d0882377c6b681970ce93e1e20487350e3a00247344dcd8832373270bcdd507360f3470b4f8583521c6a28bc1ad0a8a145a7c1c61d0a6938062e683e71c013e0630e860908953dfe2208f7d809a381a7bcc21d17013dde22f82b705e90496074812480cf019c05783ab01d21ad2713c3a91dfe389a7bac5d90a7e15dc20185c0926f2c4410e8ccc926b0acc310845e8b9324d42ae89368a2717240f38512864f11fc1934f719baa017c2888e549d0b010c05584411d0a38f671e83408a1f010c6ea83970c7a143c29a4f6d8b020f6c02f820717be109c1d542cd88f601dc1c482cc9ed334d4107436788820d9a788c00f00d238ac0ed4e9f86e61c526b4c4f51ad11a6e23b847907c6106436085ed1e2216b42e6869b1d3d37de6fb87de9ecf08d47b1c6a11e213a3627885f29cab375470d820681eb0fdc07a4e3d815638f440d49478c663a32309c2a90a95017622480ab020201dc3098f631ace010402e8947018e03e415f88950356075c016863d0539251e22480ab1ace395442784470852251a309c6050c253d8e310860d088d3d86025828f03b12b565848ac502662b5226bc4d71a12135467c44d789ae136c6774d0f9a1e33c42708d008a2f15fc28b48d191a21cda5efce891ba91f7e1c383f11da912f625e87df15e112f625e8b3702762f7a25ec13f02862b3a25bc4bd096e0fa27adc3f70d3e3c42709c0470fa107be02981ee822b100408c87370af208745d08003000200140428113022a384c77841198e562e8400281189eaf019420b83ac9bdb10646f64a23813623ea252c6ab094908ce13e8279008e08cc0e849d593aa39145114f4b8afa0fdc76a4e1984f609e41148e189e0f284c77a83c512dd3aae75588fa9deb027c47d4eab8136263a70cc3710665275e1e2899686af1e1c3c2872b0e6a0d5a4e7c6d50e1d240e0278231139d23ee48188fb139126f60398387009237224ddc22113ad23ee4dd812911f5269e03c89bc91f723ec4dd4283835200e414148fb91f604b450548fb931e23ec11480990ca20d340938965078226a247dc099054a0acc13c827f0256049c47d89a69b63107c0524bed844e273a4ddc9bb0f2f0abc159827b04fe0474755879694db08645c64a65844e26ca4e7c27d04f214bc0ec49bd883e01ac052490185ce24024d9c1fb17d9240e48189c8935f052409789cf0d7e26ca481c091137a0e1c03a827d04fe240c032802d009a263c09d89ae9207240c1dd89f28f331aac3cc4a3f87ee395a4dec9e301260f044b749b9848e10742be85f10ba1240e049896e8c5709f413f83891c31069631581a491f7011408680c8905f08d40e646bf88ea1e5a120c3f71c961a942d541839dc21afc0c18b1b0482050c46e8cde8483024c6d8418383063bd40c180830481060e0c182410d7e024c41788dd11f63a9451f48fb91ba050c439c3c51a0520be049873f8e7e20bc53e473f87823d320c1c6bf0482060c43988fb01261cfc78348fb8b6a01340328417071201d4055801d005921ce04989bd144a0efc5164183812621cc47d873f0a0228fc2da80930e7e22040268065082e0e242ee8075015600b429d818307611cfe2da873e91f721cc01788dd110223ea0c1c04d012626e421e8d7508be03a47a481830302240a439c5b501263d2c7ab87870e563b44532804b0c8f019420b838900ea191c00e887294cb29b41df8a649eaf17743b48a7f077e2a927a5c3c1005e23ec26e83c519ad3c1e7b68ada9def117c21e89b89b7f001477b49bd87822c42120c2411dc2337239fc04d00ca105c1c48075088234e44dc83b10a7626f2193c0ab05e2048a120cb210d7e090446e8dbe84831afc6df82411d4a0c8a120c241064704a4606424180ca105c1c485770b6a024c03a80ab1bbe206c0b58647075a007422f802d0c16187421d804b1a4e152c1548241021a033414b8327064609c42eb879f0e7d26f67158d57005a0ad44de87c890df088c437473f99861c0c63646bf9dc21afc58d813b17851afe0498f4b0d7e1cfc7834f4984ba1f22783c3c517ad23ee7a0878711c31cac5d0473f8d7e1cfc09d8093020e03bc2ee8127030605c456d41838f92097412c88e1030623ea39fcf490d7e04ec03284170bba15dc32383ad0a7a3d5c7a087870f1204fc0c887930e7e08e43e480e908be10b42138b2907e212a47838f269eaf137459545138a26152a7a7c63f0c453d361e28cca9e933d240498f4b948e04ec77a4f498d7e0f045dc813b16213d0e09f8b129e7b1ca45d04f39878a3122770cf3901261a347704f3987763c3279bc12918093ca629783f305093c7e1de8b249e3b0e7c77c4f1b82e2023a786c3bd19e50e6602783989dfb17ec77e47bb8d3e1eea783c5191e6d0d0e23883429dfb1a7c2d5492788de249a6dfc14319dd1afe6df8b2089db2fa41f884ed09421c5421c86bf0c453bd60498a2a90db1eac4364ee98276297a770c09315213b2627385e308413b0e23d8171023d176e34185da9d833c7453d4ebd9c9a29823cac7330f293ae610a807a9d63139c2104ea78aca15cc0dc4de78772) (q (ReplayFast.packedGroup 6 0x98612b8233093609ec511826084f7095c24d823304f608744c0427b8466085c24d4261842e274a12bc25704c209ec24d823313fe3c4c0278d89043a265a130c26104f7126c1198211136625b413d804f1b1208744b0427b93663c52130c49b0466084430f860d04fa09e413d82610a66076402383bf043a261a130c2330422098213dc49b04660f0c4f0804f1b1208744c54257846608444d9858906123c1c4a088b313c108ce11980930b2a3c1c4a08257093627fc13d83090cce08cc4eb86151ead09ee12b85951e0e126c2fd8a07054a18346cf82af0c36275c36789ff0c2a09ec64e822b0466024c4a08c29056208044e981ed1212243c48685bd0dc2241412d890684f709ec13c826704de1c1a2cac257046630a404880950306271212bc09704670944050823284a33c1c4fc42339e0e30a41198251134225b44c5825713a60bfe7228d351c5109963e38dda84af30a47838251134208cc4c5896d005e095c5c689e104c3013c68742578816089c24d8577170109461198c2913ae186c30682af054a09ec13c85fd0bfe1b3c6cf86010b92013c49f87af0a3209844b5896312f6095c1288265044625a43578685047e24f449c82ff1275095e12b8c2884c30a943068d9f055e186c4eb86cf0c2a30a44be8997133a098412bcdf104ae09ac11f8921124a1b8449142619852102c4ce82af0c36275c36785d70c1a094413082230d5e260c11f86850b2a250c2af891092d718042e487af0a3230a449f85770bae3ad249fc5fd142d17262fe8f070b92288466683c3128117265098233185217241e1898717ca267a2e4c60d0bfa187c29982a50bfe367c4eb861512d6146c2b482610b91180615882a5040217f4306861f0a6a17fc6cf82af13ae185411982b30ad2268c4b989971bb61cc439189d48467187c3068233009236243008d290bfa14d2300c2330092362478389d31e0e26841198c29081626f40288e8e84673c1c119809d13c108ce30f860d046606c429c82b1054a08cc0d882010c1a24fc6cf89d70c2a15a45094233927e275c30085fd13a609b4119494192da17f44bb4601813a180249fc5ff12da22ce1e189fe8f5f013c4598261100516562bb85c1128224fc3d786d90b2930a650d89d78be230a44eb85f7195a23ec4b689ff078627840248cd51b130894687c26d1be1335630f860d0a6a34a2656c09b13ad30a604c89d6962734d478b49d7985217dc2f885d70bea2c4c4c589d712c12c4e5898f1513fe25b41e189e09627126c78389ff140e25b42bc802f1bb61c0c5898dc6985317dc2f8849b0bae263c77a89ff0af21c0c4e98267136522ce02788b296271cc44e986850f56013c64e858f04461464401446589920d7407486d10c321192570c52b1ced1c8601b872107211e463c8810b025a2b4c10b8ae093a327442dd4791842a1e4252bca5716252b761a986d095832fc45738f43158d1dfe3bf8ac115ba2b340938aec8ce719cc6a6413395ae2c4c0998ac6835701040d54919923236b45cd4919825a04fc5c8456f923236d42b74ac1958236245614ac1827e04b45604bf197e22eec09d8c3a97e3050c0a48b9a972f2e5c5f84ae3843a30a2085c10b15c530ce4238cca9087210c58a41f5987a04ec5df41ab83ea06aa52bcf371875227652b8b9c8e831d0460b812d026e2bc21cecacb113a2ca21a3c3f307390bae1a382ea98430fcc6f54bfd8a9a15a25f3c88118892b560d6862289af135c6874a0980d210545044913828204d45f341ab835607523b8c91315aa1dc40a48bfc95ab244c56a4bff881615dc7bc4bef99220f0453b49d187a6390a4e1cae91939265639f8cc30f3f1cfc3cf495b9b160eac20a853a92af255c6108ade92af255c5ff814117dd255e09a812918652476324864b0e1d1a1e3438c9719491a1e343868519a924666da8995196e0eec6614559923a15642ae8575123105ce1a88172923b15644ad8561123905ce4ee8172923714644e889c2922f086c58149139226245c56081391599245e0988db29227051c3b845699226154c2b685691235244e489855d0ac2245a489c9130aea255a4eeccad023927462b585631045270e41288cb0ace22ea4cacdb5150126162ee8d2092ff050462240c3818625fc4ca81451309030e06189dd02822742061c143029a270a05ec0c30179081602982049daf1cf41514e51806e394473446578cae355431785a88d9b15f41fc8475045a17c46c28d3d0b5d077611f81dc8ce319c43664d4f8bde3b5a5a6c3ff0bc2374a1b0c3ef06c1236603a841d1a9d055e0ab8beb11b22d3230ec03100dd185e30e8617090137960188de48c13187430484469f1b0e2420683e89d97369466543a78bf200b41d380eb08c539de1c38e9d1ced225621e84451c9516560c8859482d3059c0b488949bd315f420c8e3e9a570fcc1034c75809a3a240ed49499bbe206c0338de8925f31d47a047df8f1a1f7a495c2171c2124a62758321881e108a124c2491a550c6e1fd82351d950c5618a892906420c6c4a44929862a24bc18f8928862b0c5418c8313125538b61ad8e2c94973294525821715f13e2e15482bb02193dc60218f709f1308546ed478b9cd21e2c3b44bdf87e62f7a1b3c3f106cd3d9e0218e8580be01c25d8c14302762ec25f6c3f11d090c260278bec834b0c240d24611870e) (ReplayFast.packedGroup 6 0x125c1d684b7881a265224bc0410a5e3b2a1d2ca49076e2f12163c69f0b3216942ce86570b3a149c0e4869f002e00442cc82c70be6185425b849d092e1a542ac864d0026149c29783a508620d6c7a343a5874a3bac231461583d635542ac45f3896e01042978994896f005c0088599058e1a7c02081c90a5e167420684111ea235542ac8eca89371a7c2cc85a50b3a195a0e7c1c90b4e16740e7849b0e0212dc7168270896f126c37f852f0b4a17cc1ad849b0dfe16942f986690c9601042978f4712e615ba24dc1cf0cd2192c02085270a5e16642d285a70b3a1b44157849b1e8d073e33480170022149c29785990b4a18dc25b81cf08321b2c3608d4f0d9e0d6e783827f13c1073e2cc85a50392149c2d386370b3a18543398559039e35fc1a9835a8ce71bf46ce82a71afd18563258017002218540f5867307d1073e36287010d3e1a842cc85a5002e004425b804b008e16744bb8b7d039e169c383497799562c2c0a48bb286b70d6c138496d856a15341f3449b86b60ad400b8011001e25b424d89730ade15346a249738022003c20a83ab085a395a4b6c2b50d961a142a5856f08ae0eba367ced9002e004432586cf0ce63b4a338c64f0cda19c24b5c539044e14ca4b4c2451b99257640a8f648fdb1fb44668ac302962bb242cc21d179d214e42c86ed10ad04064298027020123364668bb112ba2c22466c7ed15c9016e03b805b1199258e04b8ee092432dfc0498a9a82a3008400880c8829f053c2398150873b0e74239892080c30184047419383262c424afc5cd03ce174a4aec13f028a2b124a9c035043e01ea4a8c3f318e9252e1f98396928710ec2218dfe837315e4381403d807a06e24a0c21d1ca124fe0a087828b771aac2dd493d84623af22ddc5bb07c62742482c6970d4e082c297843d15aa241249dc401149914464a889530dda252a239c93b025e295409d812f013e2faa1f2c3f1040e10e421f8dd500be010c1ec83e508e61d7431585110c450dd61ba8d68927724ec0978c0d027604bc0518bea8ebb193c32683a886870d0c3ae493b825e0f1460b49398be23b6a494c545132124965f484390f1a3b8a491c12f0292304a490cbd3026e2e5248fc2ab054e05ea143c0bb050d244635589d0921f01341f884411c79243674e8de8921323ac2d749079a7a35da482c2311ec123be31c844691d71a5c353829c853318ec14c48b3808a07323e3c2290699147e10a818a8373147c0dc44c5898a3cd21a8c35102f5073611681cc8f7b11a46d147838f061b5e64e877514ea1b5c04c8b068daf1e0c64e80790dae328a3d7c5770802087411f87c1000600045898e928f071e0c64680a114ea0f0c65147838f5e1e0c04e8b068f071e0c653809716c60bfc633809d160e028453a8ca31bba034c28c8ca50bb215dc10e8eb48f070fac0508a75005e328c04b878301462d8c6338c2f1cba377465285190af208745d08eb50e52179439a8ca905463a3465047839946028453a81ed012e028c5b18c2f00a61ef465287c719420a8c39c87270286187464f8f7f0f051f1e2fb83eb014601e41c38e651252063a3dec0a114ea328c0f682210a3a360a2dec5770b791ebe0508a748f2f11d46ef8e9102f512ce25982390d6e174a36bc6d7077e323236bc77514ea38ec58387970dae327a3cbc143160d1e0e0778bae8eeb0f1465146d791ba04ec5d7410b95c6042a056c0ad00960a3c21d80d08d0b103c23b83e88ce310b47a343e387c6399c73f406980d2151c1d6466781b60422310c57904361dd230fc3730e21186e2be85f10fa518061108dda851710fc14545c987d63b742868e548b7b1764381459587e62f7c21e8206893f0fcc026834714062b8216ec0af1d2d03ce16e87bc81b3036428384ff02fe120c07942c7893e0b1a2c3c2db1b3d0ba631982e881d703ac7874535884e031224dc6711b5e16ba1b1c3ff0bc60d8a16fc5b50dae177c35c8daf12ba15742b0895f05be247a201c37b1ad10c6e13f81df13c50c262bd84030f0509fe13d896f0786284a13ec23f006a08543e041df83be09ee0508ef513f10986278842283bf077c05189c904ae077c04b8143135e04a43cb89c111ba26920efc1df04b73c1c4ff4255829a3272100cd3703dd077e12d88fb13f20fac12d81050c3e183415882a50c420acc13c827f021a077c2a6840d0402006400883ab1c0e098449a4201820a187c15881df0a9a10341f584230c2a1834152865d070e09541d58dc9126a12d40278e57040214d448a4255801e381c12d825704aa237435f819284ab0acc152810d0c1a188413c827f04a9098649482558192112a0efc60d054a19741f58387020a187c30d82b104c210342ac83a9075a108c12a8201126a006425a830909720fa40ef858684c325bc1de89f284b7028c12842579d56263c04e89f884670fb44944105846604142fe825704b6098410b899a84c308cc08285fd04b606c44dd425b820a17f4119821104da098412d8c7c84c30414152860d0bfe367c2fb86150bfa08cc108861f04da096c29a856884b7187c306827d04f207440e9804f0a65095e04e81058466186c30682b1055e0a94159825704c217c42fd8f070c2a28143678d9f140e27fc4e982150426262c64e80991c320c6c4b68201138a26b408281ed01de23ac47788ed0b7a1b84471825b11c9))) (q (ReplayFast.packedGroup 6 0x5c6ca85d503a1080e1f083cf06da09341ad85af0cde0e241c68549003e0e1c28783a109fe13cc10188db10f6155c1858c9084071b74231887504a6080c42b44f391861b744634463870e1b742dc88250ab6336a1d0c36d06b6143c1f083cf0b5e19bc46588d310e21b84445820304b221521adc38d070e25ac2d386310ab10c0666d823f16d9093600f836d07c20f3c1c383d7071217c47818301049a27b41ad846302e60e821adc387060209344f6801f07ae0f842f88f03079e0e3401285ad1c6e16a411684f316290c061f085f1079e195a126c3d707c217c4781801f079e0e1c1ad853d0ba217340ff85990ab6155c2a788bb104a21d4126825312722114180888e8b330f5c2f8835b0a7a007c1f085cd03fe174478183cf070e232c43885510abe22e4411824d04a624e4420888b060305cc18089d88863024c2b7435b8712007c18d835b07ae0f842f88f030b3210c40b9846288630f3c1c683e10be20e242d6843103c624522ccc36d0be20f841e783a18ab216ba1adc5f1071a0e2446588c103c615d4411417387c20f3c1c6802507ae38143348da0803f0db41f0838707ae007c4f7817313e20c962f88f0282e70e1c1c489df0c96192415e864d07be0f5c014853f0bbe230446188c70bfa1b6437086b9118a221c4f58371064a37647708172803f0db41ad801f04da0e821d1c3a311890e8611583e1079e0d6c08288eb0b620e1c1c685390c620e242f885490bfa175c2b780990126027c1d08843198631f45b68c3d006a139c2b8c21512750e861c3838903ba0e8410a8b0d07722c3a1d0c387071231b41dc8c6a83bb211441d855f1031007e115835b020a23ac2f885fd0056005c2b885b307120e342a485d706da005c1c5801f0b32024c038826f1e5a0e841d1861503ba1b6436d888e8c2b207437688248747230c376888683bb0e1c1c4856119b632dc5b6857b074607721d0c3870712231441388a50ac20e8465b4599870e0e242b74571870e0e240fd856e86b70c6c1ad456784262bea2acc26309eb13d446788cb0dda222a287c84d10821b7442244ff89fe1b9437b88da89ff225c36e888e89eb13d444986e9111d13d637b86f111ad13ce1ef8387005213cc69e8c8f026e2fe2279c3df070e00a40a681351a7a301225ac55b1075125e1e7838d07161a641a043a5871a0e1c24b88210ace15c445b83a511850db61b68387071202846a08cd0893701647284497871a0e1c2ab855b0a9e20941d2881e8863175c1f083d70ba2230c126857110410e96318896a86db33e41b68389070e364465d436d99f20e1c1d98cd0863f0f7c014831f120e224a186c8b9103e15c445d4305861a0c041828848861b20c4186889286b70f841e7822b12110c3e434830f11250b7e1f98ae0839707dc1b641bf837e072c01642b18f0a1cd413fc23f1e15096e1e9850e83d701dc23a8a3e839f1b2475441c9924636dc5dd404784b6012c0e48047002e004400785270b3216942ce83a50862073c13f82df054a0ac46ce855903d6364c1f484b507550b7e2ce80470392012c12d83a50862073c13f85990b4a1854331427f8d4213d40f341cf8b3a07242188497074a096c0258047002614bc0e786a10d1e079c27e835b1e8e1dc423e8d3c83cf1fb44668141028a04f456641cf8862012c02081cf09fe079c1e183b512ca126c52141e78862012c020852f148226a41de849b1769073e2188041008e14bc0f381cf04fe28944c383bd09362c3213fc4310082011c1e183b512c2126c51341cf83ce10c40e780410a4e16642ce866d07860ed413f849b151218dc2798549151e0b7c546466d83ce10c40e780410a4e14bc2cc86370b3a19c427985490cda0ef45428a7f05be2a0a336c66d196919c612d852f093605244f3466d8c6e13cc2a48cbb05be32e20f3c1e70862096c0258041008e14bc338866d07860524549467194520f0c58744ff874a096c27f466d997e05245db46638cae1562279c41108c7257c6c985cc83cf0e9412d84f30b3a169c0e483a508623c1c38487050ab209c42938eed03ce118c6c944f3883e13fa218c671074a096c0258047002e00442cc85a50862198c279899713322c94342840f0cd63d1a279c6c509e612f2331c25b1a0510c61d2825b0096011c297867d0a3210c4681449b8022003c2cc85a51f1a103424d443189a610c421ac14917ad10c659b8acf162a2cec23484350ef6198a1d2c25b00960104023852f0b4a167421886730cda0e9459280a309790e963678423081a0e9466983b719d50e961d28bbf0276028c61e43a582920e92367ccfd0d8b05245e64673886219c612d804b0082011c297866d0782332a336caa3145a12de0a48a48892f1934324855888c700442cc85a50b3a23e478280110b3216944b988f90cda3d1a218c25b0096010429785990b4a18dc2ce8449092e192432e865705560a943478f470ce212dc00b80110026108c34283d9081a118c21846718a5e010439f44978a5e01040e485a50b3a125a30ac64d002e004429385990b4a07ac1f4866b08ee3d1a24dc67107550b1e23c8f4684b701040e4852f0b4a1674163849b04b6125e2ac84970be71cfc25bc79f1979125e211840d08223d4212dc2c70082149c29785990b4a18dc2ce85f30c9a125c25b801700220fa4211825b17d117ce020800f0a5e) (q (ReplayFast.packedGroup 6 0x65e1ef80290246080c08f4193874a1bb437088de81b30f3c00b826700f902e6087836d04f218ec12688970dbe220c01483df003e0ca4091838707160e240998193045e127427c84ef0fd621f422e82cf0c4e02e406c887e8197007c194810f06da0f3c1c3801701961acc198828700fa24dc3708830819709e431d824d00520f7c09183cf070e005c183889710d21b7c441849d0196065c198883100fa24da0cbc2d511060f3c00b82970fa20e1c0cb81a112262b9c0958ad6832f0e1c5fc8b03022604a4402819718590c1e13c863b049a00a41ef8123079e0e1c00b86e1062e21ec24e830301960b541438bf909e60a5c2a48816850f09e431d824d079e0e1c00b833100fa24dc42641dd821e0db400b8029050e034431c82c5093a077437c86f7062e22a43258669020a0a720eec38711061b7c4f189e503ba225a162c0170052034431c83870716111a143c10f003e0e1c1c5830110ba0b1431482f70d660bf432987c30eb20a1c227887c85ef0db4087831b070e0bdc44b86df1106127443e80bb05222eb4183831f10d10bde334864b07be0f3c1c68387071600a434c829d0c7221f425180bb1a5e2eb408f830705ee21a2180c36d070e0e2c37086f70602007c1e78387002e0d7c35985590aa6157c2aa8ac08abf0f7c014855b02460cbc4644559803e1acc1e78387002e156400f838717821acc1ef83cf002e00a409182ed065601f45608ac7065e087476c884c8ab70e1c1e780170ab304cc2aac22900f90d7e1b683df079e0e1c25185550ab22eb41af831306062e6c432885b09de23222acc3df070e00a42a98d2f023e0bdc2ab84f310b602ec43544f3860613ca2abc7ff0176201a2aac3df079e128c1c68387071600a435482910aa6192c6978d870d32047c08289b51016044c4384553914202ec4324291871a0e1c1c589ab052115361b6810f111e0d3c24e889b003e0f7c1c68387071600a413c8329024621d4181854d045e1fcc05c89ab0a9f1a645d6422f8c7609e41e7838d070e0e2c16a8e8105361a6411789b7135604bc4c4454d802e00a42a680ca865318ec33783290d5d153616a863b069e0f7c1e783870052048c43a8303092e0a5c5fc8113101e15260cb8c2d1c2604a45814497879e0e1c00b833100fa125a291c89b002e00a443080d10176148a29fc89b003e1acc1b6810f111e0d3c1c3802b002e00a43568d8d0c7622ec43080d10176148c19581d9108a06d60da8ba48a470e1c5dd83df0052048c43a8b911232044c0cd880e869f0f7c1e78387002e00a418b88ad0c9619a41a78105053a18e431d84a301a2226c430848d0a1f02ec5dd446d871a0e1c23644b5871a0e1c318853286230c4437d86e51169125e49b884483c7162c0f1434f8df61be44654317862e22d437088ac862f1be437388da8623234c37388a8861b1a641528d9c83c7099c4224117910a06c41c6802b002e0e2442e81d7022e078c3ad88870f4215442858522860318e4226429193521a62135c34f1c45080e26088c883930e341c48310821f098c1378269021e007c1b6838d070e0e2412c82030522025c051809d03922064415826b0a9212d4180426b87c20e341eb838904d61744287837c85230a442f285e919850a4666c85eb1989080e1c383891082072404e820283932c5c10e8916821f0dc418b801f07be0f3c1c380170052098c03e826f06de09a408781c91b2a161c6ce863301a212a456041c992360c32087c38d070e00ac00b810f0a660a440e84133839204ca0fac387187a27b44f781f50252050c6038cd3064e125c221829c8a1f0aa42a6444f8c72113a173cc9d05ce3002279c11317f1118e01a8a4c863b0c7446b86f911610e9646d86db11ad0e861b68893111e1b6437588970da6220a1adc6eb11050c7637686f311590c5e1c38cca862317142a4430b871a0e2444381e310390c1641386db105109ae1f0838d07ae0e244b6424d8c960776334829c82e7223c2a88884804b214c428401f804a09b4135802502e616742d08389071a09342a4801f06da0e1c185826f074a0774648830506b60c4441886ed10910c461c6838b062e21e444983110dc2218c1d088de862f0e341c5831d062e1b6442e8869112e0e8631f8d8686b70e8442241dd83ba0d6c2af83a0874b185441343a191ae0c5c447435b870e0e24645853f192909ae01281730b3a16841c4838d049a15241b6826b061609bc1d1426b86da175413583a286170e341c3802b002e16cc318853882e7007c1c4838d049a1524012830b02e622dc136856d10410c2e1c3802b002e0e246488cb704da09744b1826706020754415821318f905ce01283e1079e05cc13385b082e7009418585fd003e168c0b9838700560e2407f856e861717f41c38389040702642b74173870e154c41c8c630ace2c0a012c01f049a0c6c1c4838d0a920db41f083cf004a0f5c18581730b5a38dc2d4822d04060d6c1d088b90aa2155446588a710450e862a783a50aae229c45d435b870e0d6a101c3e1079e007c126831b02e616b411685a906da0c2c01283d7071a38dc1c48549070e230445b820306b73244669814d1629080e1d28563114e230a0b9c3e1079e0db4126835b0b5e1844185801f07163d1c0b9820286170e241c68549070e277c4f789f10a7e177c460420386da0d6c30882030056) (ReplayFast.packedGroup 6 0x1b0428042c9928a1ea41b142c584263842160c5e70f350ace3268d3a853b08a4756424d8426093214bc21305050a461dc8c48850f1c0476c427988e210e4799427588de3b320c6c01707e6389449c8075048e10744dc88d9121a19ac6c98e8905760aa415a847d0319093611f8b131c2107560ea81d3035a1904311422f802e02ac026802c84071904169829a83eb134c1fb869f0a4a3c1c2fd891d0a562fa425341e39c3a37520f0c77514e90776026844a839301dc23f8e94836b18f46fe419b90b22b22046c01708ea02ac69e8e911bbe0fe40228e7b094e023425f819b123e2d940bd41b387ee13a4149419f88ea0b220c6c17700c1062620683eb07563c441d4417d8d86174a00bc189002e06342ff817c831b06340c48017070e05f427b84fd198e30e404e8192832f050c663419382862c420c6c3cf07ae108c0bec189070e0e2465e8cb3077205f20c4c3891b4a0e2405088468307121438e41818c92192c388417d870e0e24619417381ba0d4205cc17f017102de15980b6829f17d4201413384563dca08bc3810611044e02f895a821f10446a7410587da380a06cc42d098901a620a806881970f4c7b640bb87a21a6a05cc07f134d02de1558d5e80570ffc764402982fe060a012c15b17d5007e0d08508802f0db41c3801f004a032c05c80d90052044c666801711be1a0c5dd84490aa5005e00f802506da00a408284b501721b6c1a28863117a0b0418980170fee063405b817d033d005e00f802506da032c0148105096a22f405c886301b20e1c015801705c20ba444f865f1c5e02ec18281b317490416012802901b2044c05c810f003e0db41c3889310ba33343418bbb016e02ec3f582e910f900a606c80cb004a1924087836d07be0f3c1c68387002e0e2c014862f022e04cc082831b053a1a64337812302e601f41338311112e1b8c4454133822e0094324838d07160c340a78117093a00940c4862f01b202e4087801f07be0e1c01486af0cde048c0b98181026636720c0cbad172204ac5cd413380520f7c0918133012220520b9c17308e62c0c0988ad682e72eb45c88135158d041608b80d90172032c0128649021e0db41ef83cf071a0e1c1c584a31106217c174831106261fbc08280b70a9d053e08b80250c5e036405c8649021e0f7c1e7838d070e0e2c0c4849d03363784152829d0d3219bc5dc813380520f7c08f838711ee155c279885b016e1f9a08bc0250c5e036405c810f003e0f841e7838707ae1acc3568def0cde0ccc114813281b302e4012801700520362065c0b9004a005c01480cb01b3034417480c88197043c06c80cb10ba224c012801f06da0e341c3838b02261a1c19b8d870c6621f4248850e81b3009400f83df079e18bc334824d0d5a0a946f040cb804a007c1ef83cf070e005c01480b901960ba425480d101b2005c05c8029004a032c17480d1079e0f7c254838710c6227c18980bb175a2eec24688b1032e156a065c0cb004a02e400b80290192044c00f838701b30364666411387be0f3c1c3838b095218cc22640d9863202e40878387192e157c19e82291581032e05c80170052032408783cf070e1fdc431818d016e0c4c5d68b9b066e23241978dc30ab502e66ca8025821e007c1b68387022e009406580b909ea235c66680d908da078c45d40d990ea0c0c1c38337191902e60128117019621d418180b900520f7c091836d070e0d3c0c08d2f101e044c4da824d036a18ec11740cb804a02e406c80cb060209e431d824c81b300941b686ed0172043c27a81c907461574012811710f20c0c1b6810f09ea0c7406c802907be048c1c38c07162a324408981f50336204a012c0b900520f7c08b8123021e007c1b6838d070e0e2444788690c8609d40c984f511260c3c66681c90c4a19fc34186eb0746220c0a7880507420d7423284c10b6a171c43f86d1004a181c0f08533110a05cc2858541196e335c3d184550f71064e087888f01720c6c12686370c7622140ee856b0aa20c2a065c0b9070e005c01480cb01a218e44f1824c817300a41ef81170246043c1b6838709fe064c447888b112e1b6444980d90172080c16281328407043c0c980b910ba223c1b688970db2224c10180170052127406882f681730db408784ff0326222c06c888f112e1b6444980cb0171064e1b6810f09fe045c1c38193050e1b8443d88d3060604141488c8d071a0e1c1c586991e4a19344f788bf0aa2231a148c291058a0c02148c02907be045c091838701b2032c099428786da064c087820309fe045c00f887511960c0c0828181036a125c117c387071623bc29141b5871a0e1c00b838b0052153424e869910c2034444d80bb1355060600f8387002e00a4359854d093a2184068889b01762eb208bc10f003e0db41c380170052060427f8203022e064c33783291e460344180889b10c2232c05d83130a7e0a445d6411786da043c0c0820309fe007c1c380170052223c44588970db2224c33783291e462174068887d0c520bdc05d86b31b1a0bf41958117110a06d44184203862e1e3a0c0c10f06da0e341c58d8711920604101831d111e0d6c4494203803e0f7c1e78387002e00a4194863901a2128c359832b00fa04cc1978ac08303065c696414f90d20f7c1e783870716044c1758bf9180a1d8c19b84a90e86053c0c086bb0fd5))))) (q (q (q (ReplayFast.packedGroup 6 0x30c1ba8c3b185a0534573437587e613f46ea4301806a01ec39587870e621d242008ea71ba50a0e04f801705060dd430d8cdd06020a4226dcde718f90c061808cde86eb0a0c04c809f1386005c141809f052232640958c08860304b460442838132027c00b828319ba005c27f82910456186c2f880170afa0fcc1758133060214041ba8b1b042a050c6394375910224c426d814318e633ac1ba8cec89b72c742f58b1e8507026400b828309b613a466e44db89b62bf410c8c6489d3005c638809f0522005c249857d07e62fb41758b6f11022c6c01a807b12761cc43a48ea719d6053464d4283802e337414184e889ff25644238cb689d3005c2494283802e02641f9828289b708545824375806a0dd2249cce3077e32ca1bac07b0e561e1c2f5842109b633821aac01719b90a0e58d8c710f06254c398874917860a0c28c8dd48507087c141430187fa10045b842e78cfa124a05dc57d083202ec174418d8bda1a841ba40a784621d1a00bc017045a02642f880b90afa063404d87d30ca21b3464e80b9014e3c343da40a797d604c45ce401781722c842f8857d06aa02e464e80a7044e39741cf857d002e06341fb83010ed60c2c6bb884705ce16da00bc0b9193a029c27f84e9031a005c40844ff9cba153a274c0b915d1029e2be85f1014e0d563e9818c814f13a405380b918fe3272053c0b91642152405c85f1014e11d4408835510363a440d982f508821c7a053c3f70a9211d418780b9193a39f427f80b9028e029c3948550814f016405c83810e6a07940a98ddf0d6a15345d480a71f0915462a88675178d154678c80b912a631b22a7c0b9013e3bbc760454d806a00cc5d445498172303405c8c9d026a13a229fc13915b1148e0538ec6804b056401244ab88e604d45c9428582863c6461b425586da0caa0c6c18d017233ba0c6c0b9031a10c429182550a7e0a1478e84aa850b3ca41f9828503be02e478e8a0118fa2a547458d5d02a6079439b872b1f11150609b814317d514fe12a809f0172050c6204533806a3ae212ac52304aa02e429988b3164914ce05c88b3077a28a2291c5330a46052405c8bcd077a2912299c09f0a4602e444e813b1881148e05c8523179a2c9404d813f1885148e12a8f1c886302e41cf8f01086112ae09b8c108863211c661425581720264590418d895602e412a843103be02e41cf822b031a2dd2218c0b9073e148c2188b788a4702e41da8b6701260ef453d450f8c2e120430585388a171b1c35e850289eb01dc055802c895713d425544ff81722dd227ec0771d160ba227ac091012e024c05c8f1f145113a605c8b20895702e455a8099013a2de41de8a34831b26e404a864d03190ee62f389848767123449e40b981721a321d2c0770156077c0278223051e12ac5a385291dcd0e8e04a8a3685df1a6431182bf05de0cea07ec93f052102e61cf84b5074624fc27a83b304f602e40fd83a3074a0e7c1118c3109d2283429480fd0522050c1dc8741143e12aa27ac39f096a0ee41d184f382762f5a274c441002913161118d6a81ab0c1c068406380c60352260c13b17b112fe0a1813b17c100561118014896b027c14843b387660ee466544ab864e382c3b741bf8416111421e8e4d07e614bc0df4497864e382a24ac3f709d1039e056876f064e224200ac365051e005206ec02300aa074200bc57d07ee01dc23a8ddf01560ba41878e9102f6039c06e80e3109e005c1838d3d0e49124e26a849289230bc4090448d8872082a242c0131e550e362c0838c88ff28bc0498abc81730ee405c445d87e60baa226c45d16f50eee35583f30bf60dcc099891103023afa199c57d1eb61f4c65440b986660ecc05c83bb18de11340a18c7888e32d840498a6a889b04ec46e8baa877702e41cf82910776027c53440b9889a050c05c8d02889b0e7c226829088db05343c1446589c217a449d4455812a115222ec093152d11560a1829081730e7c226829111f61154665845d042a0fc401a8129017201ec3988729142a2a6c60b87230e6a010c3df83971c7214ac21c8d0b05ee3914689445d806a02e410a83f1025201ec39887291a22285454d8c170f561cd402187bf00ee38e41cb85191a1637dc60e445587762482227c13b17a911361dd8d428893051c3c1444789561d4a201c4db15410fa6320844a87c317a475841838af2060c6c043df8252300a1ebc2e5014e37021e7c79d1bd90e9e53f865515090b062bc8217058100e604d8290801b00e400643a580f20e8e1dc833287432aa4751436d88320db21c6c47905d10e2e20d8f1a871308c424a438786ba3aa21b6c4790b0a0ba21b1c0ef15950d7e46e8bd886b7354c3d38ea1171d0d462f486831ede374a1a7c7c70f050d160968a54866f10647828dd686673bec04c8b2c86630264594432b88323c0c6a682e885230a4461f43178be20c5a18fc04303f60c761f88227041614bc21c8ebf0b621a540ea43198446371218bc22b0d2e3b6a0dfc231120a16c200bc017037d016e00b805a8627005c71040eb802e03aa188c0170ccd036e00b80da817b005c05e430f802e2362186c017074d0c2e00b8e648613005c7a54307802e180a182c0170f8902fe00b80be8607005c3354301802e3b5217ec0171cf50bde00b8e7485d7005c6a342e9802e0fa2016c01700590b4e09b8bea859f) (q (ReplayFast.packedGroup 6 0x2bc05881d103b23d1c0fc81f30486073a12ac05f1cdd036620a857d0be23c0c18d8039044e145c06c81bd04a9084e2f882450425095601c8e5d03f6145c18d84150afa17c4781822703a614b43b6822c846b23f43308de2845b02ac0258d6d01a1036606c80a484273aa41a98270837b02ac03b8295051a1db47488d3d1cd60c1c2d540d98be2105404a82470f923aa41ae80d90a9a0b9a074c2470f9217c420a8ea90072025403a84f500960d7411381770626038c0e181bd0b560a1c13840d9812a079c01c87b3082a15f42f88f030636091c3e48df9044e07e413883791d520d7404a8f2f02e21b4472e8d67074102ee1e083c5192100e601c835501b202ec061c31b065502ee06c831b07f608b471289390c6e17c40398e57082a15f405d80e90646095205dc0d9063602ea01cc395002e08d401c861b072a036401c80c3002e01cc18483fb01360244366822d12720a440ba865105d62a245288a3302b6084a175c3c505d50e5606c8f0700720cae03983fb1cae1054184857d0be208b449c8f031eb638142a28e00846b030c1418a66831b19e417a4039865603647838039046a0634061856f07f615f4039841905d211dc2f88e251e060b7a195c0d907f615f4039818d08320ba41b68039046a3c1c2f889390d4e0cac191c5450b9a130c1d4418d81b200e406180170646063454583bf14f201244174323831a1542175cc0b024e2f120c6c0d900723c1c074c07307f6395c20a8e79046a15f42f883171c4a24e47818e010d4e151429c818d0c4500e607480390645084e5288a73042635dc4804039802e03a401c83c519d500e606c801701d232640a28038839b366426a8be6831b10a431640e981b23c1c05dc073082a15f42f88f0307f608b472b87f9060616b431b86b10176024404d81cd069a3614007850f0c6e1054781876d0a1a19641f3877313ba03a408e40d9831a31dc06c818d06a90a163b68e5681b30a1406c861b031a03640f58c9d05d6237425542eb81b2063464e81eb096204d46004285831a2c8206cc18d164206340618a91042a0634258857d01b232f41f982eb0a9233ba06cc4b1031a036401a807b0e521cd465e8285026e33ec6fd8b76850b17c418d8285031a3032142c3f3082a15f4781807709fa38fc2d481db072a003c31c83ad0a8a1db206cc4150afa17c40c68075048e02543e48ea902a61adc79884530992036465f82850f2a117206cc0d91c7d117665f8c3708ba3302258c0c31069117623484d909610c8e00b80c3150d0636061801709662a1c191818d03d612cc061861b0aaa0efc22e88dd0fc9155652c813514ed12ce04184b30aa3005c263c3c519c512ce0c6861b03d60f1460b81350ee90c3e31184570f99077620a85f103d60fdc12381dd012a1f24754835d05cf05dc0748f30831b030c0c68a69031a0a0e1e28c7c831b030c0c68283152d07762f8841503b90a0e0c6887283bb091c18787c9098e3aa20c6c28303ba0c8c06182e7031a1354180c0350aa106362be83bf15320c04271818c860315f418083f305d60e9e09b8a5486030efc01a8215060224ec2f583a6831b13841d383f305d6297c5508a55031a04d453a43a794ba2a141d3818d08bb293c09a8a7085cf07742aa80c3146d0a0e0ee855506460a0c20a80c3146e117441a846909aa15f42f88f03006a3c1c54083f3042a01ec394872f09661d540ad8a5909fa0e542d4843305cd117606181dd064620d409b857d154a2a0422e8a5883bb0f141918283082a15f42f88f0307823c1c09b8ccb07e6305c03b84fd1c7e16a41ca81db08fa18e40ee4555864615540a18ee48aab0f1419180950aa7050c624454f89920ec21e3c215006a01ec398872b0e921c8c3c38e1f078e3a9c210454d848e1f2420a85f11d5213d62648f3089d3138c575432381060c8a259c4010e6a1e042598f0a8647030c51542838186005c77c8ce2843f00cc5d340c381260264141821f03d6030c04f861b1385087e04c84f5043e030c19184e88a9304dc60644f5818633bc14180c3082a017c27481491b9e01a45e38545035e00fa274c0c31641087e04f80c31881064e2718b7a8187026414180c303d6027c0c983bf0c36255a0c9c2830186064c10f84e9025207ac60144e98506030c0f58f0711ba13a43fe421f8506030c0c981eb1e0e2c442748b07033b04ac56d41939e0e030c0c9809f1872237427487da8327027c57540c381862e640618f07032613a45b441938506064c061809f0a9a2da20c9c0c3013e064c5598b5102862daa0c9cf070506027c274819c8187030c68183bf0325072e1df8d028187064c0618143105900fe01f84f48327030c10f8f0709d2064c663417d82fa072a10fc283013e152410f854d198d087e14185490186027c2a6854f18de323410f8cca8a9f027c1418549162215362be83f3059a063a2a4c54d0506027c663819d833a15222a6c0c30286153210fc21f0601153606184e30506027c2808b11165615240ac8e09101113a62a682828187030c04f84e88187030c04f854f050515460d48215127615942b98d308a9f3c1c61c854d882a017c1f982071baa14943e6875d062e06d22a4c41500be15f41f98043040e375471f852b0f9a10a422585f91a4a117c1558e488187027c06184e9877e3122061cf070506105404f857d031e) (ReplayFast.packedGroup 6 0x13fc4238cb08033006413d8027008e0c2400c803900961a7c04086ab082a07ac6bb86950d4a008403a846f00be03641fb85170afa188c22b8765093a10ec0a384cd00aa20544ae82990dea32a4113870680ab15f420a80470032017c06c802700961a5435280390a2e188c22b846f07ee0c240108765093a051c05784cd14121a7c04080fb02ce05a415f819900aa0b8a025c02707ee02da023c4150032017c06c80390082009c0f583f70a2e15f42f882270132186c04981fb14ca027c081876b009607647ad827102ea14b434a8e051db2141c32b86230042008c2288333008e090c72380f901d9011e020802303a20b540c38beb026a2bda00cc415004e011c184801901b20fdc01c851702061dac18d852d0d2a0c3a025c3f7082a15f42f882270c36040c781826b1eb614b41be81f90095011e0238027018607740524047808e00e401383f70205011e01c805b044e009c7ad80468097145c15282d117d228fc0088294808f011c01c802707ee10542be85f106d60ddc3b5831b1cd61a5476c80c8808f00e4113804b007214b401381eb0a2e105402382b705720abc5f48a3f00321f3422f861905f200e42978213038e1c1c05d4047807214bc01381eb00b601a41fb8517082a15f404d876b06361a5470280471e8e006401187cd08b20afc0f981d1051a092202dc4150afa0c92025c61b004f094c02d84150072012c118821304a6009c02dc1fb0071009e01c804b0462094c01381ab082a017c06c80411006029c15f82d70072033c1294027882a094c02f80d900720104025802700b607ec054405b8072094c0fd804b00b60da401c804b0462009c7b18253008237c4296805b02de145c0f3841500be0364718857d0be202641b7831715ba257c072877e80b700e412981fb0072012c118802704a6105410980390a2e14b402081e700b608c46f8841500be03642be80b70d2e167438980c99e8e257c0e782be816f1dac01c405b80be01041188415054e3d54144802300b6395c34b8287090102a6118857d1be20a1406e88f880b708c40e8833500460bec33c8e56804f00e429682530096167c2d280270152142402d865d06e60912054c231034602a40e3833c8153017c02081a100e1009e2be84150b3e012c12980270072027c02d80a904d6010402f8dcb01b209642e8854703d20afa054c0390082017c6e5859f07f60f44118841500be036401c81fb04e203a4121845b084a02da02dc03900961694118828906de0cf2013c16f019215f420a859f00b609ac01c82530082017c6e5852d01b238c40258231012607ec013828f01520d9432d82bf046a03e4175884f02e9009e01c82530192016c049816f00820fec1e883d501b605cc1888027023e1dfa06dc03904aa094a067c0411d09032602d836f0095016e01c825303f605bc01c804b04a603242cf804100be372c1fd83d5082a0364118827101d2090c02d80e10226036a02dc2310082017c6e585a5082a0364718805b051e21bc42780a915e6033a02dc0410b4a0fec0de81c300b60e720dec231067905be04f82528193094c04f85010072167c12981fd0b4a0aa4155804100be372c20a80d9019206f403840c98072167c12985a507f638c402f8e6f1926356c26b816f01920ad668a83bf19a102be05786cb09a1051e20a845708ee133447c84cb0032051a142c477058d09a66ca865f03a5094e01c8e5d0be5092639f8835176e2c3c0978c00809700e472c804a848b1c64167871083cf105402f80d900ee18ac0f340ed88b203b20ffc01310ed079e03b8284838b006c2fc87cc837b1c5438c86c31be502ee05d8c9c82df14440b789550dee253a0b7c6f10dde1ba44a6414b88f222320a3c4150b8a153a07bc16f0491036632787dc81a302ac06840af86ba0d642e9404b809603640578c9c81932c9c67f814917a102be0578b2302962b22057c14d028e2f22025c31b082a15f42f88f030072012c11380d9193a145c0de8c0f0a7e2c8a025c04b01b2327420a85f10072089c057824506d63aa40ff8706815f012c06c80f7038a00e464e831b044e10540f380af0ee6032412940af844e17c43fc80af0ee1094e113877305ce0dec38340af815e047a0f3cc9d03321c1c3b98314838b00e4025822701b2327420a857d0be23c0c18d85ab1dce074c3b981f30e0e0dec1298ea903d23b6207bc04b0072089c20a857d0be23c0c07b40e98be2105412281d9070e1f22068c76d023d012e02581e6819309a4383404b882a15f42f88f030636012c15a82a7048a07643e48df901d1012e01c80d9193a10542be85f11e060c6c1138517009606f4574404b8072089c18d84150afa17c478180a90096032406881010cb639b2068c0390096089c18d84150afa17c478180a901a207142968e5d0fd23cc405242eb8fd203b205dcbef01760efc53842e78b4a011c6d08303052b008c0e84287885a0eaa07bc04b063602a4064806901ed07a622d83aa839f11641d540d98072073c06c41c5807210540e240d981b2063a054c04b0036009c05481f303a20a3415f824303d107162be85f11e060c6c1138e5d020620041ea81c501523a5a0e2c04b038a03920ecc039044e084c0fd80a481cb0afc73580e50755036601c8e5d01b2027c39f40d981b2079a0e7c09f1cba1cfa057c57d0be23c0c1138013004e))) (q (ReplayFast.packedGroup 6 0x61a0b2c16510950b3e027831d04da039a163cf6b01061ebc0e241c38c9e070a117c22b0fa60f6c117891085731a7c1f885cf0b5e1fe411784a8855f2e242f08b8484131aac11583bb0a0e082214dc675092a0bc421f843905360ab47448ebc851b08545b041f589a61a7c2fd81f51c66247475f87ba847b11040d940d98b621c9406c8e4c845f1d7475f416f82de2caa104c3f3094e0f643ae8342823f374479f40fb9e42374422280fb1c1504562fc845f08fa047a061c0c3022a05e20f0c735041105e605c8a86822b030c1188115012205e20c1c515047a0ec20bcc2310186045404a8a2b0286297a090c02914bd04560bc8115146e1f1c200809b153e0484117828d08421e1c0c8862114e9048620f80171539045620f80a502f20784157831b02f2060c0f08a2b153e28dc20a837108022a7415c8121058e29a4111821d059e1e1c21084e114aa2a8423581150bea1ca441f8e98859f046452a42c79da20b1c39885f51ad21eac58c41218242195453482c7806a08842328aa085732a7454c81759e8a1e1c3958174855f2a74117c5e71535078620f8017153d05e60bc87c702f2026c0f0814514bd08260ac8209045d05e618d8a2b083e05e4052428d89c6297a0bcc17903060a341d3429f82660a7c2958e4c851b0dc4209807708f60cbc0b28dd9002602c41468a9d0f5e28da146c3f3045638fc16f8b4f1c9a0d1c2cb8641067905e66d8828d030605e454c82af029228c2157c3ff096e0a662f08298854b00d42b8427d8af609f20bcc179074d0a3626a8a9882f30dc42da80ab064e0cfc36a8a37051a05e43d7823f12f22a9c1d284d5078e29ba0bcc28d0bc20ffc0bc87e315320a662108295850a1e120bcc22b0d4217ec0bc833c851b0ffc4ba8aa5074a0a1463e87290a650a1e2bb823f042e06a470a80091a950a1639a823f1eba101a134ca390f6e2e02104c48f1e15060e515814d14e9033e3ae80da818708c406780c3012208c406780c304d2107c08e80c3012a0e7c0c1811d01860824752831b012a105c3fa807509060a145cb8b2e850b0fcc1c6849f087a25420c1c02903062baa104c11d018616d41048268850704ec6254269812a09a206dc3f30a56036a13bcc4b04e304a460c4269878a2f5c596813b1891030617a8677018108f60268ef68413013432340c384121f1c10480c301362d4c0a28b628187082411e809b0bba0ffc0618f38847b1f1c0c380d3047a0782126c43d140508f602983c5049a31f2104c11d073e09a40418183878a17742bb83ff005e08745d08dc705921cc4394872b0d121a043d587930e461e1c322827708423d140c1800b070a0e0c10485c30ece1df411e87d90f4a0d242a185be84d3020c14a8f6b01a6095617f828282732c2c09c8ade8187374c3c287350185059e3d78b6e823b02e426340db9c9a13f2067c11d02ce036c04a80ce82cf047404a824904aa02440418143048e1f240b3854102e2311a0b3c02f048e059c5d04255823a0954048817284ab115408e4249883e005c0c3416789aa0ff4394878102cd076620f8268823b08c47b5811d038b0f14689411d823a0f1420f8254823b0a341248271078a0764029840118fa0a1c76882210e621ca439187350f96021411c8153050a04dc60b81a91de20b940e2811c850f31f41108286851b107c00b828d052b0f14688428d84920f1414685f5029a00bc09b84010af208743e082390566328c60b83a508690a3610e8287805e119468a42498492020a090c16508f60cbc6ec849101623744111847b02420b7419742858bea0f3a138c2491b6109ae2fa8b448493026c124420b841614bc44a4269802e339212cc41f002e312a12ac0171a21094e5ad801716b909261a783c5028a312211ac3f51c2508c67a68a7c845f11a47c341ff865a363c05881ff101a0bc47a7422d825a300a109c017199d017614782310ede080c02e86090eda0bb4353833a84070a3c11640e3851e04046ae8e910cb6038c15f41a1834235720a5c05f1b9e362c29a814a83af0ff40eb42018d2e16ba0fec6b3064e1ab20fcc0b916dd07ae66781e9877e344a0f3c0b919bd077605c8ce683b302e4671416387e6010c1038dd500be14ac225842702c60f741d541d788022e2a0c6c18d139d073e39e8f08838f15942c941758af205d45d041c38c9a0eba0dfc3dd0a1a373a06ac0431a722fb422080ab01a9068e23a81a2837b137461c40bb81562d1c05d41b5804a02120d1cddf03433a4427d884e8333357474888ab02f5063638c83530e1d061e68883c51539060626a84dd18a505d6002844682e702e458d416f89ba2baa0b4c8dd148d059e79884af0f91058e02f842b084e044c016414b879a081a0a3c60b1f0504860b182ed024104d677c8cf282071d440d4800d0a463bc206fca3b152101c606f820300e103ee3c6892881db14dc04040e9803a0c32073c1df044e1f541f9852f091a392a072c3f7006e3c6410885ab0ff23dea06ecab11c222be206dc0911661033e0a18c4c819308046ed40c380a608fc78b40c1831a35c403b82e881771afc07340b794ca0c7a057c7990b7502a66aa8268814f240c0df40818c9e06d202dc5850295015603b822e80970604276404789061e4201cc5c91ea5006601181d6802f005c72e8038802f005c00c8020804f121406083e88043) (q (ReplayFast.packedGroup 6 0x69c457408b957615ec0454027813e0062004c0270382006404c8009017a347c59c8b8918aa0ee43b4878b0f0e000447040bd8012006404c80270382017c05e8e6f007e146406380dd0f5e2d5206ec5dd0aee037410e883681bb1ebc5c140c78bba031a05ec5dd0012009c0e080e9017a2d5461280350442073449d40bd81d2002401381c101ba16f41108d1d09ba02f2074c5dd0012006404c80270382031e59a8aed156e056415887688013070401381d7018e00240748c5d0bce05d2074c1d70286002600c809900d631a459f847f15ea11a45a185e708421e2c3c280091d31031e0e08027018e050c07484d50f5e2d5a074c21d0179031e00c8027038202640eb8c691e821e140638aef050a2aba063cc691e821e1459581e1156901ce02f80431ee20f3403940bd8032017c021892f0a3237541e683d500e7373c07483aa807f017c70b4027804e341c0138c4d028600640398b31004f031c01f81c1004e0844110807101b9009e0e0803f018e0ffc00c805f08260eac22b8073017a24bc7a085190f0e0e6c3958ed100f6001406e81fb01e2009c72f8ad081e301c4111878281bb1ebc5b040c7807e17741ff85770032104c6e7853d00e6070405f8ab71e821e243c9808b847e170201fc08b007e07042c480c7042201c457140c7817a3d043c387850e56064403d8591091636fa05ec7af0325022e0a1803f803201cc2c4808b042201c4085808b042200fc038c01900be104c1d5845b1b9e23ec02181fb1cde011c286801d0a9607441548109018e02f41ea8206808f017c20983ab08ae070c021839b03aa074c0638536807f022c10883ff0aee177400c84131b9e14f403980bf1e821e243c985bf0d6e1e1c0c8805f0756115c2c48043083e1454023807708f600fc06e802d01e214242ed84cf0a32046c1cd81451d6e01c419d8a4a808f162402341a7847e2ab206ec0190826373c28a808b00e6017c1d58457008601dc01f80dd07360f24286869d0c260c4206ec2110b12006475b8071028a292c1b9833c81170ffc2bb85dd0032104c6e7853d00e602fc7a087890f2617040e0808b047e2aba045c3ff0aee177400c84131b9e14f403980bf1e821e243c985bf0b820d2c25682c90f0e06442c8808b0fae1d84497851907361a2c340867d0d6e1d4402f83ab0382010c0968dbd034e037428a8231007e251c038824106e6187c133833c84832afc7088b0084632ab47088ad2834f37541ea839b00be104c1d58457008607ec013802d034e08320e0c093003105d60ba8c58817f13a4594407380be104c1d584571b9e01cc694862d0c7a0f24225869d017e07041a6419383262d4a10dc2951e89082612683d108f203ea0dec1bd199100664198018833f138c26e8b82830f297c0bcc143152d030e20980c282c31a7c4c64121842a06a469f8f18822b1e2c000893a8033006411840c39af20eaa00cc01902f20064061841f022a2a5c0b08017153a0fd47098049033e0a7454d8a69148e04843c14161822a030c00c8a9702c2061a090c51d0241061e3328a9d0122012414e8187153e28dc1ad8254830f086c3c1412185821d2c14b41158032030c0908a971456107c00b819f148e2a7401981871536179c08a4187883e005c54d8a9d0bce06e453441218636030c00c8a97030e04841d18a371456090420f819f0411090603a87f5082e0fc423782411dc63afc2bf824e82432a741d18a37153e107c0904187863600640618a97033e09240c38a2b153a107c523820907e228f409d847312ce0b3475f84948413082451e4187830e2a7a117c7d50a5e0eca0c3c401145605a4019807f030e2a7413a85d70bc208bc2bd826884eb034c0198a9904ea24ec239821114c60dc4355833905361fea13ac1f50805061e209818705a21c345318eb30e621c8c12ace1114d1092600c8a2b0f5e2a7a0cfc0b302d100660618019033e3d32081c217020508964688086838b107c00b8d04833f21cc024809b11ba0a741e28f390f0604f45eb416586da093407d4161809204be1128eac8033006439f40d982523022041cdf7072d006600c80c30106025443980d9033e0f1408ec4f3189103661e28c490252305a00ccf4d018603640418019023904561cc85190af208746994019883e0294124831b10e600641e2811518fa1f5402783f1082a0c6c46e875d07320e5c5eb8529025e249403b8c16822b2dfc76887290e6a105420087cf02a623745eb812f182e11d40b086b5022a35f200cc3c502ca00641cc8d150a3215e410e85e91d6905961b38c7d1da20884398872317ae06a477882e502ca11ca0cfc44107e211d44878e6280331f54027846f09de10546eb85f5029e0dec13a86c10d22235422b8d611ba218d400c87de81b31cfc08e825501860c6c43981c5058e061c04a841f00ea019420b87f501b20b5c23a8ee305ba0ae4283819e857317ec15c42dd8b363c9a16bcf571e4e0b5c71587c90576228a06cc3f1087e10e475f83051dc6149424c877901b10b5e7ab8d571e4d0b1e1f887f5082e01d42378ee3030e15fc75f8241049f3cc423782c68483105c03a846f1dc61fd40328f490f92093c28983b108ae0b7c12042c788ae12ec18286a5094104962fc812508bd071604a81c5083e00a479c42559ed60b1c041825503890b4623784ef1bae0b3a12ac25501a6) (ReplayFast.packedGroup 6 0x1e9c3d687ab0e661e245d08421000a121c74c4047809608742bc80190182017c004809f019639bc045822303f6179c13d80dd01d2031c2c78519007f011c01f40e98032002413d808b0182017c04f80cb044639bc62280dd80be1f3407084151b9e15140e183f111ba1f541038109124a008c7aa40cb8096006404f85e7019615e438181431845032e06080190012107c00b80730096179c2bc870318f103060608019012607e2060c0270522012c2f3808b003203040fd82230af20874063858f0a320e6c39d81ab01fe1a740d68f5917f9031e20087ab0f123bcc0c284208183012c26d80b78bce06e2045c08b08da012a045c08b0102006404980b701822e12040c0090032017c20f827b002e01cc04f80811cdd030605b80090116006402f827b013e030473780811a05030600c841f0012005c0258079011601a402f87cd082a373c2a2809f016e24b420081c304f6010c039823704b631f40d78e5518a200d476883d50af21f0439580eb04721e1c1f08d230bea05f205fc5e7003200240258093083e005c03981b916c102de3c180190116017c004804b013e02dc737827b12fe020602f87cd01c210546e7854503860fc446e83e50f7e1f541038109010224946ba82a71b76161436380c1099e127433d40b780960064004841f002e01cc0a085e703723092045c04b004e03f2025c41f0012005c00c8099165e006404c804b1659016e34984570a01012e00c809901262ad42f384010012012c00c805b0132009c05f80c7011610843c381910f0a017c3e681fb1ece03840e18415016e088c13d80430af22bac096827315b62cac1d28457008e042408f851905120b641788db90b19031e00c805b0132012c013841f04f6024c00480170086022c02f841500d21f3412d81c31b9e151472a83d516521454075802d061a10bc0638c7d15e22ae410b84010af20d445a2826b06e625a434981f7057e09141708f66818f006404c8093156a179c2008aeb15fe21b416040b7803202640258b2880b701c43c1804b004e2ca40a28aea8097006413d80930012010c1f8804b0faa07ec045805f11ba0f941038dd5082a3d9c3e6875d013e10e429480811aea06dc74a81c90d8e0a9c16a88150046133c0e8849d0446030402d404b883e002400b801900e6022a004c009019602da004c027009602e400c8009018e07ec67383f111ba081c6ea8f670a5202f2063c04b003200240398ce6816f0774025c0b90032012c0658009018e27d405b40c78096002406580c6819f00d410f40c7803212d400c809901260ffc06785e1018e2dca067c0cf00320264049817309b60a945b740cf9e0e07d473040cb9e0e006400483f100be237410381c31d7e10e45ef86951baa1494103809f017a3d9c136825f0b5d02f602180cf017a06dc07082a90a96052a05ec05f1b160eac71583dd0179012e0258ce50096006404c8b1b0032024c0b3404b803200241f8804300be23741038099013e012c0398e6f01961f6c575404b803200241f882071baa027c28c8439087e017c0e1809911ba09ec021807303f639bc2948dd1019e032c6cb81d10422099c131804b027605045d7404b803209ec025892f165d012e273816f16661a4402540cb8446032a067c01d1d5e044a065c0cb07ba104c6ba81131eaa0c42065c05f075600747aa81b680e70fc46ea8f71037e3952004c00903ce009c03940c781d22c72045c0b90032026458d407380120a4400c8099028605ca038c0990031002600c809300e2075c01380090116031c0398c5316aa315471880ce80e7031c0458019012601c40eb80731c6203740658d1f1a42322426e830081bb006404981d700d6067c238828d055e118a065c0191c62032c0ac82b101e21da2065c27d190901ce063801900e2009c004805f038630d45cb84bf074a01dc03940c7818e022e03880190126009c004841f019603740a1825318c2316471884d5011503760658019012601c40eb802701ba042c718813901e2046a09cc01911f6017c0e18149026e1f845a4813917d5046e00c8e310436046a09cc3270b29046e13e8c268217037400c809300e2075c013800916b6315c0c0829918b503c62f080e984fa31f206ec1430197006404c8b3100e2006404c802718d2024c0eb80cb15de2abc14c8af0819701c400c8099004e024c00488fb00be070c0658d2b07e6375429280dd027e04b40a28aab155a125c55840dd80320fcc6ea85251a5623ec02f81c302c6382c06e8b4d0f0a078459540dd828a1d041938b0a819700640498b3d157607843c28b4d1681022e62e8301185501c601380710032017c20983ab08ae23ec0e1808b07e6058c4a8806d0719022e01380091a2e01c600c8093004e0ffc04580c700e2032c5aa80cf84fa3092038c08b018e006401380091c6201c41118c348197022c06383ff0032017c2098093004e002447d81c3019e032c1ba8b7b025209f45fb40cf87fe321c13e8b86818f0cc400c408b8116031c00c805f0826009c00488fb0386312c065837505a5031e0a1808b80320264013808b15d502f615483108117009c00c8099017e017c20983ab08ae024c00488fb0386022c2f185e1017a2d045a280cb07e6033c0998138817b178400c80991baa0fcc5a0408b87fe00646e7853d00be070c21087890f26022c0658375025a)))) (q (q (ReplayFast.packedGroup 6 0xc201fc2270bfa13dc34f8efd06c214b42c0818d1ae6197416d8e4e803b2ad408d80a10b6a28ac00e811d023d0076596803f165a28ac206817f0b6a013c7bf8233003a041c56585ff04ba09b413385b301de08fc471857511e904762068ddd009e06247038529084e117c15d854b1dfd046e050811a82173a1c7ba4031801200ac0858ab5023a17f457f8b2d145600c402981ed04662cac1518739007e1c9c7bf836300dd04d62fe8232823b2ad408e8a2b165a2bfc595805303da0a8c39c803f0e4e23741b1861c823b0474090ca2b023f2cb41e18b10823b13ac1f6817f1efe0c84083826f04da17fc5158b2d15fe2cbc5658b3303da147407788e911ca239c6aa86f911d9046e5158115965a044e1de8b1a82170284004410994562c441db8b1a800b001409a40df800a037a07fc005033503f6002885881eb001440840f1800a3032076c005179903ae00289fc81d300145e740e1800a33d206ec00519f9035e0028cf0819f001465e40cb800a2f2a063c0051739030e0028bc68183001467b40bf800a33e205ec00513ed02ee00289fa817300145f940b7800a294a056c00519e502a60028c428117001466e4081800a31da03dc0051521016e0028b0e80870014592402d800a2dd2015c02b005a010a023ca5f078630e2021c09d15d501067a983ed11ba081c6ea83c90a1a02f47b3403f81ae2c42016c0a300570014620802781360022010cf8101d9007e0028cee8033001462040099642001600c8093000a2e6400c8093000a011a003c1431a0d001603d801f000e009c002814303950016003801f0012006401380b90082001420f83bf0042285402f84f3028204a43c1805b182d001e00480270032026400f800702fe010c78380050032050c0a08a5717e227a402e8c8e800f0014665804307ee009c20080050bc200b400384210056022c0b08cd0800f007c0218009044e009c20080050f0e1e143a88735025215ec11f827f06ae021c0a98219000e377c5fc820f0d5620f2016c0270bc202e400484010086001400c802d00be00fc296852701021084015808b19a2030c07a4081803e010c0048227003207ec0138f07000a1e1439a813b135608fc13f835702a605540ac821917222ef40ff8bac807f010c0048227003207ec20f801701fe3bf429d80a90ad1009e0138c49077e00fa004c00900f7010c20f8017000a07aa004c07b080209f400483bf18f901ee0048019013220b2004c08100f60022040c005083e084c021407b880209f4040407182863412025c28f015a0bba021c04b077e010c688404b8086001466640438096006404980431731016e03b80ba8097010c00c8093008d010e03d80190096017c00f8043183e39bc0e18401077e00dc0fd827b000a312402d87cd01c202dc649824317421cac3c383e1056a17d403840b7983e0efc08e405b803e010c3d781e88087007c002803f02fe010c66581bd1992179c10e8114808701ec00f801903f600fc05b8043000a332c2f38579043a031c0658d810cfa016c0198bb9098a24fa02dc005127615b426984e700b60ad205bc7af003d01ee00f807b08020efc60f801900d6346463e8ed10e561e1c62483e11da21cc439187490f561ca41108721006e0dfc2bc812104763a642c98489017d022e0bf8005037902060028c6e80f7007c0028c6f016e332a01fc027007d01c618c893e80b717d4360890b04c61c52025c0b9000a124a00fc071003d00260388008808f00145b44043800a333a01fc005187100b60028cb2803f20b4004cb11000b007c02581430012009c0028258803f007c0168019007e07ec7b3802704f60024040822301b900fe20f8009002e006400f8073005b00140e28008803f02e400481d9000b0064025801f007e027c0028093005900fe045803f044600640fd801f000a09ec0498009013e03047b380dd170900fe00f80050096006420f80930012005c0608073013e2e14016c14316b1007e002808b0096006420f827b0012005c0238483005a07ec11180cf00be10543e681c3013e3d9c6e7803f0a62356410e8043003e050c241807918be3b7c2708933097a07f43a040438a8a107c2fa837300b63712016c0470096001400c841f0012005c02180cf00be10543e68c7d1b9e00d41108ed10a8a1454232873103c61c8c1ea802d01d610bc44482391a2a096c02f807b0f99033e02380270522050c0254047800a022c0258019083e09ec0048027008e07ec11180c100be10543e681c31ece373c06e803f0a8a314428c85310af208746ac80cb0bae17a469183730632016e2e5871700b60912065c0c70b1d030605c800519c5011e013804b0802001400c841f0012005c021804700be10543e6807318fa096c6e78c51006a088476885790a8a14543e0872b03c608e43c383d507c203ac0168d23085e01ee2fa8ded08bd011e05c8cdf0096107c00480170172296c0138291000a100402385e90af2006403588dd0f7e033c28c807b0f821cc411d87ab0e921c8c2c98c71017f06a475d8ef103760b0c0f881a4808f15e405c8019018e163c28c87bf19bd001602580190126027c002804702862d4a023c00500320024060805f013e022c13d806b017e088c73780dd0899001600c80c100be179c045804b04f6100406581fb044639bc0238483007e14642bc821d0b1e) (q (ReplayFast.packedGroup 6 0x42652f8345152d036602f85f7021208cc00680d9078603e62a98d0281b300dc5d087310e921eac10e857915362a5c28d8d510e42164c75384330d1629a43b7878280d3036402f81090142105403480f916be36aa07cc037174215e410e87310e521eac39a8d631ce62a6a034c0371e7a1cd403483c31ce501a652f8a9704e62a6202fcc1f01b204242f9805f015a146c034801904a203ac01b8415001a2e842bc821d0e621c843d58749086635442c985d70bca3a9c05f808103f639bc64980f904860afc18c86c30dae174c345812b07a6007c14980f082130424050809d036628aa08cc09d024104260048099106903f62048ed701f9036606c80a3036d03660ab8119021206dc0d380d9187d069e0df8111034e08b466341a7825202841db8a5482af04640158157036e02846b74157836e070403f800d036e012c08481c3021206dc08c807f001a012c006847b1aba054c10e81ba823304640ab8c3e81cb05fc39b82f30e561ddc61786ab01c9055e61c83b51891046608c8109034e03647af807f02ae079439b872b001a0f7c0e2c1291e3230644df82f3042205d40578bfa834f04240db800d00fe012c0d341c38286337a0d3c197028636a2025c0770822012c1f684750afa0ba208cc1b7038201fc0d381570212036420281e50e6e1cac5d181191805069e0db81a7038330fc0dfcc39076e06f60508a5e837707940a187371c1a331a0d3c00d036e162403f804b0212050c6638d01034e337a0dcc73d01f904260db809d014204220dbc431011506b60a1801e826318dc0fe40fd86fe383a06ec02b08e5003606e800d0afa005c20883ef01fa04c40b2c0a3173d04c60a1812917a604045ca40fd81ba00340d6801681bb003406e813102a203f2098c0dd001a005c1f784110afa040423940dd801a0544006813101ba027400b4131801a005c1f784110afa04040ba87d30f0602740988ada824f04b456d40dd81ba2baa07ec13b0292311206ec13f1651032e57580a9824e2b6a035c1c71b0100360068bb9001a01ac05180ce80d70034035813b187101ae00680cf013a2c4201dc3c31a2100360068bd90076003404e806b01460a0a035c00d165d00ee070800d983e01ac01d800d013a2b2c5cf811102862f4a035c0c30077307c0b281b70196059403585f2801b0374054800d028600ea006c0dd001a2f4a06ec0a9029204ec0068c1f188902a605480cb813a06cc0b240c7827e2baa054c16500a6037405480c7019502a660f80a881bb030c01380a9801a05941e180a9027e0372006c165001a03f40dc805301462f544a08b9e837303f40518165001a06de09d818f8786312207ec18f0185031e07e8c1f1ca2031a0c7c18f001906d61e180a8801b0594006809d03670f0c596400d8186059406b800901360f0c1fc805301520a8c39b8e13001a31f20d6c09d159502d60518aea8077307c5cf400d8352085c290803b06fe1d143bb800d037602d474d41ab814228aa0b2c1ab0142059452380a31dd106ae0b280c3019e063e60f8185827600620b2c18502ca01ea0c2c0a102f702745154165813200220a8c0a3002d051e2bc821d0d0617946e3412587e201dc76781010b0605ca088c5f70465040603b847505d1036e02683f3081a3df43ae818903b610f449a80da819b11d403b82e907c606ca025c41108ea1afc025811109d6375a025c3ed082201dc23a80ab1bbe206c74882fd02f60bc427d82bd128606ac066834109ee0ca200ac015051e088c50684430202196c07c804a822313ac1f6841100ee06b207dc0fb0221046e28e82171bc90446208807707da11d417485850bee095c211875d0516381c79d800f009e051c1d58f77024903ee35f841100ee0fb423a82e90b061d740b983411c0e3c9c34c804f028d03ce23d884f1aba13147c580f2804710441f5824d02361d7407d8223051e059410486c700460544088818509a1059e08d8167031d06be08d83eb02c2088c02685f708223df43ae842303b610f4281852901f61a4c1b9850b0c3e21bc6b9867906ca008c74a41ad86da06ae23a807712863b3a08dc3eb1efa013421e811b03b5069e10e849a834b1b042788e9e823718f420883eb0bee108c0ef875d1c361e3428685cd023612e41d4419f8d8213c438a410580ee13ac08283371bed059e1f5816108223df40b3875d087a03ea0c5c18908ae062a001c5ff04c10006205823f17fe087400180010449066e53083e30fe1064e1158200831b0e4c7c089471a4e2452010c3eb1c0e00840ed418b9ba237720c2cd6506c904361d2884f057a0ab4086414b844e082a053c14b02390176053805c8303102c143417f881206d20b3c61902cd035603b80d482c318340b0417d88c2005a087c10f002d00ae015830a82eb17bc00b4173887e24920b7c3f309f9059e30781c882c318143058607088a3c820a5c04f0312381c6ee84570a62112a018c40b006104e629584451841047e1f9829e804b054c6ef802480570fbc00b40138056007404e8081029603c408f8081018604f414e801302721ad209ec13d0dad052e0aa814b024e030a09cc1530271052e3288211031504e60c5808904220b9475680131d89047e328822901190226205857b047e06a47b48088803b0074594411b881a0eb4713800f1c0d00c611f8d49125500760158009003a) (ReplayFast.packedGroup 6 0x2cc0d880f90066297c01c804102c500f6205803c8067017c0198c4d1872102c11f803d9c8a0b2c01e40f985fe03be02f8c4c8197017c09d8c4901960ef409d805f187d039668883bd19c903660008a9c819702f402f80a11dd100f610a8ea7007a15843ab40bd80be0612054c40b047e3524722405f8152017c05180bb80020382054c0a3014b0304034c00b00d1017e05180170182028c0a480ad003e017c1e1831b0146033c07582cf01170bfc0404083983e332203bc7cf03de102c686407380023332037cccb1992334411f857b0bbe35ea031c00b153d017e04f804b814601ea014c02d0182012c070809500520062025c04b04a203ac04a805f01220024031822f00d7024c2f940638032050436b405f8102013c00c805f019e237409d80c280bf024c03d82a1015900a60488028809f0244004404b8122002400f809502860062024c1ad003100d6013800b00d200341f58411006a15f430d8101113100d60058c4b001a23742604027801601a40518035001a002c03480a102f6014c01381df0bee0fac20880490afa02747818aff16562bac5968b29027e39a45658737009a1d144a5842303b610f42818519023e219c6f24035801a002c03483eb014600d4024861b013a2c1c0ce8aea8093002c21b8068806b01a4208809d020215f45974027801601a40068e5d013a2cbc01380a30231009e0058069001a397404e8b2f0146312c138800b001a39740348a19009e077c1f5841100ee04042c18173072d008e09b8bf480170124051800b004e16240ae8049006a008c03187310e521eac3a48735030e012c02f811b01f1017e017858902ba17dc63e8c7900be05340a3867d0f06069464140639da232ba024c049006b028401a80a10046007c0a180268047008c00580270b12057402480a300c6376c39887290e921cd4088804b80a6012c08d8e7280c7008c0138579001629a454d851d0e0615cc75d404b984639a463d40498016009c040807b0c021cc43a4811b0159008e006800b004e16240508073043a02040458023006b027c00c402380b210141c080351da204a4398872901e21c8c39a8e710095002e00580a30045002e013821d00c60124011807b003e00bc6ed87310f56002c06b80ad00be051c33e814f017d002e10e8ddb0e621c8c3d58729017a02ec2bc80ad00be053434086890015018e024800d03be008c01380a301d601ec10e8ddb0e52018c06b841909de0d9c09284730185018e39a807b01d600343ea83f103de37ec0a980f100ee11d435a80b11d2a0012024c09f00470124013806b014217dc10e85790046271c4e58c4914be31140178ddb028e1cc43948c4f0f561c8c02f814d0cfa276c340868906e6002c0cf8c4680171cd43de813703de002c1c2838302be018c1064023843a003405081df0bee01e42c4806f02f200bc6ed87310f56020c01180a500be19f41de8cdf028e053467481a50f05029600683eb02c2077c0278d03142a04b460b82f7011b10f47034083843a0034050806f02f215e41f58ddd1d1a146475a80830bca34240a48bdc810710d4681406f843a003405085f702f2014c6ed87290e6a39a46808d0b142205343c1822300de0e940968c1480df376c3968727005e041c5ea80ef00de15cc479406b804e012400680a1043a01ac6248a5f00a6376c39887290f561cd402f867d010605fc0888c46810727340ef83eb082201dc23a8df505160d02035c111001a237410e806b00a6376c39487351cd2113a035c0a11dd2291a024c02700f201fc0528027003206b400c825101d6003402783f1025203c403b808308ea0064006807f0276030c2208198804f009c0518048804f009c024c049013a01ac5948aeb0092023409f8aca811b00340508a2b0af22ca4072898f0b12008c08a406b80d62bfc0248aeb001a237456580a9001a028451580530bee263c2c4810501f62cac58d82a30702040c39b404980d60024024801f003202340a286d6811b1f1c0064049801a012400c829d0dae032c00c808d027a030a035c0d9014601aa06cc02700d7036404e857901b20034596898f00d6120c2c480a1145603940848113004702840118166821315e4072800d014228ac2fb8aeb1596041c0778b2d07d6120c027858903b60e5c74685310a6e2ccc35686830bca23fa072c00d014228ac575898f09061624595840908d204fc1518acb0e6e05143af8b07070206bc58d40d9801208d4006406b80d6028c013806a819704ac078406b801a013c03580cb001a0fac20885f70845032e006804f00d600341f58411009e095c04e8b29132623741cb8acb051601dc065406b801204bc00f405f8af201aa025c1a91d321c6c1eb8ef0808f077c023822b02f9011e2be8f0302dd003602380cf0146011c61c80cf001a01fc02f8b110286331c094804b1805017e023809d019d011e02f80690146042402380e501b200ac7af40d981b2017c01d8a9c81cb011c02f811100d1011e06c80e5008e3122072c10901b203940bc81431b4d04660388c4a81cb042406c805f00d2003403f804b04ee05d408c8a5f188e014c072411980be01a4084807f001a012c06c81c50e521cd40948c150546295206cc05f01b1042602f80d9023201a206cc0a100d3005c070405f983e01a402f85f70466028406c810907863124681812d182d))) (q (q (ReplayFast.packedGroup 6 0x40094007801a001c0708e5900450036003809d00022cbc001800100fe00745988e5d0019001e0408001013a2bfa001c003013a0082001c00100622bac0018b2b02b211a4007802716622cbc2bb8021030200cc57f8b1b023a028458880fd1455000e000803115d6003c0138b310816264c597898f0042120c0088b1100062cb42ec823f005e28ac3e5812d000e1cdc56d8b1b0322029c0c58621064e2c1a001c00115fe0084000801116220fac207800f004e2cc4597892b042e354c3d3894500062cca008c00100622bac007802716622cbc0158acb002210cc0a2812d160e2b6c3b78aff06fe102c2bb823f0e1606a410b8014802300040158acb001e009c5988b2f0aee00c4575840b006e2ccc272812d15b60dfc34183cb08ce0e3c4c9898f090605146ae8e91160e05b40088aff04460a3c427820303e6074c0ca8024806f00040158acb00622bac007802716622cbc0a28b0700222bfc01085ff000200c45758993001e009c4c7807f06e6049c111847b109e038c3d88e911f1605b40f9824b1b3500ae0008031018d009e000800b165d003e000803115d600040078b31004e00ac093403181460082007c021000215ec0078b2b005e28ac0188001165a00bc515800f165616d401080a315d608142298189022500c658880fd016900be0508020801f008400081ab00022cb411f8021005e102c00080870e6e1d444c9898f0b6a17f41f78483077a2c6c1e18b11001e034c01f8aff0b02064c1628782805f000402981aa80430084011c0010011008604d8019004204fc0614021814a011445980230dae08a403e809907a20064010802f0156048c6ae82e502a6017a017c0a501c204b405c80b700a600c2010c0190042008c36b8045045201f41e880990f8e22cc18d807f034203ac079402582620cf2011c1450031008609680f0802b122470a40119d361d3c4954007847e042c3a64001802a008c03d802101860004003801101e20bfc0408137003e396c2f9401180460054008802101860a0400c80eb04a200040a1801f07ee08f406680cf08263692011c0210046028c0128bd302862e7a012c02f01460094003840b047e0bfc13282190f0615040a189cd18460e940c78c38805f00042fe802500460fbc0038a0b141e0bfc6d38c790296331a012c0150146297c0bc8023802a004409a8001802a000454e802300763332011c001004600841af4023800e02ec0518039000d0006000800780420294003800b001a028c0128c4b004623740384025800e005400880a50222005400880a5000e00ac0518f5e800f0294012803707da001a012cd13002a01b450e802117b6286c01e8011014a103c012838d007e015a012c01500422f6c01e802f002202942078d17078600947bf8d070006051c68d403f809a02344a8403d802a2a7a01bc0470149005600a80a10149005604f80a10032005405080cf0042030c00080e101a60204054851f028601440aa801f01aa03c200ac0a1047e00dc13d8021018603ac056803d010207ec0008a6d01c21b5c1c48527002a007c02e813701e100ce11f81cf022d00960068cce80472f6c0058bd8802300440198a9900462a5c0a1804b14bd008e06c802314fa009439b872b1e32010428c803e808308444b8896f0042291c0cd8a6d14e9009603d83ed12e225bc0108a470816009402c8a87081a033452a81290146297a01fc03700f60fb44b8896f0042291c3bb83911b4a10cc20680cd14aa394c0948a7514be13e42524025810a38d40a98ddf14a9008e0108168802300445f2803280230044019802500e600cc00880bb0b6a057408e800101c9004600880250066014c0378011004a00cc17f8c6f019e16d403f80a3007e065c61c401183be00cc06980110066009402088dd01a6022c2da802301b6018c50a83bd13e9008e01982ff004631e2031c04d07e6076c29288dd011604e42da80db01a2054c03b873705fe31e463884691c81010601080c3177201045e9814302c901060108bd5018616d40208bd900c62eac08e8bd7077a2f0a031c0210186014c30087290e6a028c7348b9e8083008406189b10bfa039c17f8baa804b00941e18d0a804b00940198da7081615ec0dc8e288073000408c4025871e008403f802517aa035c04183b7188e3384206894902523052012c03902a6056c0ac8041004a377c05180f0808300840b280c2807300e401083c317ad00e6019807f00721e0c5f18041003204a4078881b03460b9402fc0890101010602f80c9042201042fe80ae80bf01fc15e89cd0f2e04a44df404180fe0edc000827719ca1e5c2068066807329b4019c039018200cc65380a302823132019c0390066306c0948040806700cc01c805f1a1a00845ed80c100fe377c0a980c9042a320405181a280bf0304003804781463132020cc4d0146030201cc039014601a201cc00b007200d408c403980d200342088039006a05d40238783029a25fa01cc0351ebd00ce54f8033006a061a019c063153a054454f4021807204ec019401185fe31ea007c18908ae077c010800f08b60314008840d0eba17f416f818d1e7500e602f80bd0072002c08c80dd00be02f4006803907d6002c08c810f0afa140c09984488073044401a403380be312405e805f006603bc61180011896034c61c83c3037900ce06580bd00be) (ReplayFast.packedGroup 4 0x4603c813b01d203fc2f288f0801b00040038019003e050c027400b803a001c005802700920022005c007001a000c000841d08ea00bc771858307e2009c00388dd063617d412382b3004200540088029001600ac07a400b800201943e480f7001603d2017c001000e01aa016c001012620d2014c007003a0022012c3f10042128a011c3f10945007604880008037000404981b5001d005600082ab056e05ac030401380520002008c001012e000420d81710026004404740138002091c00640118002006c7614007812e0002001c07500030044011800300023dfc0034011805a004c008800e8003000400a802502760072000c027000100b605080068047009400e8027004500ae1a0869904f202c474186b4801f01ec04b800e8053025c0064027812a028c0034025813a001a008c3c30021008e0a18000804305cc1f88583020100060008b52803b000455a401580022d2a009c00116d100460008b7e801f000451b400d800200a2005c6a30682249c0bb4007800200b2001cb7b0003000c0068001013a007a000c07f00060004003800d00260fe47094007801a001c005809d01810036003800b0006000403f801d1661001e003809d00022cbc0038003000201fc00e8b291662028c09a8034800f001c001801f00d20304001807f0362)) (q (ReplayFast.packedGroup 3 0x4a400380f10002024c0078007003a000c002805b0786010a002c003000e002436b8027019e050400d40038002025400280010006019400982470716001c18d87f5082e003401084750016141c0114009800202440088007001100460008095002100160008093000e0012008c001000e00440498004802300040098247000e005c04980650716007c00885f300020c6c123841d0fea0054032838b012604340c1805480230004003800b0a0a024c08380110031007e0098001000611d4123806507161fd4003841d00160c6c283802d004a033a008c00b000e02fc0008093000e037c00f8011027603b200fc4df01ad) (ReplayFast.packedGroup 0 0x9c00380190052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23776 : (runProg 6 (evenMask 217) (s23776,get4 s23776 0) p23776).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [4, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [4, 32] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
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
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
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
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h8 h14 h21 h24 h36 h38 h44 h72 h85 h88 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s23776 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4206,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1039 u116 116),(R Z6616 u116 116),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u37 Z1962 37),Z7354,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R Z2906 u116 116)⟩,⟨⟨Z317,Z4526,Z317,Z317⟩,⟨Z1307,(R Z6844 u116 116),Z1307,Z1307⟩,⟨Z2325,(R (R Z7550 u44 44) u108 108),Z2325,Z2325⟩,Z3166⟩,⟨⟨Z605,Z5210,Z605,Z605⟩,⟨Z1502,Z6958,Z1502,Z1502⟩,⟨(R Z2483 u108 108),(R (R Z7818 u44 44) u108 108),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3294⟩,⟨⟨(R u14 Z778 14),Z6046,(R u14 Z778 14),(R u14 Z778 14)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7155 u44 44) u108 108),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u101 Z2734 101),Z3666⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4296,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1114,(R Z6690 u116 116),Z1114,Z1114⟩,⟨(R (R Z2035 u8 8) u38 38),Z7385,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4620,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u27 Z1372 27),(R (R Z6868 u44 44) u108 108),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2376,(R (R Z7713 u44 44) u108 108),Z2376,Z2376⟩,Z3199⟩,⟨⟨(R Z668 u78 78),Z5420,(R Z668 u78 78),(R Z668 u78 78)⟩,⟨(R u14 Z1520 14),(R (R Z7009 u44 44) u108 108),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2560,(R Z7838 u116 116),Z2560,Z2560⟩,Z3322⟩,⟨⟨(R u72 Z821 72),Z6138,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u36 Z1773 36),Z7196,(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2792,Z3780⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4356,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1180 88),Z6754,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2161,(R (R Z7461 u44 44) u108 108),Z2161,Z2161⟩,(R u121 Z2982 121)⟩,⟨⟨Z495,Z4696,Z495,Z495⟩,⟨(R u27 Z1395 27),Z6901,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2418,Z7743,Z2418,Z2418⟩,Z3245⟩,⟨⟨(R u14 Z685 14),Z5580,(R u14 Z685 14),(R u14 Z685 14)⟩,⟨(R u27 Z1558 27),(R Z7031 u116 116),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2616,Z3434⟩,⟨⟨Z916,Z6270,Z916,Z916⟩,⟨(R u36 Z1831 36),Z7254,(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2829,Z3854⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4460,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1240 88),Z6787,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R Z2220 u108 108),Z7486,(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3105⟩,⟨⟨(R u91 Z548 91),Z4933,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1430 91),Z6929,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2449,(R (R Z7777 u44 44) u108 108),Z2449,Z2449⟩,Z3271⟩,⟨⟨Z751,Z5954,Z751,Z751⟩,⟨(R Z1627 u24 24),Z7089,(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u36 Z2657 36),Z3591⟩,⟨⟨(R u27 Z954 27),Z6538,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1899 101),Z7280,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2865,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4226,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z6629 u44 44) u108 108),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1973 37),(R (R Z7363 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2932 121)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4538,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1344,Z6851,Z1344,Z1344⟩,⟨Z2335,Z7555,Z2335,Z2335⟩,Z3175⟩,⟨⟨(R Z614 u108 108),Z5322,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1507,Z6986,Z1507,Z1507⟩,⟨(R Z2487 u108 108),(R (R Z7822 u44 44) u108 108),(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3306⟩,⟨⟨Z784,Z6064,Z784,Z784⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7161,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2753,Z3694⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4312,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1135 88),Z6723,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u121 Z2096 121),Z7408,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u65 Z434 65),Z4660,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1380 91),Z6877,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2380 u78 78),(R (R Z7717 u44 44) u108 108),(R Z2380 u78 78),(R Z2380 u78 78)⟩,Z3203⟩,⟨⟨(R u14 Z673 14),Z5432,(R u14 Z673 14),(R u14 Z673 14)⟩,⟨Z1533,(R (R Z7016 u44 44) u108 108),Z1533,Z1533⟩,Z2577,Z3372⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z6194,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1812 u100 100),Z7207,(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2800,Z3811⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4364,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1194,(R Z6760 u116 116),Z1194,Z1194⟩,⟨(R Z2165 u108 108),(R (R (R Z7470 u44 44) u108 108) u116 116),(R Z2165 u108 108),(R Z2165 u108 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z506 u78 78),Z4710,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u27 Z1400 27),Z6909,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2427,(R (R Z7749 u44 44) u108 108),Z2427,Z2427⟩,Z3252⟩,⟨⟨(R u14 Z689 14),Z5606,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R u27 Z1566 27),Z7038,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R Z2641 u116 116),Z3495⟩,⟨⟨Z925,(R (R Z6322 u44 44) u108 108),Z925,Z925⟩,⟨(R u37 Z1883 37),Z7266,(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z2845,Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4472,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u72 Z1244 72) 88),(R (R Z6799 u44 44) u108 108),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u37 Z2278 37),Z7519,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u91 Z557 91),Z4946,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u21 Z1461 21),Z6938,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R Z2458 u44 44),(R (R Z7781 u44 44) u108 108),(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3275⟩,⟨⟨Z760,Z5986,Z760,Z760⟩,⟨(R u88 Z1634 88),(R (R Z7130 u44 44) u108 108),(R u88 Z1634 88),(R u88 Z1634 88)⟩,(R u36 Z2661 36),Z3614⟩,⟨⟨Z985,Z6548,Z985,Z985⟩,⟨(R u101 Z1904 101),Z7299,(R u101 Z1904 101),(R u101 Z1904 101)⟩,Z2873,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4246,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1095,(R (R Z6636 u44 44) u108 108),Z1095,Z1095⟩,⟨(R u101 Z1987 101),(R Z7373 u116 116),(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z4546,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1351,(R (R Z6856 u44 44) u108 108),Z1351,Z1351⟩,⟨(R u14 Z2348 14),(R Z7693 u116 116),(R u14 Z2348 14),(R u14 Z2348 14)⟩,Z3187⟩,⟨⟨(R u14 Z619 14),Z5338,(R u14 Z619 14),(R u14 Z619 14)⟩,⟨Z1511,(R (R Z6994 u44 44) u108 108),Z1511,Z1511⟩,⟨(R u121 Z2523 121),(R (R (R Z7827 u44 44) u108 108) u116 116),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3312⟩,⟨⟨Z796,(R (R Z6075 u44 44) u108 108),Z796,Z796⟩,⟨(R Z1737 u38 38),Z7178,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R Z2777 u38 38),Z3750⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4328,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1139,Z6731,Z1139,Z1139⟩,⟨Z2112,Z7438,Z2112,Z2112⟩,(R u121 Z2974 121)⟩,⟨⟨(R u65 Z450 65),Z4668,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1384 91),Z6890,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2405,Z7733,Z2405,Z2405⟩,Z3207⟩,⟨⟨(R u14 Z677 14),Z5490,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨Z1544,(R (R Z7020 u44 44) u108 108),Z1544,Z1544⟩,Z2587,Z3378⟩,⟨⟨Z883,(R (R Z6208 u44 44) u108 108),Z883,Z883⟩,⟨Z1817,Z7242,Z1817,Z1817⟩,Z2804,Z3823⟩⟩,⟨⟨⟨Z88,Z4380,Z88,Z88⟩,⟨(R u88 Z1231 88),Z6770,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R Z2169 u108 108),(R Z7475 u116 116),(R Z2169 u108 108),(R Z2169 u108 108)⟩,(R Z3075 u44 44)⟩,⟨⟨(R Z510 u78 78),Z4718,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u91 Z1421 91),Z6917,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2434,(R (R Z7753 u44 44) u108 108),Z2434,Z2434⟩,Z3260⟩,⟨⟨(R u14 Z695 14),Z5847,(R u14 Z695 14),(R u14 Z695 14)⟩,⟨(R u91 Z1585 91),Z7072,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2649,Z3519⟩,⟨⟨Z930,Z6328,Z930,Z930⟩,⟨(R u101 Z1891 101),Z7271,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2855,Z3876⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4500,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u88 Z1249 88),Z6829,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R u101 Z2307 101),(R (R Z7532 u44 44) u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z587 u44 44),Z4959,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1483,(R Z6942 u116 116),Z1483,Z1483⟩,⟨Z2469,(R (R Z7798 u44 44) u108 108),Z2469,Z2469⟩,Z3279⟩,⟨⟨Z765,(R (R Z6004 u44 44) u108 108),Z765,Z765⟩,⟨(R u88 Z1646 88),Z7140,(R u88 Z1646 88),(R u88 Z1646 88)⟩,Z2665,Z3619⟩,⟨⟨(R Z1014 u24 24),Z6564,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u101 Z1936 101),Z7304,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u88 Z2889 88),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4256,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 Z1103 21),(R (R Z6644 u44 44) u108 108),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1998 101),(R (R Z7380 u44 44) u108 108),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z4594,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1356,(R (R Z6864 u44 44) u108 108),Z1356,Z1356⟩,⟨Z2361,(R (R Z7698 u44 44) u108 108),Z2361,Z2361⟩,Z3194⟩,⟨⟨(R u14 Z628 14),Z5408,(R u14 Z628 14),(R u14 Z628 14)⟩,⟨(R u14 Z1516 14),Z7001,(R u14 Z1516 14),(R u14 Z1516 14)⟩,⟨Z2541,(R (R Z7831 u44 44) u108 108),Z2541,Z2541⟩,Z3316⟩,⟨⟨(R u72 Z811 72),(R Z6088 u116 116),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R Z1761 u100 100),Z7191,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2784,Z3760⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4348,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1148,(R Z6744 u116 116),Z1148,Z1148⟩,⟨Z2148,(R (R Z7446 u44 44) u108 108),Z2148,Z2148⟩,(R u121 Z2978 121)⟩,⟨⟨(R u14 Z472 14),Z4680,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u91 Z1389 91),(R Z6897 u116 116),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2414,Z7739,Z2414,Z2414⟩,Z3219⟩,⟨⟨(R u14 Z681 14),Z5519,(R u14 Z681 14),(R u14 Z681 14)⟩,⟨(R Z1550 u78 78),Z7025,(R Z1550 u78 78),(R Z1550 u78 78)⟩,(R Z2591 u116 116),Z3385⟩,⟨⟨Z906,(R (R Z6265 u44 44) u108 108),Z906,Z906⟩,⟨(R u36 Z1824 36),(R (R Z7250 u44 44) u108 108),(R u36 Z1824 36),(R u36 Z1824 36)⟩,Z2811,Z3835⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4416,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 (R u72 Z1235 72) 88),(R Z6775 u116 116),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z2211,Z7481,Z2211,Z2211⟩,(R Z3100 u116 116)⟩,⟨⟨(R u27 Z522 27),Z4726,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1426 91),Z6924,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2439,(R Z7763 u116 116),Z2439,Z2439⟩,Z3265⟩,⟨⟨Z733,Z5857,Z733,Z733⟩,⟨(R u91 Z1596 91),(R Z7078 u116 116),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u36 Z2653 36),Z3564⟩,⟨⟨Z934,Z6494,Z934,Z934⟩,⟨(R u101 Z1895 101),(R (R Z7275 u44 44) u108 108),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2860,Z3883⟩⟩,⟨⟨⟨Z247,Z4508,Z247,Z247⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6839,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2316 101),(R (R Z7546 u44 44) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3150 121)⟩,⟨⟨Z593,Z5003,Z593,Z593⟩,⟨(R Z1498 u85 85),Z6948,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2476,(R (R Z7802 u44 44) u108 108),Z2476,Z2476⟩,Z3283⟩,⟨⟨Z774,Z6020,Z774,Z774⟩,⟨(R u88 Z1650 88),(R Z7148 u116 116),(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u37 (R u21 Z2710 21) 37),Z3635⟩,⟨⟨(R u88 Z1026 88),(R (R Z6602 u44 44) u108 108),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u101 Z1940 101),Z7343,(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2899,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4210,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 Z1044 21),Z6618,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1970 37),(R (R Z7355 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2929 57)⟩,⟨⟨Z320,Z4528,Z320,Z320⟩,⟨Z1324,Z6846,Z1324,Z1324⟩,⟨Z2329,(R (R Z7551 u44 44) u108 108),Z2329,Z2329⟩,Z3172⟩,⟨⟨Z608,Z5294,Z608,Z608⟩,⟨(R u14 Z1503 14),Z6982,(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨(R Z2484 u108 108),(R (R (R Z7819 u44 44) u108 108) u116 116),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3298⟩,⟨⟨(R u14 Z780 14),Z6058,(R u14 Z780 14),(R u14 Z780 14)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7158,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u101 Z2738 101),Z3670⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4300,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1132 88),(R Z6694 u116 116),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z2058 u100 100),(R (R Z7404 u44 44) u108 108),(R Z2058 u100 100),(R Z2058 u100 100)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u88 (R u72 Z399 72) 88),Z4622,(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,⟨(R u27 Z1377 27),(R Z6870 u116 116),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2377 u78 78),(R (R (R Z7714 u44 44) u108 108) u116 116),(R Z2377 u78 78),(R Z2377 u78 78)⟩,Z3200⟩,⟨⟨(R Z669 u78 78),Z5428,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1527,Z7010,Z1527,Z1527⟩,⟨Z2565,(R Z7839 u116 116),Z2565,Z2565⟩,Z3326⟩,⟨⟨(R u72 Z823 72),(R Z6154 u116 116),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u36 Z1775 36),(R Z7198 u116 116),(R u36 Z1775 36),(R u36 Z1775 36)⟩,Z2794,Z3786⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4358,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1181 88),Z6755,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2162,(R Z7464 u116 116),Z2162,Z2162⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z499,Z4700,Z499,Z499⟩,⟨(R u27 Z1396 27),Z6902,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2420,(R Z7744 u116 116),Z2420,Z2420⟩,Z3246⟩,⟨⟨(R u14 Z686 14),Z5584,(R u14 Z686 14),(R u14 Z686 14)⟩,⟨(R u27 Z1559 27),(R Z7032 u116 116),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2618,Z3456⟩,⟨⟨Z918,Z6308,Z918,Z918⟩,⟨(R u36 Z1834 36),(R (R Z7258 u44 44) u108 108),(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z2830,Z3859⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4464,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u72 Z1241 72) 88),Z6795,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R Z2221 u108 108),Z7512,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u91 Z550 91),Z4938,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1446,Z6932,Z1446,Z1446⟩,⟨Z2450,(R (R (R Z7778 u44 44) u108 108) u116 116),Z2450,Z2450⟩,Z3272⟩,⟨⟨Z753,Z5958,Z753,Z753⟩,⟨Z1629,(R (R Z7121 u44 44) u108 108),Z1629,Z1629⟩,Z2658,Z3595⟩,⟨⟨(R u91 Z971 91),(R (R Z6542 u44 44) u108 108),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1901 101),Z7293,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2867,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4240,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z6630 u44 44) u108 108),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1974 37),(R Z7366 u116 116),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z326 u5 5),Z4540,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1345,(R Z6852 u116 116),Z1345,Z1345⟩,⟨(R u14 Z2339 14),Z7688,(R u14 Z2339 14),(R u14 Z2339 14)⟩,Z3178⟩,⟨⟨(R Z615 u108 108),Z5323,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u14 Z1508 14),(R Z6988 u116 116),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u57 Z2490 57),(R (R (R Z7823 u44 44) u108 108) u116 116),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3307⟩,⟨⟨Z787,Z6070,Z787,Z787⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7165,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2771,Z3696⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4316,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u88 Z1136 88),(R (R Z6724 u44 44) u108 108),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u121 Z2100 121),Z7409,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u65 Z437 65),Z4662,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1381 91),Z6884,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2381 u78 78),(R Z7719 u116 116),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3204⟩,⟨⟨(R u14 Z674 14),Z5441,(R u14 Z674 14),(R u14 Z674 14)⟩,⟨Z1535,(R (R Z7017 u44 44) u108 108),Z1535,Z1535⟩,Z2584,Z3373⟩,⟨⟨(R u65 Z859 65),Z6196,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1813 u100 100),(R (R Z7208 u44 44) u108 108),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2801,Z3816⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4366,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1200 u85 85),Z6764,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2166 u108 108),(R (R Z7471 u44 44) u108 108),(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z507 u78 78),Z4712,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u27 Z1401 27),(R (R Z6910 u44 44) u108 108),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2429,(R (R (R Z7750 u44 44) u108 108) u116 116),Z2429,Z2429⟩,Z3257⟩,⟨⟨(R u14 Z690 14),Z5734,(R u14 Z690 14),(R u14 Z690 14)⟩,⟨(R u27 Z1571 27),(R (R Z7046 u44 44) u108 108),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R Z2642 u116 116),Z3496⟩,⟨⟨Z926,(R (R Z6323 u44 44) u108 108),Z926,Z926⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z7267,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,Z2850,Z3868⟩⟩,⟨⟨⟨Z141,Z4480,Z141,Z141⟩,⟨(R u88 Z1245 88),Z6800,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u37 Z2285 37),Z7522,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u91 Z558 91),Z4947,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1470,(R (R Z6939 u44 44) u108 108),Z1470,Z1470⟩,⟨Z2463,(R Z7783 u116 116),Z2463,Z2463⟩,Z3276⟩,⟨⟨Z761,Z5990,Z761,Z761⟩,⟨(R u88 Z1640 88),Z7131,(R u88 Z1640 88),(R u88 Z1640 88)⟩,Z2662,Z3615⟩,⟨⟨Z989,Z6552,Z989,Z989⟩,⟨(R u101 Z1932 101),(R (R Z7300 u44 44) u108 108),(R u101 Z1932 101),(R u101 Z1932 101)⟩,Z2876,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4248,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1100 21),(R (R (R Z6638 u44 44) u108 108) u116 116),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z1995 101),(R (R Z7377 u44 44) u108 108),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z4548,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1352,Z6857,Z1352,Z1352⟩,⟨(R Z2350 u38 38),Z7694,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3188⟩,⟨⟨(R u14 Z621 14),Z5403,(R u14 Z621 14),(R u14 Z621 14)⟩,⟨(R u14 Z1512 14),Z6995,(R u14 Z1512 14),(R u14 Z1512 14)⟩,⟨(R u121 Z2525 121),(R (R (R Z7828 u44 44) u108 108) u116 116),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3313⟩,⟨⟨(R u72 Z808 72),(R (R Z6076 u44 44) u108 108),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1758,Z7180,Z1758,Z1758⟩,(R Z2778 u38 38),Z3756⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4334,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1140,Z6739,Z1140,Z1140⟩,⟨Z2117,(R Z7440 u116 116),Z2117,Z2117⟩,(R u121 Z2975 121)⟩,⟨⟨Z459,Z4670,Z459,Z459⟩,⟨(R u91 Z1385 91),Z6891,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2406,(R (R Z7734 u44 44) u108 108),Z2406,Z2406⟩,Z3208⟩,⟨⟨(R u14 Z678 14),Z5492,(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R Z1547 u78 78),(R (R Z7021 u44 44) u108 108),(R Z1547 u78 78),(R Z1547 u78 78)⟩,(R Z2588 u116 116),Z3380⟩,⟨⟨Z898,Z6234,Z898,Z898⟩,⟨(R u36 Z1819 36),(R Z7244 u116 116),(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2805,Z3824⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4394,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1232 88),Z6771,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2170,Z7476,Z2170,Z2170⟩,(R Z3076 u44 44)⟩,⟨⟨(R Z511 u78 78),Z4720,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u91 Z1422 91),Z6918,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2435,(R Z7755 u116 116),Z2435,Z2435⟩,Z3262⟩,⟨⟨Z724,Z5848,Z724,Z724⟩,⟨(R u91 Z1586 91),(R (R Z7075 u44 44) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u36 Z2650 36),Z3521⟩,⟨⟨Z931,Z6370,Z931,Z931⟩,⟨(R u101 Z1892 101),(R (R Z7272 u44 44) u108 108),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2856,Z3880⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4502,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6830,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2310 101),Z7533,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z588 u44 44),Z4962,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1494 u85 85),Z6943,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2470,(R (R (R Z7799 u44 44) u108 108) u116 116),Z2470,Z2470⟩,Z3280⟩,⟨⟨Z771,(R Z6014 u116 116),Z771,Z771⟩,⟨(R u88 Z1647 88),(R Z7141 u116 116),(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R u36 Z2666 36),Z3620⟩,⟨⟨(R u88 Z1016 88),(R (R Z6574 u44 44) u108 108),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u101 Z1937 101),Z7312,(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2893,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4266,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1104 21),(R (R Z6646 u44 44) u108 108),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1999 101),(R (R Z7381 u44 44) u108 108),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u88 (R u72 Z393 72) 88),Z4612,(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,⟨Z1357,(R (R (R Z6865 u44 44) u108 108) u116 116),Z1357,Z1357⟩,⟨Z2366,(R Z7701 u116 116),Z2366,Z2366⟩,Z3195⟩,⟨⟨Z656,Z5409,Z656,Z656⟩,⟨(R u14 Z1517 14),(R (R Z7002 u44 44) u108 108),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2553,(R (R Z7832 u44 44) u108 108),Z2553,Z2553⟩,Z3317⟩,⟨⟨(R u72 Z812 72),Z6090,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R Z1762 u100 100),Z7192,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2786,Z3762⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4352,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 Z1160 21),Z6748,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2150,Z7447,Z2150,Z2150⟩,(R u121 Z2979 121)⟩,⟨⟨(R u14 Z478 14),Z4684,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u91 Z1390 91),Z6898,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2415,Z7740,Z2415,Z2415⟩,Z3234⟩,⟨⟨(R u14 Z682 14),Z5530,(R u14 Z682 14),(R u14 Z682 14)⟩,⟨(R Z1551 u78 78),(R Z7027 u116 116),(R Z1551 u78 78),(R Z1551 u78 78)⟩,(R Z2593 u116 116),Z3388⟩,⟨⟨Z908,(R (R Z6266 u44 44) u108 108),Z908,Z908⟩,⟨(R u36 Z1825 36),Z7251,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2821,Z3837⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4424,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1236 88),Z6782,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z2214,(R Z7483 u116 116),Z2214,Z2214⟩,(R Z3101 u108 108)⟩,⟨⟨(R u91 Z541 91),Z4728,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1427 91),(R (R Z6925 u44 44) u108 108),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2443,(R Z7764 u116 116),Z2443,Z2443⟩,Z3268⟩,⟨⟨Z739,Z5863,Z739,Z739⟩,⟨(R u91 Z1597 91),Z7079,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2654,Z3568⟩,⟨⟨Z935,(R (R Z6508 u44 44) u108 108),Z935,Z935⟩,⟨(R u101 Z1896 101),(R (R Z7276 u44 44) u108 108),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2861,Z3915⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4512,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6840,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2317 101),(R (R Z7547 u44 44) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3155⟩,⟨⟨Z596,Z5008,Z596,Z596⟩,⟨(R Z1499 u85 85),Z6949,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2477,Z7803,Z2477,Z2477⟩,Z3284⟩,⟨⟨Z775,Z6026,Z775,Z775⟩,⟨(R u88 Z1652 88),(R (R Z7152 u44 44) u108 108),(R u88 Z1652 88),(R u88 Z1652 88)⟩,(R u37 (R u21 Z2716 21) 37),Z3637⟩,⟨⟨(R u88 Z1027 88),(R (R Z6603 u44 44) u108 108),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u101 Z1941 101),(R (R Z7346 u44 44) u108 108),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u88 Z2900 88),Z4194⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4212,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u21 Z1055 21),Z6622,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u37 Z1971 37),Z7356,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2930 121)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4532,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1329,Z6847,Z1329,Z1329⟩,⟨Z2332,Z7552,Z2332,Z2332⟩,Z3173⟩,⟨⟨Z612,Z5313,Z612,Z612⟩,⟨Z1504,Z6983,Z1504,Z1504⟩,⟨Z2485,(R (R Z7820 u44 44) u108 108),Z2485,Z2485⟩,Z3302⟩,⟨⟨(R u14 Z781 14),Z6060,(R u14 Z781 14),(R u14 Z781 14)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z7159 u116 116),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u101 Z2740 101),Z3689⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4304,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1133 88),Z6721,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u57 Z2067 57),Z7405,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u72 Z401 72),Z4644,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R u91 Z1378 91),(R Z6874 u116 116),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2378 u78 78),(R (R Z7715 u44 44) u108 108),(R Z2378 u78 78),(R Z2378 u78 78)⟩,Z3201⟩,⟨⟨Z670,Z5430,Z670,Z670⟩,⟨Z1530,(R Z7012 u116 116),Z1530,Z1530⟩,Z2573,Z3339⟩,⟨⟨(R Z826 u78 78),Z6170,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1808,Z7205,Z1808,Z1808⟩,Z2796,Z3789⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4360,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1183 88),Z6756,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2163,(R (R Z7468 u44 44) u108 108),Z2163,Z2163⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z500,Z4704,Z500,Z500⟩,⟨(R u27 Z1398 27),Z6906,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2421,Z7745,Z2421,Z2421⟩,Z3247⟩,⟨⟨(R u14 Z687 14),Z5587,(R u14 Z687 14),(R u14 Z687 14)⟩,⟨(R u27 Z1560 27),(R Z7033 u116 116),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2632,Z3489⟩,⟨⟨Z920,Z6318,Z920,Z920⟩,⟨(R u36 Z1837 36),(R Z7261 u116 116),(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z2837,Z3860⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4468,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1242 88),Z6796,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2222,Z7513,Z2222,Z2222⟩,(R u57 Z3112 57)⟩,⟨⟨(R u91 Z554 91),Z4941,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1447,Z6935,Z1447,Z1447⟩,⟨Z2451,(R (R Z7779 u44 44) u108 108),Z2451,Z2451⟩,Z3273⟩,⟨⟨Z754,Z5962,Z754,Z754⟩,⟨(R Z1630 u24 24),Z7122,(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u36 Z2659 36),Z3596⟩,⟨⟨(R u91 Z977 91),(R (R Z6544 u44 44) u108 108),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1902 101),Z7296,(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2870,Z4074⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4242,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z6631 u44 44) u108 108),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1985 101),(R (R Z7370 u44 44) u108 108),(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u72 Z335 72),Z4542,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1347,Z6854,Z1347,Z1347⟩,⟨(R u14 Z2342 14),(R (R Z7690 u44 44) u108 108),(R u14 Z2342 14),(R u14 Z2342 14)⟩,Z3181⟩,⟨⟨(R Z616 u108 108),Z5324,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1509,Z6992,Z1509,Z1509⟩,⟨(R u121 Z2516 121),(R (R Z7825 u44 44) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3309⟩,⟨⟨(R u14 Z789 14),(R (R Z6073 u44 44) u108 108),(R u14 Z789 14),(R u14 Z789 14)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7173,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R Z2774 u38 38),Z3708⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4322,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1137 88),(R Z6727 u116 116),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u121 Z2102 121),Z7434,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u65 Z441 65),Z4664,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1382 91),Z6885,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2382,Z7720,Z2382,Z2382⟩,Z3205⟩,⟨⟨(R u14 Z675 14),Z5443,(R u14 Z675 14),(R u14 Z675 14)⟩,⟨Z1537,(R (R (R Z7018 u44 44) u108 108) u116 116),Z1537,Z1537⟩,Z2585,Z3375⟩,⟨⟨(R u65 Z866 65),Z6202,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1814 u100 100),Z7238,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2802,Z3817⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4368,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1228 88),Z6768,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2167 u108 108),(R (R Z7472 u44 44) u108 108),(R Z2167 u108 108),(R Z2167 u108 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z508 u78 78),Z4714,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u27 Z1402 27),Z6911,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2430,(R (R Z7751 u44 44) u108 108),Z2430,Z2430⟩,Z3258⟩,⟨⟨(R u14 Z691 14),Z5735,(R u14 Z691 14),(R u14 Z691 14)⟩,⟨(R u91 Z1580 91),(R (R Z7061 u44 44) u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2644 u116 116),Z3510⟩,⟨⟨Z927,(R (R Z6324 u44 44) u108 108),Z927,Z927⟩,⟨(R u101 Z1889 101),(R Z7268 u116 116),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2853,Z3874⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4486,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u88 (R u72 Z1246 72) 88),(R Z6802 u116 116),(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨(R u37 Z2291 37),Z7523,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3137 121)⟩,⟨⟨Z560,Z4949,Z560,Z560⟩,⟨Z1476,Z6940,Z1476,Z1476⟩,⟨Z2464,Z7786,Z2464,Z2464⟩,Z3277⟩,⟨⟨Z763,Z5998,Z763,Z763⟩,⟨(R u88 Z1641 88),(R Z7133 u116 116),(R u88 Z1641 88),(R u88 Z1641 88)⟩,(R u36 Z2663 36),Z3616⟩,⟨⟨Z1005,(R Z6554 u116 116),Z1005,Z1005⟩,⟨(R u101 Z1933 101),Z7301,(R u101 Z1933 101),(R u101 Z1933 101)⟩,Z2887,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4250,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1101 21),(R (R (R Z6640 u44 44) u108 108) u116 116),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1996 101),(R (R Z7378 u44 44) u108 108),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u88 (R u72 Z387 72) 88),Z4550,(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,⟨Z1353,(R Z6859 u116 116),Z1353,Z1353⟩,⟨Z2356,Z7695,Z2356,Z2356⟩,Z3192⟩,⟨⟨(R u14 Z622 14),Z5404,(R u14 Z622 14),(R u14 Z622 14)⟩,⟨(R u14 Z1514 14),(R Z6997 u116 116),(R u14 Z1514 14),(R u14 Z1514 14)⟩,⟨(R u121 Z2529 121),(R (R (R Z7829 u44 44) u108 108) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3314⟩,⟨⟨Z809,Z6080,Z809,Z809⟩,⟨(R Z1759 u100 100),(R (R Z7181 u44 44) u108 108),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R Z2779 u38 38),Z3757⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4338,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1141,Z6740,Z1141,Z1141⟩,⟨Z2135,Z7441,Z2135,Z2135⟩,(R u121 Z2976 121)⟩,⟨⟨Z469,Z4672,Z469,Z469⟩,⟨(R u91 Z1387 91),(R (R Z6894 u44 44) u108 108),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2409,Z7736,Z2409,Z2409⟩,Z3210⟩,⟨⟨(R u14 Z679 14),Z5494,(R u14 Z679 14),(R u14 Z679 14)⟩,⟨Z1548,Z7022,Z1548,Z1548⟩,(R Z2589 u116 116),Z3382⟩,⟨⟨Z901,Z6254,Z901,Z901⟩,⟨(R u36 Z1821 36),Z7248,(R u36 Z1821 36),(R u36 Z1821 36)⟩,Z2806,Z3825⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4408,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 (R u72 Z1233 72) 88),(R (R Z6772 u44 44) u108 108),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨Z2181,Z7477,Z2181,Z2181⟩,(R Z3077 u44 44)⟩,⟨⟨Z512,Z4722,Z512,Z512⟩,⟨(R u91 Z1423 91),Z6921,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2437,Z7756,Z2437,Z2437⟩,Z3263⟩,⟨⟨Z726,Z5850,Z726,Z726⟩,⟨(R u91 Z1591 91),Z7076,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2651,Z3524⟩,⟨⟨Z932,(R Z6386 u116 116),Z932,Z932⟩,⟨(R u101 Z1893 101),(R (R Z7273 u44 44) u108 108),(R u101 Z1893 101),(R u101 Z1893 101)⟩,Z2857,Z3881⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4504,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6832 u44 44) u108 108),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2311 101),Z7536,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z591 u44 44),Z4976,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1495 u85 85),Z6944,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2471,(R (R Z7800 u44 44) u108 108),Z2471,Z2471⟩,Z3281⟩,⟨⟨Z772,(R Z6016 u116 116),Z772,Z772⟩,⟨Z1648,(R (R Z7145 u44 44) u108 108),Z1648,Z1648⟩,(R u36 Z2667 36),Z3632⟩,⟨⟨Z1018,(R (R Z6576 u44 44) u108 108),Z1018,Z1018⟩,⟨(R u101 Z1938 101),(R (R Z7313 u44 44) u108 108),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u88 Z2894 88),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4272,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1105 21),(R (R Z6648 u44 44) u108 108),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z2000 101),(R (R Z7382 u44 44) u108 108),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z4614,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u27 Z1363 27),(R (R Z6866 u44 44) u108 108),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2367,(R (R Z7705 u44 44) u108 108),Z2367,Z2367⟩,Z3197⟩,⟨⟨(R Z665 u78 78),Z5412,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1518,(R Z7005 u116 116),Z1518,Z1518⟩,⟨Z2554,(R Z7833 u116 116),Z2554,Z2554⟩,Z3319⟩,⟨⟨Z813,Z6098,Z813,Z813⟩,⟨Z1763,Z7194,Z1763,Z1763⟩,Z2790,Z3763⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4354,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 Z1161 21),Z6749,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2152,(R Z7449 u116 116),Z2152,Z2152⟩,(R u121 Z2980 121)⟩,⟨⟨Z488,Z4688,Z488,Z488⟩,⟨(R u91 Z1392 91),Z6899,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2416,(R (R Z7741 u44 44) u108 108),Z2416,Z2416⟩,Z3239⟩,⟨⟨(R u14 Z683 14),Z5540,(R u14 Z683 14),(R u14 Z683 14)⟩,⟨(R Z1552 u78 78),Z7028,(R Z1552 u78 78),(R Z1552 u78 78)⟩,Z2594,Z3390⟩,⟨⟨Z911,(R (R Z6267 u44 44) u108 108),Z911,Z911⟩,⟨(R u36 Z1828 36),Z7252,(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2824,Z3839⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4428,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u72 Z1237 72) 88),Z6783,(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨(R Z2217 u108 108),(R Z7484 u116 116),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R (R Z3102 u108 108) u116 116)⟩,⟨⟨(R u91 Z544 91),Z4730,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1428 91),Z6926,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2444,(R (R Z7769 u44 44) u108 108),Z2444,Z2444⟩,Z3269⟩,⟨⟨Z742,Z5865,Z742,Z742⟩,⟨(R u91 Z1598 91),Z7080,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u36 Z2655 36),Z3572⟩,⟨⟨Z936,Z6512,Z936,Z936⟩,⟨(R u101 Z1897 101),(R (R Z7277 u44 44) u108 108),(R u101 Z1897 101),(R u101 Z1897 101)⟩,Z2862,Z3931⟩⟩,⟨⟨⟨(R Z298 u78 78),Z4520,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6841 u44 44) u108 108),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2320 101),(R (R (R Z7548 u44 44) u108 108) u116 116),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3158⟩,⟨⟨Z602,Z5038,Z602,Z602⟩,⟨Z1500,Z6950,Z1500,Z1500⟩,⟨Z2481,(R Z7804 u116 116),Z2481,Z2481⟩,Z3291⟩,⟨⟨Z776,Z6030,Z776,Z776⟩,⟨Z1655,(R (R Z7153 u44 44) u108 108),Z1655,Z1655⟩,(R u101 Z2729 101),Z3661⟩,⟨⟨Z1029,(R (R Z6604 u44 44) u108 108),Z1029,Z1029⟩,⟨(R u37 Z1960 37),Z7347,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u88 Z2901 88),Z4198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4220,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z6626,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1972 37),(R Z7358 u116 116),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2931 121)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4536,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1330,(R (R Z6849 u44 44) u108 108),Z1330,Z1330⟩,⟨(R u14 Z2333 14),Z7554,(R u14 Z2333 14),(R u14 Z2333 14)⟩,Z3174⟩,⟨⟨(R Z613 u108 108),Z5316,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u14 Z1506 14),(R (R Z6985 u44 44) u108 108),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R Z2486 u108 108),(R (R Z7821 u44 44) u108 108),(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3304⟩,⟨⟨Z783,Z6062,Z783,Z783⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7160,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R Z2748 u85 85),Z3690⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4308,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1134 88),Z6722,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u121 Z2093 121),Z7406,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2949 57)⟩,⟨⟨Z406,Z4658,Z406,Z406⟩,⟨(R u91 Z1379 91),Z6875,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2379 u78 78),(R (R Z7716 u44 44) u108 108),(R Z2379 u78 78),(R Z2379 u78 78)⟩,Z3202⟩,⟨⟨(R u14 Z672 14),Z5431,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1531,Z7015,Z1531,Z1531⟩,Z2574,Z3353⟩,⟨⟨Z830,Z6190,Z830,Z830⟩,⟨Z1811,Z7206,Z1811,Z1811⟩,Z2797,Z3810⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4362,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1184 88),(R (R Z6757 u44 44) u108 108),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R Z2164 u108 108),(R (R Z7469 u44 44) u108 108),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z501,Z4708,Z501,Z501⟩,⟨(R u27 Z1399 27),Z6907,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2424,(R (R Z7748 u44 44) u108 108),Z2424,Z2424⟩,Z3251⟩,⟨⟨(R u14 Z688 14),Z5599,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u27 Z1565 27),Z7035,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2639,Z3491⟩,⟨⟨Z924,(R (R Z6321 u44 44) u108 108),Z924,Z924⟩,⟨(R u37 Z1880 37),(R (R Z7265 u44 44) u108 108),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2841,Z3861⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4470,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u72 Z1243 72) 88),Z6797,(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨Z2276,(R (R Z7515 u44 44) u108 108),Z2276,Z2276⟩,(R u57 Z3118 57)⟩,⟨⟨(R u91 Z555 91),Z4945,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u21 Z1455 21),Z6936,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2455,(R (R Z7780 u44 44) u108 108),Z2455,Z2455⟩,Z3274⟩,⟨⟨Z757,Z5972,Z757,Z757⟩,⟨(R Z1631 u24 24),Z7129,(R Z1631 u24 24),(R Z1631 u24 24)⟩,Z2660,Z3613⟩,⟨⟨(R u91 Z980 91),Z6546,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1903 101),Z7297,(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z2871,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4244,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R Z6632 u44 44) u108 108),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1986 101),Z7371,(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u121 Z2935 121)⟩,⟨⟨Z352,Z4544,Z352,Z352⟩,⟨Z1350,Z6855,Z1350,Z1350⟩,⟨(R u14 Z2345 14),Z7691,(R u14 Z2345 14),(R u14 Z2345 14)⟩,Z3186⟩,⟨⟨(R Z617 u108 108),Z5326,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u14 Z1510 14),Z6993,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u121 Z2519 121),(R (R Z7826 u44 44) u108 108),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3311⟩,⟨⟨(R u14 Z793 14),(R (R Z6074 u44 44) u108 108),(R u14 Z793 14),(R u14 Z793 14)⟩,⟨Z1712,Z7177,Z1712,Z1712⟩,(R Z2776 u38 38),Z3746⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4326,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1138,Z6729,Z1138,Z1138⟩,⟨(R u121 Z2106 121),(R (R Z7437 u44 44) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u65 Z443 65),Z4666,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1383 91),Z6886,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2404,(R Z7727 u116 116),Z2404,Z2404⟩,Z3206⟩,⟨⟨(R u14 Z676 14),Z5462,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1539,(R (R Z7019 u44 44) u108 108),Z1539,Z1539⟩,Z2586,Z3376⟩,⟨⟨(R Z878 u85 85),(R (R Z6206 u44 44) u108 108),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1815 u100 100),(R (R Z7241 u44 44) u108 108),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2803,Z3820⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4374,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z6769,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z2168,(R (R Z7473 u44 44) u108 108),Z2168,Z2168⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z509,Z4716,Z509,Z509⟩,⟨(R u27 Z1404 27),(R Z6913 u116 116),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2432,(R (R Z7752 u44 44) u108 108),Z2432,Z2432⟩,Z3259⟩,⟨⟨(R u14 Z694 14),Z5736,(R u14 Z694 14),(R u14 Z694 14)⟩,⟨(R u91 Z1584 91),Z7071,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2648,Z3517⟩,⟨⟨Z929,Z6326,Z929,Z929⟩,⟨(R u101 Z1890 101),Z7269,(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2854,Z3875⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4498,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u88 (R u72 Z1247 72) 88),Z6803,(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R u101 Z2304 101),(R (R Z7524 u44 44) u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3138 121)⟩,⟨⟨Z576,Z4951,Z576,Z576⟩,⟨Z1477,Z6941,Z1477,Z1477⟩,⟨Z2465,(R (R Z7797 u44 44) u108 108),Z2465,Z2465⟩,Z3278⟩,⟨⟨Z764,(R (R Z6002 u44 44) u108 108),Z764,Z764⟩,⟨(R u88 Z1643 88),(R (R Z7138 u44 44) u108 108),(R u88 Z1643 88),(R u88 Z1643 88)⟩,(R u36 Z2664 36),Z3618⟩,⟨⟨(R Z1011 u24 24),(R Z6556 u116 116),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u101 Z1934 101),(R Z7303 u116 116),(R u101 Z1934 101),(R u101 Z1934 101)⟩,Z2888,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4252,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 Z1102 21),(R (R Z6642 u44 44) u108 108),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1997 101),(R (R (R Z7379 u44 44) u108 108) u116 116),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z4552,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1355,(R (R Z6863 u44 44) u108 108),Z1355,Z1355⟩,⟨Z2358,Z7696,Z2358,Z2358⟩,Z3193⟩,⟨⟨(R u14 Z624 14),Z5405,(R u14 Z624 14),(R u14 Z624 14)⟩,⟨Z1515,Z6998,Z1515,Z1515⟩,⟨Z2537,(R (R Z7830 u44 44) u108 108),Z2537,Z2537⟩,Z3315⟩,⟨⟨Z810,(R Z6086 u116 116),Z810,Z810⟩,⟨(R Z1760 u100 100),Z7182,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2781,Z3758⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4342,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1146 u85 85),(R (R Z6741 u44 44) u108 108),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R Z2140 u44 44),Z7445,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u14 Z471 14),Z4676,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u91 Z1388 91),Z6895,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2411,(R Z7737 u116 116),Z2411,Z2411⟩,Z3211⟩,⟨⟨(R u14 Z680 14),Z5496,(R u14 Z680 14),(R u14 Z680 14)⟩,⟨(R Z1549 u78 78),(R Z7023 u116 116),(R Z1549 u78 78),(R Z1549 u78 78)⟩,(R Z2590 u116 116),Z3384⟩,⟨⟨Z904,Z6256,Z904,Z904⟩,⟨(R u36 Z1822 36),Z7249,(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2810,Z3830⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4412,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1234 88),Z6773,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z2207,Z7480,Z2207,Z2207⟩,(R (R Z3099 u108 108) u116 116)⟩,⟨⟨(R u27 Z518 27),Z4724,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1424 91),Z6922,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2438,(R Z7759 u116 116),Z2438,Z2438⟩,Z3264⟩,⟨⟨Z728,Z5854,Z728,Z728⟩,⟨(R u91 Z1592 91),Z7077,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2652,Z3525⟩,⟨⟨Z933,Z6390,Z933,Z933⟩,⟨(R u101 Z1894 101),(R (R (R Z7274 u44 44) u108 108) u116 116),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2859,Z3882⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4506,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6835 u116 116),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2313 101),(R (R Z7539 u44 44) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3149 121)⟩,⟨⟨Z592,Z4980,Z592,Z592⟩,⟨Z1496,Z6945,Z1496,Z1496⟩,⟨Z2475,(R (R Z7801 u44 44) u108 108),Z2475,Z2475⟩,Z3282⟩,⟨⟨Z773,Z6018,Z773,Z773⟩,⟨(R u88 Z1649 88),Z7146,(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R u37 Z2703 37),Z3633⟩,⟨⟨(R u88 Z1021 88),(R (R Z6601 u44 44) u108 108),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u101 Z1939 101),Z7314,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u88 Z2895 88),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4292,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1112,(R Z6660 u116 116),Z1112,Z1112⟩,⟨Z2011,(R Z7384 u116 116),Z2011,Z2011⟩,(R u121 Z2943 121)⟩,⟨⟨(R u88 (R u72 Z396 72) 88),Z4616,(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨(R u27 Z1365 27),(R (R Z6867 u44 44) u108 108),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2369,(R (R Z7712 u44 44) u108 108),Z2369,Z2369⟩,Z3198⟩,⟨⟨(R Z666 u78 78),Z5414,(R Z666 u78 78),(R Z666 u78 78)⟩,⟨(R u14 Z1519 14),Z7008,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2557,Z7835,Z2557,Z2557⟩,Z3321⟩,⟨⟨(R u72 Z820 72),Z6130,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1765,(R (R Z7195 u44 44) u108 108),Z1765,Z1765⟩,Z2791,Z3764⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4355,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 Z1164 21),Z6753,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2160,(R (R Z7454 u44 44) u108 108),Z2160,Z2160⟩,(R u121 Z2981 121)⟩,⟨⟨Z489,Z4692,Z489,Z489⟩,⟨(R u91 Z1393 91),Z6900,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2417,Z7742,Z2417,Z2417⟩,Z3240⟩,⟨⟨(R u14 Z684 14),Z5578,(R u14 Z684 14),(R u14 Z684 14)⟩,⟨(R u27 Z1554 27),Z7029,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2600,Z3433⟩,⟨⟨Z914,(R (R Z6268 u44 44) u108 108),Z914,Z914⟩,⟨(R u36 Z1830 36),(R Z7253 u116 116),(R u36 Z1830 36),(R u36 Z1830 36)⟩,Z2827,Z3841⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4444,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u72 Z1239 72) 88),(R (R Z6786 u44 44) u108 108),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R Z2219 u108 108),(R Z7485 u116 116),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R (R Z3103 u108 108) u116 116)⟩,⟨⟨(R u91 Z546 91),Z4732,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1429 91),(R Z6928 u116 116),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2445,(R (R Z7776 u44 44) u108 108),Z2445,Z2445⟩,Z3270⟩,⟨⟨Z744,Z5870,Z744,Z744⟩,⟨Z1622,(R (R Z7088 u44 44) u108 108),Z1622,Z1622⟩,Z2656,Z3575⟩,⟨⟨(R u27 Z941 27),Z6536,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1898 101),(R Z7279 u116 116),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2864,Z3959⟩⟩,⟨⟨⟨Z300,Z4524,Z300,Z300⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6843,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2322 101),(R (R Z7549 u44 44) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3160⟩,⟨⟨Z603,Z5052,Z603,Z603⟩,⟨Z1501,(R (R Z6952 u44 44) u108 108),Z1501,Z1501⟩,⟨(R Z2482 u108 108),Z7807,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3293⟩,⟨⟨Z777,Z6044,Z777,Z777⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R Z7154 u44 44) u108 108) u116 116),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u101 Z2732 101),Z3663⟩,⟨⟨(R u88 Z1032 88),(R Z6614 u116 116),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u37 Z1961 37),(R Z7349 u116 116),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u88 Z2905 88),Z4204⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23776 ok23776)
