import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s9333 : Store4 := (node (node (node (node (node (lf 155653) (lf 140204578824415) (lf 155653) (lf 155653)) (node (lf 15973351599) (lf 9150368781461153497132) (lf 15973351599) (lf 15973351599)) (node (lf 7449862223) (lf 14764703764) (lf 7449862223) (lf 7449862223)) (lf 6778593321)) (node (node (lf 1269787) (lf 3227941) (lf 1269787) (lf 1269787)) (node (lf 95509714830349899516968988) (lf 1466410) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1745107) (lf 96768029491236) (lf 1745107) (lf 1745107)) (lf 132507057823917)) (node (node (lf 122608365592731) (lf 3178845) (lf 122608365592731) (lf 122608365592731)) (node (lf 15302557900) (lf 936847139790258212) (lf 15302557900) (lf 15302557900)) (node (lf 105180088500219139439820828) (lf 120958896275516) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 141303419347153)) (node (node (lf 59926672416811) (lf 3309935) (lf 59926672416811) (lf 59926672416811)) (node (lf 6241787981) (lf 10334978062) (lf 6241787981) (lf 6241787981)) (node (lf 15906676963) (lf 130856782774366) (lf 15906676963) (lf 15906676963)) (lf 140754200477940))) (node (node (node (lf 221195) (lf 70927023841401) (lf 221195) (lf 221195)) (node (lf 105564995961004) (lf 1116988373153153070) (lf 105564995961004) (lf 105564995961004)) (node (lf 16040730831) (lf 114359544709146) (lf 16040730831) (lf 16040730831)) (lf 7449960491)) (node (node (lf 119859250970779) (lf 3326251) (lf 119859250970779) (lf 119859250970779)) (node (lf 17114325167) (lf 1466438) (lf 17114325167) (lf 17114325167)) (node (lf 1794139) (lf 13959299114) (lf 1794139) (lf 1794139)) (lf 13503516619794991923246)) (node (node (lf 29140078338083) (lf 3162463) (lf 29140078338083) (lf 29140078338083)) (node (lf 876621) (lf 130853897093162) (lf 876621) (lf 876621)) (node (lf 1135028616763637916) (lf 15972810822) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 1085498367919390896)) (node (node (lf 59926672416805) (lf 3219847) (lf 59926672416805) (lf 59926672416805)) (node (lf 14832771277) (lf 11811553294) (lf 14832771277) (lf 14832771277)) (node (lf 16443547813) (lf 114354578571278) (lf 16443547813) (lf 16443547813)) (lf 70926889492573))) (node (node (node (lf 5436088335) (lf 3326211) (lf 5436088335) (lf 5436088335)) (node (lf 1482931) (lf 9150620984139798331438) (lf 1482931) (lf 1482931)) (node (lf 12396644407632502292552) (lf 12616957984) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 16040943843)) (node (node (lf 51131384602653) (lf 3293511) (lf 51131384602653) (lf 51131384602653)) (node (lf 141300197744817) (lf 15839158380) (lf 141300197744817) (lf 141300197744817)) (node (lf 14967087323) (lf 17180917802) (lf 14967087323) (lf 14967087323)) (lf 8855513644349823500462)) (node (node (lf 15302295717) (lf 3178861) (lf 15302295717) (lf 15302295717)) (node (lf 99740291233317385855844362) (lf 1062947930162167856) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 70925010329693) (lf 129756331606096) (lf 70925010329693) (lf 70925010329693)) (lf 2056371)) (node (node (lf 130304812884133) (lf 1080990364875931676) (lf 130304812884133) (lf 130304812884133)) (node (lf 15906611405) (lf 14764703758) (lf 15906611405) (lf 15906611405)) (lf 135255904018658) (lf 141304224653501))) (node (node (node (lf 46732801122323) (lf 3195157) (lf 46732801122323) (lf 46732801122323)) (node (lf 16510337202) (lf 2023438) (lf 16510337202) (lf 16510337202)) (node (lf 16107839694) (lf 14898937888) (lf 16107839694) (lf 16107839694)) (lf 13429720636300764741676)) (node (node (lf 1302559) (lf 3293515) (lf 1302559) (lf 1302559)) (node (lf 15302557900) (lf 98418102239246) (lf 15302557900) (lf 15302557900)) (node (lf 14967070875) (lf 122057602613296) (lf 14967070875) (lf 14967070875)) (lf 132507192107185)) (node (node (lf 90068884532267569981440010) (lf 3309933) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1794255) (lf 1071986465699643500) (lf 1794255) (lf 1794255)) (node (lf 70925010313249) (lf 129757136912476) (lf 70925010313249) (lf 70925010313249)) (lf 16443416757)) (node (node (lf 61026184060943) (lf 1035923578652311592) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436465167) (lf 17180917774) (lf 5436465167) (lf 5436465167)) (lf 8121016393) (lf 9445872510601273245884)))) (node (node (node (node (lf 9518817198302440800260) (lf 140203773386943) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 130854635831471) (lf 8486367060699206123566) (lf 130854635831471) (lf 130854635831471)) (node (lf 6375989263) (lf 14898937876) (lf 6375989263) (lf 6375989263)) (lf 1925227)) (node (node (lf 85232590831888008332066826) (lf 3195179) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575611) (lf 2023466) (lf 12953575611) (lf 12953575611)) (node (lf 1810645) (lf 114360215797796) (lf 1810645) (lf 1810645)) (lf 8855504637150434525356)) (node (node (lf 2214846493) (lf 3195229) (lf 2214846493) (lf 2214846493)) (node (lf 12027736546106405347394) (lf 98418102239274) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 105181121531399715726917660) (lf 13959299142) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 141303419347121)) (node (node (lf 33538124898341) (lf 3342703) (lf 33538124898341) (lf 33538124898341)) (node (lf 7315529805) (lf 262158) (lf 7315529805) (lf 7315529805)) (node (lf 15369789605) (lf 140752387571806) (lf 15369789605) (lf 15369789605)) (lf 17114816747))) (node (node (node (lf 352267) (lf 70927023808577) (lf 352267) (lf 352267)) (node (lf 131953275027628) (lf 1035923578652721198) (lf 131953275027628) (lf 131953275027628)) (node (lf 16040845519) (lf 11006148640) (lf 16040845519) (lf 16040845519)) (lf 16040960235)) (node (node (lf 51129237069845) (lf 3277117) (lf 51129237069845) (lf 51129237069845)) (node (lf 9371810785588751483038) (lf 13960110160) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 6376104027) (lf 14764703786) (lf 6376104027) (lf 6376104027)) (lf 13503584176538449985582)) (node (node (lf 88255274414894044026257412) (lf 3211615) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 745551) (lf 98418102419504) (lf 745551) (lf 745551)) (node (lf 105785658228184424664121374) (lf 17180917830) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 2056437)) (node (node (lf 103915728511141) (lf 810733699665920028) (lf 103915728511141) (lf 103915728511141)) (node (lf 15906513101) (lf 12616957966) (lf 15906513101) (lf 15906513101)) (node (lf 1099008066820260004) (lf 122052099489806) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 70926889492541))) (node (node (node (lf 5436219407) (lf 3211535) (lf 5436219407) (lf 5436219407)) (node (lf 33538661720085) (lf 9371981913024715604014) (lf 33538661720085) (lf 33538661720085)) (node (lf 131955422773452) (lf 573472) (lf 131955422773452) (lf 131955422773452)) (lf 16846282987)) (node (node (lf 51131384569877) (lf 3162443) (lf 51131384569877) (lf 51131384569877)) (node (lf 140750441922748) (lf 15973376110) (lf 140750441922748) (lf 140750441922748)) (node (lf 14832853147) (lf 11811733552) (lf 14832853147) (lf 14832853147)) (lf 9372026984762365821102)) (node (node (lf 125356406571173) (lf 3195245) (lf 125356406571173) (lf 125356406571173)) (node (lf 1695949) (lf 1071955129416925232) (lf 1695949) (lf 1695949)) (node (lf 53332690051105) (lf 130855843250256) (lf 53332690051105) (lf 53332690051105)) (lf 1859763)) (node (node (lf 1433647) (lf 783720896249823272) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 14898937870) (lf 5436465223) (lf 5436465223)) (lf 16510673122) (lf 139104127525053))) (node (node (node (lf 10182981059645553156114) (lf 3227925) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1531963) (lf 1466400) (lf 1531963) (lf 1531963)) (node (lf 16107839692) (lf 15838576672) (lf 16107839692) (lf 16107839692)) (lf 13429788191944845393964)) (node (node (lf 18144022454287) (lf 3342667) (lf 18144022454287) (lf 18144022454287)) (node (lf 1736908) (lf 129754385448974) (lf 1736908) (lf 1736908)) (node (lf 16846119067) (lf 129754184122416) (lf 16846119067) (lf 16846119067)) (lf 141303419363537)) (node (node (lf 1417261) (lf 3162479) (lf 1417261) (lf 1417261)) (node (lf 1925327) (lf 1112519965682810988) (lf 1925327) (lf 1925327)) (node (lf 15504023779) (lf 130856648556636) (lf 15504023779) (lf 15504023779)) (lf 2040055)) (node (node (lf 61026049810447) (lf 1135002771930857512) (lf 61026049810447) (lf 61026049810447)) (node (lf 6375989319) (lf 262164) (lf 6375989319) (lf 6375989319)) (lf 8121016361) (lf 2089087)))) (node (node (node (node (lf 2483200005) (lf 9445881521099734106302) (lf 2483200005) (lf 2483200005)) (node (lf 132503030849709) (lf 1026916379263565870) (lf 132503030849709) (lf 132503030849709)) (node (lf 7449731087) (lf 15972810772) (lf 7449731087) (lf 7449731087)) (lf 7449976939)) (node (node (lf 119857371906203) (lf 3244331) (lf 119857371906203) (lf 119857371906203)) (node (lf 12953575599) (lf 12013928496) (lf 12953575599) (lf 12953575599)) (node (lf 2007253) (lf 129753378816036) (lf 2007253) (lf 2007253)) (lf 9298240007368015970476)) (node (node (lf 4362346527) (lf 3277149) (lf 4362346527) (lf 4362346527)) (node (lf 5436416071) (lf 114361222430762) (lf 5436416071) (lf 5436416071)) (node (lf 105181121531399715324264476) (lf 14764703814) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 132507057660081)) (node (node (lf 59926403964965) (lf 3252619) (lf 59926403964965) (lf 59926403964965)) (node (lf 7315628109) (lf 11006148622) (lf 7315628109) (lf 7315628109)) (node (lf 16443613413) (lf 130857722298476) (lf 16443613413) (lf 16443613413)) (lf 17114816731))) (node (node (node (lf 9961593105864873598986) (lf 3195139) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 131954281685166) (lf 8486529190285791756334) (lf 131954281685166) (lf 131954281685166)) (node (lf 130856783577295) (lf 344096) (lf 130856783577295) (lf 130856783577295)) (lf 15906726115)) (node (node (lf 33537319477269) (lf 3350935) (lf 33537319477269) (lf 33537319477269)) (node (lf 70922862567457) (lf 16577593424) (lf 70922862567457) (lf 70922862567457)) (node (lf 6241869851) (lf 15838576682) (lf 6241869851) (lf 6241869851)) (lf 9372026984762366017742)) (node (node (lf 12081004709) (lf 3293535) (lf 12081004709) (lf 12081004709)) (node (lf 876623) (lf 936847140595564592) (lf 876623) (lf 876623)) (node (lf 1144036915530023070) (lf 120960238452816) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 2007219)) (node (node (lf 130304007577765) (lf 1080962877084827676) (lf 130304007577765) (lf 130304007577765)) (node (lf 1810637) (lf 573454) (lf 1810637) (lf 1810637)) (node (lf 7449927751) (lf 999913472794427462) (lf 7449927751) (lf 7449927751)) (lf 68726792364093))) (node (node (node (lf 5436219425) (lf 3293455) (lf 5436219425) (lf 5436219425)) (node (lf 1098981675319574692) (lf 9298276001523035996206) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14027440332) (lf 13959299104) (lf 14027440332) (lf 14027440332)) (lf 13429788191944845590604)) (node (node (lf 121508719730843) (lf 3195211) (lf 121508719730843) (lf 121508719730843)) (node (lf 581699) (lf 17181335680) (lf 581699) (lf 581699)) (node (lf 14967070931) (lf 114361021104176) (lf 14967070931) (lf 14967070931)) (lf 9372026984762097385646)) (node (node (lf 3288670245) (lf 3244397) (lf 3288670245) (lf 3288670245)) (node (lf 1794253) (lf 129754385449030) (lf 1794253) (lf 1794253)) (node (lf 70925010313297) (lf 140751448047696) (lf 70925010313297) (lf 70925010313297)) (lf 9224480056518695862450)) (node (node (lf 26941189349391) (lf 95662343831592) (lf 26941189349391) (lf 26941189349391)) (node (lf 6376005711) (lf 15838576654) (lf 6376005711) (lf 6376005711)) (lf 8121016421) (lf 9445872513900345131196))) (node (node (node (lf 83418980840616371454885892) (lf 3195163) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 105016045559963) (lf 2023456) (lf 105016045559963) (lf 105016045559963)) (node (lf 119861130461395) (lf 15972810784) (lf 119861130461395) (lf 119861130461395)) (lf 13429788191944442740780)) (node (node (lf 52229017165839) (lf 3178833) (lf 52229017165839) (lf 52229017165839)) (node (lf 1867980) (lf 130853897093134) (lf 1867980) (lf 1867980)) (node (lf 1810525) (lf 130853695766576) (lf 1810525) (lf 1810525)) (lf 141303419363505)) (node (node (lf 26941055131685) (lf 3211631) (lf 26941055131685) (lf 26941055131685)) (node (lf 128657491869900) (lf 1153051258992459884) (lf 128657491869900) (lf 128657491869900)) (node (lf 1876069) (lf 140752253354076) (lf 1876069) (lf 1876069)) (lf 2089207)) (node (node (lf 131404458762415) (lf 783720897994670124) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449731143) (lf 12616957972) (lf 7449731143) (lf 7449731143)) (lf 8121000009) (lf 70927023726687)))) (node (node (node (node (lf 122891) (lf 9445881521099733975230) (lf 122891) (lf 122891)) (node (lf 132504104607917) (lf 1035923578652524590) (lf 132504104607917) (lf 132504104607917)) (node (lf 14966989007) (lf 10335027226) (lf 14966989007) (lf 14966989007)) (lf 7315742763)) (node (node (lf 981886983952629915) (lf 3260715) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953575583) (lf 12617932860) (lf 12953575583) (lf 12953575583)) (node (lf 14967038163) (lf 11811553322) (lf 14967038163) (lf 14967038163)) (lf 13503584176538450182222)) (node (node (lf 2885984291) (lf 3293533) (lf 2885984291) (lf 2885984291)) (node (lf 647245) (lf 129754385449002) (lf 647245) (lf 647245)) (node (lf 1135028616763703500) (lf 14898937926) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 141303419117745)) (node (node (lf 59927477723179) (lf 3187075) (lf 59927477723179) (lf 59927477723179)) (node (lf 1712333) (lf 344078) (lf 1712333) (lf 1712333)) (node (lf 15906676901) (lf 140753327095916) (lf 15906676901) (lf 15906676901)) (lf 2072701))) (node (node (node (lf 3288604687) (lf 3293443) (lf 3288604687) (lf 3288604687)) (node (lf 131954281685164) (lf 9150611976940543574062) (lf 131954281685164) (lf 131954281685164)) (node (lf 1712209) (lf 11811553312) (lf 1712209) (lf 1712209)) (lf 16846266603)) (node (node (lf 51129505521685) (lf 3162439) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115691421873) (lf 14765416540) (lf 106115691421873) (lf 106115691421873)) (node (lf 6376087579) (lf 15972810794) (lf 6376087579) (lf 6376087579)) (lf 9372026984762366017710)) (node (node (lf 15302230181) (lf 3318163) (lf 15302230181) (lf 15302230181)) (node (lf 876635) (lf 990890336124108848) (lf 876635) (lf 876635)) (node (lf 53332690051153) (lf 122059750096976) (lf 53332690051153) (lf 53332690051153)) (lf 2023603)) (node (node (lf 130304812916909) (lf 9298023790048298139676) (lf 130304812916909) (lf 130304812916909)) (node (lf 1941709) (lf 13959299086) (lf 1941709) (lf 1941709)) (lf 135255904018658) (lf 139105067180221))) (node (node (node (lf 1812111379) (lf 3326223) (lf 1812111379) (lf 1812111379)) (node (lf 1564851) (lf 1466382) (lf 1564851) (lf 1564851)) (node (lf 131955422773452) (lf 14764703776) (lf 131955422773452) (lf 131955422773452)) (lf 13429788191944845590572)) (node (node (lf 14765490333) (lf 3260747) (lf 14765490333) (lf 14765490333)) (node (lf 15369674957) (lf 12012830734) (lf 15369674957) (lf 15369674957)) (node (lf 16846151899) (lf 120958090969136) (lf 16846151899) (lf 16846151899)) (lf 132507192107217)) (node (node (lf 90068884478223274941366282) (lf 3260781) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1925325) (lf 1071971072536854608) (lf 1925325) (lf 1925325)) (node (lf 53332555735073) (lf 122060555403356) (lf 53332555735073) (lf 53332555735073)) (lf 16443547861)) (node (node (lf 61026184060971) (lf 1026916379263352872) (lf 61026184060971) (lf 61026184060971)) (node (lf 7449747535) (lf 15972810766) (lf 7449747535) (lf 7449747535)) (lf 6913040457) (lf 9445872513899808129212))) (node (node (node (lf 10182981059645553156100) (lf 3277083) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 138001394393243) (lf 12013830180) (lf 138001394393243) (lf 138001394393243)) (node (lf 1744981) (lf 17180917792) (lf 1744981) (lf 1744981)) (lf 139104396091621)) (node (node (lf 52228882915343) (lf 3211601) (lf 52228882915343) (lf 52228882915343)) (node (lf 1867988) (lf 806241101328810020) (lf 1867988) (lf 1867988)) (node (lf 105181121531399715726983244) (lf 114361826410556) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 132507191877809)) (node (node (lf 33538393350187) (lf 3285391) (lf 33538393350187) (lf 33538393350187)) (node (lf 1679437) (lf 163854) (lf 1679437) (lf 1679437)) (node (lf 7315693605) (lf 129757271130206) (lf 7315693605) (lf 7315693605)) (lf 2023655)) (node (node (lf 130854635831471) (lf 8486285994806401679404) (lf 130854635831471) (lf 130854635831471)) (node (lf 5302181903) (lf 13959299092) (lf 5302181903) (lf 5302181903)) (lf 8120999977) (lf 141304358887647)))))
set_option maxRecDepth 524288 in
private def p9333 : Prog := (q (q (ReplayFast.packedGroup 6 0x5b403b8056804f02cc05380a3004d015615e833e80a7002c0c480fd03c1014611082ab01a6025c02982a30562015402880610549014e02880710542017c02982a680e30154152405380e2014c14f407180aa014404b8075054901560288373038a01c402a82b080e3014402d82d880ab0194150405180aa074c0e68373038a0144129816a80a30dcc1ba805502e207340e381db012e07440e781c500e20214043805105760b7416a816d00fe01ec163407f85060a4c105829080a301541b981c7038a0244028815d00fd02460e981cd02d5020e03d819c80ff07340ed837502e20a5c1298071020a0ad404b81d106ea073c02a81cd010a01ac0fa82a3054e01ec0f580c3052a05ec13d407186ea0aca02ac37501220dd402a8071012e020c03f40c3830a06a4149829104ba0824064407f85a60b440c28171059605d406182b704f2060412e81e503620b3c072819880e3015415c837505a6041404882c300e20afc02881a104a501c6169817500ad015604b8375010601540e6817700e205e40be81f30382076c03f417d82f20dd402a817700e2025c04182a9039a05b413c827f056207040d081db051a05fc148417986ea015403882b302f20614133817d04bd05e60bc825082fb0394157417984660adc154417786ea05c20bac2d302da0b2a048c07105a60a6c15c407f80fe024413e8289034205d4142409182ee05e414081a1051d01fe143827f052206840be828c80ab024403f837500aa072203fc07f01230884166407f84420dd40e4837505ae0b141ba8171012e01dc03f827304f2068413b817704e90156110809100aa0b040fc804c86eb0dc41b9416b82d6099a157c1e5055d0dce11082aa86e3042408a436f80220ba208bc319001e0ce2083c107022d0d4614e829900220ab2124c317069a004417840a5814a0922194c2f700220c72164c2c906510bae18d835105b7004417a42c9861a0044173414581ca051215ec31100220baa064c1b10191034607280d0845b017411641c38016070a0f1c1e301b905360738196822b039c08a40c38186053415bc16d030a03f40d4416782ce099a14dc07b058501d602e82a280e301c403b8079056d01c615e80750591014e038805284430a5c008829a80a702440b3805281a307a4110402381a2008a0cec16d00ad05be032818702be06740884057831205bc02b42a385460a8404c42d984a60a7a0f9c2d905b6026201ac0f103e600d2135c1c501a509a6049826a825f010409740af815e0262129c091009902c603e8098811b02c4046424981220262110c185032905260e380d2826707a41ba4035826600d40a4420d830a083210dc21b0221087600582488263047c09881e7028d0146048805083e305b40c481f0840b01841b741df848e08ec0ef41f180ee06a20d5c23304a1015e023805681ef03dc0884135820206aa08ec135023900e601c802882a3054413440a9815206b207dc0b5025603ec10241dd82ba02e20dac0c5018506be0df80e70441036e0da80db035d070e0c3804703ba0662053c0a7016500fe0e181f10349002601f8009043a06ea116c047045908d61298142845308d4088416f835208a4131415b82b605ba0cec21b0331065e08381148193065c064819c837703fc0064113821206ec089415980160562134c1fd0295008e096802284cf039c05e42618316069212dc1550221060e0c181e70349000e0238002846b081411e40ed82ce03b2106c235041909260c3820482b3061c107414583d205640a2421f82c205940ea4215849e085209dc0ef017a02ec0b0818d027604920a0c153028104ee09d80dc80af062402b412781de087a08ec127023908e60c58048843f059c10f413f82a204fa0b4c189008e05a211bc0ef046d087e0c5806d043d030e07e80c2846f059c05e421f8372068a068c21f01a106360c7818d024b048409281d4828304ac0a041dd84760772011c0170056008a08dc00d0236015a0efc0e503d20672024c10b06e5007600e804903bd05a603d805682c7058c0b481d4846b093c0d440c382da030a118c0c3035205361278230825f042c0a64009801204ba02cc00b00b108b60058370818702d406140238012008a006c0070019077e11681de845308b41144217845a085a107c269041d000e1348002840b099c102423384ce096a108c2670491034611b80d0841f08d4068420d84720342102c23301a1000e106800283bf084400141dd841e000a0e7c1dd040905be0ef816e82e3073c0b8424f849e0982076c0ed024603020d5c1fd035509960c281aa83cb03b409180ba819b039c05d40cb83ca081a063c0cd0196031c0f6826486eb05640a1426586ea066a12fc15d0331094e121823e8437094c134823e843309a410c420384ca086a0a6c203029908ae12f822a848709a4121437584ae09140a1417183a605c210fc25f043d0966123823b849e0962103c1dd040d078611d80d0836309a4129412f825e00fc01140a9815206c20edc1db03c105ce0ef817283f3068402841f785fe0bec00882de82e7056c0b94095812202520e5c1f9039607da058c0b10131015e0058056848b097c122422384d2088a08dc11b04450dce09c80dc86e3062403b8056845f099c117436f830e0662110c109022d087610e811b84d2084a08cc2650441034e08c80d30235) (q (ReplayFast.packedGroup 6 0xcb2012c0090181008e00e8211004d007e0a68004803b090412880d100be01da004c0110012007400f81168043003c18c401f803e001200ec01d001200140108153061a0c3c189805702ce0c2a010c01d0012020401f80050042099c0ad833302da0a2a010c01d0042003c186830b045a088c12e8091062500860b38004803b0024051831c801309ac002c13d003a00140308025004201c40fb802b002e008c0044025800a0d441b9801100d60094175810d02750096036800500c20074072803d025600cc038402380f60b2200ec01100f90016008806d06e601f41a8810503ee00bc03880b50052008c1758237001600c409b800502da0b2403d81890106011c0d4825d04c608641118217003a01640dd803900d5008e03880b500da07dc008807d020a0d441b9813d01ca0614011806b02720092014c11f0176037c03880b503ee01b4008807d020a02141758185004601ac06a835106e604f4012c041013200a404e80248083010404c403380660b22006c10501720032019c07b00ba014a013c12b02a1007e07581968033039c083401381d2045409180d900ea01e40a3401180220534009401580d200ca009c01500220064009806c8033039c0df81068027004c035804d00e207dc07f80b5003e01fc17580c70045004e0088139009a04f400f805105d60d440fb802f0092035c062806703d2004c01b8055039602b4013826e802701441a8804901ae0314033801f05d607a4017807f0592061c009811f016e0514123823b032a066c0af805b009e00c2009c01f05d60b240c3805106a2012406b80c500ce01c405a802f00fe02fc0ae80ab04aa095c08c8245028a006408e80bf00a2058c04c8201013e02bc05880128093012405d80a5011900660188005008e029c00c8065009501360f282488067077c0a2401186e200540fb806d03ca0924017801f05d6004403080330592054c095803d00e202d400f82eb043a056412082130496021c0a081bb0296019c08f807303f606f402680be806703fc01940c7830e0b22062c1ff037a042c05881b2813b027401b4023800e04b401d802281870c2c00783208183003c18d40a9801e0c5a04bc01f021203ac047818b012e02a406540ab83d20652051c00f0679026e12c81448073026c01c407f827a0044175406f80de01fa048c0fd03e1023e0db801e81070414041408984b2034200ec007002e007203cc19f01a5015e07e8056805b003c1994001805a024c0008132807f01e40614011802200fa015c011005501f6008835280db004418a406b80220c22033c01106a90186008834e80630044191401b80220bba009c04101550046009810f011e007c00882db00c100460f280c101ba0144047806d05320bb405880f300220a6402880af01120b9c03580a305c90046087808f003e0bac0f280c1057a018401881ed01ba01f400880c500ce006a047c1e5011e0d6c04782f1011e0d140b680c501220caa060c10f0491023e030808f0651028e06280a2811f0044176815701c2023c11e822f036902e610a82648167087419740a7800a057c053408b8312022a04ac0ef031e063405c408f818a03da045c07b02690006000822480cf019c173407f83de069200dc0e30036031c06782350221017610b81ba807f03941a6400b807e087c09240038016000a02bc05d00ad00ce019836d02060da200ac0950027004c00a836e80fb0044176401f803e01c61a182ed00db0044030404d82e6036a019c0f501f20daa00fc01f006602540dc806d0116023c156804c8067007c0308011025e0a640dc806d01160134047401f83ca00cc00f809500a201bc0dc818b01de01f40d182ad043e00fe0908084803f00cc030801101e602d40c580ef025e092406281b900de00fc070815700fe0be416481e704b6002c11f801f005e07da00fc24301c201c400f812d025100ce0608033012b02cc0974033812a00cc01b81f70372030419f8323012609b2060c06100aa092401880c500220b940fb803704d20256077809503b20594060412f85d20bbc00a8060816702cc19a40a982e602a2094c2e104720bca093c07b065502e610f80b8824b03bc05e411383ca0bc206ec15700c1000e0028002814b042c06e404d814a013206ec13703260372046c19102490186030831280fb06e40a14061824e053c00980c501e602d40f2831706360b8c003829d04420c340c380610632026403e8113037a0232089c31701c60c7c0898129025a04bc18341278442004c0a780c5024e04fa0a7c2e3018a0c740b68091061904fe0f2829d01de06e404280bd03ae04840b081d5027e050e03781ef04c104fe17d830b0622025401b803304d1024603d8189012104ce03181688027004c187411381f2001c0aa8228803f04ac0a781428003080c000401b83da038c0cd80c70435000600f80010035032e06581e3040d03260738112818701ec19340b3801e0c5203bc0e500ed00fe037803e80a702d402940a780ca070a051c0e302dd021e07281328027004c171402b86120bfc015834c806700cc0438031005a0c0204bc1730359024607e82308067021c17d8033062d021e1888341005e00c417e408581de02ea03fc1b904c101de09581e9027d01d607380b880e3090c107818302850186070814f025608a2012c1390049017e08f81dc80af) (ReplayFast.packedGroup 4 0x42000c0010225009600082de80470004171402180020bb200fc00105ed006e00082f8802f0004174401380020a62008c00105cd003e00082f4801b0004179400980020b92002c0010035000e178800183ca00141248001029a0d5a000c001000a0132000c00103ca007a000c1e5000a0004008835b02920d7418b81fd007a049c0064001804200041358001000a000c009831680070004002800f00260cda000c00905d601b4164800100d600ec03880b5002201f403d81bb042607dc00b8002800300141248035002201f40828005049203c402a82c9008e062403d813300c6089c08d822b007a07dc0308043008a024c050813100010026004802305d600140768248804700240b38021800a07941ac401f800a0cdc00280a8801300c4192826b0185001e0448144800b001c189802d000e00440028349020a0c4c07380090292065c1a58347007a008a003c0ff016a002407280050022033408f8007063a0c14017801f06c204ac0a080b30481001e00280cd023e099c0ae800901ca06140a6800706320c0c010802f067205241b1809b0155001e0b68009030a001407380ff016a0394003812b01f60074106807b007e0524198400980120014012814d06bd0096004801106ca0414002831b007a009419d814906ce009c126824f0116))) (q (ReplayFast.packedGroup 2 0x12000c00502ce001401280e700420144009800103ca033405e8023023e04840ae802f002a007c0048017029205cc00d800702da003c0058095038a01bc01b82708013005400f8021004e002200ac005004a0004011802f01ce02f40ae80cd023e002406481af0036005c00a800f011e006404b402780ae) (q (ReplayFast.packedGroup 1 0x600b8007003e000400780050042079400180e504ce0574008809103560812004c001001e07940018007003e061408081fd034e08cc00e400786e2) (ReplayFast.packedGroup 0 0x84003801f000a00040a4801b02da039c0a680090019))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9333 : (runProg 5 (evenMask 217) (s9333,get4 s9333 0) p9333).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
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
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h6 h8 h52 h56 h68 h70 h84 h85 h98 h108 h112
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u68 (R u65 Z65 65) 68) 98)
  have u72 := (R u8 Z353 8)
  have u91 := Z1361
  have u100 := (R u108 (R u98 (R u68 Z1859 68) 98) 108)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u121 := Z2913
  have u67 := (R (R (R (R u68 (R Z190 u66 66) 68) u72 72) u84 84) u100 100)
  have u76 := (R (R (R (R u68 (R Z193 u66 66) 68) u72 72) u84 84) u100 100)
  have u75 := (R u91 (R u76 (R u67 Z546 67) 76) 91)
  have u12 := (R u76 Z565 76)
  have u74 := (R u108 (R u76 (R u68 Z606 68) 76) 108)
  have u80 := (R u108 (R u76 (R u68 Z609 68) 76) 108)
  have u92 := (R u108 (R u76 (R u68 Z611 68) 76) 108)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u71 := (R u68 (R u67 (R u65 Z115 65) 67) 68)
  have u83 := (R u68 (R u67 (R u65 Z117 65) 67) 68)
  have u99 := (R u68 (R u67 (R u65 Z118 65) 67) 68)
  have good : Claims4 f s9333 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z3251,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1197 u71 71) u83 83) u85 85),Z5428,(R (R (R Z1197 u71 71) u83 83) u85 85),(R (R (R Z1197 u71 71) u83 83) u85 85)⟩,⟨(R u37 Z1972 37),(R (R (R Z6911 u6 6) u70 70) u74 74),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u52 Z2663 52)⟩,⟨⟨Z618,Z3491,Z618,Z618⟩,⟨Z1526,(R (R (R Z6050 u6 6) u70 70) u85 85),Z1526,Z1526⟩,⟨(R u108 (R u98 Z2145 98) 108),(R (R Z6947 u6 6) u70 70),(R u108 (R u98 Z2145 98) 108),(R u108 (R u98 Z2145 98) 108)⟩,Z2792⟩,⟨⟨Z766,Z3742,Z766,Z766⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),Z6370,(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,⟨Z2351,(R (R Z6986 u6 6) u70 70),Z2351,Z2351⟩,Z2899⟩,⟨⟨Z1099,Z3824,Z1099,Z1099⟩,⟨(R u37 Z1907 37),(R (R (R Z6885 u6 6) u70 70) u71 71),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R u98 Z2573 98),(R (R Z7029 u6 6) u70 70),(R u98 Z2573 98),(R u98 Z2573 98)⟩,(R (R Z3100 u92 92) u116 116)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3265,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z5548 u100 100),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u101 Z1987 101),(R (R Z6924 u6 6) u70 70),(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u37 Z2716 37)⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z3525,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u91 Z1597 91),(R (R (R Z6066 u6 6) u70 70) u99 99),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2276,(R (R (R Z6963 u6 6) u70 70) u85 85),Z2276,Z2276⟩,(R Z2829 u56 56)⟩,⟨⟨Z888,Z3750,Z888,Z888⟩,⟨(R u37 Z1876 37),(R Z6442 u85 85),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R Z2379 u112 112),(R (R (R Z7007 u6 6) u70 70) u99 99),(R Z2379 u112 112),(R Z2379 u112 112)⟩,(R Z2908 u116 116)⟩,⟨⟨Z1108,Z3868,Z1108,Z1108⟩,⟨(R u101 Z1933 101),(R (R (R Z6889 u6 6) u70 70) u71 71),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u98 Z2587 98),(R (R Z7137 u71 71) u99 99),(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3172⟩⟩,⟨⟨⟨(R u8 Z362 8),Z3327,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5578,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2032 u56 56),(R (R (R Z6935 u6 6) u70 70) u80 80),(R Z2032 u56 56),(R Z2032 u56 56)⟩,(R u101 Z2738 101)⟩,⟨⟨Z687,Z3649,Z687,Z687⟩,⟨Z1641,(R (R Z6090 u6 6) u70 70),Z1641,Z1641⟩,⟨(R u101 Z2304 101),(R (R (R Z6970 u6 6) u70 70) u85 85),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z2855⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u84 84),Z3810,(R (R (R Z933 u66 66) u81 81) u84 84),(R (R (R Z933 u66 66) u81 81) u84 84)⟩,⟨(R u37 Z1888 37),Z6482,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2438,(R (R Z7013 u6 6) u70 70),Z2438,Z2438⟩,(R u121 Z2941 121)⟩,⟨⟨Z1139,(R Z5183 u56 56),Z1139,Z1139⟩,⟨(R u101 Z1939 101),(R (R (R Z6895 u6 6) u70 70) u71 71),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R (R Z2642 u83 83) u116 116),Z3199⟩⟩,⟨⟨⟨Z469,Z3413,Z469,Z469⟩,⟨(R (R u91 (R (R Z1393 u75 75) u83 83) 91) u92 92),(R (R (R Z6032 u6 6) u70 70) u71 71),(R (R u91 (R (R Z1393 u75 75) u83 83) 91) u92 92),(R (R u91 (R (R Z1393 u75 75) u83 83) 91) u92 92)⟩,⟨(R (R (R Z2062 u72 72) u100 100) u112 112),(R (R (R Z6941 u6 6) u70 70) u80 80),(R (R (R Z2062 u72 72) u100 100) u112 112),(R (R (R Z2062 u72 72) u100 100) u112 112)⟩,(R Z2776 u56 56)⟩,⟨⟨Z724,Z3668,Z724,Z724⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u100 100),(R Z6122 u71 71),(R (R u98 (R Z1759 u97 97) 98) u100 100),(R (R u98 (R Z1759 u97 97) 98) u100 100)⟩,⟨(R u101 Z2317 101),(R (R Z6977 u6 6) u70 70),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z2889⟩,⟨⟨Z1068,Z3816,Z1068,Z1068⟩,⟨(R u101 Z1895 101),Z6702,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2451,(R (R Z7024 u6 6) u70 70),Z2451,Z2451⟩,(R u121 Z2982 121)⟩,⟨⟨Z1158,(R Z5335 u84 84),Z1158,Z1158⟩,⟨(R u37 Z1962 37),(R (R (R Z6900 u6 6) u70 70) u71 71),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u52 Z2655 52),Z3210⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3257,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R (R Z1199 u71 71) u83 83),Z5537,(R (R Z1199 u71 71) u83 83),(R (R Z1199 u71 71) u83 83)⟩,⟨(R u37 Z1973 37),(R (R (R Z6912 u6 6) u70 70) u74 74),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2700⟩,⟨⟨Z640,Z3519,Z640,Z640⟩,⟨(R u91 Z1580 91),(R (R (R Z6052 u6 6) u70 70) u85 85),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u108 (R u98 Z2154 98) 108),(R (R Z6951 u6 6) u70 70),(R u108 (R u98 Z2154 98) 108),(R u108 (R u98 Z2154 98) 108)⟩,Z2802⟩,⟨⟨(R u8 Z779 8),Z3743,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R Z1788 u3 3),(R Z6402 u85 85),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2353,(R (R (R Z7001 u6 6) u70 70) u99 99),Z2353,Z2353⟩,Z2900⟩,⟨⟨Z1100,Z3825,Z1100,Z1100⟩,⟨(R u37 Z1908 37),(R (R (R (R Z6886 u6 6) u70 70) u71 71) u80 80),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R u98 Z2577 98),(R (R Z7030 u6 6) u70 70),(R u98 Z2577 98),(R u98 Z2577 98)⟩,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3271,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z5567 u112 112),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u101 Z1998 101),(R (R (R Z6932 u6 6) u70 70) u80 80),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u101 Z2729 101)⟩,⟨⟨Z678,Z3602,Z678,Z678⟩,⟨Z1603,(R (R Z6070 u6 6) u70 70),Z1603,Z1603⟩,⟨(R u37 Z2278 37),(R (R (R Z6965 u6 6) u70 70) u85 85),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R Z2830 u56 56)⟩,⟨⟨Z908,Z3752,Z908,Z908⟩,⟨(R u37 Z1879 37),(R Z6458 u99 99),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2406,(R (R (R Z7008 u6 6) u70 70) u99 99),Z2406,Z2406⟩,(R u121 Z2931 121)⟩,⟨⟨Z1132,(R Z5117 u100 100),Z1132,Z1132⟩,⟨(R u101 Z1934 101),(R (R (R Z6890 u6 6) u70 70) u71 71),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R Z2589 u116 116),(R (R Z7140 u71 71) u99 99),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3173⟩⟩,⟨⟨⟨(R u8 Z363 8),Z3384,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1324,Z5580,Z1324,Z1324⟩,⟨(R (R Z2058 u100 100) u112 112),(R (R (R (R Z6937 u6 6) u70 70) u80 80) u99 99),(R (R Z2058 u100 100) u112 112),(R (R Z2058 u100 100) u112 112)⟩,(R u101 Z2740 101)⟩,⟨⟨Z690,Z3661,Z690,Z690⟩,⟨(R (R Z1655 u80 80) u92 92),(R (R Z6094 u6 6) u70 70),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u101 Z2311 101),(R (R (R Z6973 u6 6) u70 70) u99 99),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z2856⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z3811,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u101 Z1889 101),Z6486,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2439,(R (R Z7014 u6 6) u70 70),Z2439,Z2439⟩,(R u121 Z2943 121)⟩,⟨⟨Z1148,(R Z5313 u84 84),Z1148,Z1148⟩,⟨(R u37 Z1959 37),(R (R (R Z6896 u6 6) u70 70) u71 71),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R (R (R Z2644 u83 83) u99 99) u116 116),Z3204⟩⟩,⟨⟨⟨(R Z482 u12 12),Z3415,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1447,(R (R (R Z6042 u6 6) u70 70) u80 80),Z1447,Z1447⟩,⟨(R (R (R Z2063 u72 72) u100 100) u112 112),(R (R (R Z6943 u6 6) u70 70) u80 80),(R (R (R Z2063 u72 72) u100 100) u112 112),(R (R (R Z2063 u72 72) u100 100) u112 112)⟩,(R Z2777 u56 56)⟩,⟨⟨Z726,Z3670,Z726,Z726⟩,⟨(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u100 100),(R Z6158 u71 71),(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u100 100),(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u100 100)⟩,⟨(R u101 Z2322 101),(R (R Z6979 u6 6) u70 70),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z2893⟩,⟨⟨Z1095,Z3818,Z1095,Z1095⟩,⟨(R u101 Z1896 101),Z6704,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2516 121),(R (R Z7025 u6 6) u70 70),(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z1164,(R Z5338 u84 84),Z1164,Z1164⟩,⟨(R u37 Z1969 37),(R (R (R (R Z6902 u6 6) u70 70) u74 74) u80 80),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u52 Z2656 52),Z3211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3259,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1231,(R Z5545 u100 100),Z1231,Z1231⟩,⟨(R u37 Z1974 37),(R (R (R Z6915 u6 6) u70 70) u74 74),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u37 Z2703 37)⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z3521,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u91 Z1584 91),(R (R Z6054 u6 6) u70 70),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u108 (R u98 Z2157 98) 108),(R (R Z6956 u6 6) u70 70),(R u108 (R u98 Z2157 98) 108),(R u108 (R u98 Z2157 98) 108)⟩,Z2803⟩,⟨⟨(R u8 Z785 8),Z3746,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u52 Z1824 52),(R Z6418 u85 85),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2355,(R (R (R Z7003 u6 6) u70 70) u99 99),Z2355,Z2355⟩,Z2901⟩,⟨⟨Z1102,Z3854,Z1102,Z1102⟩,⟨(R u37 Z1913 37),(R (R (R Z6887 u6 6) u70 70) u71 71),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u98 Z2584 98),(R (R Z7034 u6 6) u70 70),(R u98 Z2584 98),(R u98 Z2584 98)⟩,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3319,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R (R Z1252 u72 72) u84 84),Z5572,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R (R Z2009 u71 71) u99 99),(R (R (R (R Z6933 u6 6) u70 70) u80 80) u85 85),(R (R Z2009 u71 71) u99 99),(R (R Z2009 u71 71) u99 99)⟩,(R u101 Z2732 101)⟩,⟨⟨Z683,Z3613,Z683,Z683⟩,⟨Z1622,(R (R Z6072 u6 6) u70 70),Z1622,Z1622⟩,⟨(R u37 Z2285 37),(R (R (R Z6968 u6 6) u70 70) u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z2853⟩,⟨⟨(R (R (R Z930 u66 66) u81 81) u84 84),Z3755,(R (R (R Z930 u66 66) u81 81) u84 84),(R (R (R Z930 u66 66) u81 81) u84 84)⟩,⟨(R u37 Z1880 37),Z6462,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2432 u112 112),(R (R Z7010 u6 6) u70 70),(R Z2432 u112 112),(R Z2432 u112 112)⟩,(R u121 Z2934 121)⟩,⟨⟨Z1134,(R Z5123 u56 56),Z1134,Z1134⟩,⟨(R u101 (R u98 Z1936 98) 101),(R (R (R (R Z6892 u6 6) u70 70) u71 71) u99 99),(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,⟨(R u52 Z2600 52),(R Z7771 u99 99),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3178⟩⟩,⟨⟨⟨(R u8 Z373 8),Z3388,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R Z1355 u92 92),Z5584,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R (R (R Z2059 u72 72) u100 100) u112 112),(R (R (R Z6938 u6 6) u70 70) u80 80),(R (R (R Z2059 u72 72) u100 100) u112 112),(R (R (R Z2059 u72 72) u100 100) u112 112)⟩,(R Z2774 u56 56)⟩,⟨⟨Z707,Z3663,Z707,Z707⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6098 u6 6) u70 70),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z2313 101),(R (R Z6974 u6 6) u70 70),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z2857⟩,⟨⟨(R u52 Z1002 52),Z3813,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u101 Z1891 101),(R Z6590 u99 99),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2449,(R (R Z7015 u6 6) u70 70),Z2449,Z2449⟩,(R u121 Z2945 121)⟩,⟨⟨Z1151,(R (R Z5330 u84 84) u100 100),Z1151,Z1151⟩,⟨(R u37 Z1960 37),(R (R (R Z6898 u6 6) u70 70) u71 71),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u52 Z2649 52),Z3206⟩⟩,⟨⟨⟨Z484,Z3443,Z484,Z484⟩,⟨Z1476,(R (R (R Z6044 u6 6) u70 70) u80 80),Z1476,Z1476⟩,⟨(R (R Z2112 u73 73) u97 97),(R (R (R Z6944 u6 6) u70 70) u80 80),(R (R Z2112 u73 73) u97 97),(R (R Z2112 u73 73) u97 97)⟩,(R Z2779 u56 56)⟩,⟨⟨Z733,Z3689,Z733,Z733⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100),(R Z6162 u71 71),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100)⟩,⟨Z2329,(R (R Z6980 u6 6) u70 70),Z2329,Z2329⟩,Z2894⟩,⟨⟨Z1096,Z3820,Z1096,Z1096⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z6706,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,⟨Z2541,(R (R Z7026 u6 6) u70 70),Z2541,Z2541⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z1183,(R Z5421 u100 100),Z1183,Z1183⟩,⟨(R u37 Z1970 37),(R (R (R Z6906 u6 6) u70 70) u74 74),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u52 Z2661 52),Z3219⟩⟩⟩,⟨⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3260,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1242,(R Z5546 u100 100),Z1242,Z1242⟩,⟨(R u101 Z1986 101),(R (R (R Z6917 u6 6) u70 70) u80 80),(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u37 Z2710 37)⟩,⟨⟨(R Z668 u69 69),Z3522,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1585 91),(R (R Z6058 u6 6) u70 70),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u108 Z2197 108),(R (R (R Z6959 u6 6) u70 70) u85 85),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R Z2827 u56 56)⟩,⟨⟨(R u1 Z836 1),Z3747,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u37 Z1873 37),(R Z6438 u85 85),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R Z2376 u112 112),(R (R (R Z7004 u6 6) u70 70) u99 99),(R Z2376 u112 112),(R Z2376 u112 112)⟩,Z2905⟩,⟨⟨Z1104,Z3866,Z1104,Z1104⟩,⟨(R u101 (R u98 Z1932 98) 101),(R (R (R (R Z6888 u6 6) u70 70) u71 71) u85 85),(R u101 (R u98 Z1932 98) 101),(R u101 (R u98 Z1932 98) 101)⟩,⟨(R u98 Z2586 98),(R (R Z7035 u6 6) u70 70),(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3158⟩⟩,⟨⟨⟨(R u8 Z361 8),Z3325,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R (R Z1253 u72 72) u84 84),Z5574,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2011,(R (R (R Z6934 u6 6) u70 70) u80 80),Z2011,Z2011⟩,(R u101 Z2734 101)⟩,⟨⟨Z684,Z3642,Z684,Z684⟩,⟨Z1634,(R (R Z6078 u6 6) u70 70),Z1634,Z1634⟩,⟨(R u37 Z2291 37),(R (R (R Z6969 u6 6) u70 70) u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z2854⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u84 84),Z3756,(R (R (R Z932 u66 66) u81 81) u84 84),(R (R (R Z932 u66 66) u81 81) u84 84)⟩,⟨(R u37 Z1885 37),Z6470,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2437,(R (R Z7011 u6 6) u70 70),Z2437,Z2437⟩,(R u121 Z2938 121)⟩,⟨⟨Z1136,Z5146,Z1136,Z1136⟩,⟨(R u101 (R u98 Z1937 98) 101),(R (R (R Z6893 u6 6) u70 70) u71 71),(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,(R (R Z2641 u99 99) u116 116),Z3193⟩⟩,⟨⟨⟨(R u1 Z411 1),Z3390,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1383 91),(R (R (R Z6030 u6 6) u70 70) u71 71),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R Z2060 u72 72) u100 100),(R (R (R Z6940 u6 6) u70 70) u80 80),(R (R Z2060 u72 72) u100 100),(R (R Z2060 u72 72) u100 100)⟩,(R Z2775 u56 56)⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u80 80),Z3666,(R (R (R Z723 u70 70) u74 74) u80 80),(R (R (R Z723 u70 70) u74 74) u80 80)⟩,⟨(R u98 Z1755 98),(R (R Z6118 u71 71) u85 85),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u101 Z2316 101),(R (R Z6976 u6 6) u70 70),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z2888⟩,⟨⟨Z1065,Z3814,Z1065,Z1065⟩,⟨(R u101 Z1892 101),Z6622,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2450,(R (R Z7022 u6 6) u70 70),Z2450,Z2450⟩,(R u121 Z2980 121)⟩,⟨⟨Z1152,(R Z5334 u84 84),Z1152,Z1152⟩,⟨(R u37 Z1961 37),(R (R (R Z6899 u6 6) u70 70) u71 71),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u52 Z2650 52),Z3208⟩⟩,⟨⟨⟨(R Z485 u12 12),Z3446,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1483,(R (R Z6046 u6 6) u70 70),Z1483,Z1483⟩,⟨Z2117,(R (R (R Z6945 u6 6) u70 70) u80 80),Z2117,Z2117⟩,Z2790⟩,⟨⟨Z739,Z3690,Z739,Z739⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u100 100),Z6354,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u100 100),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u100 100)⟩,⟨Z2350,(R (R Z6984 u6 6) u70 70),Z2350,Z2350⟩,Z2895⟩,⟨⟨Z1097,Z3823,Z1097,Z1097⟩,⟨Z1905,(R (R (R (R Z6884 u6 6) u70 70) u71 71) u74 74),Z1905,Z1905⟩,⟨(R u52 Z2554 52),(R (R Z7028 u6 6) u70 70),(R u52 Z2554 52),(R u52 Z2554 52)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z5426,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u37 Z1971 37),(R (R (R Z6909 u6 6) u70 70) u74 74),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u52 Z2662 52),Z3245⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9333 ok9333)
