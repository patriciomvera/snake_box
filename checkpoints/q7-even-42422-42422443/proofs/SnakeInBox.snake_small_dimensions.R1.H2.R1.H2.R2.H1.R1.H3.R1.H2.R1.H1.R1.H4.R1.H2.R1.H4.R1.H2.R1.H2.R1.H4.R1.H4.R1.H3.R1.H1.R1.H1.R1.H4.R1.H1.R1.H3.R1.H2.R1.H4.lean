import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s39727 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375385) (lf 57349) (lf 57349)) (node (lf 1318945) (lf 6641584557038233780252) (lf 1318945) (lf 1318945)) (node (lf 16711622825) (lf 96762392371248) (lf 16711622825) (lf 16711622825)) (node (lf 64328745918533) (lf 6493974574551758274586) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 9740205152083657170948) (lf 3260747) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 125906229502117) (lf 1117024660258488360) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 8707529810309797806088) (lf 1581121) (lf 1581121)) (node (lf 13503516619794991923246) (lf 130852890460196) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10403111059) (lf 3539325) (lf 10403111059) (lf 10403111059)) (node (lf 15906250925) (lf 1144046262049292388) (lf 15906250925) (lf 15906250925)) (node (lf 1794253) (lf 6493947545257412608012) (lf 1794253) (lf 1794253)) (lf 16443547829)) (node (node (lf 12416393353) (lf 954857688666898476) (lf 12416393353) (lf 12416393353)) (node (lf 8855234388183685070992) (lf 720657307662549012) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16711868569) (lf 8707601871202370748430) (lf 16711868569) (lf 16711868569)) (lf 70927023841345))) (node (node (node (lf 1204359) (lf 3227941) (lf 1204359) (lf 1204359)) (node (lf 106113677910173) (lf 1080973872201269276) (lf 106113677910173) (lf 106113677910173)) (node (lf 16845856923) (lf 1112519962998456388) (lf 16845856923) (lf 16845856923)) (node (lf 1612353544697692198) (lf 882790194729222170) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 1206988890263601156) (lf 3195229) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11745419427) (lf 1080989266438029356) (lf 11745419427) (lf 11745419427)) (node (lf 12953526433) (lf 8707583853505326350344) (lf 12953526433) (lf 12953526433)) (node (lf 141303419347121) (lf 1071964470836330564) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 117110136283283) (lf 131951864864796) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906218125) (lf 792708304630841352) (lf 15906218125) (lf 15906218125)) (node (lf 7449731087) (lf 90169349013516) (lf 7449731087) (lf 7449731087)) (lf 16712114361)) (node (node (lf 981871590655615122) (lf 900825488254632000) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 93091568007182266614972436) (lf 1153057304226037780) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1117015867118911640) (lf 129751902421006) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 141304358904001))) (node (node (node (lf 10000343173) (lf 3506485) (lf 10000343173) (lf 10000343173)) (node (lf 7084274890716363292816) (lf 8412490003615593103390) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 16980123805) (lf 15973376110) (lf 16980123805) (lf 16980123805)) (node (lf 16040943843) (lf 8707601881097975398432) (lf 16040943843) (lf 16040943843))) (node (node (lf 96216999387271) (lf 3539303) (lf 96216999387271) (lf 96216999387271)) (node (lf 10920724719606218145800) (lf 1080989267377553466) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 11953868501719538221060) (lf 8707745983091911983112) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 2023669)) (node (node (lf 10268893319) (lf 1008889889079164952) (lf 10268893319) (lf 10268893319)) (node (lf 16040452263) (lf 693631311851765772) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 1071933684510752780) (lf 14698569875) (lf 14698569875)) (lf 16846119099)) (node (node (lf 88521223397517) (lf 1135030261064368224) (lf 88521223397517) (lf 88521223397517)) (node (lf 1515699) (lf 792721498770374688) (lf 1515699) (lf 1515699)) (node (lf 8523538463) (lf 720657309608706068) (lf 8523538463) (lf 8523538463)) (lf 3227907))) (node (node (node (lf 9597689991) (lf 3506497) (lf 9597689991) (lf 9597689991)) (node (lf 55528894308389) (lf 8264952085320225423400) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228341791) (lf 5682236760618164142088) (lf 4228341791) (lf 4228341791)) (node (lf 132507057823949) (lf 8781713116566119088160) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 97316510998665) (lf 3391859) (lf 97316510998665) (lf 97316510998665)) (node (lf 15772016813) (lf 1135039060915486792) (lf 15772016813) (lf 15772016813)) (node (lf 126458200178822) (lf 639588118269378572) (lf 126458200178822) (lf 126458200178822)) (lf 8121131109)) (node (node (lf 10330428900450345582600) (lf 963857191340261406) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1369129474381430824) (lf 9396215820) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 134704470204565) (lf 6493947546356924235790) (lf 134704470204565) (lf 134704470204565)) (lf 8658083963)) (node (node (lf 2214846479) (lf 8412490000317058220056) (lf 2214846479) (lf 2214846479)) (node (lf 3825639465) (lf 882803944261713956) (lf 3825639465) (lf 3825639465)) (node (lf 70925010214945) (lf 8781442893991406600212) (lf 70925010214945) (lf 70925010214945)) (lf 3244301)))) (node (node (node (node (lf 548869) (lf 3490073) (lf 548869) (lf 548869)) (node (lf 35736342749209) (lf 1080956280014962716) (lf 35736342749209) (lf 35736342749209)) (node (lf 1414164371814629402) (lf 11812134960) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 130307497681061) (lf 6493992588950267789338) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 110512261177481) (lf 3211601) (lf 110512261177481) (lf 110512261177481)) (node (lf 8412490009117514285188) (lf 9372062974519473537064) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35737953509409) (lf 6051225685288554807304) (lf 35737953509409) (lf 35737953509409)) (node (lf 132507192058031) (lf 882802289357127728) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1220629) (lf 3441023) (lf 1220629) (lf 1220629)) (node (lf 1417357) (lf 135798813253640) (lf 1417357) (lf 1417357)) (node (lf 1925339) (lf 8707556834106585333772) (lf 1925339) (lf 1925339)) (lf 1040503)) (node (node (lf 32437673615379) (lf 1116987275252531244) (lf 32437673615379) (lf 32437673615379)) (node (lf 1466419) (lf 882803943187972116) (lf 1466419) (lf 1466419)) (node (lf 16711852233) (lf 96766553096206) (lf 16711852233) (lf 16711852233)) (lf 70926889590881))) (node (node (node (lf 1089541) (lf 3424553) (lf 1089541) (lf 1089541)) (node (lf 106113677910161) (lf 9150593952646429409308) (lf 106113677910161) (lf 106113677910161)) (node (lf 16980123835) (lf 974928) (lf 16980123835) (lf 16980123835)) (node (lf 1108016365720846502) (lf 10335420442) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 774704907479523460) (lf 3342685) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15503515783) (lf 8265006131814288850990) (lf 15503515783) (lf 15503515783)) (node (lf 17248559265) (lf 738665111048454152) (lf 17248559265) (lf 17248559265)) (node (lf 1153054011731837104) (lf 140750642741316) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 7822122132367603810436) (lf 774711499381112872) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 61027123585039) (lf 74772159815688) (lf 61027123585039) (lf 61027123585039)) (node (lf 1513262256791076936) (lf 792710505600253964) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 8523849851)) (node (node (lf 1286173) (lf 1135012668878323776) (lf 1286173) (lf 1286173)) (node (lf 134702591025301) (lf 792718200235491354) (lf 134702591025301) (lf 134702591025301)) (node (lf 8389402709) (lf 5903651739295679725588) (lf 8389402709) (lf 8389402709)) (lf 141303956250849))) (node (node (node (lf 11074117765) (lf 3473719) (lf 11074117765) (lf 11074117765)) (node (lf 8265006124671624741008) (lf 8412724190796216795166) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 16979959965) (lf 1071986461673111660) (lf 16979959965) (lf 16979959965)) (node (lf 2056427) (lf 96767761055776) (lf 2056427) (lf 2056427))) (node (node (lf 783713206245908614) (lf 3195245) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 101716705222821) (lf 9150593972437638709312) (lf 101716705222821) (lf 101716705222821)) (node (lf 1026937276964864197) (lf 1071931485487497224) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 2007219)) (node (node (lf 10671546503) (lf 774704907478728732) (lf 10671546503) (lf 10671546503)) (node (lf 131403384938639) (lf 738667308125552652) (lf 131403384938639) (lf 131403384938639)) (node (lf 5704933397) (lf 140746884644876) (lf 5704933397) (lf 5704933397)) (lf 8658067565)) (node (node (lf 10537361549) (lf 138554572406908) (lf 10537361549) (lf 10537361549)) (node (lf 2023609) (lf 98417028759584) (lf 2023609) (lf 2023609)) (node (lf 1576329145255313438) (lf 9445453623052120358932) (lf 1576329145255313438) (lf 1576329145255313438)) (lf 3514795))) (node (node (node (lf 10134610055) (lf 3195205) (lf 10134610055) (lf 10134610055)) (node (lf 88255274378863047984037892) (lf 9298023796645367906344) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341855) (lf 7231763262812585050120) (lf 8523341855) (lf 8523341855)) (node (lf 139104127590573) (lf 96768029491236) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 792713258540826760) (lf 3375481) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 128655344124076) (lf 1144046260975550548) (lf 128655344124076) (lf 128655344124076)) (node (lf 1477224663142137864) (lf 5682263784414951669772) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 8389566549)) (node (node (lf 88520954929289) (lf 1144001176435408926) (lf 88520954929289) (lf 88520954929289)) (node (lf 106114751783081) (lf 1153019920293822476) (lf 106114751783081) (lf 106114751783081)) (node (lf 1761491) (lf 8707556835206096961550) (lf 1761491) (lf 1761491)) (lf 115457138711704186634747966)) (node (node (lf 88521357615255) (lf 1080969473886257176) (lf 88521357615255) (lf 88521357615255)) (node (lf 4362543129) (lf 90167940087844) (lf 4362543129) (lf 4362543129)) (node (lf 6913040483) (lf 8781532965983954173972) (lf 6913040483) (lf 6913040483)) (lf 3162383)))) (node (node (node (node (lf 548871) (lf 3244315) (lf 548871) (lf 548871)) (node (lf 53330676293661) (lf 1080958479038251036) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819325083) (lf 1071953476324278320) (lf 12819325083) (lf 12819325083)) (node (lf 130307497435301) (lf 8707601877799440515098) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7379454317793297612932) (lf 3342673) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1368103) (lf 8265006130714777223212) (lf 1368103) (lf 1368103)) (node (lf 11806492703664705568800) (lf 84671522357256) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 140203773452463) (lf 11811815472) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46732801155093) (lf 85771570872331) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318390243469) (lf 666607519627640840) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906480269) (lf 7231844329804901122060) (lf 15906480269) (lf 15906480269)) (lf 2089207)) (node (node (lf 10404224881745549475850) (lf 1008901983707070510) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 417811) (lf 135799618797588) (lf 417811) (lf 417811)) (node (lf 15101141145) (lf 107761669537806) (lf 15101141145) (lf 15101141145)) (lf 14167680482238421467232))) (node (node (node (lf 4630585349) (lf 3359023) (lf 4630585349) (lf 4630585349)) (node (lf 123705863938201) (lf 1117024659453181980) (lf 123705863938201) (lf 123705863938201)) (node (lf 12550774941) (lf 130853897093200) (lf 12550774941) (lf 12550774941)) (node (lf 8255283307) (lf 129752707727386) (lf 8255283307) (lf 8255283307))) (node (node (lf 918828892453707908) (lf 3318163) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 22542605918217) (lf 1080973873811882036) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197630113) (lf 9445471630853560107016) (lf 141300197630113) (lf 141300197630113)) (node (lf 958547) (lf 1071986461069115472) (lf 958547) (lf 958547))) (node (node (lf 7822230220957885309060) (lf 131952938606636) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702671) (lf 9127223304) (lf 11879702671) (lf 11879702671)) (node (lf 184724396580936) (lf 9445525676248111906828) (lf 184724396580936) (lf 184724396580936)) (lf 17114833147)) (node (node (lf 15944730714125) (lf 1135017066924834888) (lf 15944730714125) (lf 15944730714125)) (node (lf 9002839869819446395028) (lf 98416626106394) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 191323345518676) (lf 693635711844433940) (lf 191323345518676) (lf 191323345518676)) (lf 9482770506747171700960))) (node (node (node (lf 13221798021) (lf 3391803) (lf 13221798021) (lf 13221798021)) (node (lf 1351843) (lf 9371954882630858309662) (lf 1351843) (lf 1351843)) (node (lf 1135012671697289372) (lf 5903588682303826657288) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 68726792478765) (lf 107762877497376) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 927837191354310790) (lf 3342701) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 6789194545579406164104) (lf 1117024661869101120) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1026937276964839556) (lf 140746616209416) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 2023603)) (node (node (lf 1253401) (lf 864776900026302492) (lf 1253401) (lf 1253401)) (node (lf 26941189365801) (lf 792710508217499660) (lf 26941189365801) (lf 26941189365801)) (node (lf 64327135043605) (lf 6051198666989325418510) (lf 64327135043605) (lf 64327135043605)) (lf 17249050875)) (node (node (lf 10537312397) (lf 1144052853481914492) (lf 10537312397) (lf 10537312397)) (node (lf 1564839) (lf 10738393120) (lf 1564839) (lf 1564839)) (node (lf 1056865) (lf 90169885884436) (lf 1056865) (lf 1056865)) (lf 3424519))) (node (node (node (lf 1368199) (lf 3342661) (lf 1368199) (lf 1368199)) (node (lf 99517145063587) (lf 8265096200508301541416) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114341567) (lf 8781289765007005958152) (lf 17114341567) (lf 17114341567)) (node (lf 9298240007368015970476) (lf 107763145932836) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1204243) (lf 3473785) (lf 1204243) (lf 1204243)) (node (lf 26941055082509) (lf 1117024664016584800) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646789) (lf 7231790286609372577804) (lf 1646789) (lf 1646789)) (lf 16980582645)) (node (node (lf 101715631349909) (lf 963862688898400296) (lf 101715631349909) (lf 101715631349909)) (node (lf 132504104607919) (lf 882803942785318926) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430150857) (lf 7231844330904412749838) (lf 14430150857) (lf 14430150857)) (lf 1153061709118619886)) (node (node (lf 105014166282383) (lf 1135039057694261272) (lf 105014166282383) (lf 105014166282383)) (node (lf 8120639513) (lf 11006828580) (lf 8120639513) (lf 8120639513)) (node (lf 15504023779) (lf 1071938082557263892) (lf 15504023779) (lf 15504023779)) (lf 3293455)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211553) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625756967207516225564) (lf 1080962877084827676) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 16845856923) (lf 13154803780) (lf 16845856923) (lf 16845856923)) (node (lf 1062975421309026468) (lf 792718202181648410) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 122891) (lf 3473751) (lf 122891) (lf 122891)) (node (lf 11342766243) (lf 1080980470344876076) (lf 11342766243) (lf 11342766243)) (node (lf 106115691323553) (lf 6051252706886319079432) (lf 106115691323553) (lf 106115691323553)) (node (lf 9372022478413690945710) (lf 130853695766576) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 83418980840616371454885892) (lf 123154966773827) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 130304007577741) (lf 806232303356608520) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449747535) (lf 8781370831999322030092) (lf 7449747535) (lf 7449747535)) (lf 13872528070710259515448)) (node (node (lf 102814874558611) (lf 131953476108340) (lf 102814874558611) (lf 102814874558611)) (node (lf 1466515) (lf 1062930883168067604) (lf 1466515) (lf 1466515)) (node (lf 1008923978503880856) (lf 9530114062) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 141304359002337))) (node (node (node (lf 2483200005) (lf 3211569) (lf 2483200005) (lf 2483200005)) (node (lf 106113677861009) (lf 9372062967922403770396) (lf 106113677861009) (lf 106113677861009)) (node (lf 12953493661) (lf 15839158380) (lf 12953493661) (lf 12953493661)) (node (lf 16040960235) (lf 6493992592248802672672) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961593105863866925062) (lf 3391845) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 31338833158153) (lf 1135039059573309492) (lf 31338833158153) (lf 31338833158153)) (node (lf 811075) (lf 8707655911099364409352) (lf 811075) (lf 811075)) (node (lf 1007667) (lf 140753327095916) (lf 1007667) (lf 1007667))) (node (node (lf 5838675991) (lf 131956428505155) (lf 5838675991) (lf 5838675991)) (node (lf 105015240155279) (lf 1071955126732570632) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698586323) (lf 8781532961585907662860) (lf 14698586323) (lf 14698586323)) (lf 17114816747)) (node (node (lf 2214830101) (lf 1144031962760986710) (lf 2214830101) (lf 2214830101)) (node (lf 417831) (lf 1062947928685772826) (lf 417831) (lf 417831)) (node (lf 1567320846488993820) (lf 9445426601454356086804) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 9482770504547611443392))) (node (node (node (lf 2617319431) (lf 3375425) (lf 2617319431) (lf 2617319431)) (node (lf 1351717) (lf 8412490009113151242280) (lf 1351717) (lf 1351717)) (node (lf 4362592315) (lf 8707493781512778776584) (lf 4362592315) (lf 4362592315)) (node (lf 1639378441399517228) (lf 1071944679627030560) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 88520417992841) (lf 3285391) (lf 88520417992841) (lf 88520417992841)) (node (lf 828759099802173576) (lf 9150593976835685220424) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 126458200178888) (lf 5682236762817187397644) (lf 126458200178888) (lf 126458200178888)) (lf 1859795)) (node (node (lf 10330320810210796666888) (lf 131951865495580) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11215908654132681343016) (lf 98415686582284) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 117112149942421) (lf 81373390077966) (lf 117112149942421) (lf 117112149942421)) (lf 17249050861)) (node (node (lf 34636831121435) (lf 1080949682676662296) (lf 34636831121435) (lf 34636831121435)) (node (lf 2023591) (lf 1062937480976498720) (lf 2023591) (lf 2023591)) (node (lf 8657838113) (lf 7231916391796985692180) (lf 8657838113) (lf 8657838113)) (lf 3260681))) (node (node (node (lf 9740061028098481635332) (lf 3539273) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 99517413531813) (lf 9150593959243499175976) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819226783) (lf 6493920521460625080328) (lf 12819226783) (lf 12819226783)) (node (lf 69826438324327) (lf 11006509092) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 82814444134824463330082835) (lf 3219847) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1351139265060642852) (lf 9372063005305799114848) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 876623) (lf 8781316788803793485836) (lf 876623) (lf 876623)) (lf 16980549861)) (node (node (lf 12416393365) (lf 1116985076229275688) (lf 12416393365) (lf 12416393365)) (node (lf 132504104607913) (lf 16577052686) (lf 132504104607913) (lf 132504104607913)) (node (lf 16711950551) (lf 8781370833098833657870) (lf 16711950551) (lf 16711950551)) (lf 1148555360443678910)) (node (node (lf 855771900802187414) (lf 1080950782456741916) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12953526441) (lf 1062939679999754276) (lf 12953526441) (lf 12953526441)) (node (lf 15504007331) (lf 140747421515796) (lf 15504007331) (lf 15504007331)) (lf 3178773))))) (node (node (node (node (node (lf 90117) (lf 3408153) (lf 90117) (lf 90117)) (node (lf 18144022470681) (lf 7084306414808068325404) (lf 18144022470681) (lf 18144022470681)) (node (lf 16711622809) (lf 135801497845808) (lf 16711622809) (lf 16711622809)) (node (lf 59930162274341) (lf 7231844337501482516506) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 84122371432581) (lf 3293515) (lf 84122371432581) (lf 84122371432581)) (node (lf 125906229436549) (lf 1135039058768003112) (lf 125906229436549) (lf 125906229436549)) (node (lf 35738356162593) (lf 8781316786604770230280) (lf 35738356162593) (lf 35738356162593)) (node (lf 13503584176538449985582) (lf 140748495257636) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14161207443) (lf 3359103) (lf 14161207443) (lf 14161207443)) (node (lf 1417381) (lf 1135043461646352504) (lf 1417381) (lf 1417381)) (node (lf 1925325) (lf 7231817308207136849932) (lf 1925325) (lf 1925325)) (lf 16443416757)) (node (node (lf 6789122479188201341064) (lf 1008900884195442732) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8855301943827497320592) (lf 1112477078823108628) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15101239497) (lf 8781388847497343172622) (lf 15101239497) (lf 15101239497)) (lf 70927023808609))) (node (node (node (lf 1335431) (lf 3309861) (lf 1335431) (lf 1335431)) (node (lf 123705863954589) (lf 1080980469271134236) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953542837) (lf 1153057307447263300) (lf 12953542837) (lf 12953542837)) (node (lf 16040911075) (lf 107762474844186) (lf 16040911075) (lf 16040911075))) (node (node (lf 1206988891270258698) (lf 3244381) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 15503515811) (lf 1117024660526923820) (lf 15503515811) (lf 15503515811)) (node (lf 17248559289) (lf 8781370829800298774536) (lf 17248559289) (lf 17248559289)) (node (lf 140753663541484) (lf 1153029265336959044) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 117110136316053) (lf 1026907583170502686) (lf 117110136316053) (lf 117110136316053)) (node (lf 1433647) (lf 806241099449761800) (lf 1433647) (lf 1433647)) (node (lf 1958095) (lf 8781388846397831544844) (lf 1958095) (lf 1958095)) (lf 17249018041)) (node (node (lf 981886983952629915) (lf 1008911879311720512) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12416622757) (lf 720660606197432346) (lf 12416622757) (lf 12416622757)) (node (lf 14698569883) (lf 130851414065166) (lf 14698569883) (lf 14698569883)) (lf 141304224751857))) (node (node (node (lf 11074084997) (lf 3359031) (lf 11074084997) (lf 11074084997)) (node (lf 8264866511433774596240) (lf 8264979101420431556638) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12148121757) (lf 15972884590) (lf 12148121757) (lf 12148121757)) (node (lf 16846282987) (lf 8781388857392947822624) (lf 16846282987) (lf 16846282987))) (node (node (lf 96217938927759) (lf 3359083) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318121824421) (lf 1080973874617188416) (lf 97318121824421) (lf 97318121824421)) (node (lf 11953940559313576148996) (lf 8781532959386884407304) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 2056437)) (node (node (lf 14429659287) (lf 131951597060120) (lf 14429659287) (lf 14429659287)) (node (lf 12819226767) (lf 806229005090111500) (lf 12819226767) (lf 12819226767)) (node (lf 981902380739747986) (lf 1152998479011381260) (lf 981902380739747986) (lf 981902380739747986)) (lf 9372081034554964132026)) (node (node (lf 10805813403) (lf 1144037460319125600) (lf 10805813403) (lf 10805813403)) (node (lf 1564857) (lf 792721503333777440) (lf 1564857) (lf 1564857)) (node (lf 1576329145255379022) (lf 87970862596116) (lf 1576329145255379022) (lf 1576329145255379022)) (lf 3252619))) (node (node (node (lf 10134560903) (lf 3522881) (lf 10134560903) (lf 10134560903)) (node (lf 55528894341157) (lf 1080962877890134056) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341883) (lf 5903597689503081414664) (lf 8523341883) (lf 8523341883)) (node (lf 132507057823917) (lf 9445795903220870905888) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 97317584773261) (lf 3473779) (lf 97317584773261) (lf 97317584773261)) (node (lf 12550774947) (lf 1144046260170244168) (lf 12550774947) (lf 12550774947)) (node (lf 1646665) (lf 78074720927756) (lf 1646665) (lf 1646665)) (lf 8121131093)) (node (node (lf 88520954929301) (lf 1008893187614048286) (lf 88520954929301) (lf 88520954929301)) (node (lf 1369129474381414440) (lf 16577036300) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1098995421161226388) (lf 7231817309306648477710) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 8658083951)) (node (node (lf 2080595983) (lf 1080958478769815576) (lf 2080595983) (lf 2080595983)) (node (lf 3825639449) (lf 1112496871106445348) (lf 3825639449) (lf 3825639449)) (node (lf 17248821409) (lf 882786896194338836) (lf 17248821409) (lf 17248821409)) (lf 3260685)))) (node (node (node (node (lf 90119) (lf 3522841) (lf 90119) (lf 90119)) (node (lf 53328528793625) (lf 9297915703657241051164) (lf 53328528793625) (lf 53328528793625)) (node (lf 1414197357364863026) (lf 16577331248) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 125909316706469) (lf 7231862351899992031258) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 6198790635083801870468) (lf 3244369) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8412526037914533249156) (lf 9372080988917983051816) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 70922862469153) (lf 6493947543058389352456) (lf 70922862469153) (lf 70922862469153)) (node (lf 140203907735727) (lf 107763951239216) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46730922074131) (lf 3506559) (lf 46730922074131) (lf 46730922074131)) (node (lf 1941677) (lf 806221308240166920) (lf 1941677) (lf 1941677)) (node (lf 128657491869900) (lf 8781343810401557757964) (lf 128657491869900) (lf 128657491869900)) (lf 974951)) (node (node (lf 85231410240267290920763402) (lf 1135001673762045996) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 434227) (lf 81369229582356) (lf 434227) (lf 434227)) (node (lf 14295834777) (lf 8707655914397899292686) (lf 14295834777) (lf 14295834777)) (lf 70926889590849))) (node (node (node (lf 872488965) (lf 3457321) (lf 872488965) (lf 872488965)) (node (lf 123705863954577) (lf 9298167905236374257692) (lf 123705863954577) (lf 123705863954577)) (node (lf 12550840493) (lf 2023504) (lf 12550840493) (lf 12550840493)) (node (lf 1925227) (lf 1062934181703188506) (lf 1925227) (lf 1925227))) (node (node (lf 918820095555379332) (lf 3162463) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8486285992611741450374) (lf 1080987067548958766) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115288670369) (lf 90169080578056) (lf 106115288670369) (lf 106115288670369)) (node (lf 140753663541424) (lf 15838576720) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 7822230220957885309074) (lf 131952669949963) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11142328850567662002214) (lf 98415418146824) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1513262256791076936) (lf 96766418878476) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 8389615723)) (node (node (lf 18143888236565) (lf 1144019868133081152) (lf 18143888236565) (lf 18143888236565)) (node (lf 12148056213) (lf 792718204798894106) (lf 12148056213) (lf 12148056213)) (node (lf 6510256157) (lf 6051225691885624573972) (lf 6510256157) (lf 6510256157)) (lf 141303956250817))) (node (node (node (lf 13221601413) (lf 3506487) (lf 13221601413) (lf 13221601413)) (node (lf 8265006124671490523280) (lf 1080987066475216926) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 864793395117523100) (lf 5239505895649074839560) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 1941613) (lf 8707655924293503942688) (lf 1941613) (lf 1941613))) (node (node (lf 927828394321764486) (lf 3244397) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 97318121808009) (lf 9298167925027583557696) (lf 97318121808009) (lf 97318121808009)) (node (lf 954875284611965060) (lf 1152996279988125704) (lf 954875284611965060) (lf 954875284611965060)) (lf 2056439)) (node (node (lf 14429708439) (lf 783712106733486108) (lf 14429708439) (lf 14429708439)) (node (lf 131404458745999) (lf 806234502648332300) (lf 131404458745999) (lf 131404458745999)) (node (lf 7852433477) (lf 8781713105571002810380) (lf 7852433477) (lf 7852433477)) (lf 8389566573)) (node (node (lf 88521223348365) (lf 139654084034686) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564851) (lf 135800424103968) (lf 1564851) (lf 1564851)) (node (lf 12913288357932064948254) (lf 6493992585651732906004) (lf 12913288357932064948254) (lf 12913288357932064948254)) (lf 3547567))) (node (node (node (lf 11208351879) (lf 3227973) (lf 11208351879) (lf 11208351879)) (node (lf 88255274414891845003001860) (lf 9371810772940340330536) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575611) (lf 639585919246123016) (lf 12953575611) (lf 12953575611)) (node (lf 9298240007368016167116) (lf 8707655926492527198244) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 792721505079378060) (lf 3408249) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 128655344107682) (lf 1080987070233313366) (lf 128655344107682) (lf 128655344107682)) (node (lf 1477224663142137864) (lf 5903624713299868942348) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 7852564565)) (node (node (lf 10805780631) (lf 774711504548495400) (lf 10805780631) (lf 10805780631)) (node (lf 97318524493969) (lf 1153057303689166860) (lf 97318524493969) (lf 97318524493969)) (node (lf 1761431) (lf 8781343811501069385742) (lf 1761431) (lf 1761431)) (lf 141304358985967)) (node (node (lf 88521357615247) (lf 1080973871932833816) (lf 88521357615247) (lf 88521357615247)) (node (lf 8120705081) (lf 135800692539428) (lf 8120705081) (lf 8120705081)) (node (lf 7181475939) (lf 9445615752638705991700) (lf 7181475939) (lf 7181475939)) (lf 3211535)))) (node (node (node (node (lf 155659) (lf 3277083) (lf 155659) (lf 155659)) (node (lf 53330676293657) (lf 9371720694350722990108) (lf 53330676293657) (lf 53330676293657)) (node (lf 16845889723) (lf 107764152664132) (lf 16845889723) (lf 16845889723)) (node (lf 134705543946405) (lf 8781388854094412939290) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 7379454317793767399558) (lf 3391829) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 2751782947) (lf 1080969475228434476) (lf 2751782947) (lf 2751782947)) (node (lf 96718788228421268019740704) (lf 8707556831907562078216) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 9372026984762366017742) (lf 1062946276331094064) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 83417800140907063963435012) (lf 85771571191836) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 130304007577765) (lf 693629112828510216) (lf 130304007577765) (lf 130304007577765)) (node (lf 129756131000460) (lf 720652911562194956) (lf 129756131000460) (lf 129756131000460)) (lf 2023655)) (node (node (lf 10404224882845061103626) (lf 131953073455150) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1482931) (lf 9932529684) (lf 1482931) (lf 1482931)) (node (lf 16711950489) (lf 8707745986390446866446) (lf 16711950489) (lf 16711950489)) (lf 14167680482238421270592))) (node (node (node (lf 1409392645) (lf 3408175) (lf 1409392645) (lf 1409392645)) (node (lf 106113677893777) (lf 1135039057962696732) (lf 106113677893777) (lf 106113677893777)) (node (lf 16980074669) (lf 135805658841168) (lf 16980074669) (lf 16980074669)) (node (lf 7449960547) (lf 130852219371546) (lf 7449960547) (lf 7449960547))) (node (node (lf 1171471) (lf 3342687) (lf 1171471) (lf 1171471)) (node (lf 26940786663433) (lf 1080980470881746996) (lf 26940786663433) (lf 26940786663433)) (node (lf 9445602264933327044768) (lf 7231916385199915925512) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 958515) (lf 1153051255569743952) (lf 958515) (lf 958515))) (node (node (lf 1237015) (lf 1008911876090257472) (lf 1237015) (lf 1237015)) (node (lf 16040468655) (lf 12013600776) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 882782498147827724) (lf 1728595) (lf 1728595)) (lf 16980599019)) (node (node (lf 1946378261) (lf 131955623592020) (lf 1946378261) (lf 1946378261)) (node (lf 466995) (lf 135800021450778) (lf 466995) (lf 466995)) (node (lf 191321466372124) (lf 84672327663636) (lf 191321466372124) (lf 191321466372124)) (lf 9482770506747171700928))) (node (node (node (lf 1105927) (lf 3440955) (lf 1105927) (lf 1105927)) (node (lf 15235063971) (lf 1080989265498505246) (lf 15235063971) (lf 15235063971)) (node (lf 1135009372759752860) (lf 7231754255613330292744) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 68726792429613) (lf 8781532972581023940640) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 79724190736521) (lf 3162479) (lf 79724190736521) (lf 79724190736521)) (node (lf 828759099802173604) (lf 1135039060378615872) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 15503909065) (lf 8781713103371979554824) (lf 15503909065) (lf 15503909065)) (lf 2056419)) (node (node (lf 18143619768329) (lf 954848892573876252) (lf 18143619768329) (lf 18143619768329)) (node (lf 35737416622125) (lf 882803942651101196) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544308434414017740820) (lf 6493920524759159963662) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16980599021)) (node (node (lf 720662262378037388) (lf 6641530511643681980440) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1564823) (lf 16577200160) (lf 1564823) (lf 1564823)) (node (lf 794657) (lf 8707601874500905631764) (lf 794657) (lf 794657)) (lf 3178761))) (node (node (node (lf 1122313) (lf 3375433) (lf 1122313) (lf 1122313)) (node (lf 125905424130211) (lf 9298113868637915480104) (lf 125905424130211) (lf 125905424130211)) (node (lf 12819325103) (lf 5682263782215928414216) (lf 12819325103) (lf 12819325103)) (node (lf 9298226494919463764140) (lf 8707745998485074772004) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1812111379) (lf 3506553) (lf 1812111379) (lf 1812111379)) (node (lf 59926672416805) (lf 1135039062526099552) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490495625) (lf 666609716033650700) (lf 13490495625) (lf 13490495625)) (lf 16712114405)) (node (node (lf 10805780629) (lf 1008898685172187176) (lf 10805780629) (lf 10805780629)) (node (lf 132503030849681) (lf 98415820800014) (lf 132503030849681) (lf 132503030849681)) (node (lf 16711868629) (lf 720654011073822734) (lf 16711868629) (lf 16711868629)) (lf 9445881521099734106302)) (node (node (lf 87421577519247) (lf 1144046256949018648) (lf 87421577519247) (lf 87421577519247)) (node (lf 12416622761) (lf 16577232932) (lf 12416622761) (lf 12416622761)) (node (lf 15772459235) (lf 1153002877057892372) (lf 15772459235) (lf 15772459235)) (lf 3326223)))) (node (node (node (node (lf 1106053) (lf 3277089) (lf 1106053) (lf 1106053)) (node (lf 10625756967207516225560) (lf 9150395794262824747036) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12819325083) (lf 16577495108) (lf 12819325083) (lf 12819325083)) (node (lf 1099004218327990436) (lf 96767358402586) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 221195) (lf 3490135) (lf 221195) (lf 221195)) (node (lf 11745435815) (lf 1080987067414741036) (lf 11745435815) (lf 11745435815)) (node (lf 141300197744817) (lf 6493974564656153624584) (lf 141300197744817) (lf 141300197744817)) (node (lf 141303419363565) (lf 140749300564016) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 83418980840616371656237060) (lf 16107307019) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11611185293) (lf 1112477078017802248) (lf 11611185293) (lf 11611185293)) (node (lf 5436465167) (lf 6493992581253686394892) (lf 5436465167) (lf 5436465167)) (lf 1693419988264583224)) (node (node (lf 120409073885339) (lf 1116991673299042356) (lf 120409073885339) (lf 120409073885339)) (node (lf 1482805) (lf 1062947928283119636) (lf 1482805) (lf 1482805)) (node (lf 1117015867253227672) (lf 1062927584633421838) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 141304359002305))) (node (node (node (lf 4630683653) (lf 3309873) (lf 4630683653) (lf 4630683653)) (node (lf 123705863905425) (lf 9372080982320913285148) (lf 123705863905425) (lf 123705863905425)) (node (lf 16980123829) (lf 15838666860) (lf 16980123829) (lf 16980123829)) (node (lf 15906726115) (lf 7231862355198526914592) (lf 15906726115) (lf 15906726115))) (node (node (lf 9961593105864873598986) (lf 3457381) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 31339370061833) (lf 1144046258828066868) (lf 31339370061833) (lf 31339370061833)) (node (lf 1613893) (lf 8781442887394336833544) (lf 1613893) (lf 1613893)) (node (lf 811059) (lf 140753461313646) (lf 811059) (lf 811059))) (node (node (lf 5838725143) (lf 702645114417414168) (lf 5838725143) (lf 5838725143)) (node (lf 131404458762415) (lf 1112519958971924488) (lf 131404458762415) (lf 131404458762415)) (node (lf 14295916691) (lf 9445615748240659480588) (lf 14295916691) (lf 14295916691)) (lf 17114816731)) (node (node (lf 2214830093) (lf 1035951069262037088) (lf 2214830093) (lf 2214830093)) (node (lf 417815) (lf 1071955127940530202) (lf 417815) (lf 417815)) (node (lf 8523620439) (lf 6051252713483388846100) (lf 8523620439) (lf 8523620439)) (lf 9482761497348356702400))) (node (node (node (lf 1543626759) (lf 3408193) (lf 1543626759) (lf 1543626759)) (node (lf 55528088969251) (lf 1080958479843557416) (lf 55528088969251) (lf 55528088969251)) (node (lf 4362592303) (lf 8781280757807751200776) (lf 4362592303) (lf 4362592303)) (node (lf 1639378441399468076) (lf 1153009474127659040) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 97316511015049) (lf 3309935) (lf 97316511015049) (lf 97316511015049)) (node (lf 828759099802157192) (lf 9298167929425630068808) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 117661570236550) (lf 6051171644292049518604) (lf 117661570236550) (lf 117661570236550)) (lf 1859763)) (node (node (lf 10330428900450345598996) (lf 1116978479159509020) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11215908654132681343016) (lf 135799081926668) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16443416773) (lf 8707529813608332689422) (lf 16443416773) (lf 16443416773)) (lf 16980549869)) (node (node (lf 2214846491) (lf 8412426949922274918424) (lf 2214846491) (lf 2214846491)) (node (lf 2023575) (lf 1071955128343183392) (lf 2023575) (lf 2023575)) (node (lf 8657838161) (lf 792714903646765076) (lf 8657838161) (lf 8657838161)) (lf 3326217))) (node (node (node (lf 9740205143286557491204) (lf 3162443) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 125905692598437) (lf 9298167911833444024360) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325167) (lf 7231790284410349322248) (lf 17114325167) (lf 17114325167)) (node (lf 69826438324271) (lf 1062939679261327396) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10134659219) (lf 3391869) (lf 10134659219) (lf 10134659219)) (node (lf 11879686309) (lf 9372081019704308629600) (lf 11879686309) (lf 11879686309)) (node (lf 647179) (lf 9445399575458545303564) (lf 647179) (lf 647179)) (lf 16980549845)) (node (node (lf 101715631349897) (lf 1134999474738790440) (lf 101715631349897) (lf 101715631349897)) (node (lf 132503030800529) (lf 693635709898276884) (lf 132503030800529) (lf 132503030800529)) (node (lf 15101255833) (lf 7231862345302922264590) (lf 15101255833) (lf 15101255833)) (lf 2105473)) (node (node (lf 855771900802187406) (lf 9150296715071022415900) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 12953526425) (lf 1071955128611618852) (lf 12953526425) (lf 12953526425)) (node (lf 1053968771944571042) (lf 8781713109969049321492) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3227925))))) (node (node (node (node (node (lf 155653) (lf 3424537) (lf 155653) (lf 155653)) (node (lf 35736342749213) (lf 7822176177757792567324) (lf 35736342749213) (lf 35736342749213)) (node (lf 9150449853405299277976) (lf 11811577904) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 13134604257418382426148) (lf 87971265249306) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 92918464454789) (lf 3342667) (lf 92918464454789) (lf 92918464454789)) (node (lf 6641602578041397330052) (lf 1144046258022760488) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 70922862583857) (lf 9445399573259522048008) (lf 70922862583857) (lf 70922862583857)) (node (lf 13503584176538181550126) (lf 8781713118765142343716) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14161240211) (lf 3383707) (lf 14161240211) (lf 14161240211)) (node (lf 11611185293) (lf 1144050660901109880) (lf 11611185293) (lf 11611185293)) (node (lf 1794255) (lf 693631313797922828) (lf 1794255) (lf 1794255)) (lf 9298276040562678857908)) (node (node (lf 1269787) (lf 1026915282704957484) (lf 1269787) (lf 1269787)) (node (lf 8855301943827497287824) (lf 806234503185203220) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16711950549) (lf 7231916388498450808846) (lf 16711950549) (lf 16711950549)) (lf 70927023808577))) (node (node (node (lf 1335443) (lf 3375401) (lf 1335443) (lf 1335443)) (node (lf 88521357598865) (lf 8412724189696705167388) (lf 88521357598865) (lf 88521357598865)) (node (lf 12953542829) (lf 655411) (lf 12953542829) (lf 12953542829)) (node (lf 15504007335) (lf 8707745992987516633114) (lf 15504007335) (lf 15504007335))) (node (node (lf 9887652997285959254020) (lf 3277149) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11745419399) (lf 1135039059036438572) (lf 11745419399) (lf 11745419399)) (node (lf 12953460897) (lf 6493992579054663139336) (lf 12953460897) (lf 12953460897)) (node (lf 1153054011731837104) (lf 129755526299716) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 117108525670533) (lf 131951999082526) (lf 117108525670533) (lf 117108525670533)) (node (lf 61026184060943) (lf 1112485874110955528) (lf 61026184060943) (lf 61026184060943)) (node (lf 1695887) (lf 9445471633052583362572) (lf 1695887) (lf 1695887)) (lf 1153058410315284664)) (node (node (lf 981886983818403986) (lf 131954281414720) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12416622741) (lf 738675004706947098) (lf 12416622741) (lf 12416622741)) (node (lf 16846119067) (lf 140747018862606) (lf 16846119067) (lf 16846119067)) (lf 141304224751809))) (node (node (node (lf 13221568645) (lf 3408183) (lf 13221568645) (lf 13221568645)) (node (lf 8265006124671624773784) (lf 8412580075608140677150) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 16980025517) (lf 17180917811) (lf 16980025517) (lf 16980025517)) (node (lf 1958123) (lf 7231916398394055458848) (lf 1958123) (lf 1958123))) (node (node (lf 113810124972175) (lf 3391851) (lf 113810124972175) (lf 113810124972175)) (node (lf 92919941079177) (lf 1080980471687053376) (lf 92919941079177) (lf 92919941079177)) (node (lf 11953940565910645915652) (lf 9127460872) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 2007267)) (node (node (lf 10671546515) (lf 711654512695427100) (lf 10671546515) (lf 10671546515)) (node (lf 16040583343) (lf 1112473779751305228) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 129751768203276) (lf 1744981) (lf 1744981)) (lf 2072701)) (node (node (lf 86322065875085) (lf 131956697333860) (lf 86322065875085) (lf 86322065875085)) (node (lf 1515687) (lf 882803943993278496) (lf 1515687) (lf 1515687)) (node (lf 1576312651909808158) (lf 8707583860102396117012) (lf 1576312651909808158) (lf 1576312651909808158)) (lf 3326211))) (node (node (node (lf 11208302727) (lf 3547567) (lf 11208302727) (lf 11208302727)) (node (lf 88253503491431971867082756) (lf 8265006128515753967656) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228243487) (lf 6051171642093026263048) (lf 4228243487) (lf 4228243487)) (node (lf 139104396091597) (lf 7231916400593078714404) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 97317584773257) (lf 3539315) (lf 97317584773257) (lf 97317584773257)) (node (lf 102266259734690) (lf 1080987070099095636) (lf 102266259734690) (lf 102266259734690)) (node (lf 44535120437257) (lf 8707502790911056789516) (lf 44535120437257) (lf 44535120437257)) (lf 8121131061)) (node (node (lf 84122774184073) (lf 1026907586123563038) (lf 84122774184073) (lf 84122774184073)) (node (lf 97318524526761) (lf 1062947927746248716) (lf 97318524526761) (lf 97318524526761)) (node (lf 1761367) (lf 693632413309550606) (lf 1761367) (lf 1761367)) (lf 8523833455)) (node (node (lf 2080563215) (lf 1080966175351324696) (lf 2080563215) (lf 2080563215)) (node (lf 8120639541) (lf 90165322604580) (lf 8120639541) (lf 8120639541)) (node (lf 17181712544) (lf 107762072190996) (lf 17181712544) (lf 17181712544)) (lf 3293453)))) (node (node (node (node (lf 155655) (lf 3162395) (lf 155655) (lf 155655)) (node (lf 53330676293663) (lf 7822194192156302082076) (lf 53330676293663) (lf 53330676293663)) (node (lf 11585104751532957909018) (lf 1062946276330856496) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 134706081079493) (lf 738675006653104154) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 7379382255801213173892) (lf 3260753) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8412526040113556504708) (lf 8264925065921484406828) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11806208975238511067168) (lf 7231817306008113594376) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 132507191861423) (lf 8707746005082144538672) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 29139004497941) (lf 3539327) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906218125) (lf 666607515064238088) (lf 15906218125) (lf 15906218125)) (node (lf 15906480325) (lf 9445426597056309575692) (lf 15906480325) (lf 15906480325)) (lf 974935)) (node (node (lf 10404098780955983101962) (lf 1144008873016803372) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 483379) (lf 98416223453204) (lf 483379) (lf 483379)) (node (lf 16711852185) (lf 8781442890692871716878) (lf 16711852185) (lf 16711852185)) (lf 70926889394241))) (node (node (node (lf 1409359877) (lf 3522857) (lf 1409359877) (lf 1409359877)) (node (lf 123708011454623) (lf 9371954881531346681884) (lf 123708011454623) (lf 123708011454623)) (node (lf 12550840477) (lf 129754385449040) (lf 12550840477) (lf 12550840477)) (node (lf 7449976939) (lf 1071941381092147226) (lf 7449976939) (lf 7449976939))) (node (node (lf 918828891648401540) (lf 3211615) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1384489) (lf 1144046258425413678) (lf 1384489) (lf 1384489)) (node (lf 141300197695665) (lf 8707601867903835865096) (lf 141300197695665) (lf 141300197695665)) (node (lf 140753663525040) (lf 15972810832) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 7822230218758660702340) (lf 131952670171176) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879702695) (lf 74774777298952) (lf 11879702695) (lf 11879702695)) (node (lf 184723389923400) (lf 8707655913298387664908) (lf 184723389923400) (lf 184723389923400)) (lf 8389615675)) (node (node (lf 18143888236557) (lf 1008916277358231624) (lf 18143888236557) (lf 18143888236557)) (node (lf 16443154597) (lf 882803943590625306) (lf 16443154597) (lf 16443154597)) (node (lf 8389402653) (lf 6493947549655459119124) (lf 8389402653) (lf 8389402653)) (lf 141303956119745))) (node (node (node (lf 11074183301) (lf 3522871) (lf 11074183301) (lf 11074183301)) (node (lf 1335331) (lf 9150593953745941037086) (lf 1335331) (lf 1335331)) (node (lf 1135012671697354924) (lf 5460866824533992112136) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 68726792478821) (lf 8781442900588476366880) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 927837190414786694) (lf 3260781) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 101716168319113) (lf 9371954901322555981888) (lf 101716168319113) (lf 101716168319113)) (node (lf 1026932878649892996) (lf 129751499767816) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 2023651)) (node (node (lf 14429642887) (lf 810733704497758236) (lf 14429642887) (lf 14429642887)) (node (lf 8781505959783715618958) (lf 738667312688955404) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5704818709) (lf 5682263785514463297550) (lf 5704818709) (lf 5704818709)) (lf 14020102025499227619436)) (node (node (lf 10805813397) (lf 1135043455203901560) (lf 10805813397) (lf 10805813397)) (node (lf 1466535) (lf 10737836064) (lf 1466535) (lf 1466535)) (node (lf 1843297) (lf 7231862348601457147924) (lf 1843297) (lf 1843297)) (lf 3358983))) (node (node (node (lf 1171591) (lf 3260741) (lf 1171591) (lf 1171591)) (node (lf 88255274414894044026257412) (lf 8265042157312772997160) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575599) (lf 78074452492296) (lf 12953575599) (lf 12953575599)) (node (lf 9298240007368016167084) (lf 8781442902787499622436) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 792721505079378056) (lf 3424633) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 128655344124066) (lf 1144046261109768278) (lf 128655344124066) (lf 128655344124066)) (node (lf 180324806459400) (lf 6051198665889813790732) (lf 180324806459400) (lf 180324806459400)) (lf 7852564533)) (node (node (lf 10268893321) (lf 837761899331797032) (lf 10268893321) (lf 10268893321)) (node (lf 132503030849705) (lf 806234502782550030) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430134423) (lf 6051252710184853962766) (lf 14430134423) (lf 14430134423)) (lf 141304358887615)) (node (node (lf 105014166282395) (lf 1080987066072563736) (lf 105014166282395) (lf 105014166282395)) (node (lf 3825541145) (lf 11006271524) (lf 3825541145) (lf 3825541145)) (node (lf 6778806307) (lf 9932767252) (lf 6778806307) (lf 6778806307)) (lf 3244303)))) (node (node (node (node (lf 286739) (lf 3326235) (lf 286739) (lf 286739)) (node (lf 10625612834976808796184) (lf 8264925057125391384604) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1532059) (lf 135802840023108) (lf 1532059) (lf 1532059)) (node (lf 1099008066820260036) (lf 9445471640749164757018) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 7379454317793767399556) (lf 3359063) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3154452519) (lf 8265042159511796252716) (lf 3154452519) (lf 3154452519)) (node (lf 12953575601) (lf 8781343808202534502408) (lf 12953575601) (lf 12953575601)) (node (lf 8855513644349823500462) (lf 1071953475720052784) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 83418980732527781374738436) (lf 94567664025611) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879686285) (lf 806229004821676040) (lf 11879686285) (lf 11879686285)) (node (lf 1695823) (lf 87970325725196) (lf 1695823) (lf 1695823)) (lf 2023639)) (node (node (lf 102815008792731) (lf 864790094165835828) (lf 102815008792731) (lf 102815008792731)) (node (lf 1532083) (lf 12013699092) (lf 1532083) (lf 1532083)) (node (lf 16711753881) (lf 8781532962685419290638) (lf 16711753881) (lf 16711753881)) (lf 141304359002361))) (node (node (node (lf 2483134469) (lf 3457327) (lf 2483134469) (lf 2483134469)) (node (lf 123705863938193) (lf 1144046257217454108) (lf 123705863938193) (lf 123705863938193)) (node (lf 16980074653) (lf 140754065293392) (lf 16980074653) (lf 16980074653)) (node (lf 8255299691) (lf 140747824168986) (lf 8255299691) (lf 8255299691))) (node (node (lf 9961448981879698046982) (lf 3514795) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 31339370061861) (lf 1080987067951611956) (lf 31339370061861) (lf 31339370061861)) (node (lf 565315) (lf 792708306576998408) (lf 565315) (lf 565315)) (node (lf 1007715) (lf 1153052355081388112) (lf 1007715) (lf 1007715))) (node (node (lf 1677910035) (lf 131954280783936) (lf 1677910035) (lf 1677910035)) (node (lf 97318524477583) (lf 16577003528) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839167571) (lf 107761535320076) (lf 5839167571) (lf 5839167571)) (lf 16980599003)) (node (node (lf 1946378253) (lf 1008923973939626070) (lf 1946378253) (lf 1946378253)) (node (lf 466967) (lf 10335182874) (lf 466967) (lf 466967)) (node (lf 191323345518620) (lf 8707556838504631844884) (lf 191323345518620) (lf 191323345518620)) (lf 9482770506747171569856))) (node (node (node (lf 1006706695) (lf 3522875) (lf 1006706695) (lf 1006706695)) (node (lf 1368227) (lf 1144046257351671838) (lf 1368227) (lf 1368227)) (node (lf 1135012671294636188) (lf 630578719991365640) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 1639378441399517284) (lf 10738073632) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 88520417992845) (lf 3211631) (lf 88520417992845) (lf 88520417992845)) (node (lf 792726454291169416) (lf 1144046259633373248) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 15503794311) (lf 9445795890026731372552) (lf 15503794311) (lf 15503794311)) (lf 2056403)) (node (node (lf 18143619751945) (lf 1008892088102420508) (lf 18143619751945) (lf 18143619751945)) (node (lf 35737416622121) (lf 1112496869495832588) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916741) (lf 7231790287708884205582) (lf 14295916741) (lf 14295916741)) (lf 141304224719085)) (node (node (lf 1302559) (lf 7084252369413516525592) (lf 1302559) (lf 1302559)) (node (lf 2023615) (lf 1062937480237834272) (lf 2023615) (lf 2023615)) (node (lf 8657838161) (lf 8781388850795878055956) (lf 8657838161) (lf 8657838161)) (lf 3211529))) (node (node (node (lf 40134925950981) (lf 3457353) (lf 40134925950981) (lf 40134925950981)) (node (lf 125905692565667) (lf 8412724196293774934056) (lf 125905692565667) (lf 125905692565667)) (node (lf 12819325087) (lf 5903624711100845686792) (lf 12819325087) (lf 12819325087)) (node (lf 9298240007367613317292) (lf 8781532974780047196196) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1812127763) (lf 3539321) (lf 1812127763) (lf 1812127763)) (node (lf 59926672416781) (lf 1144046261780856928) (lf 59926672416781) (lf 59926672416781)) (node (lf 1646729) (lf 81373255860236) (lf 1646729) (lf 1646729)) (lf 16712114389)) (node (node (lf 101715094446217) (lf 1026913083681701928) (lf 101715094446217) (lf 101715094446217)) (node (lf 97318390276241) (lf 9529876494) (lf 97318390276241) (lf 97318390276241)) (node (lf 14430150809) (lf 87970459942926) (lf 14430150809) (lf 14430150809)) (lf 1153061709118619838)) (node (node (lf 105014032031887) (lf 8264852999531353325596) (lf 105014032031887) (lf 105014032031887)) (node (lf 12416622745) (lf 1062939679261089828) (lf 12416622745) (lf 12416622745)) (node (lf 15369789603) (lf 129752305074196) (lf 15369789603) (lf 15369789603)) (lf 3358995)))) (node (node (node (node (lf 1204357) (lf 3326241) (lf 1204357) (lf 1204357)) (node (lf 10625756967207516209176) (lf 8265006121918684200988) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 16845889723) (lf 1062957276212330564) (lf 16845889723) (lf 16845889723)) (node (lf 1099008066820014244) (lf 8707655920994969059354) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1155085) (lf 3539287) (lf 1155085) (lf 1155085)) (node (lf 11342766215) (lf 9298167914032467279916) (lf 11342766215) (lf 11342766215)) (node (lf 141300197744801) (lf 720650712538939400) (lf 141300197744801) (lf 141300197744801)) (node (lf 132507192107185) (lf 13153992772) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 86321931657363) (lf 16107307075) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906218149) (lf 738665109102297096) (lf 15906218149) (lf 15906218149)) (node (lf 909391) (lf 7231862344203410636812) (lf 909391) (lf 909391)) (lf 1693423836756623416)) (node (node (lf 102815008776339) (lf 1144013271063314484) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363716797751741530148) (lf 1062930883906732052) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1117010369560772760) (lf 1071934784022380558) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 141304358969537))) (node (node (node (lf 4630814725) (lf 3375413) (lf 4630814725) (lf 4630814725)) (node (lf 123708011454617) (lf 8486258965512056012830) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953428125) (lf 16577822828) (lf 12953428125) (lf 12953428125)) (node (lf 16846266603) (lf 738678305187987488) (lf 16846266603) (lf 16846266603))) (node (node (lf 81605370723245044522893318) (lf 3457383) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 10920724719606218145828) (lf 1080973874214535226) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 55531042054213) (lf 882780299124572168) (lf 55531042054213) (lf 55531042054213)) (lf 679987)) (node (node (lf 10268893331) (lf 756688309945958424) (lf 10268893331) (lf 10268893331)) (node (lf 131403519221903) (lf 806222408020246540) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698602707) (lf 9395896332) (lf 14698602707) (lf 14698602707)) (lf 17114816699)) (node (node (lf 1946329101) (lf 131956428898400) (lf 1946329101) (lf 1946329101)) (node (lf 516119) (lf 738678303241830432) (lf 516119) (lf 516119)) (node (lf 6510272543) (lf 6493974571253223391252) (lf 6510272543) (lf 6510272543)) (lf 3162371))) (node (node (node (lf 2617368583) (lf 3440961) (lf 2617368583) (lf 2617368583)) (node (lf 29140078370853) (lf 9297933724652820332584) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592287) (lf 9445363544462503018504) (lf 4362592287) (lf 4362592287)) (node (lf 139104127639781) (lf 129753110380576) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 97317584773263) (lf 3482023) (lf 97317584773263) (lf 97317584773263)) (node (lf 11745468579) (lf 9371954905720602493000) (lf 11745468579) (lf 11745468579)) (node (lf 126457663258758) (lf 6493893502061884063756) (lf 126457663258758) (lf 126457663258758)) (lf 9224480056518695862450)) (node (node (lf 10330428896601853558792) (lf 1134992877669023772) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1369121227842879528) (lf 9395658764) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14295802005) (lf 8781316789903305113614) (lf 14295802005) (lf 14295802005)) (lf 1153060609606975724)) (node (node (lf 18144022421519) (lf 6346436649659320827928) (lf 18144022421519) (lf 18144022421519)) (node (lf 9076653869361316282518) (lf 1071944680231256096) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6510223393) (lf 96766955749396) (lf 6510223393) (lf 6510223393)) (lf 3178765))) (node (node (node (lf 9740205152082650513412) (lf 3195211) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 125906229469349) (lf 9371954888128416448552) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325151) (lf 666607517010395144) (lf 17114325151) (lf 17114325151)) (node (lf 13503584176538450182222) (lf 1071946878650286116) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10403094675) (lf 3416479) (lf 10403094675) (lf 10403094675)) (node (lf 1450157) (lf 1117024664285020260) (lf 1450157) (lf 1450157)) (node (lf 1486246156383567882) (lf 5903651734897633214476) (lf 1486246156383567882) (lf 1486246156383567882)) (lf 16980549813)) (node (node (lf 10805780617) (lf 837764098355052588) (lf 10805780617) (lf 10805780617)) (node (lf 7084346957107568115856) (lf 806229005626982420) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 16711868617) (lf 738668409583337486) (lf 16711868617) (lf 16711868617)) (lf 70927023841401)) (node (node (lf 855771900802154638) (lf 9371657643955939688476) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 16711688377) (lf 1071946879254511652) (lf 16711688377) (lf 16711688377)) (node (lf 1876069) (lf 9445795896623801139220) (lf 1876069) (lf 1876069)) (lf 3277077))))) (node (node (node (node (node (lf 286725) (lf 3473689) (lf 286725) (lf 286725)) (node (lf 53328528793629) (lf 8264898035527627112476) (lf 53328528793629) (lf 53328528793629)) (node (lf 1531963) (lf 12013928496) (lf 1531963) (lf 1531963)) (node (lf 130307497681093) (lf 8707583863400931000346) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 92919001391241) (lf 3178833) (lf 92919001391241) (lf 92919001391241)) (node (lf 8412526040113757855906) (lf 9298275998224501112872) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 70922862583841) (lf 5903651732698609958920) (lf 70922862583841) (lf 70922862583841)) (node (lf 140203907735783) (lf 9445795905419894161444) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7748434236364146507923) (lf 3408255) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15906218149) (lf 1144052859924365436) (lf 15906218149) (lf 15906218149)) (node (lf 1925327) (lf 84671790792716) (lf 1925327) (lf 1925327)) (lf 991351)) (node (node (lf 32437673631771) (lf 131952939237420) (lf 32437673631771) (lf 32437673631771)) (node (lf 8855301943827363070096) (lf 792714901700608020) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 15101239449) (lf 792711605111881742) (lf 15101239449) (lf 15101239449)) (lf 70927023611969))) (node (node (node (lf 89070240841860) (lf 3408169) (lf 89070240841860) (lf 89070240841860)) (node (lf 106113677910169) (lf 1080987066340999196) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953542813) (lf 1466448) (lf 12953542813) (lf 12953542813)) (node (lf 16040911015) (lf 8781532969282489057306) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293082253) (lf 3293533) (lf 95118293082253) (lf 95118293082253)) (node (lf 15503581351) (lf 1144046258291195948) (lf 15503581351) (lf 15503581351)) (node (lf 17248559281) (lf 7231862342004387381256) (lf 17248559281) (lf 17248559281)) (node (lf 132507124990128) (lf 130855037943876) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 6641530511650192507012) (lf 774711497837576203) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 61026049777679) (lf 882803942382665736) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040714383) (lf 7231916387398939181068) (lf 16040714383) (lf 16040714383)) (lf 2056315)) (node (node (lf 981886983952621714) (lf 1116998270368809024) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 101716973625493) (lf 806234503587856410) (lf 101716973625493) (lf 101716973625493)) (node (lf 137453652033690) (lf 8781713106670514438158) (lf 137453652033690) (lf 137453652033690)) (lf 141304224686305))) (node (node (node (lf 10000375941) (lf 3424567) (lf 10000375941) (lf 10000375941)) (node (lf 8265006124671624773776) (lf 1080973872335487006) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 16980025501) (lf 1071986465699643500) (lf 16980025501) (lf 16980025501)) (node (lf 1925347) (lf 792721500716531744) (lf 1925347) (lf 1925347))) (node (node (lf 113811198713999) (lf 3178861) (lf 113811198713999) (lf 113811198713999)) (node (lf 97318121824393) (lf 1080987068756918336) (lf 97318121824393) (lf 97318121824393)) (node (lf 125908377247941) (lf 1062924286098538504) (lf 125908377247941) (lf 125908377247941)) (lf 2007251)) (node (node (lf 14429642899) (lf 756690508969213980) (lf 14429642899) (lf 14429642899)) (node (lf 16040452239) (lf 806232303625043980) (lf 16040452239) (lf 16040452239)) (node (lf 5704933445) (lf 130851279847436) (lf 5704933445) (lf 5704933445)) (lf 8389615725)) (node (node (lf 10537361557) (lf 136355549151352) (lf 10537361557) (lf 10537361557)) (node (lf 1515671) (lf 87966299349024) (lf 1515671) (lf 1515671)) (node (lf 1576329145255378974) (lf 8781370836397368541204) (lf 1576329145255378974) (lf 1576329145255378974)) (lf 3416479))) (node (node (node (lf 1122439) (lf 3178821) (lf 1122439) (lf 1122439)) (node (lf 88255274414894044227608610) (lf 1080969474959999016) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8523341871) (lf 6493893499862860808200) (lf 8523341871) (lf 8523341871)) (node (lf 139104127590605) (lf 792723699739787300) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 720655664502898824) (lf 3252619) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 128654538801314) (lf 1135039061720793172) (lf 128654538801314) (lf 128654538801314)) (node (lf 180325276262468) (lf 8781289767206029213708) (lf 180325276262468) (lf 180325276262468)) (lf 8389566565)) (node (node (lf 10268893333) (lf 131951999713310) (lf 10268893333) (lf 10268893333)) (node (lf 97318524526737) (lf 1071955127001006092) (lf 97318524526737) (lf 97318524526737)) (node (lf 1540295949585891350) (lf 84671925010446) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 8523735103)) (node (node (lf 4228112399) (lf 8265006119719660945432) (lf 4228112399) (lf 4228112399)) (node (lf 4362543145) (lf 98417297195044) (lf 4362543145) (lf 4362543145)) (node (lf 1859683) (lf 8707745989688981749780) (lf 1859683) (lf 1859683)) (lf 3326221)))) (node (node (node (node (lf 286727) (lf 3195163) (lf 286727) (lf 286727)) (node (lf 35736342732825) (lf 8412490002516081475612) (lf 35736342732825) (lf 35736342732825)) (node (lf 1564859) (lf 1062946277069520944) (lf 1564859) (lf 1564859)) (node (lf 134706081079461) (lf 90170288537626) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 7379454313395251101828) (lf 3293521) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8412526040113757855876) (lf 1080962878158569516) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 11806492703664705568816) (lf 693629114774667272) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 131407411994799) (lf 8781532981377116962864) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 46731190542357) (lf 3309953) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686309) (lf 806225706286743560) (lf 11879686309) (lf 11879686309)) (node (lf 13758931085) (lf 6051252709085342334988) (lf 13758931085) (lf 13758931085)) (lf 2040055)) (node (node (lf 10404224882845128286218) (lf 864786795630952494) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 417827) (lf 81371847065620) (lf 417827) (lf 417827)) (node (lf 16711950537) (lf 882783597659455502) (lf 16711950537) (lf 16711950537)) (lf 70926620958785))) (node (node (node (lf 2483101701) (lf 3457325) (lf 2483101701) (lf 2483101701)) (node (lf 88521223381137) (lf 1080989265364287516) (lf 88521223381137) (lf 88521223381137)) (node (lf 16980074677) (lf 135805524607056) (lf 16980074677) (lf 16980074677)) (node (lf 7315742819) (lf 1153006175592775706) (lf 7315742819) (lf 7315742819))) (node (node (lf 918828892453732493) (lf 3277151) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 26940786663461) (lf 1080969475765305396) (lf 26940786663461) (lf 26940786663461)) (node (lf 141300197695649) (lf 8781388844198808289288) (lf 141300197695649) (lf 141300197695649)) (node (lf 1007733) (lf 17180917840) (lf 1007733) (lf 1007733))) (node (node (lf 7822230220957683957892) (lf 131952938418187) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819243183) (lf 135798813491208) (lf 12819243183) (lf 12819243183)) (node (lf 184724396580942) (lf 8781442889593360089100) (lf 184724396580942) (lf 184724396580942)) (lf 8523833403)) (node (node (lf 2214830107) (lf 131954818285640) (lf 2214830107) (lf 2214830107)) (node (lf 16443154581) (lf 84667764465690) (lf 16443154581) (lf 16443154581)) (node (lf 8389304349) (lf 7231817312605183361044) (lf 8389304349) (lf 8389304349)) (lf 141303419248833))) (node (node (node (lf 13221666949) (lf 3359035) (lf 13221666949) (lf 13221666949)) (node (lf 11208532131) (lf 9298167906335885885470) (lf 11208532131) (lf 11208532131)) (node (lf 1135012671697354908) (lf 5682227753418909384712) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 59930565189677) (lf 882793493264105504) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 927837191354318991) (lf 3309933) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 101716705222793) (lf 1080989267780206656) (lf 101716705222793) (lf 101716705222793)) (node (lf 1026937276696404100) (lf 130851011411976) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 2023635)) (node (node (lf 7895918115861830975622) (lf 837755302262030364) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1450033) (lf 792710503654096908) (lf 1450033) (lf 1450033)) (node (lf 7852433429) (lf 5903624714399380570126) (lf 7852433429) (lf 7852433429)) (lf 141304224768237)) (node (node (lf 10805813389) (lf 1144050654458658936) (lf 10805813389) (lf 10805813389)) (node (lf 1466519) (lf 12013797408) (lf 1466519) (lf 1466519)) (node (lf 794705) (lf 738671708118220820) (lf 794705) (lf 794705)) (lf 3383707))) (node (node (node (lf 1237127) (lf 3293509) (lf 1237127) (lf 1237127)) (node (lf 88255274414894044227608580) (lf 1080973873006575656) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12953575583) (lf 8707502788712033533960) (lf 12953575583) (lf 12953575583)) (node (lf 8855504637150434525356) (lf 882795692287361060) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 792721505079361672) (lf 3449251) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1417261) (lf 1080989269927690336) (lf 1417261) (lf 1417261)) (node (lf 1477224663142137864) (lf 6493920523659648335884) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 7852433461)) (node (node (lf 88520954912905) (lf 864783497096069160) (lf 88520954912905) (lf 88520954912905)) (node (lf 106114751783057) (lf 882783596854009870) (lf 106114751783057) (lf 106114751783057)) (node (lf 15101255893) (lf 6493974567954688507918) (lf 15101255893) (lf 15101255893)) (lf 140204578824383)) (node (node (lf 88521357582479) (lf 1080989265095852056) (lf 88521357582479) (lf 88521357582479)) (node (lf 8120639529) (lf 12013830180) (lf 8120639529) (lf 8120639529)) (node (lf 7181492323) (lf 1062930883168305172) (lf 7181492323) (lf 7181492323)) (lf 3260687)))) (node (node (node (node (lf 548883) (lf 3178785) (lf 548883) (lf 548883)) (node (lf 10625756950164884652056) (lf 1080959578549895196) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 2056379) (lf 13153894451) (lf 2056379) (lf 2056379)) (node (lf 1099008066820260004) (lf 7231916395095520575514) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 106507) (lf 3424599) (lf 106507) (lf 106507)) (node (lf 6912548903) (lf 1080973873275011116) (lf 6912548903) (lf 6912548903)) (node (lf 12953575585) (lf 9445426594857286320136) (lf 12953575585) (lf 12953575585)) (node (lf 9372026984762365821102) (lf 129754184122416) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 83418980840616371656237074) (lf 94567664214060) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 15906250925) (lf 720650710592782344) (lf 15906250925) (lf 15906250925)) (node (lf 663631) (lf 8707583855704349605900) (lf 663631) (lf 663631)) (lf 2039929)) (node (node (lf 120407194837147) (lf 1008905282241953844) (lf 120407194837147) (lf 120407194837147)) (node (lf 1466531) (lf 9933086740) (lf 1466531) (lf 1466531)) (node (lf 1117015867253227720) (lf 9445615749340171108366) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 141304359002353))) (node (node (node (lf 4630618117) (lf 3178801) (lf 4630618117) (lf 4630618117)) (node (lf 123708011454621) (lf 9298275991627431346204) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953493677) (lf 15838576691) (lf 12953493677) (lf 12953493677)) (node (lf 13355992209000642732130) (lf 8781713113267584204826) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 9961593097067773902854) (lf 3375461) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 26940786647049) (lf 1080989266974900276) (lf 26940786647049) (lf 26940786647049)) (node (lf 680003) (lf 96766150443016) (lf 680003) (lf 680003)) (node (lf 1007699) (lf 130857722298476) (lf 1007699) (lf 1007699))) (node (node (lf 2080579607) (lf 131956428505099) (lf 2080579607) (lf 2080579607)) (node (lf 131403519221927) (lf 1062947927477813256) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430150867) (lf 8707745985290935238668) (lf 14430150867) (lf 14430150867)) (lf 16980598971)) (node (node (lf 18143888187405) (lf 131955757809750) (lf 18143888187405) (lf 18143888187405)) (node (lf 516147) (lf 12013748250) (lf 516147) (lf 516147)) (node (lf 191323345420316) (lf 8781343814799604269076) (lf 191323345420316) (lf 191323345420316)) (lf 9482770506746634698944))) (node (node (node (lf 1543577607) (lf 3350935) (lf 1543577607) (lf 1543577607)) (node (lf 1859747) (lf 8264916056523206393896) (lf 1859747) (lf 1859747)) (node (lf 1564735) (lf 76974940848136) (lf 1564735) (lf 1564735)) (node (lf 1639370194860933164) (lf 1062937480238071840) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 97316511015053) (lf 3260783) (lf 97316511015053) (lf 97316511015053)) (node (lf 828755251310133384) (lf 1080987069293789256) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15503908999) (lf 5460875833932270125068) (lf 15503908999) (lf 15503908999)) (lf 2056371)) (node (node (lf 31338296188937) (lf 1026906486611935260) (lf 31338296188937) (lf 31338296188937)) (node (lf 35737416605737) (lf 76971183071244) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916693) (lf 666610815545278478) (lf 14295916693) (lf 14295916693)) (lf 17249050869)) (node (node (lf 18144022454287) (lf 8264843990133075312664) (lf 18144022454287) (lf 18144022454287)) (node (lf 1368215) (lf 1062947929088426016) (lf 1368215) (lf 1368215)) (node (lf 6510223393) (lf 9445471637450629873684) (lf 6510223393) (lf 6510223393)) (lf 3227913))) (node (node (node (lf 40134926082057) (lf 3490121) (lf 40134926082057) (lf 40134926082057)) (node (lf 125906229436579) (lf 1080987067146305576) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114325179) (lf 6051198663690790535176) (lf 17114325179) (lf 17114325179)) (node (lf 1957999) (lf 9445615761434799013924) (lf 1957999) (lf 1957999))) (node (node (lf 5570256915) (lf 3187075) (lf 5570256915) (lf 5570256915)) (node (lf 59926403915789) (lf 9298276029010826690656) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490495625) (lf 8707529812508821061644) (lf 13490495625) (lf 13490495625)) (lf 16712114357)) (node (node (lf 10268876937) (lf 131952670801960) (lf 10268876937) (lf 10268876937)) (node (lf 132503030833321) (lf 12013649934) (lf 132503030833321) (lf 132503030833321)) (node (lf 15101255881) (lf 8707583856803861233678) (lf 15101255881) (lf 15101255881)) (lf 1153061708850118846)) (node (node (lf 720663361889681550) (lf 8412426952121298173980) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 16711622837) (lf 1062947929356861476) (lf 16711622837) (lf 16711622837)) (node (lf 15772475619) (lf 130851816718356) (lf 15772475619) (lf 15772475619)) (lf 3391763)))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 1335429) (lf 1335429)) (node (lf 88521357631633) (lf 1080969474154692636) (lf 88521357631633) (lf 88521357631633)) (node (lf 138001528610971) (lf 1071964475467087940) (lf 138001528610971) (lf 138001528610971)) (node (lf 1892455) (lf 8781442897289941483546) (lf 1892455) (lf 1892455))) (node (node (lf 1206980094170578948) (lf 3178845) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 15503532199) (lf 9371954890327439704108) (lf 15503532199) (lf 15503532199)) (node (lf 12953526449) (lf 87970057289736) (lf 12953526449) (lf 12953526449)) (node (lf 141303419363505) (lf 1062957271447371844) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 117108525670547) (lf 1008892084880637963) (lf 117108525670547) (lf 117108525670547)) (node (lf 130303739076749) (lf 806234502379896840) (lf 130303739076749) (lf 130303739076749)) (node (lf 647183) (lf 738667310071709708) (lf 647183) (lf 647183)) (lf 17249018101)) (node (node (lf 837756402579759250) (lf 131953878761530) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363716797751741530132) (lf 1112518860265586708) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1117015867253129368) (lf 1152999578523009038) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 141304358904033))) (node (node (node (lf 9463472261) (lf 3391797) (lf 9463472261) (lf 9463472261)) (node (lf 123708011454609) (lf 9371702681051725103134) (lf 123708011454609) (lf 123708011454609)) (node (lf 16980123821) (lf 15972810803) (lf 16980123821) (lf 16980123821)) (node (lf 1941739) (lf 90170691190816) (lf 1941739) (lf 1941739))) (node (node (lf 87420906365063) (lf 3506535) (lf 87420906365063) (lf 87420906365063)) (node (lf 10920724715757726105608) (lf 1080987068354265146) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 11953940565910847266882) (lf 107761266884616) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 111830139851395718072385586)) (node (node (lf 10671562903) (lf 864774701003046936) (lf 10671562903) (lf 10671562903)) (node (lf 11745419407) (lf 806225706555179020) (lf 11745419407) (lf 11745419407)) (node (lf 14430134419) (lf 1062926485121794060) (lf 14430134419) (lf 14430134419)) (lf 16846250171)) (node (node (lf 88521223397525) (lf 1117015862554853472) (lf 88521223397525) (lf 88521223397525)) (node (lf 93696104730989123072213014) (lf 738678307805233184) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8523620383) (lf 7231844334202947633172) (lf 8523620383) (lf 8523620383)) (lf 3195139))) (node (node (node (lf 9666265043505212620807) (lf 3473729) (lf 9666265043505212620807) (lf 9666265043505212620807)) (node (lf 55528357437477) (lf 8264925063722461151272) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523358271) (lf 5460875831733246869512) (lf 8523358271) (lf 8523358271)) (node (lf 139104396091621) (lf 130852622024736) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 88520417976457) (lf 3359091) (lf 88520417976457) (lf 88520417976457)) (node (lf 12550791341) (lf 1117024662405972040) (lf 12550791341) (lf 12550791341)) (node (lf 126458200129670) (lf 7231763265011608305676) (lf 126458200129670) (lf 126458200129670)) (lf 8389599349)) (node (node (lf 10330428900450345598984) (lf 1144000076923781148) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1369129474381430828) (lf 12013633548) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16443416725) (lf 6051225688587089690638) (lf 16443416725) (lf 16443416725)) (lf 2089087)) (node (node (lf 34636831121423) (lf 1080956279746527256) (lf 34636831121423) (lf 34636831121423)) (node (lf 1515577) (lf 792723702357032996) (lf 1515577) (lf 1515577)) (node (lf 8657838113) (lf 8707655917696434176020) (lf 8657838113) (lf 8657838113)) (lf 3195149))) (node (node (node (lf 9740205152083657170950) (lf 3244363) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 125905424130181) (lf 1080989266169593896) (lf 125905424130181) (lf 125905424130181)) (node (lf 9371810785588751483038) (lf 81372987424776) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 13503584176538450182190) (lf 129753378816036) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 14161191059) (lf 3441021) (lf 14161191059) (lf 14161191059)) (node (lf 11879686285) (lf 1135039062794535012) (lf 11879686285) (lf 11879686285)) (node (lf 1695949) (lf 6051225687487578062860) (lf 1695949) (lf 1695949)) (lf 16443547861)) (node (node (lf 12416458905) (lf 864785696119324716) (lf 12416458905) (lf 12416458905)) (node (lf 8855301943827497320616) (lf 1112473780288176148) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14430052505) (lf 90169483231246) (lf 14430052505) (lf 14430052505)) (lf 70927023841377)) (node (node (lf 855771350710796430) (lf 6346436651858344083484) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12416524441) (lf 1112496871911751728) (lf 12416524441) (lf 12416524441)) (node (lf 59930162520133) (lf 6051252716781923729434) (lf 59930162520133) (lf 59930162520133)) (lf 3326229))))))
set_option maxRecDepth 524288 in
private def p39727 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x415601f80aa8fb7215c3ed40958baa14ba049c0930036025276dc64506660b9a147c3bf0d7e3b6c4224287851e007c143505380d60d2406650518a72169a827c1f307b921361df88651099203e47c880ea09b0c147ef504b804a04b2803c647200d3d1e1ee806b067e0342450c5b5043a3d1c45050498faa1f7e47c87dea08f014426648a5914a236443650458e761dd2543ca8714f61e0c54550439bea1534752504186860f7281fc76d06961a5a81ec3471d8940ee4d589a30f06269a81cc5df0b6940de1a3864505cd2036406811511ee1fe281ac6490db940ce0be8248a0630c14785502f860a40b612882eaa0571914174502580364092814c5370db9238647086bea04f008c144502580460a12809c3470c8a404a811c1d51fc523267f588888103232447c888880ff0204000807ea0431f8c40d821c823304643fdc8e70ff5407e40688f710cd225e4778896a03b192432386dc842b085480dc80d11ee205a80cc06101a6033280bc3471fd1207642b881ca02b142c320c6430c821b72809c2ed00460342808c5730f69403e02284f70999403601182eca01717f41cd828ca0130544094500784ae0bb2802c40705d13fb60248feca0071914800c3051e413ffe12882e49ffb09441424f7583823dd40554ffb8ba216d27fcc39b04dd3fde1d3812c9eeb14040d044fb89f63dd27fac16f01193fce00e81a49fe301247f2c2511fc93fbe2a2812c8fcf215c3f34fed860a02c240dc8d910353fae47c88a09fd3191434b4fe78c8a142a7f2c30505093f8e0678fe181a201840774fdf868e3f763228f209fb7018406980ca9fb3018406c80ca9faf101c7eac64505d93f4e01580a09fa320ec4474fcf89f23ec27e6c503067e09541734fcb84a2009a7e4c3cd0db618a27e3c2cd01213f1606e8fc3867a03327e0c02b00f93efe0d68f9701e63dc2409c8d910253ef612882ec9f7701b426d4fb9808a02423a8c7510eae1b727dbc06709e6137242cc85909213ed61818fb384a20a227d8cfa701413ebe0b98fad8aba04a27d5c1730aba03f40278128893b127425783dc9f530e641cb80269f4f3b2432c4fa5883a1d0a7d1c2ad01213e861a380cc907722c441d4f9f83d606827cec29b01a13e6e45485b29edb00dc7b64f998a2202c27cbc097006606dc04f4f9583de07c41ee4f938bba14c2467c8b1119d3e4628780b09f1f01442674f398e2211dc79c47758e221dd27c6c04509ee133a7c5c40105b11fa63f488f70fa53e261e383c303fd3e1e1eb83d103fd221644284fc9f0b21a44444f83806e3e060508f7f8a563df63f3885711211f5e47387d68f4323e4464440d88e21e842594187871a061c2064f7b871a103242cc8591207241448147258e1e10043924f7983c606327bbc3d309653dd6079818c9ee73dac050486991f221a27b8c18d1edf3b343ee4f6d813e13047b5c7e710ae21c2480c8ab11ee221a431c86310ca24027b4c1770119213e482884e9ecf0dec0754f65836a36ba643c1b5190d3d8e1f982d8907f06b46db47c78f8e20fc1cf4f61827614d42b34f5f8e1e1c927aec17d01193cc63878f309eb705f41224f5988de12ca7a5c70707ca3d2a7abc173024d3d5638784011e613d4e23d86949db30af41df8ed910493d4637e83b0873f0e2c1cf4f4f8e221cc43b8489391fa224a701c1b31c0521463e38851081520ae1f78707105523b642e88ef11d93d363e488f290570b0438d882b11ba23c27a5c71b073a07ee79d88ea83ef07dc1e981fa99fb06cc67e4f49842e1f7c7a3c8f910311f2e3e588629e8b17c430a4f43891a3cce799815e900b23bc4024f41992206d462b48bd91ba22f246fc70f0dee0fdc39247cf8f9e237c35f4f3f912a200279ec8031e7723f441f4f398e7a1dd2421c7cf10860efa414c85d11de20a279bc15b1e6b0efc76c88009e672014477885c9e631bc43924da9837636a2797c701076120260be80908f931f244044f2d872a1c4439e86dc87630e4c1d84f2b82ee0242794c72d08153c9e12f82bc912b241444a4f258e621dca791c63f1e4309441734f1f849e0aaa3fec8d90ff9187636986168bf30efc76c885885471c4c15185f90c51186630c86c50c393c761e183d105ad3c6e5688b030f022c1278cc0fd03413c5e02580aa9e2b1bfc30a4f1387fe0b62788c1cb1e1f011c05544ad895a126c1ee4f0d863e144402480ac9197232c435c8e710d53b060258ec09e17012c28780ac9e130fe41ff8248906b0c4405642db91ba20d216ac2d5078a0b6a783c2a70be218a2782c03505e20284781c35d1e031f7c47c88389dff032c066808f011a052c23c83ff1d8d3bf619986948f8702843f087c310d6130a77dc5b51df31f8c77bc8d911493bd625a8603007a130a779c6390a153bc612b86dc9ddf0c343374eed82de049a775c86f104722c44114ee9882207b40cf4ee7864a02e2772c29905a5208601a88210143025c05040b9813202e2771c33101993b86047808d1dbf0ffc1694edd87f612ca76dc8fd11c13b6648288429daf0b2c0474ed582aa085a769c7dd1da323dc3f44ecf82d20f72766c8f710193b2e40788f90fd53b2646788b10fc9208613487e111ce20821dec3b5077a1242205c38d08153b1e389829f07b93b1629380d09d8709cc13f80269d83143c2664ebf853e18a275ec06f09c1) (ReplayFast.packedGroup 6 0x49c1388026a2e7049c3818128a2e303642938fc91f2a3f628b7c0d922db01847d0c5271f413f162938fc4a2d702848b4cf6b0985459e3f587df0141459631e91638c761b728b0c0f3036221928afc2570c353fe62a284bd1ff204aa8aec7e71109456e31e863b21ed45661a382eca2af212445651558a1a142a8a9c5a5084206928a8c51f2025453e156807c9f5b013c7d6514d860219ba098c50d026144b628f912ca29715a407f8542a293009414450478c7241aa098c611208d04ae098801d0255451e1838288a28b0bc415b8fd320923f028a1c63f06020b9a8a0c00f104144fe0bf824aa27b07ac068513b8b461b7289cc3471e4544de0f5909ea26b01341448025025144ce824809ea20f18e41899106a2631f7c7e9512f837a15344724faf809e3eba896c1e3016d44ae288803f2253037c893c30d0159438e02290e28eab1d5436e51258a1a13cc3089052a2470394022817d21c544862a684c0a23f038c88ec3191e15446e2f187baa233014430884d0a22f1eec3dc87310ef14456066821f01a1444e23b873d0ef144462f88628a21f181445d887c917b13fc283866e8fef22f43fb510d85aa25aa885c0cb00d20f72884c639220f1a74337510584ae0baa852c5212149440e40984fca20317f433750ff89e23b0287ec0f1032143ee1988f22a1f3221440a818ca1ef15542ad86dc9d9f05ec76750f590e243ce3f3809ea1e315ac0a750ef84be130a876c04509e6019c87184cd0996023c3038ebf0aea137a778c19b0b46169477882eaa1d7143430686730df61342874c0450aba42ea873c7df013d432686490e0a1cb012418880a8919700ec46550e389e6019c04650e181e606cc0c650df87ba43760a28149004d436e76880b6a1b3204c3f780b6a1af03cc0c650d587a20b4a869c2ad06b9434637f8562a19f1d2432d50cd81c60bfc862801f0151432e32685b6a193407c84750c780420232862c2ff1db5430e2ae84caa1830c8c05c50bf899642f637f8616a17713dc26550b99d9602f285bc067004d42d62ba84daa16740bc7908323080e02e47658190a16305f404950ab809242aa857c89f0b65429e07190a6a15b416c04548cb8cae232c84750ab860a02a2854c2ff01513c5e2878f16a14f0bfc78550a580aa3b9a851c1b50145428625880e50491427e0df8f18a13b1494036832301a1426e12780268ab3156436e509990aa243284bc1bd0066029284ac1bf1ed9424e00f82e6a123182c30986dca11f1534262508d8de617c430b416982d22412838c04d20e1422e46d8680a113011403384f3011d421676690850319421e7668191210b005c422508381e60642840c0430596022a819c0e5206541a642a840a89571264255505d8056027a81fc055016d05c617a8fd282c7058c0b883dca02f148c26d501380aa02e27dfc50705cd3de6292806d1f413dc6292806d01a13db607e81289ec3028400080b89e97078c77fc8651db3003405b490f8c5a0c943414905858e0b3c1ee48fd8a4a01b406548fb80aa1f7476880b891f3019c83448f78a4e404a477c02b1db1239e0308efe91cb025c7b648e381363efa3e1c0370f8523860198f7091bb1b947a548d385f64202462c4b520b9230e293903e916b1c347b0486581363de2310c70b0c41130625a84c0898b12d426244bf896a12fa261c4b5098510261c684088e3b1c1c38e47198e0e1c6238dc7070e35159e38685668ed31c243b441938136064a0c5c09b0315064604d8190831f026c0c7418d8136063205dc09901750e761c5839c87430e2c1d040b5813202d205ec099017902de04c80b6813f025c04f40a3812e028a052c0970149215e293901690ab219442a482d90ca20b2405c86510151fd647787f48f7f23bc3df47c590ae1f1240ac85710291ffe42b87fe8fe7215c3f9484991f2212200cc8f90031207e47c881e913722d444d4877916a21da45dc8dd117520be46e882e90eb237443a48b991fa238243dc8fd10f51f3647e87cc916323f447d48ab91fa22e231bc9050c6d03e648280f880bf241402f4831920a20c2441c8b1121d1f0647387c0908b23dc42247bd91ee1ef2440c8f711a521fe47b88aa8d7f239435f487d91c61afa31bc8c30c6d21ee462863689fb220427e484b90fe13f2424c87d09f9211e44184fc908b21ec27e43bf90960efa3fbc849077d1fd642383be8fa321141df40f98fea03e23e6c7f701f1017e3e6805e8f7f1f4402f40198f7e00623e2c7c500311f063e080188f7b1ef400c5053808a1332792c7111e493c1e3898f068ee31c443b847798e221de23b9c7110ee51dde3888776820f0e640834ebf8e263afa314c7130c513f2629390528da31b447e447a38f463d52791c3071e45420606e833103d6033c2838f20a0ff037483ec06d0a4a3b8a46cc8d7115f23644574f71812e06c40798f7101490aae31382aaa0f7009417181a4a0f30bec790507781ca41d6033816f008241ce27a808ca0e30f740b883a7024d41be43487d4a0db0bec144506b8a46142a834c0431f95419e16782c703da07a41ee50658bea009a78fc3351e3d418e19a83dc91b722c446d50618ec61a0a7e1c5271f85417e0be824aa0b305bc82c44ab8956416a82ec03705ee180c3e1505b80c601941ee5059a0b204a276ccfc100f60fb476c50598042022a82bc8cb0cad)) (q (ReplayFast.packedGroup 6 0x1f7c25d84b5255e16d469085111cfe18643a48e830bc6289448f921ea59b06a40e592af1a414b0e90c92e703a2348290cd2f51ba24b0c7079219259a49d290cd2f51ba24b0c70781db0bba4ae427f84e309ca32ac020806709b615942e288ad11663fac407881d237e03c490c52f58bba4ae427f8bef0a9a48242d984e309ca227c4548cab10fe1f9c03392e709b613746908565007e17148f581e11afd4ae628081a9037206bc95c52f38a2e2122966c88910d244846e88891103a203c7f587df0ba606bc95881db239646fc69082170a8a03c49669008a5e312c40be92eca5df15cc26d52ed81ca092a8f4c1ab23d14bae0d682f501454b063ef8ed12582027a974c1b51c1d4b9e01b9264a5cb0234047829b23b14b8e77b85b8a3f300fc8fc52e18ec617227d3cfa701494b7e19884a507054b7602284f311cd4b6e18692d98c7e0baa96bc5e30952092a96ac81511514b4e26092d1914a16ca967cf7d0a5d4b36023804b1ba2448473852cb8056015480980b71f8201ec232813706a20a5447752c982ea4b1e1d28126a58b06a4961c50125554b0600080b6a57f140c2808415257b069495dc02505d54ae66e892ab1c1d4ade01981bd013d4ad632685b4a5673e1426052b1836a4abe01b809ea55b12d401b854d037a027c3ee87e10fc621144358ef70ff3432c26244fb82aa06ac07981150ff23b4476684faa55703f420a81a4a3f314448fc52a98a4e406233ac4f50122160426d466d8cda140c33a52a78d124a961538628905701dc415482985360b4a39ac0271f520a841ee44939052124a399c7330e6a142a951c61b0c2e430e02784f121854a862338768a53f006c011828ca53b0d2c0f880cea53712d427287c2a533191483c471b8dca1c6a94bc06d0a4a033294ac7290ed13c9603384db0af602323cbc79708f61a2c792529388be1242948c45d09214a3e09b928d8222056a945c5170a5224042e148ed8e3223b42485289897e12d43268844a50f13e4445852ca50b146c296925901714a0e31c8670a5031cc43ba527f8036137293ec0e3015d49ee01a82f7014149e6000809ea4ef1a742938694a4eb173c29452738376492c92852718bb614a2937c62b0e8a19c2936c845118e196241ac049106947ee8fd8f18904f0af441386049157142433748279156209a8cbc02d232d15662b08558a4d7071478c5269a4ce3df49285267805649960dd809ea4c7493c295416b82fe05ac1ee526189fa497e77b85b0a2c719d4337873322c549763e087e0a4b7436c44352598fe6224292bc845110d49560718f10a4a7075c05b52518bba14aa927c7db1121493600c87cd8f9a1f42899c02b2265492e7be809ea49300ac923c657248b3b2405052439efa028287cc0f321f149068b986dc948b083c522523f86ba02ec41bced1106d48f641d83629f8f05d47e3523b8a3e078405d52399dd6130a91bc021012148d631c8696a2b319148ac523381f60f72845c1790251211e8458846a463003c03e522f8e8a19ca911c2f32445449e2889126a44718b491191dca45b3bac134522981ae48a2915c2ad070148a617f8331015a0334281922780460b9a912c8690985488e4678846a44300f430184c4a43f1934424521d8ad6136a90dc0310982485c03d52198ba6472c10b92178a8a402290ac84f081547962ae91e4a4273f6c23c9018a42317142b284daa02b148c80a520f864a02ea906c4f511cd482e90384c091cf149403384dd11ce136a8efc03f23bd3b9e2908ee6a41315348909207914a472a902c3e50e31480e05e832305d148060c09040a3ff171443f889e8ffb21b443887fd0fb647f608a800d00f51cf607991be88ef1cf423b8772a3f711d40d25121807644828fcc0e1063202b28fbc5f9091d47d631484d8a35b07842e991aca3e716942d191f18c0e183436e51ef9fd6472a8f6d1cb23461fcc45451eb81a6239a27dc05509f547a60168055232e1f543e9880f1da213ea8f3c1d7207d479627884caa3c7143c7f651e18096143c8efc0e105fe02b28eec6032339476e1cd82649dc7018477151c9808a143482984cb0c0e456c8e490f6a3b306040b683dca3af1f7c7cb51d5a37e174c8e9cecd215d474637c8616a39f147442250638196418c06651cd86920d2c1ee514784a2451a0c5c1d5080e062a820c33f2081418e23c9062a397174c2d951c98b4a142a8e3c35514ad3b8e06d8ee2a38b1f543ef905ca38709dc01351c1907a0e7242ac8550d7d46fe0ed818ca26706dc89991969fef05e47fb51bd8ad60f728ddc34b1fc5413e0fa904ea373143487451b7809e430e28690c2a36b075c0c691b3a036085a8d8c1d721b206320b3c17902ce0f728d7c1e1042d46b68d1821710361fba8d5c1771ed93cae0208f2aa353010c0468091059603aa8d3c07107b9468e28f91a289f7075c27d80b6a34b03cc08a51a383c202da8d0c04102ee04a28cfc0b71da6027a8cec62d0cad41b6128906ca3370094173519980aa01ea8b4d169013d465e0aa807aa32b0b9c175829b232711cc1a651918ba216c28c4c5112311463e025830d1f21463601f80df0155462e288831f009202c28c4c30d0161461e18680aea30b14440718319015d460e7b5908ea3030bc4050517f84ae17ea8bec1e311c145ee1fc82d2a2f30cb417351778a3e078c05d517581fa) (q (ReplayFast.packedGroup 6 0x562a0fc3ab03a547160158055238a01f2994c69d265150761f9870104fa0ec2249c05b00ba1fd215ec3e709260af2a0dc6a10eb219c27bac86b109502ae0f581c11eea02ac01084ff01953c061af8f0101493da60208f68a8330a9c1a654178de61c9246cc68511b2170a9e7d3cf0b8950563f988b2a8270ffc1ee54118376028a954c3472551503e02183a3059a0a12989c0672625503601f80df2771502e1ae83e706bd502601a9180a80f0bbc7ef540589c2500e2b884dca80306b404f53ff87ba410420782e4a7fb10540cf52ab838e4aaa9b0c05726c14fee0368026a7f315ac31383dca7ef071478753f5a14a0c9441b534d8a3e4d3241bc83706b94fce18480b0a7e3177429753ef880e43f276ac1b91da94fb614d82d8a7d7493c29853e98d121a9a9f3c52500da23f426d93e583aa15942e247c78dda1f1a9f1c6450d313f1e0218fc6a74f01b49d353e181ca42c29efc56509c14f7619e80d7252d4f6e28182eaa7b3101c81748c9919216d27dfc2ff1f7d077602d81dd016d4f5e2018f30a04f006c81353d580460a8c26e53d3808641b29e8c06709b94f3e45987f3016d4f3601281a4a797054403f53c98a360154296924f00f94f1e296924f1f814f160eb818ea787069c01282e4a7831fac3ef92b6a77f073c85440b583ae086440c8817101e3b4405a800d03194ef608081e9034142ce18290b2a7770c249dcc1cf01514ede1d58284a76b0c0c79053b3839a12a422a53b1858a093c14253af859603941c353ad863a18fc9c153ab8c1e182436e53a9a59e4ada9d3c525111e221c46d887f0b92170c0ea856501a21384191861f0d094e9611a822311f94e8e068822b01994e862e792faa73f145c296539d8952129435548ab8a0222aa9cdc045099d4e6619880cf0a0e0ba29cbc51922423e1493845e9852e17a431041df83be40fa9cac52700da188c26e53938a3214ba9c8cf0d046a462a9c7c41505d148a6183902ca12718b431a910e9f7f035c1989093015a006c00f8fbf0199424e19884ff0a06424c91451878a22461a9c6c1af03194e2e01f850f21754e2601884e509814b9680c921325c94e1e01b84c0a42321fc76885d3234607840299210a70b0154965825f1f814e0e128841505d54e0617a80a0a6ff13e417b86569f9f0bd47e7537d87f20b629bdc8a50b614de678384c8a6ef06ec879c5b521e622a29bac1050a853d8e144828d053e3d8a9b9cf6f031d4dc624f837ea51b1d6433643b5a512028a0b0c3e3251905660b083b502b14dbe99181fca6db00ac93151a780de469a9b5c50f09954da61eb82d8a6cf3d2c3ee536580961342931c0550a36498c03d536382ee16829b0c05910854d7e012801f0259412e026904b05194d76128828ca68322342954f7f9efe027a3f4c0550a3640fc3f49340a6b706b4957535980da149426d535789ca33329aac4e50a554d4e28c852ca6a30754762534f8a3614aa9a6c1e3207d04f609e81068df71bec3ae534b88fa1dda9a4cd7f1b22180c6d05347a1220144268532986264a0a091c12326514d160a0813d004d4d0e82d8026a6831394018807aa67f00dc050533d8a3602e299dcb3309ca30625b6cb6d00aa2c7a99cc341068a0f7299bc8870a5d4cd63018d349e973b34768851f1e954cce409888ca6631a6c9415169806e45a2997c147004d4cb631184e0a6571c8c1ee53298e060ec2993cd210c063512992c05501694c8e23c84751fa94c86481870908ce4a8435c8842a63f146c05d531d83c6363a98dc51b0a594c667c2852ca62f31fc6f284e51bd948163729204a62b388c6c88d3522fa3792989c4f509b94c4601b8f7309814c3e38987110d254c36017930b80aa01f2984c5090a0202c4983c01f05d54c1602a8c90a60701549425301809a049a3e1c4b50f854bfe8bb92fd9d96219290fc04d025604a41c99232944b134c2d0491f9cf2487c48f8e3f0bba28927d5c54525ed247e73c85cf123e39c42878d211f56374495b87df111239e497dc5170a5d4bb6316851910893eae0e68e790a2e4bec90f8fab123e39c42868e7f0a1e348404f80a300560bd46558e6902de129497652fb9cf24be63ef88890b9e14ba90fc91f1ce2143c69081bd036a487c6e850db80aa436c3ee52f78a62195c27185fd099d4ae60e192be9f57247c738850f1a424bdc0d481bd257206d46e88e3f1f56383a97bc5cd144b247c7388e790a1e34842868e7f0a2e28942da92cf012e027c05180090ca2495c297491f923e39e297ac2f50cb14b360e684a9048948660da818c923f247c6e8854d0a2e486471f85cf25863484297888910d2448427184e51956019c0be92c5807e037c04652c3837a4adc944cef90b6549d644488692241486628b891f25ea3742512cef7111a14ba48fca2509ca32ac28b81770082138c033808d0b9e48643ef92c31c7e037c9668d21123e06d490f5219944a139465585cf09c6019c27f84db0aca145c45685c524ea38fc90c81db038e383a93ac1d50a0213fc7ec909f1afe078c7074a258a2e49d42e78889110e1f7c9618e3f259a247c5128d212562487e9628e0e944b1f7c966891f10d23fac25a850317e62fbc28880471cfe28942d8854502e604a4095802501f603f4707809b109218b41d28e8106120bac173847306820f72512c5af0982000c944491f9fd6) (ReplayFast.packedGroup 6 0x6b48b44b13871e0e2c01b826b2472208c27287e5162e500458954b5a91e2e8a91cc38f071648e28afc63f05d648a48af54ab886a10bc50c5239a47209aa830c51d20c13b8e27f94aa96eb0edc5ba948f1dc6141ca59c331271e2ed2a58c4c3295f3e149cf54ad876e2dd2a55c63f066219c41748429070552a62fe87450cd951e61d58286a58f13e4963416981ca05a2916c03d245950ae3bf942aa36306bc8d851eb807e47aa778c5091de1432601d90c8a36b06bc8da50878136421a842c09b210950e67a79438a86f1b9ca1b4f618a363d82799c2091e6550960da94248e5b1e2c396467580ce19d2947c3e3251d3c9627a8f24a3ab06bc8ea43e5805a51e20fdc3e503f54f160d793c489f700b427d52c980824b2293bc33d24ed44be25a912e81f30e4407c508f8076423a46ec38b11b951be185946ea763010c9d840ab81aa02aa9dfc0e3277d4e0e1819382a65b148c996471b87ca1c6a94ec5272539479602791e4a94f06cc8415057a0ae130a914c63f24514dae025936aa6cb143c9b2517f8c8e45fa091c3f5024552962838670a947130ca50cf852635527e36e83ad051952768bb91819d96064a4e8c037230126ae4e789ab0f162742a4dd4970a59526607284a5070d525e7c284c2a92b419c120548189160d7aa3ec46d069946068c082f10fca208ca3e4b938c7e19c233dc67b0b910ede1db8b92a7fb105495d819e972704645c952c78b9e19ec9d087c1920217221dbcc250f820edc61f8521006e0274059838f071605dc963820125ce06ec2ee80670fca1f8c3ef84f51e56208c77b888923520ab42958bed04d612f48e552c7a91e2f345da88b780ce13d4795804101fa009c14c94948f831f0408c8b8b29362c323e0c3b7187e14843e08b29116e45d69738b318fbe2c2644493f08f83523c1db8c3f0a4200dc25a809907220e3c02a949b0f8249745d787ed035203f49fe48b7966222dca478b13162e2c2439ac0fd1dd212940df92ab082a0bf4284944105d6112c17481e90046007c1d2873496630edc61f8037096a2cc459483b7187e523c25a803716622c4c2908099274222243ef88490142460431582ef27062c72598c09907220e3c02a90a50f821fb245bcc0129362c8243dc5d125c1212e02694808fa705e496346378e0218521dbd48f176a04645c983b7184a146c3e9949717990ede5988c250fa619dc01b816f292206fc2a283b700a63fd4072863710671f7c35dc889274118de0208091180a46048ba8bec876f146c01b84b501320e4435c83b9076e1acc35d838f0f7a1f043ee88670fda028426280b91096193c31b887b116e20cc302918106552cc6612949b291e0464a4c8b0d16622c4aa4dc51b006e12d404c8391071e01543de925d10ce221ca4d5499984a146c01b84b501320e441c794990f7a4974433888703762c5ca4dd3890b564d52a4ccc250a361f4c02a8b17292f148c97392110fb92cc66128037166206fc07e851b096a02641c8838f0f821fb49fec0b703aa4ff2a4ac04101fa3fd40b781bf01ca024409383f322ea0b4aa47c1b525623dbca4747d3a92a13d43e951ab808246aa90dc333271d1f4e0da81bd0352138c01b84b501320e441c78b310f7a1f743e98867110e02849c384c30b564d3c5c58baf165203f490d807d009a097c5f24b3180aa2cc2a4ac4e3096a026427a925d255e01543ef8b29292722249cf5491808205bc84a548f87220e340c8525d87220e3c01b925d255d3d4e7a98692a91b0104a45c0fd27aa009aa44c5f11d7d521e07e93fca90b0c8c9c7548389ea3caa08cc03707220e2c95b854d02314ede02693b6a30700dc8c192b6a9030eac84d947f82c64c02a3ec38f071600d41364119837a04643f0547b896a23923e2c51b096a02641c8838f00aa1394018852d0f8a224241ac50f10693e460258f90a8f30e441c58155022551de2ba8fb8a4eb49d4928547585e64772904c1b924113ba60e18ee882d351d40468169011d51d603280631d9e24140495473885210d4120547185fa103c19782e4a8df18fca36c40f05d151ae2e992c2a8d322a43f392b69feb01047fa40bd864602f276bc0431dad519e1928f049ed73dac84b5465a3b20242a31d3f11efa50427aec06101b23d72a30d3bd07b9517e7c993330e7951760d0945b8a0a032aa2cc3232025211e28e8846a8af412403f545580f6119414a813711dd514e02a91a28e7b06ac39e5451838a03f490d544f8b6a18ac91751fd863e19ca7cdc0d71f851ffe2ee84e5006215340aa81b91f361f6c3ff91fca34b06ac8d2522b864648aa9a0c5b30a2e3bdc9a0544d8c7e0b9aa25c51f242144662869118a177011485d522da45a130aa24c2ef05cd511e890815aa79f078428f85d3279d511628d9250a887147c05b519b8c7e466aa18c06101b63f0a84cc2f10149102e231872f081642643b441fba86207ec902544181fa067a84dc071213550fe0718f0ca87b186c2868616a877131c2b154398eee3ce42388450a5330ccc94c54378ca61d32370c6e1286b0fbc38c5433829607fa799c13707d23ccc94848638272056a41ec84f10791cb61f586df0e5a1244431874ca8631b941ce542f92064a52a16c47b0eed436e86d905ca857117c79d885b0ba61242a14d25922ed509e3a887b4a84b48647b780a2a847475c4445421900a)))) (q (q (ReplayFast.packedGroup 6 0x22c8ec950d87260e5c36486db0c2a0a2a0b2c04102ca03ec094550b80c240f2a84c0fb2601541e16682c507b93fbe2d980f11fdd54160e381a4aa070d5c1a98a5ea9ff0944a7f5501804e03ec82054b7828a52daa7fc303276d53f61818fdea9f7533c68354f98c564ed2811c0612046034c01f8fa924194a1e77a803d0c060bcc435928720ad53de3169056a0472d7c81154cd80860b34a6654f583aa4272a79c025050953c61818b74a9df0d2c7b8502389ea149481154eda9da3dc4237847d0f6953b623d846d0f6953ae02184f50a4a018426d856b04a23f8a7b1cf6328031494a0054e98ba616c2a5fc61905aa52faa73ce7928ea3ab286bc1ab21ad3f5e7eb81929ec73d8c61384bb267601847d4803f16bd49b6316926ca9c70c6c1d581d108a549ae0e280fd00920c6c1d58fed0152049c280817924d602fca714013913e228c8e787fb00260452a72c1af0b65538e07e80490a02009c935824f209d0d261a5834923b1488e25a9222a9c3122c2ec8218a9bf01040bb80fd29bb071c09454cf84a2533aa6dc5d30372153485754d981364fc4a6bd2ed110d535618d93b6a9a70e8c14254d1a7e2421444354cf882a0c0c17251bb8302476482791baa99b0e9c14254cb82aa1cf40d580f3101953260ed85c49fe70c2420a81c9257e4c247f980b0a98706e4a6154c78ec62b52a62c0fd038e4c02a61c54d2395530604d8844a977105422852e58f4251d27b1c52509c612ec03684dd29764b9469e8f6305aa12ec30c8eab1d2252fe6628e7905e6180c15b830914b13d8e182804904a23f7c7b185f1291218543808284a5cb52ec27192e51a793f8e01383471faa3f8c0ce932303f152ee271806d09ba187c26d856509ca408c62b8c9f199a32dc2b585170bae3e14444888f110e1e8446d887f297632aca3a8ccf068e52f62e281d51ee152ee0368305009209447ef8027199e18b43408323297352e47b8502380da136c2b292e51a8a34546958f850a2e175c444888f110e1e8446d887f29763484a3a8d47068e408c2e254bb8a2e01b426d856b09ba187c47c830304a23f7c6a3862d0d020c8c7f194b985ca52de23a819d03f14b9603080d3007e4b928f5c06d09ba136c47391eb00863482a5ac1db01e24e3254cca9b0ade2a62a59c06100863ea2a56cdf30e7a38ba6d4c1bd036a36a28e1c2832385452600e9148a9570e4c1cb828ca29f014c8a79026a94b00dc0da94a51df20292a52c1b50b69525e1d581cd291f129422a54878a021424338506381ba01b447e81ef20c55006389871500da13829fec1eb03454b462a692d12241407e890901f21c11b5e2a68dd08293037419e929d0c72149c34e869702920e0c36b84b10ee93dae7b59120a5f700dc921d2430a59453631f914ca4ef06f46e1525d8e261382885c1bb239541be27f94a49bff525c7c94c0198fa1cf46474bbd8a2e21125dac3ab20960a1c0a882ad00fd044e0aa9197001a044a5d7c2c914012e1e0ed818e964318fc19882e8963b0e4c1ca845293a30e641ca81a4929f14646fb48ff828a04fc98047bf836a37fa35cc4e5009a0a1c14682ad004a4c0409781510a8a01fc83793888d67178c122405f8616017ca5643bb859a022a1dbc0fd038e0eda1dcc0fd076f01341d5812e8767169489d426b80c2046606c8ff480bf017c885948f1769017e4a7826b13a22ef4a5a81bb00be523c5d7405f8bfa45a404b84b524ba0edc1dd83b90c9613943df805f11fe200408c8037013e1f8c40d83bb07661ae4359815d0bba2c7410e848b0e9927464a785fd04d62c8460089d1275a2f92590c5fd04d62c844e893ad17d92c8601b8bc1170e4b9c0dd80fd038e1f848b4886b09ca13145908545234148e6146842f0ce53e162eb92fa974713045bdcf850a61253e4a78b7b291e442c5d74b7b9746442ca47811916f5442e0e181eb1dc718fc9fe4ba5804a067a5c3c119170d2e8e1358ba3177a2dd4a478ba5178f20cca044bbda91e2ea25d1c1cd03d6521a5c0c63f0ce5253e4a78bc7291e046497381bb175e2e2c3f18ef70ba616d43a292ab12fb14042848672929f523c4be894f188a2e8a4bec119188a2e024a7c26b1dc60e340e3863f275a10549c79441018625f44a782f103762ef2771cbc1188b20cc9734b75809a0eac9ae4b1da5ce06ec2ee8efa84d709aca564b17a59e027a50dc5690db928061d1828693a713fc2838672933b1b0c369861a93370e2c27049959f2a442a0a4c33d0a4e18e493b8fc30d2e0e041c180cf029211f4415c3f91d8d0e2e38a814b07b90b5e3ac928084d718fc19890fb05ce008c135869d0d4220ac064863f05d2444c173825516ea4e3c4e9838b179a12941be82d707e610044ca899d13361e1462249d388ea0e2c10081f9078e0b5c1be8427084606ec4a6482b8c7e03745e694b3072200dc0d6809f0fba3b348df438987020e0c1fc82d684d718fc19882e7004609ac77180cc84d703745e680dd066251bc31f938f05ce095412b802305d243ec1a783b90d660e241c584bb04d60dfc24f8429084e108c33686710bfa186c27f86c10de603440dd83dd1402286c8b4813f1056274a135cb75055a2c5c2fe826a962f0e2c33681bb29552c4e272926884d709ac58b8be484d70e3c1c58037162609ac5e38baf104606b43f2809e962f2c745de8ba509ca) (q (ReplayFast.packedGroup 6 0x38340a881db2a2915462e9922d17d62f9c0188ff31c1a076c0d79511241605442a28fcc851f08546629009008e00c40e895272a963fb4433886d10e2014c00685031d9a3bdc3ed8fa9051e1544a00926a8aa354d42a281d11fda011c7d484ff06360eac5d994e90e8a1d24a7184551c5e11ac251855102a24c04a6a80fb296e3e741ee4551a55201fa147c1db27b2064a10accc5201248b41478be517d2373c10a8ff31c1908560aa803129961cf40d58551102208543eb87fb0912120c8cb811326c24702147c28f1fe65532147c03103b60a3c3ea87d91fd6203c434881b0e7a4e3426084c30ba606bc2da8b8b171e03dc2a585ff170e08643a386bf090641a2147c1db006248242e981af17162e3c905854b0a8e54440ab81530fa201f40068059051e4e323e8c031035e482c2a3854b24122e3c5c585d303b60ab4159828f170e3ecc261886d10363bdc10c85b509061d1c42887d0851f2044766886b102e227c26182190b6a17fc2418747051d54460d7807b042e0034a888818a01354bc73d95531bde55440e885d3008e00c40ed81af24161514aaa87d50fb2203c40d938d2012085aaaac2b7185e30b403f81511f9940260789008aaa70adc0aa807f0faa203c39e95519fe638aaa97d2091bde30bc616803124d6549caa58e2b10ce00340ed952e842b076c10a873caa9700c4aa5554d8ffa36c2aa5d54b10e21f6c03d807d02a20ab4a6a554b8062549aa6ac1d107565354918c025260148b60188ef50c060bcc15b8871245a1f6c91847fd80620554890854d03721ff2a9ac3ab03a20124095812f02a2009403f82ad29a9549e26184c10bfa1514a9352a9855a53fa869c4710eed380669e8b239fb63d8c95490d32a962c8c6d6c5191d31322e7f98e1e9647434ca9a954b164612d4645954d1c9a38e43168ef510ce53047f98e009917434ca9a954b164612d40248c8b1c9a18b42e785291112221c445886925e653043eb912100163804a288dbc9917434ca9a954b164600c425a852d1112221c4349389098615142fe8c8b0ffe3fcc31695271649322e3ff95271bc12c96a608dac964712d464d8cbb0a3218b47c988872982322c7c9888910d23bd46528b23164a48249358c78aa9f22247c9554baa9654d4869904d1c925536018951d1bfd552e8698cb6a5c744842a681b925c621b2aa4c1db0b9154d68698e96a4eb189c27050d3a1a654d494392751c7d434e93a90d326a6413472f50d3a1a649d4444803110d2130c2fe93890a8a549c8908dc2aa8f03f40fc5535a4ea39729f9c5fd2a6949d69f98c3d250e49d45f953f3a1a649d4aa38f93250e222443493890dae247c02381d127e5551e7c980311112222c3eb8e7f056e01fc03e800d02aa0544434938900da15144079547008e3ea47e655479fe654fc6da4fcd808e0c240e880b1025604a47e683a5004a550607d93feaa7b41041735539856e39fa93ad0d324ea41347c98889111621a43eb953d2a725502aa2c5032001550628c803110d2130c2fe93890a8a12d4a938ff329b236caa9ec031111221a426185fd27121514a9e9540aa87140c1735541aa4e37daa5cc2530bf549d6869904d24ea3e4aa5ad041297149d6018888910d2130c2fe93890a8a222c3eb880f00920c6c5da914f2a7a253c1288ff3004e52d493a553f835e46faa9ec88910d2222c3eb95398062130c2fe9538aa774d4c75b553982aa54d403f5537841e2822869d0d3193d546e024951aa6a3026c97650d3896a434c66692871f2622249a88caf0a325364a95cff319114d4640783470c8a0c247f982e705d232240d7840700464d440c750d3aa5641348699353199d434e28b9537000600ec86946598c5a1962869c889111e20ec7f584b521a654e431686510bba3fcc2da81af192954e625a8848a1a72124316953319060c8c86994feaa6f222443484c30bfa13042a284b52a4e44846418ff329b231ca7d9c5fd1f6554d61568fb380920c147d955338c564002a93c0490636549aa95c049096a4134669851926a62224407952b0006001401d8c8104a22124315902f080e01b401380fd192606bc0c8552d8bfa12faa95d353111221a426184c10bfa1514024831b22423204a93c1d10756548e09793e3804a0a32085c10b0f794aa6a008d2b25523d8c6a292871a414aa668a85251ec64aa4a918fdb01de3514a7e83231a8e4d4c44587d7111e22244348031098617f49f185190c5a236c340861f019613840a58031098617f4a78830319ea055403f82ad050e0e4c1d19040a7c700c49f155239fb6547e0779296a7c70c0c8a752a99fb6315a5dec09b1779484e1db8d06a0474c9c261501984a20c0c1d1828c9fb750047ed4fe58a4e1c44389834727c53f6e8118e9120463d8ca95952d2552547c01f80d300c20c1412880ad1f9a13fc9098fdb2032009c0a28fe4aa3f3ab4a8f8e789fcb00fca9195271fca022aa87d5072a1d54c63af86989faf00940788fd6a2af026c8ab94c8aa5f3b349c6552da04634f2a95d0231d55547e316951ea1f3026c87c55298c0638faa93c29b007e0b34a914fe587ea3f92a92c60329ed548e7d483dcaa430404013551f807a180c179905685170e4c1cb828aaa3b180c734551b8636544aa8cc6a71389545e002938caa2b06bc10b551383a202a2a88c80f271949d693a8db4aa1f) (ReplayFast.packedGroup 6 0x138c9ab80371f6603640be8093055a4a5c1918f051cfe0bd4781cf0327012c9628c8b24948f022c52393bb806e4ee641993809fbf1f7c5f2c8891f092ed628c93f0948f179c2728ccd176a022c2f384e300c2291c17782f10a4a136c2b594010a4a4f5461c8e7f281e52d447c4a47811600dc5234bb58bce13940458037013a333452382f129d639fa523c0a10fbe22247c28e5c8bcf022c2f38e971fbe36b404585e717ca3a5c52380370a5a22243ef886920ba130ca8e85fd176a44d40d88e1a9fbf23147ef926a948f291c2f38cb6a553146497d46bf82e61afa905cf951ee12f960458a470bce02740778f791b5a022c2f38e97118a00dc29688890fbe21a404f84c30bfa2f940db8e4897cb39a45dad4f11bb905e60bc91968bcf022c2f3803717c923563ef88890a620bd498888d50a59179e0458a470bce2ed490591c185e239fa5dacccd2a7249ac17783470c8a3dc49c782e903aa38c420385170a5a4f1c444800d101e064a2f3c5e7148e022c95491c1006e482c4db809f2a760bbc444888b10d21f5c01b84c30bfa4e1c2a28bb526c344d4972cdf5036238c296ac64905cd482e01b920aa38300dc669935311121f7c434809f098617f48e052a9a80e49ae28b92faa38353c464081b1192644d60f58fda8bcf022c5238037013a03bc2f38f7924160bc46568e851c82424e28c92688bcf022c01b8a4723820274077929724160bbc292806d0d4e33342f389b78fbe524a2f3c9af0646096401b809f24d614649a98889111e21a441d88db270e130c2fe86eb226a15fc27089b70c3e0a9c314870d0a6a30dc34085e7212544d62a281a90646250c087913512ee0d8414d82d907e6083c35c8dc4a26b0ab489a8df4a4d74b9c730520b81421f7c444953aa383291c0459069813a39b60778f78948f291c06c84f5252e0d1c35389ae9c7321a477a4a47811641a401b91c12416231404b84b5148e39b471c862d1f264bcc4444a47811641a401b91c12416149427a806109b615aca0080432966239c35393d5148e3922905c09d29d6231401b951d1bfe38e28e0ce4b219306ec9258f92a0d3022c01b8be520d2022c27a852500c200dc9cf88890fbe502404f90c91c823e5c0d68dd3291a3842864d0690a4a13d403084db0ad652cc02188e70116500429286a727aa3974523d54f008600dc3ef88690142027c26182ef0bfa0a24a83808713d6083c1018ac308de291a834c08b20d2145c29688890fbe50249738e40a0d3022c80fc09d29d53f7e1778fcf9fbe39a25f4c5fd0f852f9617a938126221f7c444852d0a6223562d48fce842b17f4a784119872a0e5c7ea408b81163a445f28215203e138c08c80ab01aa022c5f48e2b1c5a18b4036852509b6137494b856b0ad2187c191851d23821a0470692e511a92fa65f28215203e138c08c80d5011612d48348be900360124023852509ba23f494b861f03aa0c8c86491eb8c5a211a864ce7d1be2180c86448478136211a436c04910d9470602482512156009c0e5810697cb08545f28118a32f0e940954fb380863d72055cfb3015545c628e94c0a03f085408c80d511fa41a410a811901aa022c0f5901f1c322fa400d80491c1a3bd443788cf28ea3e84716501f842a0754834811901aa022c04d917100360124023901f1bb63e846e78df10a3a488a8b8c21517d20462834c08b1d553f6e9c184151f9b070c28481a2823334f4045c2150116046427184e51f9a3f6c01f8cb69fb73d7465b4fcd97ca139427180d517d200fc02480471f66145c9ab85cf27ce22b43d08fcd192a51d46444fcd9fd612d404d8f9d109218b46414dab9f3a4b548704b258c5a1a0208cc2150116046425a8be51f9a36ac5f48049008e3ecc28b85cf1fb618b42948889110e21a48908b249fb7387c7368de11fb63bd2804c1cb015136ae7e68be5096a4a1c5f48049008e3ecc28b852d1112221c43491211b564d446ea4fdb914a3e727e6cbe9008e145c25d852d111221a482193889f67006c00e80d503d60704a2e4f9d8a9a06cc2d94f63874e04aa08cc2150232022a700d351110e4e7a5f5c619138921b618d93b8823321b408c8be90092011c9cf888910d23bd48908c7697d303549dd4be581aa3e8400d93ba964703547d0486d999a046606a803f2775022e10a808b1a8a34ac272886d09c614940368c5716be351c06c81190c5a47ac67a860305e6232a436c06d18ae214606c8fa08117022c6954811868e3dc2045c51701151f660b987d1839a1afe1d5812a8117022c018852d111221a426185fd264e4484a788cf48aa305ac24e8244877718cc849408b8116315a16fc45505be113a1adc04302f60eea045c08b264e12ec30c821501b245bca8c408b80c2085406c817d0086022c1628f5d09760d6c0e683ab260204ac07d8583048607c42a8435b842a05f46a2851716c62d7c03080d90086022c16682c5055a12d47ca91711fb2032428285070d7e17342948889111e221c434883b06b6070c89087d086b70c8c25a82410902125c1ad83dd05de4ef412882eb08460a342fe84c300761f46674935119f11afe1218249084e10f481645ff8e1e167a2a8c04316c62d7ca8742159ec63f6c59182151c010a3e7f98e18842b3a4472a8cc520120854147922d17d62f9c01885d30aa21f543ec8869103613042a28ff31f9a))) (q (ReplayFast.packedGroup 6 0xbdc1c18e7905ee025c25a851b0666495c7405511aa4e23b28eec8ef23ba515e17b8d7ea3bb23bc01b864b09764d240a294f701ca12c4a888da291df051425894ac828b4774a2b814511dd49269ab8e791d5a0bdc316924891df23bc258953b1989551e0b585a0aa77178c9ab84bb00aa39e417b8fd30fba1f84768886b211e4c5c0b9851f016e07540f18245037e38a2a9cc2f7195523be4628e7880f7148402a87dd0fc23b443eb80b7017223bc03d4145a8ae47740a25245806e49129fcc5230f761edc391876d234e136c9fc84dca9c7538c12541458962025c6158c270bc6051494c8ded1d5a1484956552f836a38a2a88c33328e9538e09f8246a8af47746cc532b861e525a8eec4b129c654448ee82f719561394621869f28ad4776a88803729c60d3c05087e5119e4caca9784e5199e4774655552f806e2314a2a532b806e02843f0886b09761a7ca9384e309ca4cec59a8cab2442178c29185450666191434a86970c4e1db40b585990b4215ac9955527806e547605095158fbe222498d5511a9c6146c25884bb04b24a64a8882ef2a2a139499d8b350bc6051498b9519aa3217f48c1414584a251c4a7f8173039a212c16482c3048a05141ee5519812e12ec5ba92ad262d545628d8097096a310c66792578c5a495c98d4c43806e146c98d87c51112223c443888b10d2236c76887d709864b2c327867d18855446a71929904b200dc1a78097096a02843ee945509ca4bb4667545581421f843eb87dd1da2146c7e78c3f199e310c02a9013016e515403e54e3a9c653aca87c8c51afd53a69a98da2a9c753ac94c94e305de52bca7454eb89ca31b2a74c03718da139489084c31ab2539e2fe8b74a9c700dc6368da309ca3f3aa62c3b3034d4ace959852ca96b3b3c85654ad85f64ebaa46c1b5238951d617e8382a8af0bbc01b930306460dfc15693c8a64b07541919324a857075412248ef826e119419388eea5eb0bec1bf47f9806e06f42a688cb0ff2425a923c1bb207146ee0d681db29c11fe63f18ef70fc221ac3fc50398e9240e233ec7090e1619f28b6c54d190542761d594c4a06b0bb48039034a0d306c404f4ff78c5a491a7ebc51926313f3e28c924296030adca2b940890b3174c2da467f81f604ba300c3231e09179ea05885906bd022e156839b050d020e2f38e91011600dc7e793810fca233c04182f5233a17f458085e70cfd020e7e7808b0bce020c3008b01198a3ab46f68347006e4e043f0886b0a4a3ab40b98c270fba3b343f2882305ea01b47b8911503aa07ac71490691cf201347fb8fd7213541a69169221056e3fe27fbc1ef03e20754a00907101e25092580c08b006e3f3c9c087e510763fdc17a85e70c02236c31688cf25ea1d14580832306be120433b86a70a3a41843418eaf0ebe407e2f187b6960304245804ff78bce3ab47e7808b0bce180408482f5068e2c027f1c4a903860912580cb011ee1062e7b8818b05c91806292806d0106179c0458037013a03bc47e929703aa0c8c75582f527021f944678fe3233a17f46628e550c0219fe6f6867729e2539a300c03727021f9446782f5233a180441d940b06be18b497a94750fc6206c3f087fb11b605540db82171ed6138c25e84dd0236187c1ce942b0cfd3f8e2f38ead0116020c8344fa781f6551a616c1bd0e923e9a580c1d503d62bf2085c10b00f52bf66f688e11c5123b69ab87c291cf01347fb434981de3e82041c08b0bce020c06c907509ea3ecc47e81d503d60d240f8817d0126149403084dd053e080425d861905a60f7c20083f907e645b43538ebf0da61de49ab8b0115fa2b3c55b878508be1b9447643499bde39ec71582f111c1020e2f380831ca9086e8278f708107022c27a852500c2136c2b4856b0bce00dc041821b030205dc1a493810fca233ca73852500c2137436893d52802010c01381072082533a1a4cdef05c747ac7cb421b806e3aac9c087e5119e539c01b93810fca20ec17a852500c2137436893d50086239c0488027055a3afc1ae909d018652dc80340838116149427a806109b615a42b584dd2802179c01b809d09764e54313948d02a206040bb85810af60d2417a93810fba1f8c766881b203e18646168fa101063ea47f183dd23760b8c47b81d5043611f42379427295930b60c084f50a4a018426e862705a64d5ca00898529d6020ca5a8fa923750d260bb84f50a4a018426e8627280202746168def069246ec7b88e2b03aa238aa46c811011600dc7e793810fc221ac2f3901f26ae13142a282f509ea149403084dd0c4e136c2b5940129c653a40fc8347291a093400f83970122413c15683f310424d7c6e754eb9e5637b2a74c3c305a6024400f9322a9c7179c0458fcf203e4d5c8c154b58e7a38a2a46c4151fa95176245821ca80f094c013421b8bb2122c10d53d9872604b29dcc7e31dee530c6f653578c0639e28f5c7e322af3bdca614fcf8bce3aaa523c635108921460d691be8bcf179c2728a47196e291c2f384e3096a0184428852509ba187c7e780d91fb24a5c0f583231d2e3a648f58e1a9f9f022c2f38a4710a2138c74b8fcf0fbe22247c28e489f9f1494030851709b6159425a8e991c9218b42eb8f9722ae3774a468e1a90a30184523808b1d2e21447e780371c923f7c0504fcf85de0bdc7e74a478116179c01b8a472772) (q (ReplayFast.packedGroup 6 0xbbc12882e5072a41e432392990362192c84994cf0cfe0bbc6fb883f1c6606dc0c5c0f30fba3b340c5467f84a212ec02694f1075653fc2fe8f150c2a0b0c16491690d824ffc0d4867e98874a6476d81b1118a310ca1141b1828a4a6401b8e5f26a6533c4448e050fbe21a482e84c3036217f4a788dc29db7051419193031db60c8c98192990662508ea848d59284653a2a84d4f126e717f4aa74edb866235d25bad54d2a12552c17793731db6543c5ba938f082a45a428481a903454dceaa582ef26e64e3c20a85090c8a0b945ba802522d206a40d24edb9db6008c7625373aa960bbc46281d52a1e1914174840726e5553e0dd9168a6e7383c0d6937320b9543e462803716ea130c8b4886b035a222c9a98e1296eb424c5ba5509aa9600dca87950926355536462832326060cc46bf554b918a051471f553ba55614249c7551986623dc241fd05d1f2e20faa84c51b1112221c44587df1da21f5c82e903f040646629abc75f20761e143c389bea62f070c1205249872a0e5c1765081837e4202922c2fd05cd457619e8ff781ba4a5a7a8c0dd25bd2ebe1878bae828b41fc0a24e838c5a45725bac6031d0127162288f5108951fe628f8844897b1d2432c4145897a4a643fc9357262e05147579245219d261617e8eda8ff34c5c01b87f901421f7c44487e5119e146c32584bb0c322dd427284e3028a3a0c3018ff701ca05f44c2809306ee27127fbd0cf19a13a0e04a8e828ff3192c25d8b75262e138c9a494eb00ce03947fa87f91ab112f69248b7509c63b3c7fb84bd19893fde9248b7509c613947fb8ecf199d3fde98b80371fee17f428c8b7509ca492498b81450c9600dc17d91dd0d46334405087e50fbe233c44486590a5e1e342528a92a4930bf498b81450c964924351864b097618645508603195603944c3524996ea1394924523385920b0c919531785ee0bbc5ba93172a12138c94c8cab1db605f4072951180ce007c046550989ca4f4e94c8e78a62f4f4c25282f705de2dd40a2864b09761a8ca8493af262e12f46678c6d0a42546225ecb75028a13946cc8eaf1d5a148425e55098c961a8c73c8e831d02139465580e507060cbc3b18777139553de04b910322c152b603384dea8ab039476b44bd8e9218b404b84b50ba2473c93088c7097a19529e9cb7505de0bdc0e684a5028a192c9e983ab292e112c39b9454a8eb1be43ae5455875607340b986fb02554f4e2718e7909ca32ac03380e51fe94c9621782eaa3bb0b2c9e94b75a8ea2dd40a2803725324c9418784a504b20d3c32586a3275e51546628c29184a2fbc7564b75a64a2dd4a3a8145295a4a6425282ef069e192c35193af23b9539e03d809ea9af2cd459983dca3bb096401b8ead1bda30a46128cc50a4201ec04f91dd03620c8ca678e28a95b4a6425282ef04b2192c98d8c430d4622249d78869224231faa47ca1f0f1628c2992cd9928ea4a646d18b751ab205149cb8da496eb51d49928be9061e2dd2a3fd2991b454c96a3a9299006e51d4992947f098621ac445886f119e0bbc0e683ab291e1d1498d8ead0cab18b432a547f85de539a992d47516ee2de412894ff039a0eaca3882c90586058ca8483dc9f8301548cc8fc102a20ab4120932506f951d6a87951128ea0bdc73c5475806e025c25a851b2a3a4c6c444888710d2130c3278844a8af35940d88d56a70b0e941ee5257a9ae4d4a83ac3ab20e9477601b8097096a404c3f588690986193c424516b90d2221c44584c31da21f5c9c251418faa1fac96550b187260e5422550a18a364c6c92c80baa10303f48385075a4624eda82fc47328fd415e7e9904923312fbe03d8fd293c30c3ca3c48ef8a8a42521b2c5fd22d505160a288ef06ca0bdc27180e5096200dc2f1817d0126092c85082cb0352075404f81cd03861f746e88e0f1d9a43821b2c8ef028a0d944f0869f09c6039425880370bc605f412590a1012606a40ea82ad014a1f943ee88cf1da241d45f786030cae415c8404bef85962fcc5f749e182fa192c25d84b109c652b430c80e5006e024c15685e30f72092c85081a903aa02943f287dd0fc2208c768886b20ea0bf45f78603244209bc82b89e1022237b282bc51b228202da5f7cbef1ba245f48338e0e86cb23bc0a280e50962192c25d905726920d9434f80371b46467446885e302fa1f9c12581a901490d9632584bb028a23bc82b93490c32417c27180e502fa024c1b28984a0bf03942589474a0af138c767c0e5059642c23dcc70f0e221ee2477c037012e12d4477869f1d9e417c82b82f723ba4d5c73e84c30c5a14847ba51dd812e12d498d888725da3a0282bc0372a4e4d5c82b90818c5a3ab282fcecf28ae00dc3258ecf09764d24261886b111621c43f388ef0d3e051407284b120ae029427c862d0352367429485cd20bd3b3e477869f028a0394258864b0976010c16591dd24ae0bbc1be908104a20cbc1968fb5050a0e4c3808ecf296b1b3430a508181ca0b2c258837d008642040119027050a503c1c987010bc6185485086cd08f2416a92bc0372a3a0b2c756862d20ae17f4187828707563dac6f651dda3ba0bbc0a280e5059612c41be82cb008603945bb8b7904a20cbc196940f29694776477869f028a039401b8da329ee17f47b58d5902de0eac187929f210123be0a280e5096223bc8ee951105de) (ReplayFast.packedGroup 6 0x222c9e94113806e044c2f68fc107020d9454a4e078c7e381a5f7c1b51e952a5601b8a9517de02843f18ef72a4e39540dd9059860219b43a28858a0af019c27a80910e4a16825f7c0e5152a0c044c34a95806e1a84a8e8eaf20ee395418085df09ea179454a43819f82044c1c0952719890e0608481130bda3f045f7803701421f843eb87dd1da20274a93905701ce4c2c156830124560e0429083331d59415e084805f2a4e00dc05087e10fae1f74768905718524c2c100851f1e6d2fbe01b80a10fc221ac26187d70fba3b44988805f096a025c1a7869d2a3a3ab46628c290a422fbc82b80552616151c79b82b90562096c0a981df0f793cde1f68055202602dc14a8f369fd30c5c336875b22c53f066cc811324d5209e0ed8d648f9b0c5c94645ed8226036c2f695271d5517b606d8da085270a4c2f6882683bf479c0ef87cc9e6f04dc2328f369e3309541764f158aae150a703c4150ce21d6c8af4be981fa06fc0934b7b836a381a472c257027e4902089c11316f62fa401b8edb11ca06a40e3809f26ce38a2472cedb008212d40dd92e711ca1f742a28ecd02ee04a407880fd1c522fce0eb938c97d32dec089804105de036c5f48eab184e30ac72a81cd01ca05bc252824b17e63c641c1832f1e293c6607281cd02de1294125804106da51bc78ac90502d2160c0b24bf382de010482c858301252fa65f48bf31e2a3c627b6c32f28dd3c5601b81a91e293c6601b8f152942010401b84c10a8a06d40bb8f6d1c092fce28d804105de00dc0e680e502de1294120824b03aa17349a78889110e21a476884c101761514191919b02512fa602082ef01b600dc61e8c391cba0734072816f094a2fa412585cd269e222443484c10a8a05940948905004a51c25f4c0e502de1294120837d03aa3fa25bdcbe9022635d46cc80e5039a05bc252824b0b9a09040ea8b7916ee036c6d0804105de00dc39a8d67036a2dec4448bf329320e0c197890502ca15149694bf38d3a14a428c8da296f700dc40788690982151409480f124311ae65bd84c28cff45a404f91c50fbe097c8a0411382262fcc76d8cc50d7206ec8b491c50bfa19fa35cce7903761ae25f9c11317d33664418c03721911ae68ee91688773056c40088310655044e177803717d209641d581131aea395464f8bd1179a146c8a087df10d2027c26181a90bfa1ae2089c3b907560bbc06d8037039a525c252844b21622fcc3ac81130e6e31b46cc8b790d72197c9d58387070603fc161905e87730eac17780db006e027407381cd292e1294225873721622fcc3ac8f1902273f046628113244a0ab43ea91c510d206d42608e290a8a0ee27e0c1cd075600dc7e085fd098621c443587db11164d3c9e69225806e044c156930a9f830134146802502e64c0278cc09d01ce01346368d9916f21ae49d585fd01fe45a4980812f036a089429c8f191acd2fce12c82ef006e333461b8c3b1d56368435c851b0bfa48948a04be9806e4c0c5f48bf3098645a4435888b1f824c6c72a4fc190e21f6c4338ed103520bbc01b84a529423f046624bf397e6395464f8e3f04be4dca5f4cc6d1b3235fc5bc8d75039a2fa2981c037013a039c9818bf3098645a4a508c2b0e6a54ba9e9d1990a364d3c05b81510b9a50aa5f9cbf3185639e4662873504be52347144bf3806e2fcc78a53cd8bb633425f9cbf304be4dcc59a8735279706d46485373806e4f225f9cbf30e6a4ba2981c09d01ce07346368d991afe2de45f4c7351ace2fa40da916897d3359c06d8da105de17f412f81b525622fa43ef866d11121a74a74522ba61648ac80952e18b6a101c954c74508a12fa601b84b5013e23943f085450fae4f2c5f451dd84be4712850ced1202541f63b18a8497d318fc095842f05d600945f44f1f836a35a2740c52103c64b825f4c01f025123b62388696866f0cdc85048c587324f6206dc4bb0c96022c462830f01b62fa2462cf1f11da022c5f494311e3e00dc4628fcf1d012fa683e808b1e3e2fa48ee50ad838e3c6283ecf1f006e23146bf951d1cf104f61c983970509036e06d813c9e3f022c78f8efd81b641f209ec2cb29fe04f2366c6451df904f6165804323ba0944a38940f050a0e4c1d686150d9a1b642f990ad20b6009c9c1813c9e3f3c7c954808b26e64772954cf1f0116051401b8d751caa47742fe94a2a537075419180baa1430cec1ee5093859653fa7f4c32321413c7e17b81451afe38fc76d8e789e2b545404f4edba88a3df49734ebd85fa54ea621c415271e0b9428493cc93c30a8c75e418b86663f52089c03713c20eac9db85fd004a130c980887102a21f6c8cc408b822633140898145006e39544628e7903161f0c05085fd0fc21f5c3fd82fb29e237b40db8155011519fe15689e08317044c0a28e55118a39e4613834f0c9600dc17793d31d5a09446218d99066241e4a6786471c5219fc0d68ded0316027a621cc25185206eca73411382263b6c62180371f9e4a646674edb822623146554c43896a54e404b929924ae333a0d8c06d0586189c78f41138362310c94d85fd2552051494c82fb1cbe044ca788df6988700dc05087df11124a6c0a28f932a512dd61998fe8836306c45ba483f809a0eac4f093b7004a094c78a812e822700dc0db81551f2e45a43f085fd0fae1fec045c07f0116044a0d8cedb1886))))) (q (q (q (ReplayFast.packedGroup 6 0x2e1628d954b170a06b45dc809f000200148d84eff91124b044434bb9970a075caa581ad0fba3b3428d8bad9da23bfa5d3c51b262206a4a184b85976e2e14aa59311174e1f74768945329792e9e0d48f9720ba071c5874b85aa962e143ee8ba7262206a404f8029216d2e9e5dc927b175a2e9a5c2ced12346552c1e683cb07820f3c0298001170a06ec04f931724261f8c60e915717352e1602993172a96306428d80992ac2180c90990b700864ab45c2556187960e5c1e783950732484cab081fd034e142417e82eaaac3460c5be555f86222d0aaaec3151f21552e5af954b2aba4c445db555d83922edaaadc1c92621552e5af81d70a36552c079938d102622349f85559807e42daaa5c1d70a360e5c1cc954b007e009c02980b71da2555e443851b27e1552eaa59555161d552e0eb851b008e17740d7954b102e227c10b85b302a2151446255558a36075c81f95539da2554644393f0aa9f221c9c9418b872e0e540c5554da1ce301aaa5ced11d9a19faa9cc045099554560f08b3ca6230f2c1e78395073245ae0fe819ea1cf0e5c1ca830125b12eb617d8b4296cb0c8c7ea4b4589ca044a5a1c2cb22d50d9e1b38bce967f036c5af4367980e54e41b34b15835a3f7c82e4b139212225c2b343678a2e3bf41cb839906ce3efc0368027009e2cfc5a18b1516262eb259fc397073201b4013804f00523bf40d781db167e2d145a984e516c92d162eb851724d2138c8734b3fa6062c2a1b3c3cf079607e41b380d711f90d9e77e85d70a2e2cfc44488ad1f26138c98881db06ce2d0a59fc3cd07960f041e787df101e54545a2873d167d54e66038397292d2d969cf888910d20e5c1cc806d004e013c026804716962d4c77a919b16c9549e0e3812eaa2b3e5c9338b0ea1cf0e5c1cc935900da159401385c50052439c45643679dfa0d9ca5ec3cd07960f041e794d686cf06ec27185d70a2e41743ee87e310fe3bdc42c8745262207541ca839311fa3dc41b3836f08994c462e2856526b13dfe0198f7ea16f0e5c1cc90b6a4270e5c1cc8041216d45c60309316a047014c0134fbb81e646c2764c2f724f63b248ce4013a622004c33b8fbb297a3bf462b862d1f0a221c81191711a0606bca8a5023911221a40c28d352712408c2a29212a2e318b425a91711a0d408e32584e50062408a7ddc0971f763e1444488870fbe549aa68c1af29a154be005801125d9549ea978efd0662549aa97c00925d9549e050809f05de54ec5cb542b89ca036a988d311285552f6027806d0a4a52f2a92c817042d548e2a284ceaa2b3b348b88017237d541607e84192a094c469888d3caa270d9c7b8408b811623f2988c06d0a4a004c33b9311009e52f62ae84f1099e13749ea91111e0e009c1e88fa71ee1528e29284f100da522e027948aa62300ac04b80130c5a4c440dd809f29461f72988c02b297a02841779310a97b52f43ee54a39d9a528c8e754bd812e18b474e84b5239d528e25a8017237e38827ddc5191662499a045c3731ee1004e045801300da149428c84f11f7613742b2861f0bae3e14447888711b621fc5928323297944ce28c94a2811737b4045942a901b13c49ea94968117022c69e47cf901a4382045c013097630a404545f78bee18a2273c2170b8a21fc40b43e583aa5462045c1b71f2e1f843fd83e50fc63bdc3ee80970c5a473c8e588590972004425b854f0e8e44cc3e7887309cd004e009808b1dfa31fc77e950f18ad022e0458de50116004c69a950f9fbe3e5a045c0131dfa139404587ff19e9004e77e8cc51a7a3a74015862d1bda05542a681b9096a004ca61550980563f3aa74c3311d793b6612b8ed8973f011c5cf5103a2062e1aa49d2f32925539e2a2936aa94717749d4514d8a1a4532a4bc33105fa1054172516383b6458c39e548d8fbe499aa41c63f22a950c659880a2a8573bf4662542381fa541281cc1af207119563a48654a7b30bf49c74f5d808a13dc7ae53d3882a2c829e6c8c723394dce27193e6a69f3efc68c529ba5361cf298bc0451f514c46198953a96430c045905303835a3f7c04f52d389ee3da295cc04509ee05a294dd4c924d7205445945e18bc214ba920c04509ee4764046522b945e28241308a188073489467880391a39489601a80331b994776040919c973f0c54a894b9b973e2e6c1ee4fd79fae3bd28e2c03d2a492d165a28b4307b9466e1989142a2d7010c09e5163901e22b42e45141a83a11323dfc1bb0f7d43260da8db2a0bf07ac98b4f2f9e5e11327e0c14b09c13b6630d87010dfe4d7a703d2cf0141321e0e683ab08950d961d58364972f06ec6434365809a0d9254ac0672905110e221812c85870b2416183dc8cff075c76c938c86cb130c26085fd0a8a548a089c11320be0d947b595271bd90d9682f8fc102260d922f6d2b91c0e19ba1b2d12f1bda44bc02f836505de2a521b2cedb1b862e5c28d803718fe17b433f9355035216ac2528364a0bf044c82f4a95806e4c6c44488870fbe3b4404f8a951db649da54ad12f01ca00dc3ef809f0352146c25a8097094a06d46d9884902fa18ac54a8240a0bf44bc6ac45ed98fe2e5c2f64fc18226036c8978df4952b4a6c9c74871820a06923edc415089519fe01b867e86cb0d9426045ed806e45ac44443818dd6151c1dd429384b60a4a1b2c05510ce21c44358ed10fb6) (ReplayFast.packedGroup 6 0x151436b84e32a7239c22f5c00b1956247c2f58d21188e011427b90e9099637446bfc54513a9311e2f58d211ce220cc9584bed8ad2169a2f5cbed1c7e17ac73f800b195600fc48f8321016207446e8957b17e303cc8ea4bed8bd639fc0058cab007e247c89445eb801632ac48f85eb1c7e073c8c645eb97ca192c0058cab2ade247c407873d1ba243a47388bd71afe3e14ac38886801755bc48f93a11112221c4078ed1001617ac71f8bf11c1e2c5439e91e71a4237446bf8bed23ca39c25f8c5eb1c7e4e8444487df24ce56422f5c00b1cfe4e844438ed111121f7cab785eb1c1e2fc46bf805501720c8cac8802b0142417417781a918852fc605581eb1a4200ac050938105de39a420a80dd273117ae00593a1110e3b442f58d21269a35fc06a8bed1ce2073c78b4bed9f7e020a2f5d3a12af22222005d3a111121f7c0058d2120ba4ba42f58e3f274222243ef800b1a4241740d4802b01420bbc04b888b0fae221c76888692ade247c5f68bf1256e37440b980fd1f5a39c425a84e5270e130c97992cb0a8a17f43158d7f025619cc0f5842f288117ae9d088890fbe564c005d3a111161f5c4438ed1111221a47f5956f17da2fc48c78e71096a139401884c30982151437585470dae011c6238e3f2b0a21642f594c125e6383c0059450988f011c6238173212a35fc9a68e0ea31f4e844448feb0b9e56542a285b30352463aacac4f126d5042e016810aab27499c690557f808a414c26586ff2afd56467f98d20ab1f020c074558d8c7a141c03390bb2ac214dc26d558b808e4622ac4c80f2b0f3b4433f55858642247c0d481b90162011c6e8558380ce1374a44808e80f71f7476890a500f5560631f957f8c8e185aabecff31c1d55ee2a286d7271639c2abcc02b0fbe50c2abbc407294d3c3e0e88f0eaaeb0c84ab9c7592661491e17a94110fc63bdc9235571a01e42f485d556f8a2e39e2887c1c702551cae19086728bd717ac326872b221d55b60da905caad707247f6550184a25402ab4cefd02251eae3d58f5e87430f8c08883a0aacf01341d5828c828304fc0a080ca93531df44d45565a6ae270aab1c63b0bf54bbe2c492eea1833b448605561a3e2403aaa9c7491f61553606684790195552ea8f92771a29547e0dc81bb19e95176021828907e6541c82d9520a887072c07650638a4a418aa18c1b5013d2f862ef945c828f14fc0a3810697770154a214b6d96862ddc5b6851b079a0f2c1e083cf29ae01545dd87dd1da2545405c4bbb86ce41740d48bba96db138c767836696872ddc1b38b0f028a50c41cb839516862f845b6928520470c8c17e82e496db014c98b8b6c96874c6c4438ed10a360d9c587814520460beca408b430646404c5935023a04654561919481872e0e5417d82e4a047014498d88871da2146c1cb8399204602e2a18c035161e0bdca8e8b76a7f701b429284dca5b7203c0c64f57808e072c7ab4f118a1e3c4296cc1cf23154156293850a9eaf0e4c1cc8f569ec3146c8094eed80823bb23e3c7c71005311e28880d51e21307e0e79186983b13949a9925921492fee15b8f0497ef0e5c1cc93fa97af3bf40414bbb872a0e4c252830f08952cde1ca8393062a2cda5dac0df0a1e073c82a4b9b872a48a250ec3cd07820e5c1c98a1c968f439c61c4b37894a112a08cc32302312c661ca839903d6070c0cf4b0f978a30e24eac5cf25850d9e1e683cb07820f3c1b3834f13aa2f145a38083161e2f5c60e917101de2cdc58c8fa900a2013c5fb82d11736060c15b893d82aa24f258cc06d168d2c3e1b3834f178a2d1c0418b19161e45c4a598be0961f0d9c5dd82f5069e2f145a3808307260e645da88890fbe028c84b8fd3014206a45878b2700522f6e2ae812e976b4e7c4ea8367069e03bc5dd82f5178a2d1c04184e300da4a5c29284dd1f520c8c30f802901421f9441d88db06ba2c945d38bfb00a2307a58ccb19168e27541b3834f2a3e0d9c1a78bc5168e020c5da4b1986ce0d3c5e28b4701062c645dad17118312c661b38bbb06463c1415b94090fbe222412c8b4716320d1c5da8bfa977727545af4ba7872e0e548ac4b4793aa0d9c1cb8395168e0c8c5d38b3d064a3f545b34ba796ee2d1c1918bc506ce0e5c1ca8325188e0bd47ea8bdb16624bac5d38bba9663146c5984c47872e0e547ea8c46979f222444387df1da23d825a3cbcf06ce0d3c10382ef168e2ddc28d92d91ec202ec3f287df107622241af820d0a5d4b663f587f11da21f7c41d888701460d7c108852e968f27545a38b3d0a365454aa980ba9fa33f44a4052c185de2e22909c5dd25a12f161858b89872e0e5496c49d593aa0d9c1a78b89007e01847d44b898612081a4eac30906ce0d3c4ea820693bb139494349d5a0620f041e68367069e484c16889d5072e0f3c1cc8083178a30745f08b2705e60adc0368027008e060c5c4815513b9484e0248367069e0f341e0839707260c6c50ec2d90509279e0568503205d27561b3834f22ae0c249098061040f0f341e58397072a0b9417586450699080e103820b04062872103c9e7040e27525fdcb39056e2fea909d157072e0e5478582e5018203b2818c397072a4b6a5c2c6171d8120d6076903086231b6c364839707260c4402488350c2a0a321b3cc0706ce2f3caa68b84a2af012c7d44b85970a2dda5dcc55d26d5)) (q (ReplayFast.packedGroup 6 0x2bd27b9c9bf13821df44e1494b806e3dcc26243ef92960fbc4a45581944e57ec518542fab020ba286ac3d1058e12ca1bcc37921aa12ca1b8c46d06e212ca701d42f11d136beaf7861a9a6311c43ba479d88e21e742594ce99b5233a2678cd03036633c2696cd310e9234b2127c043049d27d60d789f499fb33f47018dbe99fb06bc0dc8dae941f16bc5074ceb8b5e28ba674cce919fa33aa674c1b9035e33a2b05c1b31a01582601f80a88f5f1ebc3564a0d8a9a28325bdc1bb16f556160778bd701d5508e17b800a94e70bc40054a0b8a365612502c0831d190a96b048255054a0b922deca0b0b7a16b42d48a04941729cc53d85ab141544eea1186d72275582612a80268b7b16f4503424f858a093ab00d6011a0e06ec702560783c636aaa7bc51f29ed58160a381070a76165ab01c1bb1b8157a62e995e8ac0306bc0da8d14a5f706d40d98cfa94e314342684a3989ca4bea0c3c461030d279e4ae895f0efa256a1f7c351128d0afe1f78295057d26e63c4877f147125a62e985cf1c8d13b673884ec8b7f25544a285bf12bd258e288866a92c301244f345bd94e216bc53d45bb92c616f44b485bb12c116f62de85bf1371089e11395ff88de07e251dc783147557f65148a2b0efa28b293ac0710a4649d2afdc7891465093e127828892c7270c4da85c112c557e617d8ffeabef315c2728d3cabeb52b426d8523054557763be8a7c819301ac19a80c8853b0a74aee54e789c6539a788c0d51e214b7606992dcabe705f427b8092a0e7019c0be9072abe3173caec55efa87a132a8e9c8650b9e474aaf6c4db295a148ca4455eba95e4482962c17d00ce13d4962552583ae3d2ca924cab995622a28f7c7df24f52c268f7851b161157a6a6181b91152207410b55e7837247b28eec7491ff5190e8ee93528553136426d85f105521b7488885a50c8641aa908c51f24214f3e02a93ceabcb1fcca295167806e459c8d15021a4ce06ec81055e3807e034c05655e183c2483aa09c52700c23f24046808f2a9a0504a0955df866640aaaeec299004d1c7638e895a93cf0c144f355db8e721dc29b1c55d26c557662a692c2abaf06a48c455d585360d3296ac05104a241e417d92d50a06191c84893470dba574e381828c9de7149c779426f8c7e0ba2133c02f00f1001e137800704cd57460f08d688c3b1b0c30e55cf8db21b4c2d35529aa52397278ecf1d070957360e8958aab970f441e182d0ab93146cac49444ab8f074448f55c581a64832ae1c50d217557062b295bf8a3e06ec90855bda8961f74933535b835a4d6a981c0372605553e976954ea6b73d2c3ee935a9d974584765934c9eff06f47bf55bba1c249ac2e255b9a3ba4e4a956c0970a3e4ab2adbc025034d56d6049808f00ca47621a5c34b1d8956cea1881b526cd3c9e14a83511e4d39e614d8e78ab630e4c1f983dca06b108481a55af8a0a141c3a14f1b8f0a2a0273fcf091e3639fc56a55ad80ce13cc02290e3011e15d4a4494acab573e4c92c91a2ab53468c92c8f84aac31434ab055a7808a13cc0338090ab4b0adc00555a38c06002a0d5c1db035544fe2f1913e9e131d7c7844acb8f0a2b2a834c03320d148365fb920ca99700b4a654ee386163b8a831d40120c51cb622c872c921f148448742538c12094a3d5c3fd0f552cde0e78b36a3f703f48fd43119e1a0c421d0c6ef074155d62889574a44b00dc91252dda2e24b723e6c6a10f99486e322921a97930d9c5e4484b839a212a7fcc03d1ff1236628e88d8a74f14749d355a18e72142aacfc1551c1d49e607981b325fd42be2a290aea42348449e787dd24f156762a28d20a8b707ac06e88fca26f018406c81eb28b644daacdc04f02e6157484a559989ea3da292dc51b00aa496c9aa50a981c6072c02390a8a53b147c04c8ed1108a00448d151b39f924a744ca41ab8e7a175c0d58155236544fe257913eab2f21fc9f355938c5a147434052f7876a1f943ef8545119e222497b55918962407a85ad00f273613fc85a55899112562444349f583ae27d2ab1c02f056e01f2129c2530c46558aac3c0d701054c3615b930cab0b14b49279198aafb03fc848557b83964392877c0310fae21ac877930aaadf13948e255538db2185aa9cc31f0cdd3d4e3498f53208916e60d485b8aa0b15bc9ac54dd8aaa132aa60c2f70c5a554a907c521241d486e17e921aa733011427b808ca18f00748634ae795ce2b143c08ae8a05b0c0c81652898a9a06f494490969df706f477d9096a66b00d405052e985e6433a8ebce1703c636128c7d3351a39463623982eaa25339fc78d4f099e3639fc78450f588f20d3273fc7851cfd3c263be8ad29cff1e2c5834e7988f20e2a565c77d0f062b2a738c87711e527161e1849708e62712734c03721ea131271fcf891e1120de41b80b890530db44144e0f837246b2005c00b1cf137468eb87ea8d1f1a3c15385f69a43442c0dd91ed11520004655c7e724c9247e1848f908daf1694a8245eb836e3d247cb400b8bd6383c0058cab0dae247c45b8e3e923f247c0058cab0dae43a47388dd11a4200dc2f58e0f01fa05dc02085cf24ca06ec3f18ef70b661514a6e4dd18bd655f2623c5cf1cd11b5e2e7800b1956374436b8d212af6311c734c5b31dee22349d04c47923e06a40dc918d1c7d1b5e6e885cf2ade247c4ea81bd1efe) (q (ReplayFast.packedGroup 6 0xf0c0fe53f587fe10042cf465d8cba199c2854443888604a2998c75906164cc29f6c1d11fd94f6e18e9566a3231d248c84eeb9dd6001a9bec255067e51329a1c30d0a2218fc339918b086a48a29a0c0d5183d4cee2888047038a4fdc97e80eca66b0724aae4ee587a20f0c16c46b79e420daca7f46b19e423b9417346af8d6e23a438c86af0d62225658987688d6f240c44a87690d6e159a997c1c31dc54c663b186850c3e170c2b294ac970310c45c0514b84a6452c36e51018a9a12d42d9889f11462114435862b2202423a937cfeb109249bc2da52fd86323e6296fc0e32af54b6e2e7934091a30bd48ce88c711a23b443f38ee700024e02960c5cf2751497e2e483230ebe1a5a91cc2f3056e4fd28f4c51b09ca4c628efc1c52b15471631f85110a1546d6209844aa303078c8c0934ca2774bf49a650ff85363cfc16c50fd80a24244a4f50e7a69a078c07992db0fd53dbe17382e904ae105c87b479785ea1e5c72e4dc9a9fe03eca834da98c92105c816479785e21e5c6d48611001536a6728800b2452101c31f85fd1caa4e0c7028b83255e45a43ee84e51d9a327c87e88f897070274b00479785e21e5c00547a3882a0bac12b913a8f2f0bbc31f809d069e3c8412894f124524eb46d484071c0a074c5c18287051a00a40218f6f0eb210a487387970f460274077809f12be25444ad87dd0f0a3b348418dc8a1cf02741a780ef12b13dbe14d937d08a92e0e04e82ef29e24eb40e990231c0a48a431f8f2108e636a45c4834f0746108c5c180ef12a20d5c9f68946970748a420382510086439c6df8b831ede41a2873d2af0fba3b345c1d4a703222e0c078934285430a841a650df8b9e29da811c63f0a1a48a4128861100a248e27fbc51f064a3ec63b186849eaf55340fc4f3f87860d3279ec0710c4e137276bc30d28993106288830d2bc5233686787490ba2497c4664c318e761a5a5edc06709ea3b5a5dbc2f71fa52ec63a986dc974f516462147f981321fe25c2c04d2a012df61fe8f5e917311c482246e38dc614d445c4b4baa6e277a1d0c47921bd05861d08f3d02c12d1e09c815e8def04b4027804d0c350fde37b83f7076105360a6932e967b04e429a81110ace3cfc0ae4b37abb63d3c3384b2b8a320252593c3ab02592c7e28d851919cd1b260c586c918312c2e07991b48d931b245a38c06941718b4290888491f733a44ac46c9984e301c1b381450d92282c59346c9980e2c7c47d8fbf163e301c1b3814506ee0a2c58586c9169655bc17792de8d93301c3648b1f980e0d9c0a2837714162cf4585805509ca3f5c94295151695282e1b38b37180d0dde6038397072a282c17f83769417301c58f8b0f16be05145054b1f83163062465d55916b1062e5ca8c07163e062c1988ff706cd062e595809d03162c3c618907f11952c7e6038a0b163e070c25282fd21612db62e790f296cf3b4c5dd4b1f980e2cac6138b1f036a06a41c98399037a2df40278bda96873b449a64b1f980e2cac5b68b1f013e1f745db8f4b16ed2c7e0158035163d2cce2c485830f752cae5998b2b16b12cfe0d381d29657012caac8bf7166e2cac5b98bc92ab62ec427d95c7171913ee8f494e709f52cce5d38366964f062c5b346c986625202188c3cd07820b64a86428b8d920a2c18882ef2c2e1a9a364d2c105150c461888c27166e0d9a188c31100160a2c58782f716bd0dde9ed91de8623439c14582ef0db61b241cb839507260ddc30a8311050d0dde14582ef072e0e541bb428b85162c3a346c02b1f610a2e599828b1dfa31043468c271f7e4cec59f8b532a122c9a47dc0d701ba232e0098bc88d1b0a2c34686d10c8713c49fd437780a20dda1e7c8fb1fa50dde09e831186da0b92145cc2718822ccc1b38b0f11960a2c1bb80e306224cec60c91c500150dde14588cb16662d0c5af428b879e31045878b331eae2e1414585fd0c850a2e87f8b4b00a20a2c1bb94aa970b2c3c32583670db61b242718b5f01c60c445c24f5796da002a1e7c8cb1882146459983cd07960f041cb83cf072a3d5c99a87dd1da22ddca6b902320253d5e1b38b33174f429c5af48cb91962e5602290b69197232c5998c19161e0d9c0a28b5e91972ccc620955f06ce2c3c316864b0db61b2430b96151eae002c60c8b95174e232a620c68d188123d62e985c4905b07fc12042bf8dbe0afc3be882d11ea50d2a97c3250a4220da776c4e5279130e64638ed12a5e3b9a5b2c39307323bb2599c68d161e192c353468d8d1a40c461c818b16ca1a341e683c1072e0e5416c8c071666309c1b3961b01aa2ddc02a851b2c3a584cb08561d87263fc2b0dc39512c21b6c36496130c2e002c4ba860321fe30625d3c60318312d96aac868c94170d9c613468d974e2ddc6138a0b16be0e5c1ca8b652636138c7ea86890d1a4f425b2c397072a2d945e74a0b96be2c3c6138ba72c360e5c1ca8b3316ee05c402a8a0b0fb92d0e99d8b42ac37062c603428b80a20a2ab0cc5631449585e5d38206a2e32f5c8b88c12ac2b13dc7605613ab4a52f2b08cb65106d583e44383231da24cf2b06c51b106d3c9e28b85d5120314bc48085c494173b445b2933c90870204297429589ca00c402a851b0a5a4a1450593c9110e0a541f68ed11e4e02dc412846588ca04dc42155fb89ca282a2efc5db0bbe393aaf7caf30efa) (ReplayFast.packedGroup 6 0x4e82b2ac40f06860ba2040c4bd01022caa1ccc40f068a0c0c7ff41a78732069aa66c06104a20c1c79194cd170954f601280fb2a79258618a9609059625842168ff08d9b1a7c36656539b524242b28c1a92201593e2a685b2ac9b49649cf564b9da244b2b24c6791091436686c818e85430bac23c82a0ac8f173c2da534380923c8c91482512686031c06091c5004e1d04b22c5412755258e3a28962821700bc4448887111621a43eb84c3098201f412d810aac872004a23479b8f364a027bfc5cf1efd493e927939e8eab1d3c3aa56418b4240a42cf563f838610549fe4391837e5102176c63f05d90e3e1c783910f791c0e38183f3076142fe85f905293af064c006912c841b078c28f81b5233d08163cb933e8407080c1068209040a275ab1ec5a5202940a637f9028ac770c2478556398062131283dc5452735273607e8047034247ec0fe907b21b9046e3c087851399045e08d8005022d58de92c95e0ab4306dc2eb8b16a497492cabf4fe19fc203aa822d0452b421dd2b1ac6f30ab64e6ab19c09725d958c662b81bd18fd5426a8487baac5f019c291962d89ea136a5d2c4f326b1225620a81c3174a0bb2215c2ed08560b9a397c72f112958aead28e8aac5310f43dd5627825e162c093562585ea504261cc62d1872195ab11cf05001549c60dd9270ac4300d48cf561f83a6029c226561d8bae3942afdc0312bf520f60e88d58873f0a6c34a4187873e20f40c3561b839a0fdab0bc1c92311585623a82ecac270c94a145611810634ca76ec0831b1908f611e8edcac17020c74f5369878e4da2afbc473245157d614d947ca1eb0a6c87a48eb8c7e23aaa0dc317283543561e290d4a3fb14448fe551580ce57d29b1c4f726c5218e1f88862a253120489450238a4654523cec30720451d361fe879c8de31bc43a64f3d8a463cf2ac6c01f224d077e1c881dea8bb0e4ca2e407b805601ea9fcc7b927f1440e04d910289cf174c273558b8a065632616c0331859472627b91c8a42706e4909557f8a321782009c2010025291e28e8a46a8771bfca1d5521810603b2a34c1e31c0950de11f84b291db11b44764161826e0582678c90719e1503e1a682e6a64b1114992537b819a08a406852c9884648a295ec68b1e4549c60f0919e8f4b0fe43d24fef8a9a37e27bbc5dd2b113be677c85b69ecb0f1c7bb4f4d9a0a06cc6794f3b8a0655fa781c1d5265d2f9631f8415061656dc1754901838607ac77148eb882a0c2c95e40f78c2234d42fe80f718ae00c44758d15120237fc69e490181ee1844afb8d3491d705cc0268b6316be0eac0e6812701fe556a37bc03111d503de3088d350bfa03dc48086f70a8a12fc435888b17ca34547c98d3c8def240407b86111a6a182430786f717cb13d41354b13a4de222237bc1770bfa345469e8dff000a145c9288889152a203c13e86f7025603f40d491bf1a0d24066718177162634f454a806709ea2402589c06709ea46a207bc4e301ee09ac6718d3d152a019c480c8b7058a341c0f1890109be136c29191109203173c28f8565120103de2718177009a3454589827304fa0b3416280f719c62f9402991a881ef138c5af80611a7a4d649fd814d1d8e444407b834a97cb174c026810923461fac7f5880f2b1606bc7f791be9627138c7958023063a4eda1ccc399020a4eaa486c51724e124262e88df2920f06f47b248f1837a43ca458c04d009218442fe88b1117734f46f691831d3922c60268043009200a430885fd0e8a22ec4588cf51a6a153484785cf26f522c647588b11bc923ae27294b09177315c65f918318fd22c60de8b6c912751a42db485b803600742b485430a0a136a3fac54327551b9e6c481131b211b862be85428d6b0bd4a97832500023c0a329cfeb0bb61d242d84605837a582a12fc25f0ca61b9c37088f111d622ec45886050d6a50da3e5c2510606503a031c0632a410ef6086839f10823cec3e4885b077a056a3d5c46f08da033a3d2c46d06d212ca3a6c7a516f91ca62f188de83f709740fd471ba82e19b237ac6f30f551ba627b8fb88aa7469c27045358dea2df2247c10d0e363d340ad42918e260a9c1ee41798d260a9c34b41398a1a184433740f79a2a145c2e981d501ee05e42e440f78272345407b8be482732d7c5b181a92a96580407e92c9209e04e40bcc8af111a584209ccd150a2e174c0ea85c50aca49d207bcd150ba63fac2da91cb101e145c33b81d501ee315c77e8d2b2c22221c448887f103a171410b821929c214d409c845f16264a520a9c50d099503de28b85d303aa03dc40b881b10fe22342e292510aca138c9ac40f78e521ba42a285d316be2d8c5ae8b6103aa3b5410b821919ea054c0ab845f0f024a544838909121a224c45887f50f961d34148848f0c9605e41a78d0701064e3407b855282f3413c0e38178ac233e1468a558b9a0e427467a55898a3656242974227827e089aabdc27b1e4117fe38a85fe9087176c42190cea85350a49d0556f8eb20eac18e93b2aabf0c2c338555d806e4e02703c51b1c0d556e6d493aaaa6f2bc4579878b158d545627a862327a154369679408aa131a1c3da55018a2e1754a73d2cf2701535e185944ca9733b44316884500223b9aa4fc3231fbb0c0c7ee4afb8e2a1c4c26c4af9a7023b4c7734acd95f22bec3c58acca8b3188ca5c5435878e)))) (q (q (ReplayFast.packedGroup 6 0x44ac24c47918a36354224cc06709ea405c2b4856b0a462bec79e90230f223df424c8c270eaa5d2469e8eaf1bda1744aec48a5a11e2294b274499869e1b2424c4f7d8f22448c74e44998d3a039418b849929313c9e11a812a9b2f366471481e315f9126624c89048f23192c587852300ce448c03987911e4e5cf427a9023202e3cf457d856b0ad21d546cb97492be235626cbcd7b1b2e2ffc28b8f7d01293c9e3c8864b161e019cba0973d09ea408c80b856b0ad21d54793800b26ce5024b5b97430fb94d9e70d92b1836a4d9c958574d874a0b4a793c64b161e13d48118067202e15ac2b48755116e002caf88f26ae9749d41ee57418f22192c587806722465cf4ba05749952a073445b82d3078612847c481750ade3d6aba3d2c11b995d1619196d8ae8738d40da8f4b1c695d0627a9023202e15ac2b4875500163a2cb5b8ea89e4f37e4b5b8ddc8f23192c587806709ea408c80b85650ad615a43aa879119c6341c6a481e31e4d1e460e18d490f223c9a3aac52315f63cf434d85e3093a1d549fc573f8d3a0c04aef8f3916e95cf607284a50d3a0ccc1808382a66f146c2ea8f4b266d448e891850d217613cc0339017201e181c2918afb1e7a15d4ad382d307820fcc1fc90290ea618e483587410616113276fc4f321c6422479e8edeae77011427b855502a5126619d849907055ce6b8a865cae6f1744968573582fa4b5ab99c8891fd65b92b98c1e321c15cbe7c48248acbf0c2cb2f572d853a0b4a500c31d14015cae3c28a34ae5315346ab5727806a00cc6e7572382e65c8ab6dc0ef0c723e8418596daae4b00fcb0b546983c251a2b91c31d2dee0094ab35721838623aab8fc5d11a855b1629381d501865b142e4571d80560832b8dd43124ca381292ac51124a95c66185896aa24f5a9c8935527a5561e8c36b855f2a4d412e18e83ab2095413e0f981f5049e413ca838a00ae2f2674ae785a70d8e186ab8ac0ff01fa169aa93c6c7075e169c07e9526ae27573c28557119e7248a2b87c0fd004d0de61fc8378ae1b47cc2855703ae063312b85c0ff23e15c260448286ae0f009c2a08106ae0b00840cf5703ab4a3a42b80d5a51a551ff66f687fd1ca94a3669f928d1a854ed66d490f6a033406482093b48fa305cc3e853db81fa0d3c0c58051061e0eac9ed94070c164a7ab7fcc6d2272333ab7ec173213920fe187883ea0b706d482d56fb9d165be60418d88adef0eac0e69300adeb4adc6ee56f38a065372b78c3ab2dd95bbe0de8d5aaddb15740bb812aa7b71b5c2ac83b6a46307349ed83ab02de48c2b75d12f1aa555f60b7909ca0b7427470b4fcb808603f47e54dc9875601341288645060640b43e593b52762103c99c83a120b637249a2814d029d4a2e1288da929e255f4013470d8e121c3494556e9863a4a32b73c1310b064462767c4f71d9d5b962e785b0adc749649d0479386a61e4a3e8c55d0fa15b863a98454aa5b0eac0e69301025600942a2952d27b55b7e0e18419034553ee19194faadbb18fcb6c56db804659cab6cc30b271d5b5e8f884c8adab14348074e11ad0a3842978c5e325e14a3634d928cada711f41a556d19202382ab67c0e5273305f49cc4bffa81232cc746817d17fd5b362f18d48ad97151cb334f5186023d42b64d21b1c692cd659a96310e6a3242a17c54502a54ae61a7818b25711076180841d285d3cde7688f36ad8f06d470d56c58ebe48d2b61d2f30d755b063a28feb0b61595e04b91cf2cad45cea188e1a97ff00d45ff8c07013e028495b943103520bbc6ec8e17008203f431f9172ad7f1774b5ec1bb162d5aee3ef92648b97215c2e5903cad73101499287b49aff35fc6ee5173a2e61e8aa1ec5f128795ade17880352d6b176c7034dd3a752374ab59c03520f70bc4703479183aa3b8a329c5db0a5e222442186530bfa41ea38bc7490aca46442e085450f221c5c2ce56b1a1ee1322872c2f52485066681a86dc80cb094479192290332106c01380650699362e07181c121c923262e788c9274128165028d8aad5f19bc33987590d555ab6071886cad57035443651e3839e478a48fc1cf123d5aa602596a7839e46225c0c43517015a9601f93bead47038c60f5333a666420ab50c54d25655a7e18a81d11f215a7602391890396449ab4dc1d12a360eac043812aa43f4a646384f639ec6487ab4cc1cb21995516aa28fecad2f35ec84e8d6295530d445545479863a51e2b4ac47d24695a4e7f98e1aad231a443d9568f8c8a4e0a031c04304a21f2ca678063208137fe0188dfe8b9707543af85caad1b149c7f3568b9dfa34aab44c0831b415a1e3c089caa7d74facab153c385fa10549e1568582ee03f4b41c1c71f5956de20a938f05d6030cadb56819fe6388aadac4e32b6959f6070967cacff06e48e5567d862a0724b04567ba66a07240768f16acf33efc6385237803a48dab3bc5fd1ddf144431f8eee82eb05941ee8175232d59d66ac8bf11acd59ce1a382e6ace357346ee566f90aa3ca2b36cff3191959aeae68d58a82700fc0699412a24f03b489343bb877659a24b1c62b12c559a604d8848accf0eec424565d89ee0114b2e5665a4363812b31c69d2cc556be20c95aeacc70c5c3a99282acc31dac3db565f882e0baab2ec55d02ee3e3404990c704fa04b2b2dc4f702ee431c7d65659806a00cc6dd5657910e) (q (ReplayFast.packedGroup 6 0x4db4443888b1da249343eb8f6103ca079c98582b905620ee2860c64b161e43046c8466b8b9e145c1df8fc3006a0d0433582d522e613949278e511c92143415b933114dd493e2e785172d7945ce01a8f8124d20bc4724466b806a148c31c869d168a4c3c3358e510c962c3c860c4f1221119ae28b864b161e49940dd8b1524e61f745b684e328961d146c88d670a1a5c343354fc3877e43041a080351f862f1c65b4fc38b9e145c0368fc51f86327cb5d88aca1830efc8608341068e173c28b8035252e3dc407781d503d6465c27193590aca171445687df281245ca8cbc5cf0a2e00d47c0852b05e22224abc8e1aa183173c28b806d1f8a3f0c45688af0fbe223493392b726aa370c8618e5094db15a42b58754906313944184a5f836a28221dfc5230c962c3c1a08639077e01b4a00924f0a2e173c52f84e309ca4e549ac93fb1a6a15948aa91b719ea29b468381ab2b7606cc68a81d51f8a3dc4b8082d50d1229dc9d28a0894db1434b8685a52d61297e2e78517249e0efc1a0939f110e21fc7e18e6d273e222c3eb88890b9e00bc695970105aa558c03f800f14be34d42788a6c94bf0544434881f0a4644842608cf50a8a0d1c03692971ee244549d18a5f045204ac532839b06a609927e1c06d0d3a0cf47e196c51ee129be07785e512e529b6036852327f629bc536868927452d460e69196877f0efc9278ce3218234d45a7c4e5093245045a88b4f0839430602a851b0c962c3c31c850d1a562d8c8a084e32662352404a888721824ee6185850d1ede51349b8c01f09950efe92783bf1a6a4c3628b85cf26aa221c67184b5005e026402a8499071e2d8420e43bf8c962c3c1df84e32211497e67194531a290efe2e785170a1a493c01785230c721a74987864b161e4e7c444888711163fac768887f0fae338c5ae8b6100aa49349a6930b017207940f38d0705720ac419183bf2e1a1a5c44d866b0ebe1d142e188b52dc9123e1f1848ea49f0d0462b524d8a363b4443f925f263d442628685230c721a7498783172cc644248f886070c1a155442d8daea3735c2c538516f862e4dc28a0d24f2619448e02a92709e6b3cd4a23449983c6173c92d441d89ca12d401780550132173c9cf925b1112222c08581e503ce21a43eb938909864c2c2a382b90562096c92643418682310424c841d06823bf489191412b1246e48b78e0d25ce1f743f18ecd1dee4ee28b7d14109320d0420e958922de50243f18ef70fba3b348dc8efd1c524ee69dc80f110a156268a0912309320d0477e91b901fa4b9c3f18ef727730104885854509ea2a540bb812d1e7a4dce1f982d2a373450424c91b9224610748ea82e31b9d47569dc9408a37310741a0916f9dfa3a428a0c41d1a79448e24c841d2246450473795c323721514a358dcea28310748a091b91d394506891916f05e200d424c91410402107467480a50fba1f8c7668ef722161514ae18e210e7a378a8b7d141093210741a08efd1c323a2428690bb09e615148db91d501e6376a8a0c41d068218e429397451d39448e24c82010682500420e80611dfa149c31c8b591a66143485d900f09e645048aa8ba50aea15548f88f3d1f7246dc399874105a61c0c1fc81d3089d12661a0841d22de395220ec00b0682310424c9123083a3f7ca04441d8682018420e8499224613d480b8565006a3bf428b85d70376027c3ee887f2992386a891c499178e448a7abcf5701954a6e271939ea2470d0477e916f1c912eb69b9939e89332eb424c8341083a08040308efd0bba341c0ed8dab19ea13d454a90171e7a0b4c2b583c303f2542a5d6c499083a0d042ee8d351a0e13cc5d285170aca46dc94d8cf489330d048b78d14883b0d0431c83472db10d0620e803f068212ec5d6441d8682562489185230016366469e803d2e9d0d068918499083a55641a08e9c883b5624891841d1a66363c7378523006a5d3e93287dd09ea512aba2c0670a1a4c5cba29154ab13448c24c8e54975b019cb92906a9033206440b880f1759448eac491232e9e12ec01f806720d71444835574fae4a448a835c32120d64622ac4d123093256243258b0f06823642ac4d1230c962c3c24c83412e9e1774b9295891c4541ae31c906b0a465c5c45586730e6610d42d3853d09c21a2413757518a3607842eb85c4ae9f192c5878e510683148c2798afb06815d1680784f315f647caba0c5170bae3e4ca6484e30aca405ab9ec00d233d448eb9e9123093235d4622912319c556660339598ae7b448c20e8d90a247448cb9e85232e8a4b9cba08edaae8b177428d80670c7213d480b856503c2171445688b3101e1fcc33f931f2e8a341aba4c0412e1d448eb9e864b161e448c291806709ea405c2b295bf1a695d0e93292732e831f74271944a883b019c27a90170ad6148c57d90230c962c3c24c850d2176403c87b86ff0aea438cad380eb06d61074482573dae7a192c58784990a46019c68a84f527a2405c2b585cf2bb2370c7b48a9501d60b3c7b68ec6a2471264891573d8932192c5878e512247148c27a8afb00ce405c28690bb224615d407590e2a2831434b86900e9fa315d480b45eb83c217aa1bccfd101290d06aba95cd061a144431c938b2daa5cec7b791f1068a0d04b2f8753082e476401186710dd20de48a051238a1a5b54b9d966323e13df60dc8c468933) (ReplayFast.packedGroup 6 0x2b362af812a9597013407e909b21010d2e0fa834a95932b345658af70f022b228abc71524b93f2616c829b1e4529be2f280ef14de268c1ab898293370a2c29192971f921a244cd5145a6ae26aa4c8c9a313220d4c4c151418baa3a6a884c5d51d5115c6036857127f543061288307051941ae96d8d3d28f63a7282ccd2b1d164d9c6c4439fa6d20e7c16c504988fa11e434b439f9d8e0e7a7fdcd431be6460c7514fc5843e08841c34fc3a306242225fcfc322d212fc9038d129f8734cc6c78d211c9d1d5634e852306761d54b4a8f709f330cf40734f81876606827bfd1a709c63cf48de90169ed701341a786c90556049cb138f3d02c53cde57a8af10f0a2b1a71ac04d27c638d2155c04d0042009407d82c3050a0e9c1ee833705551d560cb83130eaa1e6c16580e69de70f748d3856b02ce053a71ac04d26024a7c09785752c4e136a6f5ce3522d237ac28b8f7e9c6b34ec62e80312961301616491a71d851e6e34e833b246a11c41bf47558d3a0cec91a847107050d061c591a7202d098e94c819682930cf47b8869d0a4648d40cb83130292013423e831303f2437447f827704e219b43cd837e832f0d041318cc50016065c19095cd04c60d0460297030c723bcc3aa9127003e012c79b802f05d6101c6cc930b0faa203c4348e351c42529c6f14f37832e30141a08755224e012c00d8ef306421444823852309c6405c29e97170b4e1ccc4be4755832e01b479b91570ea93cde779806d032e0c8431c9673003e41aa779cff3032d38d68908dec980b30140cb45718ae21382707cde51c4606ac7284a6183722292131c263001516c62a2959484c70d040cb864b161e30141318a610a22173c19095cd0c724e844448feb10d232fc63f908f0a9a17f491785b09813055453ac0551c1d098e0cb864b161e0d04602826314c3012c893875589e2500431c83472771098e0cb8511208e301419095cd0c72098cb5393410036007c3aa8e8b1b22450427190170a7a3fccb2f85a68eab00bc2728755056e3bb453085fd2961298633987451ab2153459a47559b1212643aa4263832e55d41a085e50b9e301428890470c720b54604962b1e6e0c8452b85110ce629d41318a61088e38d2604c5cf180a1444823802f2b9a18e42728c09056e3bcc79bcff32e2d3bce19085cf14ae14443398a750e8a098c4648a61035238d6217930898132e8c2a68ddc980b148caba973e966b5ccc9cf4b0180aa56aa20ec499083929f603693fb0aee138253dc0470a223e64a2180ac87530ea45324a6d9b4a37e493c8e3490d73c2c7c881c101d91d566048c05083a362234ac1eb2079167e23e9280832f065c00543b98766411a052d0490149065e1dc81971a790ea653d878114f9065e1a0859f05aa0ee4b818695075214341a0859f05aa0ee4b818755032e33123aac06d0c720bbc17895731d363e841a3938f207a03bc70c822b043e06d42e88a068c0301b494b913d01dd065e1d4850d0b3e3f4c3f18ef7032e0ee471481b51d2201b41a082d52e06148c31c96db0c02557c34d8f051d5e0c8c2e887548c031d143ac8ffb1d5d065e2cf83b91d220ea42868ef300da0d0416a97030a46065c300913c832f03bc72a88fd0376065c4a343a987720ea474e4755a22a4e8c503459f87720ea42cf470580aa08322cfc5230c723a742868b3487530ee469e83b9068233141dc83410b3e5c0c16a83a90d2b03a474885c785e25c621d4c3410b3e0b541dc9703280201b42918c271d220bc47e987e50fc6208c77b85c709c64e549ac85690ad61a543aa8eaf0ba257646f68173039a3fe44a585b30b6217f40da87451c521b5c89e86dd239a157c1d487210e091a5674880ef1caa3d5c0dd91d5038e251a2e3ce9105e23f4c3f0886b0fae1f7476687e5104600f49c38b012ac63dac2a28151001e00346f68265073604ac0e681c71caa2144714459f8772171c1dc811309c6366402a85230c721a74987803d2b7a083472a8e290b3e1fac3ef92b70e6a37b22cfc51f069e1b2434e8523016e02e40ea8323246a167c7578f390ba20e44aec8dec8b3f18e434e85230d2a188c91a8f3d261e178c3b684b114da05ac9fc87950b3d171e34e8523067a48d43af806d1d8a07547e28e5524ce1f7443f8f3709c64d642b285d30b8d3cde72a92670fc63bdc0dd869d22d217f482c4d7f81de3d5a605ce1b269a36223e0c48125511e8e28d8055005649c42e784e5225e4d549b688871e6e4f221dcc3b9001514ae28b87c10a550efe9558c7487730ee47e183bf06821e8c63685cf006a41ec65b47a387723f0c1df852306821e8c65f850d0c722cd6a0d973e8f4700d463687a30a46173caec803518fe302ca188b35013d302e0b9869d0c721f7492681d503c632440df973f0d6712c435947a38a46327c335c51b2e850ee62e78517077e3f0c01a8523068218e433583b901d20b54860910900aa08343d184e3181641ec2868afb0c962c3c70d970d218635fc2644c0b9d160adcb5b89730bc63aa23d1c5cf0a2e00d43258b0f1efe465c7c0914505de302c6ee8e8b0f46013c87551099b120adca0489730fbe222404a85e31b49430601a84e526aa3e0444582f121de36221dcc5230c721a745a2834f040243041dc84e322e6192c5879108a2e700d402a820d2436388a1dcc5cf0a2e00d433b8f7f273e))) (q (ReplayFast.packedGroup 6 0x74c20c8f7f20921dbc0d344198bca493c6f584192a6d135e3b5876d2756469c01381030a7e5d2a1d0c639032e0c7428085110a1a03dc33685fd003a0e8c13e827705060cdc1cf83930a464c3c79c88df08a2070c1d08235274a135c23d84be89af148c8d38a2909a71a4425f43a18a464c3c1d08a2b08f603a425fd05907f725dc26b89868743469c3ba80270daa051ca1d8107268a166a1cfc3930a464c3c0bc869707420e7c1fd87b70f66163c2bc814909b611cc0108b3f08a10fee46f8e7f1d363fec2e78a6e873f0e7c3db87290f650e7e1c988df1cfe053c0d492fb08a23fec23983dd277a33c437b8c96866f065c18e866d003a0a0c13b827d07460e4c2fe85230c724c3c07b850d0a221e6c4e892f5234e3dfc19b8027029a04042a986912b22237c73f81fb9bd633c497d8d0d230636e200ec197063a19b42fe85230c7203dc286851104c62f1400e922f1dca0e7c22a844d080206a40a78f39223608f20a7c7b3132d00760cb851101ee098c5e2831d0cda183c2fe85230c724c3c286850104a6096400e814f01de134c47681fb07f6128c3b58f7f275615a42a985430d22151494b954b25b612fa26bc35113250fee3a680ef0bfa17942598f3908a606a41fd9435252e135c34893fb09c637ac2e784198bbe45a4b8f41fb8c72148c26988ed0a22098c0a780ef032e0c7400e80f7178a19b42fe930f0a1a14040bc86930ef6128c1ee86e10f5a05242b585830a864eac3a18419084e33a44a3894d129207ec4ad46e1978a128c1ee91a701de0c7400e866d0f624bbc2b5854327561d0c20c842711f51a4e07785e511fe4974aa58dea89a714440a78197063a03dc31c8455047b4e0c0e9414f832e0c7400e80f704c62f1431c86e1092e128425497110a464c3c8d381790d2e1a4c1ee8323029e08b411e90f0829f0f748d386ef09a605ac0a781ef03d208a453688ff91fe26f23fac9c713961df44e446ef8a460522370c197063a0074336860f0a02094c22686ef0fea2ccc2f187b70f761b8479647f58a1a1bbc2718197063a11540d4844d0cda183c2fe85230c724c3c07b85110a023ce40bc86970d26134c6f58e7f1ebe2f1418e844d08e605ac00e866d080a16243fa46ef832e0c7429186ef203e3c8c7fe869124fd21066f18d8f1a6632f47658e208ddf3cf40cb831d08aa06a4226851101ee19b430785fd0a4618e4987850d0a023ce434b88410dde3d7c4cbce7f24e121068688537204a405a377c31d08aa00745e2866d0dde08c420285790feb36a43fa46ef863a11342398bc50cda05ac2cc85692ab50e7657a8af30f022b1a155c9a715ce1bbc1ce88410f920aaa47fc9cb0efe27221fdc1d3084e53121a0cfc31b1e3d2c71042ab94964a3c4f64149a34e48741ee40f7832e23fc0cb804d0a020c7412985230c724c3c07b875b0ea6199cab394ab004a1b742b48f1481ef05241318197009a0c7450e82ab09c619b430781a90a020d042a280f68683148c31c930f1b52452a07bc5fd0a1a144407b92db22d23a72155c197063a19b42918639261e05240e683ab009a3cf41558a1d068223b491793b70046136c4cb935f07f6050c1ee49978a46065c18e86390292073433682ab009a28741a0922f276e008c26d851101de0eac12c85730eab271c46e899889af03bc4df88dd132d0d060a481cd032e0c7433682ab009a287479e860f0756094c2918639089a0d04772839f1f163c4c26b802101fe047c26d84dd1e5a28943d985e489af065c307804d04a6148c31c8ec3164e1d543dd8f390d26135c9fa47558bca1ecc2ab8f2c868353fc0cb42ab9e7a065c2918639261e144418e834f0eaa1b241558c05276e008c26d89d1093e0d041ee814321e1274697a8f99070d05260cb814911ff1984a784149832e0c741d589d108a6140447f804d04a6148c31c866d0292183c0bc909b01fe3cb24e8c19707560c7429186671c6905262918639261e065c1d5831d163a11540a4922f1fa105260cb831d07561154229846b163a3dac155849f029207dc77948ff87560134291909d01fa071c85683b723f6426cb1389d111fe15d457d834120e24d64a1a53e38a7a14e42cd53878b9e4db672d8df324123a8a9b3c52300ce455c02190b7004e5914823533180ce13d42d090170a6e4342984c0431ff94c06291806722ae010c048901704e60534a8352a98a46019c8ab90b707713f4600e812f809a04bcb1393011e7a3c4c14280231fa137ae6f58ffaa4e748bc7fe52719ff625b46f5525d92da3fea927c5cf2a6e37aa91ac9a52d0e272200ec01d29e548be77283f9073d481e07f812f0a7219724cdc523019655344cd51d580ce13d404685812a2946f64d289c70f0a272a8cbd2bd023545ce7c592750afa3cf2840c9c9138e1e2c4d2472d8e5a25ea559c97f0f16262a4abc951128e255c4ae895b12921e2c12f457f87ba0d042bf927486833cf41a04a79803a4f8a51dc147004d28b60f683409457148c82494ee942f287c5048355142d26ae036852327461a2453e49a9a27203a24d3cab9156616a455a496d9d521394668472d92da1cb44b7411b9356046c4d489a6945313842bb84dc942b087c145852301d201b4a00911521e24732503ca872bba29e215fca07145628a451682bf142928de23e9044937357f44dc8a3b146d2bde4ae89b912a9) (q (ReplayFast.packedGroup 6 0x3ce4348844b07f606a40968178827703a42f284e3202e008c118813b089609f446f84d3237904ee2178f39050a3d548de411b832e17f4097831d003a55ccb7385e5272208042e68263097e148c3259283135603a482384190b4e14f409d827d11be097c08d875f0d161a1c79c84d908a2138c0d482d7075605e41ab8351131d0b5e396897882f305e474491d70a5505e68b492d119dd04ee29c844d1e72046ca0b858f10b63ff2097c01d04c612fc0cb831d2ae6148c31c81791d3604bc337867305161d6c3a98337208e169c367853d24ea4f8c7898a0128f20a1c813844709c2462c34483a107de03a490580ee825f098c0cb831d003a55cc25f81790a4618e433b85fd0c2204cc26b85430ea622c432f85a71ea614cc2a0853d0a72189c0978f0d23165734b539127086a4e1c51582d70d2e030c5258aeb158e2bd455f813b08ba1cba097ce9b07d60eac097812d039a3c4c537856d8b9e174c72d454384c6065c2a180492272449a2a1c197063a007413184bf02f2135cab98611026617f489c80e903f60eac22a844d039a1d0479c81f70b4e14f42dd44d7803a411a25fc1970c724e0a0bcc263032e0c7400e95730a4618e40bc866f0ce61d6c3a98337208e169c29e927527c63c4c5008287204e111c270918b0d121a1c25f899b1ee2089407744bf81d240ec9ab95650f1e273a0bcc263032e0c7400e95730a4618e40bc865f208e3d4c89c865f032e22c4308831d224e12fc46f94171ff912fe07491bd25021a4477284be82f305e40cb8263063a0074ab990470a860134ae683ab08aa11340e687411e7203bc2d3971509ae046c29c85950259150e00e8197063a55cc94181790c1e098c89c81970a864b640cb854301d2135c8cb8f5f0b2a5cba26bc9b1135a1e344d04179832e098c18e801d2ae6148c2718afb09ae1d4c4588a1d2756411c29e853909c605e49eb859889af148c2718afb032e183c131831d003a55cc941828b208e135cae683ab08aa11340e687411e7203bc9d59715023614e44738f5e89af00740cb831d2ae64a0c82384e304c6135c2a1806d26b214f40a385a723861d04226454381da3c340e98ce912ba25543c6895089af065c18e828b0a46138c57d854325b2135a2a1c52300da4fec9ac8689028e44548e1845489af138c307831d01d210649d5853d0a7216640bc817f1ebd106639d87410236237c22643eb826607ea118c44704620a147aa859c82f3138c2cb40f79a0a33cc93c8ce0803b065c18e85230c7200743a986670cca1d6407b843b1a620a1c0bc869707f20da416c40f7832e00743ac971101ed040e7a68103037a515c02a8c7c872732f4b9b8c7c867738a46cc8ded198a3b2c69e41039e9a06f4a2b8037041a36c207bc5230c720074332930f0cce1d4c3ad8501032e0c74129817902062f1436e80f70ad20cec9b48ee52b624a7c26d858314f2150a19dc5012292409c2a181a78b06136a07bc103032e0c7400e875b0cce1d6419b866501ee143428881a701de46f4099938713790cde46f8725050d069e00e875b0a4618e4332930f0ea6065c129851102062f1436e86970cce140418e81a704ee0a1c8a49027088e15a426d85430b16092c12280c301d1069e00e875b0a4618e4332930f0ea6065c129851102062f1436e81790eb2199c286831d0c9628047aa8f13066e092c0d4856927ea166c2718545237a069a19bc197020614444d441a7a5b64a34a3d8ea2826725b475741038c72007433285230d2e05e498787590cce1d4c3ad80f70a1a1444280819704a619dc1a78baf06760cf43648f31234e3dfc1ee86dd026615b408184db0a8615142c1858b21e2069c07391bd270e268c4df89c3136a0fac22f86ae834f07a483583a11e6e06460c88f4d037a24220c8c5db074100760cb8191259200740cb92bd034d097e5598988834f007434d819111be065c1d186610d3a0a2c07b85110a020c74291863904ee45248139157034e17944d580e91452046c313868904be255c1d08ee928c1097e2168231044643c423f83dc834f00743308197063a18e4291828b0d3a06441d18277204e1a6c46f80f70a1a144432583371d36069c53780ef270e173c4cd8393251a06ec72d41a7832e0c7400e869d0d36064446f86390a460a2c1d182770cc2409c8ab914901ee1434288864b034e11444d4825e87434bec68681bd1b710e7e23a94ee866f1744564425f848e092ca7184750afd069e14585230352070c0d391b3045e28520d3c0e9228a49c419b85cf12e6260c4e0825f137d064600e86610d3a065c18e828703220fe47e44191832e0074330831d050e1a6c22a844d080e3ce40d381910bc9069e31c8523003a0a2c34e81970cc20c74143869b089a3ce413b845501ee14440d3823c8727148c271896d202e4a3472d8d9f0aca484213bcee526d20b64763829b0d3106460e181a9003a1a6c34e9173055a198407b850d0a22065c18e864b0b9a26ac11a811b066e25b42988889101e09dc000800503210cde9468e2f1be6332c7658d9e834f007434e86610a22065c18e8455050e070c89c81a68323064428b8c97278e343213bc7df101e027c68694a719f5069e0748e3e803b065c00e92c9032e0c74336801d050609dc13e83a3072617f42918639261e03dc28685110a020cdc1cf84d71e72237c1d084510352) (ReplayFast.packedGroup 6 0xef221cc6cb2069103628c94d887df0bf435b43eb8e0e1b8a1d6c3e316790e7e04c8a0a86e3520496a42bfaa523942146c4f32b1509c686e81fe84a700c4776424faa062aa4532422d8a2254e2113c0eb1379065e54f8a910f022a720bcc7110e761b7429e85390b3904f62c49118823b2b7456d877d15b1021e5be9417070d00761388197023a5ba400e80730bca1354043813d0f4a3c8a09ec1792dd20c74143813d08760dc4336413d82f25ba418e82590c720a1ca3c914911be10ec211843923fa25f433681a50d3a103467482be810f007427a8197023a5ba413884d50bca007409e83eb010e0b2c2918067051a010c18e94ab22ae094c9e89017075a1d6c3a98a1a810f065c1658067063a148c044808727a2405c113853d045a093c3329046849f019c0cb86390cde28ac28891a8845b065c18e866d0d12093a113c19700860c74a55852300ce455c129822d0d12089c127c19700860c74a55852300ce455c31c91fd01d63f84827839f089a507c228413d832e047400e8043063a52ac1278523027a0b3425f43ad8cda0fbc34489911d350a361388197003a010c18e811d2956093cb7482530a4618e446f8337050e0a34363875b0e4212fc8ea822d23fa11341cf8f6684e3065c00e811d00860c74a55824f0a460fac1668271092e12fa138c19704a60074291806722ae04741f582712462111a138c043063a52ac0e18453075a09c41d9945d082207b40d144538386010c18e94ab051a115422580250eb610447c081e92a0d111e1f58197003a010c2918067088e09c401381472c59111e0cb801d0086047486043ef8cda1a1c56443eb832e0074021811d1f690a1603384f5101104761f5819704a600743078043050a4aa418e95730a4618e42f283ef16fa111c165827d059a09cc7b284b308d623b432f84530c1e019c02184f5004e581408e811f20ad111e31c852307de04f4476865f08de53bc236847108d612540cb831d050a55cc1f584d50c1e2df424085e504a6007402192a900ce449433b84f5152a023c0488fe102a2462c0d4844689ab17442b6444789aa294452184470815135626984d509af51a44138d7289ab145ca34852f111222447f5881d043a593c6a744d3a8d235c40ed8d62888f2944527877d149904f60cb831d003a010c09e84198a46019c8ab84f51e7a51921f7c285003a0fbc20c44058ea6104c22643ef832e09cc1f78197063a101220cc197050a094c00e860f00864aa40cb831d008604f4291806722ae13d454a8f3d202e02442b4814723b24eac3a98413238611321f7c75326cd0fae0cb82850a4600741f583ef032e148c24b84470516106416284bf80ce455c27a8148888f0c7431c812f0ce110660cb831d25924c221f7c197063a148c00e806722ae010c1f784f51e4a05f480b8235012215ac2b490b104fa541c8da93aa880b09f4139844d208e1d049b343ef850a065c18e9573003a183c29183eb1ebe019c8ab8043224a0c7412984f502fa415c9989017075607345b296e120510fae02182cd0cea05ee16683a3094205ec20243b9abde2bc2142c197003a0a1402180671f52199c280852322ae18e427a8f3d0292405c2b493ab0ede3e921c9cac715360d5c53b42d787860f1402180671f52148c8ab84f523b24c02142c1970f960072116c639261e19b4113c75b176105e61fc8a0082774e0c67481d312b1046e00d802329a500760cb811b003a04be2149228803b04bc08d8197063a0074ab9813b0bca128424b9391178a098c2bb927505b25b9c113823f045a23f411b85cd097e148c31c8673250617f437a817907d641144f38cf104ee1ae419d4277806200ec01b8c4c84c7148c79e823195f60522113c52309c62bec7bf413b803a04bc25f811b032e0c74ab986390276462c02495cd2d4e449c82381a9088247f494185fd0c22183c37a822709c608c49c385df0b9e1ff41c9425f950e1dfc3c48a888463097c118936c844f4fec9ac86890a7a3dc42b182271449097e11883930ffa3a72118c5311112203c11886b9000a00c401d8c73237e31d2118ce511c1e31eca2f8c8c827704bc08d8197063a0074ab985230c722f1409d86730ea610ec698825f050d04ee0cb812f178a046c18e85230c7204ec458865f087649ca09dc197025e2f1400e84bf02360c74ab98523250604ec03682311eca35fa118d4010a46125c25091b304523dc434491cd0ad6154a09dc197063a0074ab9811b025e2f1425f85230c7203a411881f70276411c45c85bf19d20eac7e8825f87f209da118c12f01d2065c18e801d2ae6046c3078b7d0c2217f45e284bf0a4618e424b84a10276411413b817907d62bdc0c88f7282f30eac7e8413b8236065c2139228825f046c0cb831d003a55cc12985230c720d3c34e9663220e4ca425286c9261e34c430788b1088210ec1dc86dd0d2e462c1b7920711f5046e0cb831d003a55cc31c8263097e04bc2f29391023619bc33989ab0ea603a482385a70a7a49d49148435085e0a1c77293691e2620b208dc12f032e0c7400e95732dce17949c884bf0bfa046c26b83eb02e6321cb7b87412e29046e0cb860f04c604bc18e801d2ae617949c88bc52dce12fc12985230c72046c3a988b10cbe4c3c82386dd1ea6150429e8539227217f42e680e9027626bc2c7859109aa46f476191c30ebe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40c3bd864b161e046c01c83ef0ec6145c2ea8201003a0e34297888f110e236c43f85d507ce0c942ea84f508d90f9e28b8d1b006e2c5caec81b51b9622dc704438d81d2272c3bb911321a650b49a584572b96267c4d2899312ce25dc1aa838d07ce123419381e517be17e21f7c5170baa00741f785af1b1a543467345af8b5e00742df8d47007a175483d88b72562387a2dfc03d187e17542df907b169e316a2dfcc11083a32ea2d7c01d0b5e145c2ea8ce7275235722d7c5af19f2153462381b30bda342a2d7c03d0baa41ec26cd5d91bc1042e04c85170baa12d4272805526aa4fac0858de087df30fc28b85d51a46360c5fe87a3006e4ea46578b171baa06d445b8e128073176c00e81030ef6192c587811b07de145c29788890fbe1d8c26c8073110e3b4443f85af061600e40e6943915ea272c1158bff14aa4cbc66f81e31a0500e601c85ed19e216fc58b933719bd17b6185863f0bd916fe6788b171a0516be7328d7b241e3a040ea932f1c15136600e80e91396117e3bb942d28dd0fbe7478d391b2a5adc73a4103ad46040a1c3cb671fa50d0600e8eac8677444ca16826e85f3160c57442abab3237520b0d34d282a3a02081c77b069e1b2400e80871e9e129408185df023646f4072822b046a165415581611a6630540de81b51bc61cd471042ab803a021c7a784a50206177c8de82350236039411585951dc60aac19d8f408557177c2e685170a5e22243ef82ab001600bc17c42ab8556329a19dc00b168a4c3217ccd352862388a155cc53191a00d4a1841fb94ce3c6c54241919b2a330c9a68e2682c33b8c0058d991a7a38a4662803d0e09040e2528317010e046c10088df1e623d542019499070e07ec0c88585045608d40958ee31082040c5088a1902c2097450441918236021c0fd8317094a3d54a4c8f310806237c0c8844b048a10547c441fb803a0c5c2528f5529323cc48b78323070e100c1ef83c511be0d3c7a787450402192c2ed827d0b0a163c2bc822b046a04ac77182ab117a07ec67882770a2e13642dd852f0c3e223c46d8fb085571d1400e85fd2e2e444432e851507de14bc26f8889110e014c7f58ed10b7e4cf4a75427d958e2a6c57a8ab514ee117c246825d10be20bc17c4191839a070c19d4087810e0c8483794872389021e00e82ab21a6021c117811b068210d42bf87f504fa08fc114823913720ee49b196d509ee064430385ff23e65b7cb20457f88e22df221ac0e9085f0b54b8189768683007486983410fea08fc2ed83b8868314345be85350c1a13c426442ab803a021c117811b05560b2491a80e90e1e1434b9d847122ca557a155c01d210239fc0748777008a0f441e182d3050908be2868197862e2e4a07bc6051bb9021e00e808701ee420486987f4810f046c0cb8087003a03dc185866d290e2674b9087711cfe09f411f8239092e26e41dc81911db25134aea8a9481ef046c04380f683f748ac0b04197810e007407480f72102434c13e8959139215fc2d789b281ef0c2c00e866d0de6186c7af85f50be60f141e1940e810f080400e8317094a19b42fe899d0ee239fc46f86f3282e115430d80871ebe0dfc0d481cd1f8a08d411781c30db20f7c1918563134e07ec07b9225013e1f741a083a9032e097415541fb8bb60e7208dd2d9023600740fd8435008648a41838f2308e657542178ffc8c732bd452585c115d505864ec89f91446058450c45df9e6e177c3c787871609177e79b8ad50f062b4221ac1fb003a046c7a780e924523c8c23995d5069a0f142148f31237a53fc91493ad086a0e844ac4529838621c20d1c1c303450fbe29488891fd621a42df827709850c4e5618adf0f0a2b8a0fdc1fb0c2245320fdc5df0626046c25293af02663c8c9d6832303f653c453641fba4524eb4791832f0c7e09442fe88b103f609c41f7817328e5177e00e811b1e9e1294791863f04a20c4c9928337237a0dac7fe88b1050d0cde128863f264a1d6c7aa833711623ff22dfccf12c8d16ee29788891fd6166c67c8d0b0366591a2cdcb17037a16660da8db68b2f455c50d84e08b2b28c4b958a1e8aff27244e5877d0efe271c2c289bc86ab25dc4d28355132515de79183fbabee5752164c7770ee20f0c3618f5e827b04f409842838af2163c26d427f81f65bda13ec233046e23fa0a7c7cb1ebd046e96c811b063a19b4308906f15f6138c1ec83d525b200740a7834d1e45053e388870f2656129473f8b6b174244bc611411b803a0c74837866d0236053c24b82c91e45053e08d831d0cda183c304861120de00740a783d1078618a47af95f704fa4c4c772427d8bfa09fc8899439089a321c0d48283050a03a48409270829f0c74336860f0c1218442fe906f003a1ddc164827f1d7e1c9413e845503520734989814e84ff09fc021828484ff03a41fd827e85931824952834d1b520f149d585690aa509fe74d8e7f0ba23d7c4de83c50af2163c8fa411b894a3db418e866d0c1241bc00e827f25ea4a946d493ab0ad2138408d855284ff09cc1648ebf058609fc0a685528437500410d456d89ca37fa2a1d5a5199d1506a5994cc8a7b40c49a143bd841e0ef221cc6d5087101be03790f08a671c54814453181c22582295c52514f91256324965e88e313dcb1a436986d257d2236c51d2631114e04c94b8888f49247b743bd87c6) (ReplayFast.packedGroup 6 0x4b9c6a344579a723084a8692b71cea15046f4422d8baa08b42d79392845b145c2ea8d190f2e543454d831d1c8508262ea877b0411079e0f385d500721dec00e85e5045a121c26c845708fa17e46974457803a115c72644d98baa1dec26c847d0be9136628b85d509b24d3a243c5d50ef6121c6938e8f0a221d8c262caf506422cda243c5d50ef613142b6847d8ec6082657a838d0eee444c86987711e9e121c23e8abf0e4e54dc1048a4a8adb17cc69c44c58ef6394c68887630a220c6459b8af4845b17543bd85bb098a08b2104c1db04123dec4f688530b02163444b8aeb116a2b92116c5d5045a34bc6c68e4d2b52078402a85ee845b175449c8937045a175430291f90632145c2b685ec8c0b145c2ea852f110e3b4449c893719ce3ddcb6181e1263e0c5c685862b290908b661f8d1917ba35e48fc8ca30062139420e96c32962390c31585fd045916ee2ea83670ef616ec3b18af50e221ddc8898771285a11f436186d31496134c21cd4c5004a10e22fcc51106425734af18de10ffe32ea2fac5d51a8e17ce06b89bc8bdf32ecae697251bc236ac70f456d8a2e13949aa856d110e17f4768866d28a61d1467392e32b9a35722f6cc5b18e21444ae68099190606e488045bb8a2e17546ca8d391ca63a3c0f091f9198640fc3f7881b1daa57346f444d98b5e14ba0f3c5d500721dec00e85e503ce13163b183eb95ea434c7a782f9859254da0f3c5170baa00e400e81e707d600dc17c96bd1c990be601b85170baa3bf4b5e85d505f10fae7298e8f1dfa06ec661802b162d0be618b80370a2e328c272935529620fac44485fd0fbe22ac955971a83cf00e43bd85e50baa00740f3809d003a3a9c17c84d91c9a03ac0dd81c712a90be618b803705f10faeaf88dc685f3368c72f81bb16da19ac3a2906e83cf3a9c04e9601255e1f746d18f4b1c6506460da8b168073079c262819100724d0469985ed096a4d045ad877b2e3e2d5c5ac8763003a341431f830b2caa4df43bb8af50b7605ac51a89f303662bd4100806d0a4a14ac9d182830c3e0c8c58288d9108e218c2b286330c6a200c9ac83eb05f1079e0c881e7098a00e448087630ef600742e8863f178a0c2cb2a877715ea2a9c17885bb146a06d40de8e0d176636c406089ca8b7f06d471045bb846a272a0f3c1e7098a3a422d7c5d50ec64e9a262c0390322115e3b185d50a3a4e9c29743ef966e2a9a1adcefd1d1506460c883408183013479182511b5253c4060802701fe4eaa0c8c1910a2e175401c801d26820d6ca868d4686b7007401c85d50a2e0d6c9a083ef1a46115c62d93411f6605f4271890d111221a4890952d19f1115e28b803109ca1bdc95985fd0a9a5c8c67c43ef87de115c65793a901b20aaa22bc52f11121f7c99f82ef10d200dc58b81a9016644d42cd836509c609acb7f43ef8a5e22243ef933f05de21a401b8b170352139426185fd0cda22ac1f781b52c7e384a1f7c7450a5e222443484e526820d949d685ba86b739d49a08d390a5e22243ef852500da0c74610864b161e4ea46f483ab07de330c06c835b1fb24ec47ca43efaada4eb471343e789ca3e0a0f3cf510071064601c801d1ea23a62081c01d1d4d00e608183e7032200e43b1877b003a4b642e881e6807306441f38039020617446c38c1f01be32d40b0828e87cf115c0c883e70ec600e43bd801d07de3384178830b08be2a9a1f7c45707de0f9c0c880390ef60794b8f82af0bda3412157c1e31d0222cc3f9920e83cb0c9428e876300be0bc4a0494670fca1f7415a82af1076236c768835f1fee1a0c90784850e1617bc31081e50fed115e1f780390ef6115c5b9811b1af9115e22b8d1f0bda4ac470644579736046a1f7c19107ce00e43bd864b161e34cc6c7811b064a39bca0487dd1da245dc2f68e2087cf040c01c8d291b0e3a242f692b11c31064601c834082172fbc716403982161d8c2ea80390ef6192c587811b020600740c881e78a22307c19081e7166e2bd4553823f06a62b520f3c511183e0c84ae681cf166e2bd45538aad047e271456a95d506ae2a120c8c10b0072040c0c88d8506425734a068d5307ce319a0c8c1030072042c0c887630baa1444100877b003a307c1908b3715ea08ec115823f13e6295456a813703ce0fa4246885d100a056c0af83e789ca4e5a0c8c5d52742221c43f8e811fe6385a085c0390ef6192c587811b020600746d183e70322145c2ea852f111221a47f584b50132307cae680df0216320c8b6908f2d865b942fe896283234e844438ed1183e037c7f9819087cf026473a84b527425b0c444862b10d2144419095cd0cde37542fe908e871b2bd48698ac68073175428b810300720e341f383ef2a1a338a1f7c03d0baa337428b8b17036a17b46b043e7871a00e401e81030ef6192c587811b07de1d8c28b85d507ce0c942978889111e221c7f588691076236c768887f1fee41849078ee70e1617bc0f381e500ba170c31088bf1182226c45a85672dca131435e87450bfa213433682ef28150f9e1c68039007a040c3bd864b161e046c1f787630baa00741f385170baa14bc443887f1d0217b468043e78a2e080458b8e0703520bbca1c8af5139608ac11f80e90476295456a807313e6079c0f283e91e850e363bd864b161e046c01c85170baa0e3466d8037162e06d42f68d5e871b)) (q (ReplayFast.packedGroup 6 0x136617983091541127e278848f9d824dac9fd85f12179123684880670dfe405cb1e848780ce15d40a38ec32b4d117e2b7857513d910a627889ae87df568c5f542d780ce13dc80b856b0ad2148c57d82d70ab615d432095a71456541a16bc4f70a462bec79e90bb1f1a140c16b8a2b02910f7e015951c8243094418280490a760e342af8121203a46547f8438da1a2574c2b1436f85e6180c61c43418e6615bc3d8873902f2142a14bc7e50fbe13e446788891f560ed202dc2f50c5a0c9429088d10d6a3b9c487920f28161a0414b85e900b611a43fb418785ea061a13ec7f3073d09762789358830f0c0c4c341318c8a40b2043c341026200e428684bb0ef600742f296e7040209f43b180871e9e061c1b78073008a13dc0be84cb15c627cc2c2856f160a2bb41f88b47100e21d4277418780721dec1a08087030e1d14b7385e50b9a04c43a9834f031630ac0058d3d071a0f7c6f64087803a1dec12e834100725b9c2f2813107de1ddc86982c907960f441e1808705a63d74b81845e87df1dec12e827d0ec60d0401c96e70bca04c4286836f008a13dc26583e38b0a0faa1efc04f0aba07340b991b91f590e3601a88f086df0b54b818a8486af1e0c53386f115010d0600e827d0ec617441d643138f3a002a13ec1310681097618b83130071057e28690ec82630f7c01c877b0262057c0c3c1870cd23c2c7c8822f846a17920c3c04b14e2160c760415f82621dec2f28201026200743bd83df1e9e1d1411780390a1a1d4cb7381870ec6272c1b7815f160a08fc11a823b0456165456a89f314aa04dc2478abb088a0fbc1a98357155a07ec14d9372830f192c587850d003a430c1c681c304ba0b540c3897712b2150c69781bd1bc1097611c84f70e2a1c4ca56418781d214ac036852509e2180426d8f070ade1322098c01d0ef60f7c7a7822f0baa192c5878039075a26f43b18131030e012c2ea832123122a6c220827c830f007406a80df02360b542434131803a17541d68763137a1dec1ef8f4f045e00e40c380ef044e01843bd83e30bbe110421d843f144e2ad454d81310852097453b83f921aa0b4a214ce430376348a098c6112e1204c21f1cf551e62100c3744187803a17541d687630ec226f43bd83df1e9e08bc01c864b161e1dec3a981870e1e123411cd73b2ac1061e57885df088210ec21482290472289c55a8abf149627b408683e30dca061a246c13d1eaa121e53b85431d31117e5338a810f162a0a17cc77b075a0be43af857f07710f7e2ea80390a1a1dec00e83df00960c84b538b370cda17941ce848707710f7e11785d500721dec00e83df0bca2bcc1d682f9137a1df4077857f15e10f7e2ea864b161e00e4286877b003a021c1ef84f126b214942bc84c507d739fc11f87f487bf14343bd8af3075a0be44de877d0ebe08a457886390a6a2df42be860d09910eb63bd83ea82bf08fc0af436f8592237c2c985850b1e0dbc2bc8abb13e62ba4571941715da2a1403b83ac86df16142c784c885f31dec17c839c862714345c9422f8baa1dec00e8317045e0c4c3b185e509b10c4e11780390a1a1dec00e8317166e17942ea89bd062e2a6c3bd827d093e0dbc18983b9085209ba189cb7d1e621834336427d8baa2bd43bd8ac7073a3cdc3c0875b027a3d5446f8f5f14ee2ad4201825d13da390c10788c8845f00e400e83170baa08bc3b184d92dce0d3c286877b062e2cdc25287630baa13644e5815f95aa080411a823b045628d44f98a5507d2117409b848d10ba20140af815b021204340878abb15d20fdc2c18703062601dc0fd422f8072447c00e850d0ef60c5c59b85d5045e1d1413e96e72186117c6a3438d871a232213ec75b094a080418b834f0ef6192c79b8f5511be3d7c1ef827c890f18345be445f88be06f46fb445f801600d4879438d871a166467c438d837a06cc68542098a42479a101c03109ca526a0f3d51311f900e60f3820900721dec2f28487003a0e3410187630bb2117c57a42038bb2007474a856d1a8206ec11695d925ce1d146f887e3103646eca708be11c5a07540a881c701fa42b4101819f084a521a2b6c01d2b9a37c40dc967711490e362ec877b1d123a8424587630719121e01c877b0bca08242ec81e7003a0c5c26c87631d4215b46a0851123f25734243456d8ec6176401b81bb144e15b46ce8efd1992499caec90f30fc637c43c0881b038e08640ed8e2c8adb4d6caec8e2d038e37c226cc77b071a2bd42408f4f285a54dc38d837e890f0d3c364801d186633246f881b929864824452889f09c617f47688fe928a615a49ac8d9c845b00dc9bb4209807239540f3c0390ef6007424381e70ec6179410441e783ce121c245822d0a220d3c2ea80390ef600742f2893712722b1cae683211eca13647c288891fd63fccaff8a4b03b6530c6db44d98a2e17546f4809503722c4a262d5db0ee21cec2854487890e1d8c01c822d0baa1dec00e85e5098911b6447888711b621fc23644c58a221dec2624487807208b40f385d50ef600747298487003a179428b852f137a222406988691946139489095cd1b8d121e28b85d5003a35e404c834f0ef617944de80ed007e1444ae68321231259446e3447da59e081222bc9cb285a264a116c1e7069e145c2ea80390ef600742f28227045a3e1410489bd11121d8c07787df08ae) (q (ReplayFast.packedGroup 6 0xef602290730a2e14bc447883b050a0ab41ae832306c619ac2a283bd188d19ae85d8f8d0a0655ea332c2f5008a145c8398285055a173ca86852f29ce22244478887000200cc3ef883b1da2028c1b181a909020ef43328dd7036a22dc70a46659eba178c7ad841f03aa02dc6a843bd835205f4b7883bd0bc608ac7ed83a0877b2a6c4f6827b04f22bbc55a86ed0779107e2ae841e84e70664139866501de246c48e851709e219ac62885d71f0a2224443887f0be64bcc9f38c5b0c56312c29181e1249919ae27885170b9e14bc4438ed110fe3454a2993e719c519960cc827301de0bd448d891d0cca197c28b85cf2a1a518c64c466585ea145c32f85cf0a5e22243ef80a3172e4bcc315938284e7066413986650cd613c462e8d25056e0bcc28b85cf2742223c443883b10fe0d74191844301d219d616a89768cd7199413981990a2e197c65886698b9e5432332c2731a92066413985170cbe173c9d487d11909197e28b802b0b9e539a221d35927ca3dc2148c1cd1f5d09ce0cc82730bc613c432f82f50522013c0b991e50aba168427f84cf211a4fec26e80e90042110c4c342918bc60a4432fc2d521be569462b429185aa0a422ecc7b90bb10a4628b85cf2752543453b95a518ed09ce13980e90bc60a062e789bc84e7014427894010a4a01b45fb93fb08221404281829104e605cc2ae8f8f1e0e445409582811e4110462788051099a132c309834085234d642b5856927f62fdc29285e30952197c08381eb0c023f8c208817f0521197e9ac856927f62fdc03694012136501c31c86288a6f019c29d85372a2a009a32bc0eb235226f42c3c5871e4a13fc85d443589e64fec0338f2b05ae1574a448f8c84e7148c27885e323ca15740b98f3d0a06168446187230291066675584350332478c1394341a8022fdc1a046398ea24fe2310c051251516361289135147509ce0cc82730b1a10d2302c407210d16367578cc51a7a05c43ee8ed10fca236c17a8c2b184e13c42f184a90b1a0c8c8a88d9927f6187cac98ead0bb314549fc458d9a7a1f446f681bd0b1a03a46cb81c312b1163669e85251ee218040ea8afc8a2b4d649ca85690ea110d60cc891f033209ccb8182d5001634f421a8f050a4a01b41918601222a297c71444c781be1452246d365085f1b1caa9427383322ed40cc817d09ee011413985450aba10bc2ff8067050a123436d84c7058a0b34305900f09fe140426d8149280e051c208c1ed0822068a263c48d204601140cc828500ce09cc2a2855d085e131c80784ff1f6e4bbc31282d307860fe488b8eae898f13dc8118045050a019c2ae8f5d20ca17c4a568fb7028e141420a900721ea068a246c273091a0bd42b68b590c4112360228199050a019c27b817d04e615142ae842f0bfe123480784ff1f523edc75f858d1d5d123627b85ff0aba155402280730976131c85e941d04f62a3c54b90b709d2123443b948911e652b49028573154516ee10393b48b1b155487b84a90ea25982217c5cd0bc616ec6a14273833209cc3e8841f9f1a13dc02284cb09fe3edc2f8907302fa4a8c2ca87011e4e4d8a139c4f7008a132c27f806709b615a41428f8d1f6e522457d90b70a0605f4217827b04e63b0c9809091028e107c175442f89ee05f42ca85a10bc63aba0ccc199085e143c27891e51d824dac2ad8eaf184e30ac72a8cc51bda0d040aa81b91b3201548d643418a4a01b49ac93fb25de15bc2ba85f106825902275c0ed2c7506662178515033213aa28ac50f2176403c78590890cbe56b2275c50f2176155480785fd25ba55645e58d730a3e13ac72c860505e6594c71e44eb8a1e42ec2aa84f31772403caac804b2046123485f4199885e143c85d855509e62ee4033804b03323e4427595a702da15d4a8a80270392041a275c42f0a1e403c27980672bda10bc287900f09e62ee4a0e90bb00e612ec2b7857309d5066628790bb0aaa13cc5dc900f0dfe019caac804b014e1454ad3816d0aea5454a569017004e1c4c2f88f070332041a28ac2ef09e62ee428790bb0a8a403c96e82ad04f655c481185f1295a3edc2b785150bb2078491f83251be206e42e98a2689d7174c275442f8b1a34f421785450aba18e2217c0ef085e014417a84f11f1e132c2fe84ff0cba4fec03686568b1b34f4332854505ea15743348e5b179237040de909725861f8c2e68ef70b6e1d1433580eb21c6261c4ac858d2c5119ae27980670a4a2e949fd92ef0aea15aca7687bb1056569a334c6650a8a199e17a83b48ccb019c27990bb09fe011426785fd1f6e195e30f86568cc342ec27f804509e6133c84489872b06197e13d8ede8caf136c2b282f51caa06ec2e9941124221f943ee8d99119e21fc2fa86571d5a13e42e5465d9caa33146cc94531da650421dac1bb0ba60ed231cce5528d637b231ac3db020d188617a8b5b2769186ea5b80268c0b114c9e645f9839e3e422fac51d10fe22042e294f52b2517ce316891d239d17be19181d5112917b601593768bd313544de44eb95e22b5c55a84eb1ce248122eccd731aae176444f8ecd0e7a3fcc6b245d99ae659fc6ab45bba58637ca2ccc06101b202322cac0452176133c27f908d1f6d160604b8d7d1b3a15fca04412382461c0c048457f8a3a3a0a2b6c2f305ea347a2b1c64128b1150e8ca85070bee3eda29ad69b1529) (ReplayFast.packedGroup 6 0x483a113c2271b3118d613e95e0844f4b14113460b8fd602ea2f9d3ed29fe372428191948b0339645e58dc920063fcc6e08323068349e470242278c32568c0058e5506123fcc17981e103ee29020ccc043241902460cc85810682024409d85cf07e21864ad196cd15dd06660cc80430b020d0404180910b9e4e84443860b2b0a089c48d85f31e4a148c6a34617a32a141c2fb93d08c174e8444385170bce338c2298d468bcf13d49d0888710fe173c0338517202e15942e1875f00ce148c8ab804316be1914142856b0d2e0d14a83458186824eec048434182760d0469a445ba742221c2e7851708b6337c2298d390a46191492681e32706340a22dc0432742221c43f85cf16aa2d4c28b82510f9613d42219359029a41021dec931125e553a1a0c199012204ec1a082f500e6145c2e793a128c64ea4a8688871c76373473b887f02de116a1a0c2f5012e145c2e793a128c64ea4a7388890012000c3ef954f0c56028c0da8341077a03acacc8dbe877b0ef46f4957d1c4d0ef6291930f077a527c5e743bd9aaa2dc46e44341868253f47294199827606641de958f07dd0ef609d8d35027602440cc85170b9e5434a73802b194d066604881990106563c9dd93a1110e3b441de925f18ad0ef62e796cd13790666048813b033203a41de8d3b19be314c2e78055137a56a42f18d10877b03a40c34199827634d4048813b012e145c2e794e7001200acaa794fd1985024669e813b03320ef474e808301220fc6ac283ee8123568c2b6933f0fca233c8ce894b0a8a1f0c27187dd096a019c1f8804102de3fd4a4880910b96042c2c045cb8a463cf480b84dd05a60fcc200812b046a28921f8d5a311750ef60cc813b1d3a020c69e806705ea4cfc3ee83bd1b322fbc7e58e28877b0bd499f87e31dee1f7425a8d990ff237b40de91830a9a432a1a0c04301b2483216bd5a312e909ce6b994c31aad066609d819904e509de28f828084e73a7469e808305ea19720ccc13b033205cc7578e9d1a7a33142f180832b1e00c417a93811b321f745f783871c5207540df824283333a7445d8d3d1bda12d404182770a9a06f49c08d990fba1f8c3fc8ef7219504ee0cc813b04e613cc5dc85cf0a1e42ec829806700e6012c25d83bd2ae2048c2f883f1295909ce0cc827305ae173c09d84f126d63b0437f8bb90096143c2e593590682117c7318cd502aa37f22e5d36b0a8a161e0768f1708d306a462342d7923e04ee1398d45033211a409d82730b9e011458782d701d6089c2c390e285af4e84443887f0b9e145ca8684f3174a110c2b282d71c82374ca648e1085af13cc9fd868f174a15aca00804505ae3c1c80c44698276066413984691a8916ee0339017204615a431c44698b9e145c297950d2752221c43f807302fa116c74387d11bf9116e10085e309522b1c4f68f3302b20fa42e487c910c24a4a140c02b224504ee140819904e6116c074849101d2145c297891d123611a444488872d861f7c768862b0b7604ec2ae83b703ee2dec4b3905d28d231ba2ddcd1718b2514c672458da27e28b412344919d72178c4de446985aa11a44bb445b8502066422d849089db499c93487dd09c6565a248c0ef0a2e14bc44384f12b2d116e140806d04e613c49fd935908b6013c3e8855d039a05cc267812b0be21c046d7445b88b60b542348a770bc63ae2234d5a51999116e028858c8503173c0cc427384e6143c140900f21761bfc279806700e6012c0cc84bb0b9e0ef430b85f123ca52b409183f18ade15cc55a8ad715e213b490243bd8096143c85d84f30a6e403c96e860b11f2143c7f6811f060a55ac31a85ba8007000c00496c285bb07dc4b3428184e6066414082dd01da3c5c0d484f126d60b862a28c4685bb247c13942818502127c13940ab80da1494025850f01aa02ac7888f0b252e23f417081ef05ba5c1c285428184e60a0441a91e304e50a060cc82730a1e0a041de85170a5e221c28783bd0a4a012c5fb94010a2e104427885e51d824dac9fd93590c1615cc87b861f0aca117c57887270e660fc457986df0e3223a4481887f0b8a17d42e184690ed10ef620884d4850309cc0cc80d51e2e4e941404273877a09cc0cc845b01d6179c871445b8332173c248827309e6019c22d83bd06ce145c5d293fb0aca187c9d0888f110e20ec43f85f50886195c17985cb1a45195e5d2856b064650041ae82ad2402569a248c273077a12440cc45e781d601142e785e6892313cc03380450b9e124432b45e78b0e089a248c5cf09e60d9c0228517174a50049fd93a1110e21fc221868f29fa3c1c2b5901888b709cc0cc83bd08b60bd428b85cf2752518c9d0950d1b7622243ef80a32d0a1efa22dc2f5077a09cc03384f308b603ac8d490890cc2261c13d85750d06403a22dc27309e606645d2856527f6187c17a80970a2e173ca3193a129ce2224447888700124bcc41d887f0bea18c42e185c5088611a419185e70ed10ef60cc83bd04e5068e20a81a2877b0ef47ae866500e6145c0be85cf0a5e221c768845b05e634943358cda88b7011414282ad0a2e14bc447883b06ba0d8c22d888710fe05f410080732d9a27b41f484911e6621742e28805168d1a0e27f84da877b3d742798045050a0b1416685cf077a0bbc12882070a861914131840f05d519ae25485e3158e27b41a98f33263d)))) (q (q (ReplayFast.packedGroup 6 0x12447458e910106130425a84a90bc64e7c444888710d23b4477a912104fe00c49c494b10a8a568c2518c0a84ff073c6338ca518f21fe47f9830929fe09440b9827f0c5646541a982448983139465b4491a58a0a5221ac1cf2e690a560488d2b09221304048843501de25a414a84f11c92136447e935903aa159428b88f5115a523465b42958a2e0a5426c808309da32ca26cc517196e0a046c442958a2e39145e18bc11936020c01b84e507ce0a546b744358922130404884351d35128e1db8ddc886b1b2426c852b12d210d428b8003275236f221ac4f526b215ac9fd940121d21574b428a95086a140c7c6829f0b2a522428a88c305a607e425196911ee114ae0418e8a800706ec2eb851728c62c5c464865100051366075959909b2438c4b481511bba39242f58d8889b303acacc89690a550a5614a94b08923024469580911d36178c26c84c10b3216ec2788e9b0952178c36485cf137a03a42ec84908b7713c40e691e5009e05cc3e8855d1f5e13fc26785a10042423426e459981223a6c2f184d9095213042cc85c08a5714ac74545998a2e07340b984d7048a563c07481eb1966385c01585cf0321136626080911d3634ac26c86c90b3213cc25485e302fa17fc2dd84908beb0b142a14491812e145c2e793a9092237822ccc7d1083d13662e0804102de13642cc808301b2138c9cf8199111247bc73245c18a2e16049608dd88b03173c295d5d91bb9136645b905889af05cc0e6824a89a71c4c26f44c181223a42248c9392a9d016e41d88db1da2016a1f7c3ab00c2010c12883030f96009c9d89540877b541c20c4353a64607fa188c2f305ea34720bad1092a1904ee0a885d70bd5029e2eb8310812304ec04880a71d49048685292592725029e04180910276029c28b812102ea54841a98c6f1aee1bdc27287ff24d2356c672951b26910d4e2e78e5d03c2496c6664175812205d4b44427184a246520bac1750242029c048813b09ea019c58786bb1fd609c41a984f500ce173c7e38e5d077a4e4c2c08eb6877b221ca2584ff27d909c6ac28f6904e105d604881752d110c46b1b939282eb04ec0488b0f014e048418886bb1fd63ae40ba83539bea530c72e41758b9e145c61e8e5d02ea3adcb1b852e82eb2a5427a80671e7a405c16983c307f207442dd856f02e90c46ac2959904e10b766e2926519ed09c66a290431a423972090c0a70106024409d812104e20b746d080490b9e333401884e5093247a493184c11c6244846fa815111dd0b7604182dd18de4d2437b42dd8016333461b8c3b083909c6ac785cf0921048696280a7010602446d085cf1a8a0484aec88b71be904866a292b11c61029e755809184e2048409d8091014e0fbc16e8049060a094418880ed209a4e84444806d004e03c444788db101e221c2e78ff309a60ef4711935112724e9c295861f0bea564c2e08353124a24d486e95fe89a7394ca9f8e2685bb0b74069831085bb4e84444880f11f203c416e8d711fe6134c9c68d6285bb4e8444385cf0a2e13643228523249a078416e43ef814e0484138809107de04ec2e784d701aa23f44de82232155135e18293a1110e3b442e784d7002224744988939047e24d41a9933d1b21135e6c88251060a4e844438ed10ff218ac173832328524cf402a966c87df037c188c91d0621029e0908271027602441f784d72742223c41d88890b9e0b5430c8cbf2b4a25dc495892d14fe29dc07692f3057e193c52d8363014e2d2c29ac5910af64d6226cc4531ca63ddc7f98e2689af00fcae2861909ae35ec9a484d889af4e84443851708a63a9c27a93a1110e148ca258e5087df09c409d809107de4b1416a8619197e56944bb8a7f01aa4d221f7c12104e20244962813b2742221c28b84531da2173c16a8ea70c3219142918cbf2b4a015453f8a77125a02e43fc83230c9a1a5c754879915050b5e018820309ca4fcc9e4427187de048416b84b5012209c4a90831192365b0c18290ab130e06a432888c884e304841f7809105ae012409d8311274222247f585cf0106135c0e78fed0a0601241288ff3205e103c13885351ace3e746ac4535839e55146d482511fda140c27f831b02e653541d59195245e04ac12282df0bc61bea26bd3a1110e12d43fc862b2742221c7688ff320020c8c99e942926090fbe090809105ae020c9628517274222244078feb110e13d41f794c309ae13d41b384b50f963fcc2c08da3081a359a26bced108a6512c33f84ff0a4655ac9f68db687df35d425a93a1110e1fe431582dd9fe64004702832328510b5e090813b01221864ad1800b27420fbc179888915421e8443480a70cb633ac910427382ce4272090c13b1d3a020c09080910276135ca9082dd18d60b5c0248d730ba60c1412890ab035207441398d57114615340aa88a50ff6402c08b42dd8242135ca908083012239540f08ff305b90b5ea90970305aa186416b44d789ae020c6cc427d896a09f485244d78122135c024812102760c446628c2b039e3fcc7f695451c52140c1919279205e37b4203840f109603c48c044d78242024409d94be844f3fe4910412182763a74041809102764b141138d99007e42dc25a84d70ba6078409084b50c69048601f90b70f9613d42c08ff311f238b46198dab024214d46f84581a0060d1413144d78b020e7c7f987f309ae) (q (ReplayFast.packedGroup 6 0x14bc44381a30622352a0d1cf5d19ca13cc79d80452046148c85f924d0a0207540f181a31a110e666d0851b2d66374a0bdc10b1d55053e1cc8542821700a4085811b0ef605ec238814e82f713dc0bd8f5d008a09441818207050a0e642fa44099b521024360875c8813094418182071b521d7436386c521f9042e0148bb5005213cc08d810b008a05f483985d10a2e1d242978889110e3fac43f96e50a8a3e3485d85950b3a13fc2d0856527a208fc2e185f123a23c220acc83324f5042e748810b023600a40228f5d09ee05642048cdb0a36176c3a48653012a0bbc443843b1192408c2918645249a06a485f81e3257e33fa204c02909ee042c08d82f30a2e194a0acc02909ee3d74085811b08b2107c17a81590f22194a0bacfa31041056615790970a8a1f949cd88cf0bfa433a085c56d023600a4100817d09ee042c4f58a9709ee01cc3a48ae1089210fc222843314422b0cb768ab1157a1214086815919e620040da884f0811042e014817d0ada046c25d820100e61d242748175021215b425d8073021505d643c880b10e6213c039815913c627c4224843f088a10cc4ec89e92dda27942428cf3036a1022085cded1a7a309461484ef055e30b443a854f0a9218bc318887c80534b140148e97005210dc0ba810b02361dec250835b1b0912860be8d270086301c059851b09ea0a148a082cd058a14bc44487df0942425c051905b1bb110de01481751a562f5c08596fb006e046c0218c0709ea0a1416682c50baa1284703417580523a2c0148d2b17ae042c08d80291b1200dc00582f72d6900a60148ea5005235140148bd7086e2c3c085811b2d12010c14282c5059a13d40ba84a185de094430b83998732098a22dd3391fb910de014810b023610dc69b845b1ce510de01484371a89116e28b85d52a1910de085802902365a245398175806e5ad2014c029086e042c22d811b021610dc014851702e90c46192846c82eb0c448c78842805305f408582f5086e046c0ba802904b213d47d985170baa54042978033111235543ef90a32d2d00a625080d9241a00a4a8044a19af6116601a950082eb10dc085811b02ea010c14282c5059a010c28d82f50bb614bc5e7832306061ac47ff90b70a0e103c25f41758a361dec0ba800a8877145c69185d5064a11b42974437886e2f5c085811b0876338c28d8099012a221c25a85e725da351a21dd5a319c6146c00582f3108510de085811b006e5402157c1bd0941042e74892c502160abcb058d9a855f042c15782f5023610dc020843b20e6036422c4437823610dc2cc80830ba2378c3a48efa8b33363c6ab94572e5212863a48ef9212d10de0be811b0386366404180d91bc610dc82f44599b1e35943a485d1294910ee89b94912afa363c2a284a11af90abeb088ce082173aac0be811b00e6042c157851f1a6612d467980990ef60804b8f96070e9215346829261038618ac9c18458855f1d2417a8ded0ba23bea085c11b02fa1dec45b8a95055a07341d08b650a26042c5ad8d332e3e341425a81e30e9210ec2b68dc9055e350221dc51f16b613d4033809924da48fc6a083230a46405c81186451fce15a461886dc82170ab405982f50d6a042c051933f0b7d042e15684f500ce1f943ee883b02160d8c1ae8523202e408c79e84810646455c2b4856b0dba190434b8f390ede1cc4ad8844e886f1d2421b843f0876278c508810d151d10de4f88aa51466043421b8ab888b31d2430c856d0b322a8457f8a2f13de10fc2198445159e2b0455b845908120434a1088528b3315b4ad185d11a663bec6f144a18c06233221aca33046a2bca06fc0df0869125e250849707b9137e0da9425000a5cf226cc4db27aa28ea1d9c2a3004d0ebe0e1824687430ebc566411b84fe44ac08d4369806a426208dc27f0236011428696d509ee449487486070c1a054c2a283691d3613646a18b6b16d2311c0d483a1076623aa26cc01d1d5e3aec26c89d51bad0da600e84f702fa178c2ff804502a65b5430686072e763d74ad380672912137c9e8856b0ae6141c98b86dd0e9e1eec3d88369093a444c78c44d98a3219a208dc4d91a92136474d84f502fa09fc757811b01b24a5c7d9809306460ab4b11411b8c962c3c08d8ea9006e369400585cf20f514566a38ce32c26341a26cc4d904fd13b62bb914689b3178c00e84a90eb21eec3db871f22260c2c8af866c8217042c6ce426b8952178c27a817d152a55bc0e6826b116e0b4c7c382448947010c2bb828488230734b9a429599723a4c2e78517181a303c5028e8d083a12642729355006239ac70e888924c60124434815122424e244778dde84ff024474b827f052a128c0488e9b0a1e13c4208848e851f406c76a427f812209fc1478e4909460a5404884f126d615147be850f23ca3772147c4a304fe0a540488e471b0e147c2e9850f09e247949b58ddb0a8a06e42d995e7113e0044a25828f0a463a52251c0910a56128a260c03f2b89128e048829504fe3a4472484a309b23614ad480110981136625a84d91dba10347f98d6089b312d42e780992a9e3a62260c5cf0132553c7bb8c8a8947173c2518e8b2df6078492d8cb6894758bc2b296fb0a2e5d4445688b3101e1fcc33f9692851f361c1cf87f3102a19fc147427f852a247c13f4491ab9e40521a9ced1181509fe0488e9b052a) (ReplayFast.packedGroup 6 0x146cb5f44919a2a5554242d21b1a0d11fe34f8d4888f3076423c8ce3162a35d223ccda32436359a0ecd0a703b1107e291850f09e23b049b58afb085e1bfc24890bc83b3107c23c83992aaa143c0ec447988f2143c8f28d5888f306ac6ba44719ad600746b444599aee00746bc441fa66a107c28791e51b65107e702815514ea359a0ecd1e51b85040e65f841f020607647df8ff301c65a8c9df8315039e2e7c00d801f24fa13fc2818ea50c5a146422c845500aa0b9c191933d250a1fc427188db0d02187c26e44598c5a244448996c288ab358c0d98d5483b3040c7df81d888a71494036856b1ead07660ec8e50888b18b428c93932a9e222444384b9096e3fac84385b51e521d2c22241d98206107c7f981d90bba146418a84532b9a07446c98e2500aa08240eb81af0fd6206410c90d91fd6120497044539fe6364428c8de500aa3eec71141d9862a076402381d1173e02c428184530bba4e4c443862d0a32358c20681af210e2484203837305d1076667e81d908a7555471141d98a3218b42ee9393111e236c33e88891fd6221c5b78d631aaa1034a68908729ca16d425c84b703b23ca42a784458e8e215221dc51927e2394220fccbf1d4e040c20f8ea71ca2040c7df8d9100aa4f3cad5856509c6405c01190c4886f4a64005441f839e4332209c0f321650e660d990e684df4f0c28488948207040c69a4133860209ba081ccbf073200ac08185192d7e04cc72884132ada4adc60d8e230e6a3792209c4a50cee1f7c4448b2b1d521a843ac87cd0bc63db43db899d0ef10f9619196dc8267394475293a111121f7cab6927b256e382c5f187351b99040e099839902063a94753800b24f61f74768921b1b224d34711413388260f94009802b0bba104c28c81bb24ce1f7443f9269249619dc75284e327f604cc19a844288273a9c1f2806d24ce1f7c44487dd10fe486cba08e2287cb41fc728439987321b2412894f129fe51c41f24411a7060fce28492aa87cb306c9198c04873334d4208929907320f9428c913318f60a046aa43e59bd20fcc6ca439988221774128929921f6525c1cc91330026379a1cccde907ca0e62208cd35197e104c2088de50a320c3c0de92b70fba3b446c88f61064641e4a678fff0c561814711441388221464128830f292e0cc467890791ffe18ac2038413210e1f74ab6906918f5104e83f8e0488234a641878e53198637a40de92b720fe1f746ca8ed10a363d841919079299e3ffc31586051c4d04ce09991110f990fce59892b687334adc3f1881b11c63b5464642858e82142a135c511061618fc77782078ce61d640d14199978a0c2c31f96dd082a0bac012825504ae0d34a3e83d5078611e45f294c50a021d6c7978672829f094410385f28247068c2f285e8805300a4043826b0d4e449401481a304d61a9c3ac80870a1a12a4022806709e6570c8618123201e198c30385e3050a113475f9113202252b2098c3f708a9046e203813081bf23e420d8146810f066404380df258a34aa043c0290346037c0438e8902360e64ab78dd9037a053a1ccc64b1cca01cc4198bfe829f361428d85cf2742311c9d48eff0a8a3764a4891d6810f021c01481a301be3a440a7956f0b0109e628c8d8c810f037c01480870d4e027427a827920b10b4e95d915282df0bd44a540df805205bc06f81a282df05bc0ccc0d900524a5c169801d03310b4e353868909ea4fea162c51b2742114c443417b90664ada0b7c16f02f6046c00e84f504f21452135c02904d6021e043802880b70bd402d80a082df05bc162801d0945053e01481a3029e1a9a162c0290d4e05bc135c1a3029f010c14584a900ce148c27a90232c5e41cc142915727a24a9c2b4856b2a0e1a1c0a7416f82f605bc135801d058a0b366d18d590a324b02162c00b0b9e5aca135c0290d4e021e0d1828b0a4613d49e886870d12021a0b7c26b039a05bc020802905160b14b7b957d03461a9c07f84a90822178c122828509ea148c811962f059a39e4a1985ff05a64f42162c16f039a0e8428980290516068c35384110bc622dc27a962f0bfe15a4162901484d700740e6802903464e742f18f5b116e3e2413542d38eda053a162c52300ce05bc02085e3050a13d4b1785cb0a723cf49e885730b4e45ec399950882f74b140bd4279a65e5c84b6e81ed0a0a50649e841a38d5a0074355405b8fca016c3ee417b9d3a046c00e817b033303640be802909ea066494b935927f656640498829254e15a435587230d8a178cb0c417b9a7a046c00e84a31b32007401486ab0eb205ec17782f11cfa0c940d18dcf230649e42fe8e0d12fa5c820d1c759152a4ecc1f9826a82f7178c0be933f0fca1f7441d8ed11d5a0c94907835d03aa0ab47f18a951b2d046e01486a700520a2c03384f51e7a408c80b852309ba1ab438a85690ad61a1c953849d0236010c83982852a0e053e2f187512a121c7c36e841308fe087c227827908a1046e014902300ce148c27a84dd254e1a1c356828b010f019c27a90170e2a15ac79e849d0bc615a429184dd204605f43a895090e3e1c8c36e84bf05a6104c54a809308fe0fdc10f844e805300a4043811a821718fc1859194805300a40858e968053046c0bd802902162c3c26381a3008a0a1416282cd09e63d741288303029d068e2ed84f31eba107c1cc851719ca))) (q (ReplayFast.packedGroup 6 0x32ba152c1a518b6312c9d08889110e203c76882fd2436577c627840703c6275a140c01d199d06960d283151f2206a42e785190a5e22247f585b10b6507f60f08281253906963648c57034a173c0fe8b9705ba0cb427891b719420cd463741fd834a173c073867703fa166420a82fd0b9e19dc286863f2dba506c175942d0bca0a8c48c89c3137619e4b2b41fd882a0bf402781c701fa54ec9559441054a0cbc2828509286a07f41c589e105d50b4e0e184a505fa105415e844b0dfa0b4a0d2c56d034a0cb62e78c6d0a9216620d2c56d0386129417e841518860af4225832f065a1d140d285cf0af51666b18859585ba33322bdc57b0015069620a81c327063f6c1d185070a121a3c1c581a5004213822bdc0352c6243ca2b6c04f039a13c47d791b723ca15740b987d10b76008427f84cf074250f4514417f8e6a05fc95545498a1a18fca0d85148a8714bc44487df0a7350c46484515992233440da933685a71d7432482d2866b14640f08eff27410b7604b85192a9e002458b4281a58e4c7a0c8cafb066505fe2828afa82f7040c0bd81911f7e05fa0d5c8fd0a4a01b428a417f820605ec0c886c902fe06ac27893590aca4fec2b681d50b9e153c9c941ab8a8619dc1408ce9011606ac82e87dd10fe13c49ac85652a3207540ec42858e7e0a12045c4f126b215ac9fd8525062e152427893fb01163dc419a85388503173c36485950a8613c49ac85690aca1494a0085190af654640ea828101860b72140ce5d0502499a2cac4f126b215a429294010a32173c6a2857b8a1a0c5c19984c90a8a456c29786732d8222222a1c4f126b215949fd861f0cee037494b88fd064607542a1857b164a235c45781d88af7173c06e88fd03aa516c28c859525ca4174140c54f0fba21fc140454381ba4a5ca2d8525254a1a3c2a1417f8aba05fc27893fb0cee013c26793590ad616642bd856c8b3315740bf84f1009e133c86193fb0a3219dca5185990bba351493387dd10fe3c1c22145998cee345c015971b1e0e11e20bfd06302fe2d4228ac5151ead165668495bb19ed160628693788af715ec0fc83d1222115ee278852500da19dca45456d8c3e3dc41918b2511b6223c9d041ab9a12345c0d58cf68a9f221c43f81d88a9307e41e886290bee150eae791548667143430683328a73143488885f70cdd14561eb814b09c218a42fb97128323064428a90a72cf65a7c6ba84f126d61514b3a45158322429cb3d90a709e24dac2a283151f2206a4b4f805523da38148738dc286ff095c1734139860218fc02886111e460dfc09c450b8a0613be27894dc86ff0db483641918d920644073837f09de338c02a95a91a2913be01582fd09de002c28c96bf17a6142c9608dc28a170944a3882fd29e218849db8021180913be04b82f7176e245c274d2ed0fb90dfe0c8837f19c613c46a291b7098f015468a959f19e90dfe0c886c9005614641bf84bfad7e35d21bfc02b0a325afc2638e5c857b070ca5d4191897e0644671851900aa4e844438ed1016e02e489681d5064609bc6834191857a00ac28c85cf27424ea458b8889036a1f7c93d819109dd0af6278837f00aa00ac04b862d094a080428c85cf2d864e849d48e07162e221c44582f703523b443eb9013016e0c9c19481d509d2178c359893302a20af403c44e98a3213a43e88df886ff0154015864b094a146433b877b0bb65ad459586a305de2224447888711163fac4418ed110fe1f5c80980b706460dfc156807902a21d8c38b85c289df173c9d48b171aa206d4acd8d5e89d3173c10693a91c2a566c6eb44bf8d9213c425f8d4519c6015426ecb630c7e4e84b0793b8897f19dc36484bf21860b34263c4f12186015401585190b9e4e8410693a9162e221c0d48ed1202602dc19181d50c7e3b8c5bf93b8897f368402a8519097e00ac2e7820d1c0e0bbc23f8e30897f1fac3ef956d256e38c4acd8df488ff00ac58b81a92b362e9cb774333a2ca5c320bdc17b08fe41fc1994491866211e2199c491066512e606b911c8923397c419926688ff040c0bd907f0922128c25c86c90a2e177419e8f7103aa01b47cd940109e24d6479e9395088615ac2b488b3115e20744468ed50bc233d423f8d4923ca12b42818639145615ec0fc8fa72d0512e60368f9b1a2912de23c926689470cf423c927b086d124600e806d1f36351419e907f00da3e6c00e82dd85ba11e62e785170fba1f7c43f88892536110a16ec02b1fa64adcb8d82dd05de54ea199cfbf1a8d0a0628b85cf1759076628b85cf0b8905ee08181d9050205ec1998d47092211e2250c5cf0e19124628d85cf0fa24ea46fb447988f200ac02a851b001649ec3ee8ed120260c8c28d8ed1016e0754106826f1c6511e66a3802b00aa146c75b90c31bee08340de8e331e06467a199c33308f200ac00e8055041a486c7184479a5320ccc140802b00aa1b2429184f11e7a2bec00582f709221a7c25885e308f11246b5a820d2d910cce14081d9066511e69fc86cd16ea188c3b6876b0f2a43dcaa343338b9e015428d83330c8a14bc4438ed1016e4d340ea88951a0d05ee081828103b205ea0c8cb791ab24f6c6b3417b99c600ac28b85cf02f6356402781730aba42540c88d668503076423c84911cbe146c1408d468923076423c8055092200ac250921b041a3812250c02b093b) (q (ReplayFast.packedGroup 6 0x5a8c13ac51b013200c427284b517ea2fe4a5892b30702524a139d6a305fe139426994a122422e645ce841c84b706c40ec800b09ca4b7c6c594a103bf44841a98db683b31394a508ef48363026427284b524ad04d616b95a281f3022c27286c901f204d4089833d22ba12dc272801d022650ac0369401225e0cf401884bb1b8a52c423c82bf2e3606c41a58272826b03e400e808b1a8a00c427294b12532568a07cc0f90af2022c09a81d920fe108a0ecceb709ca1464934907f1cb904d607c8579011604d46a3852500da14642e79355110e21fca8c919b03aa0a8c9ef81d8826b00c42728d4b0a3241fc68b921324a233dc444886909864c9c026827481f3022c272811301f2351a00cc055013200c427284b50a5a526c12995fb1112221c15c82b104b621a47688019207e4cf409a859481f3022c272811319c6022c2bc80f900aa146401884e5096a14b4a4d92b304a657ec44488870a9615342a383ed1da240fc99e8137064e015404c8d1516c20a4c0ef801881f3338c10080550132146401884e5096a14b4a4d92b304a657ec44488870a9615342a383ed10d23b44149903f003204dca238801093203e22cac4652c8515ee0ea81510fd115e604585790af650ac6a3457ba856004c83f8d148af3022ca158d47011650ac58f857909ca12d49a9888b0fae3804272803125661534a4d85fd04a20bec8a78d0719ea0134b874579811615e4a1584e51a8e12d47eb80131a1e3804a2d8cfe8af3022ca158b1f1a8e139425a8fd70c5a4d4c66d88890132212229ec53d1e1906460c884d88ac7192c24f456182b209fa0c6c0f303c606349358e8089a7011c071900888a3514c72e444b99c62c0468a44238a4a01b4a8c919b27a63db41c8c2a31f8207e21a4d06d0c6e3ff2176c32305d90cd6889844c8507146458b427580da0cc4a8c907f04a2186cafc4243836e2c5a0dfc71509a5069e88994390eb211420bdc75902f503de0158b170a5e06f44438ed11b6a4d346ad408b811603dc65b41799d9a55da0acc5af2afd03de07b808b1d1504760df8173213e0e4412182410a0a108c5f4812b003615bc0d340f781161b240ac940100da1494141801d09e24fec9ac93950ad615a41a480f712d20cd4287804b1d824dac24790910c264bbc2b785750e6658f480a960502f2114c3a080271d86470c13a8f912c3e57fc7b8868904fe27b408e8077140d0cd600e80ef252e1a2419a40f785060d242788f3d272a4d649fd857b01561b24a008f9503d615a42b5801d01ee125c225822b043e158413f85db144d15860d186870e46509a225c01d252e1a24348827f0bb646f42bc89bc869313c40368bb906920074292806d089605cc2ae84f126b215aca0086c916a247322acd347212215842b185588af7204414145498b5e34ba144c4a90ea21142141c2830512117e292806d09e24d6422980ef00962ee426c4289850625a414485490d4e09fc3bd85e509e24fec9ac8ec126d62b5ca44845f00ee29da2a4c6c92802149414484a380964624186863f238a43ac778428985061494077860107d6143427893fb06160a221f5c6a7066b09fc3bd8122850702ac19a83eb0c961a9c292806d28021b2413f877b0bb61d242518549285a13c49fd9359254a0a9c2b586c50da6125c3ae8af3050639fa2a4c52500da44549d180f7144d128e251804f09e215749fd8f07099d128e292806d08974e8c2dd43eb866a1494036913d0c961a9c13f877b0bb61d24a1683eb0a4a01b489e963f0b4a1d7432186c525490fae292806d15e60a0c1f54335866a112c74b44918a1a18f48ad96d68897149427893fb26b24f542b494832b9e169c952874105d90cd64808e9685131a3c78396ae82b3022c19a8d8902b2112c0768289003a3c2c364831b083d112e0ac8289003a1b248f1841e86a759349a6428982b221ac182801d00aa148c025850f0d9213c42778ec126d62bec37f90bd0c820aa431185650a36173c9d08289110d0cd6045815909d6022c0ac83350bf21a9c177827f1d32020474b4335ad5205660ac81fd066a3584ab683530fb90cd60158055041a386a0feccdd1a025b8c9a6415983fa34ac00e8e9702b20a96b47800a85133b4443f80b90b860c8ca9841fd81d207f413c85cf0d4e246c297891d1112212474b862d1d3109e628d827883fb14340d291e5033106960288f230c220c1c12890ff051105ee350959082073b440fe408b82f6040c0d28fbf020605ec152808a85bb1f7c407951724c90a9690d81a5067a457462b8c9f094601b476281d5003a324c23c9265000a4864409880f111a0a92045c10302f60b740d28ccf20fe022c19a8b970b9e165219acc590026314216ec10302f6069483f94e905ba316c6518c8313aa3e5c2a2847909e24fec001858119a50b7683f94e905b90cb60dd81bd18e90b7628c85cf06620bf49e9949704a2310c16e81a900263144b2c8b1685bb31646508cad006a124493241a5834a31b485385cf062a59ecb4f8f910352324464f8c7f2b92075c27190e126d63b3485742a5915a5d02140cc9f1eee32420d2c1a505020a9416e832d18de4e84444921f0fbe49ec632432d865a4e8444488870fbe2fbc93d921b25323222196d3a1110e2fbc90d8c9285bb0a046388cd30a362cec2e793a1275222244438c830fbe2fbc93d8c9527b6) (ReplayFast.packedGroup 6 0x7402b81b51a8d015e00c8519040617f41a7826b0a32080c2fe81b50c962c3c02b826509ca00c428c92b30a9a33d202bc4e500621464959854d036a33d4272801900621464959854726a6222c3eb888f11b620ec444880f02b60bbc0da834f00de03bc94b88fd0646075413c8d152b4a0b5403e807f06c2003402c805702ae120c107938d128e071c22989710ace22745a0884c80df13940188519256615140e694010c962c3c31f965526fa058c09583a52a7a3e5403783dc84cb01b4a0081d882b7056c14181b500320d3c272801d050e03b46a391872b9a072413291e92242371cae48db6850f06d400c84e5003a03e4ae692d91b4647a41299121056e3752141c0190a32139401892b3183a056c0da854d2cd6338a132c01d0c9611649098d5c82b7145c00c815b036a0d3c10185fd04d603e20adc0190a32080c2fe81b5069e0c2c0ad826b09ca00649a9888f11b620ec444851900624acc10185470dd60d3c25a80ef252e2454191835d056e2d74143415b840213949a9888b0fae223c41d8889103e146401892b30406192c587854d02b6151c2a693410c7e0c2c37585450bfa500425a831f0506077c132431f86164df431f9655280205ac9a0904b19e909965a68b49077633fa0adc2b72ac601fc1b1800f00ae0fa40ad87c704c90a0e2a68cec84e30c1c9148f23228e43049be84732b6106d600c834f09ca00740da8283063e0bbc1788329225e09c2194c4e50a364c6c129888706a24282138cd5d1b0653fc31f8270863f1394018951d003a368a141c4e5050506d600c81b5065220c43cb41b5863e500400c803109ca0074897832905de0bc40da8353129e173c9d6859a86a7149400e81cd02e60eac83a9723025652242b841b58c962c3c00e8dd50a2e173c31f81df162e06d4709432989ca0c9e4db8fd2863f139400c8283a6a622243ef905d0a32080c01892b31f9e0bc402f80970b5614643868282850f09e4b3342838dd612d4b6542798e121c2c34242738032315c045801902fe311464f417f83fa0064045817f1fe6038c5cf8fbf04e505fe0fe8019011609e4143817e848b18b4b61417f98ae00dc2e7817f199e58c4141417f848a138c0bf4245a8b60912143cc57003a0a1a13cc1fd0032022c25d82fd20fe09e400e89850a46577c28980231fce105c12284e317da405a13cc1fd0032022c13c81fd20fe0064045831f04e731b4648827318fd0c7e0e681fd20fe0bf42528019034e05ec62b851518d90b5e28b84fc85630ac48b68c468563145c636829582065542149cc6118de10346384287828a333213ccccd028a315a139c5cf2c0d096e95787e31dee39a4a5485b6848b044c62b41fd803232da0e0c6a704fd00660fe81c10032022c1399521010613944b4851726aa222444388691da2448412d80a9048a514c6de425b89ca00c443484c30976145c04184b504b635bc13c8d608153011c0e293f7015214044e642799fd61774ae481af2cd24ad45024275863e0a1a139c08b003207040fe896909ca145c9aa888910d24484b3841fd83820064045803109ca07f4041851704ea14b495982031112222c2a6860310d21f5c139824505ae372a139c4e52df20154139825a84eb022c25d829484b7126428b8ba91756107416b8e08848b57ac6a941fd8032007404584e503824d0413c803103fa5a846ee41fd80325a720efd527082a4c1a0e0c0190382022c69581df010613947248edb1b11077e00e84e51c9236b493441c18032022c27281c11d36174412d82450106563c69681fd19ba2cd492d854d03bd091600c8e9b048a022a12dc01903823a6c2e8808b04b6145c04b803109ca12ec25a83e726aa2224443888b10d23b443eb84c31092193c5028c0f181a43bc965425b811600640e08e9b048b12ec00e86ab0071070600c8d2b0382022c272912f0032377425485e30032022c0b981cd09ae09140f580c32d8e11e495741d9809a3c8c86083a71709070600c808b09ca03a425485e309ae076425d81c1038641620efc1d5023a33ba0ecd6eb19b90706123857b049506c6ad1865a81f300746a3401981f23efc0d88019003a19dc04584bb0dee51fc9a441b18032007407c808b09ca06c40e0825b003a0a4c61d8c37083a002a0e0c01d21524a6402a84e52b5600c427284bb057e52c20d8c08b0032076421b401981f2022c00c8da3036209d4b5182b08363145c0e081b103be00c427293532566222c2a287d72a69077e01884e50976077c928888910d24d2426142ff80621394b5042b99aea484c6ac42b19ab21ffc6ba4275863214440e0804726764bf40d485190062139425a8d750bba49444448869098617f46b38feb289e59a20efcd771fae35b20e0d0a90363146401884e52d42356200cc0f90116139402a81c1003206c41a9939f1c0a222444588690fae44841398dc68363015427295aa8033015404584e5036256ac02a851b013200c427284b5273e2224443888b10d23b441c787d7207e4cf48cc930b06460ca4193813707da006479181de8363015427295ab036109ce0239450836306c428d8bd517b2107416b827484b739749098df483bf2efc79a40198a362f445e680188383139412d829304e630fc158918524aa52840e081de8563312420e8e8484e709cc149c4e5287e4b7c6c594a122420d4c6da427384e6))))) (q (q (q (ReplayFast.packedGroup 6 0xc8c20380c1003250a471140c19aaa11546b19333274101c6018806fa8024d04292801d161e0064045834f00de128c22f406f8032022c1a794010a7a14948e28ff32e2e09aa018c0311a8a01bc038802b006200640458da10a3601542e7820d2a1a0a94718406f8032022c1a7807101d201bc01886a700fa145c1a780910ef6176c091852f1112221c3ef8ed11fa60bbc3e8847f01ed01f61a795a50ce901c600c808b00e20d1ca7e800b08f25022038c019011600c41a786a700da5004015806f161e145c048877b0bb654342978b17111206a43ef8fd305de50e403e862100e101f61a795a505aa41f4742407183764d843cb406f8062006475240318032022c587834f003a00c405980e900de069416a807100aa13c426e4071ab4a171c005406f803234d400c808b003a0154059834f00563a9c77383250fd62fec3ef800b013e48a479183fb082a53fc4834031961e00c4037805719c501be02b801d21860b3202bc63f0a4a5004286801d0032022c1a7830b00ae03bc09181ab0eb25c34339405786164df431f852522aa007448095cf0c52190a018cb0f0062012600c8d34806300c400c808b1b224a5c1918bfb0a2e00acb5f80570f2e002c02485cf162d0126a009297067e149403680cb1f2a0e8c6d481ef092e07acaa681a9120e41c416f973904c900c600c808b069e03a407794010a2e240497c802b013e0124018405790663f4a024c0c1120d00c60158fd305e24994a1896d10f2d0066024801900fa327c01884e300ae333c291944b2aad0126037803101ae146c296888910d2448403e8049069e54840388019215631fc0e2828080df00c406b806f250e01f4038801919325724a9540d781ae07f403e806f0062006490d8c9f25325114ae488891c72322206bc07103fa0c5403e836700de00c400c8057009212ec59d8ca3288a57249098889192a320c43481c9008e03f477a80b1195e140441f909d23f6068409f82c280fb01bc0bf807d0062173c28d852f111221a43d08071009212ec06b83232006002cad1861905e6488432d81cf026b0c2450740d780e23fcc01880192852324203ec0710032015c03e8ff3192901f69d088871da222244078031013212d4b61862b03c650a48968323001a0c24802819280e301c400c8c570062146c00c807c80e300c40bf806f0a3600642e7852f11121f7caae8c5680df012400c8ccc8063012400c806f003207f4139803104e607f400c80572cf100c69ee8c6c8033012409b80710032146c272852d110e3b4401891e9098604d4228401980320d3c024813700e2035c2728083089504de00c80710a36139429688871da240fc02a933d04a60aec15995fb0f8a08048f4813709ca511c40084a108c9035e28d803109ca0ca49214071803201c41a7804902b654844ee834f0106139400580d70572546c671415b809213940188019069e020c0ad8d590a9a05e20adc07102c6056c01884e502e6072c1d5812b0a8a05e62e78ba282c7568c37b415b80e2012400c834f0106338c06bc03109ca23540b84071809200641a7968880af015c03882c502b501c60248057069e020c0388c6c80af015c7f9807102fe035c14080710cee012425a829318c5056e02480711999035e0ad805680e3015c024801909ca00c428c92b3069e020c1018c1d00e23fcc27280310a324acc60e80d7096a38042a68d4c81af277427280310a324acc2a2935311161f5c60e84b51c0254d46af4071869e020c2fe84bb0a9a356ca78934880af015c038804904e60d3c0418c4b058a3162038c273096a025c01b807109d24e02038c049199a015e02b85190092139400c8c1d26a60d3c44480830fbe21a4671834f010600c42728a3920ba4394102940905de06a47cb8d8106ca356a037c34f010631b202bc17f0092015c62b84b5006e01bc9c096330fb901be0248ccc80af0d3c04184e5006230749a988890fbe146402b806f05fe335a037d3812dde417202bc4e526a6222425a834f010600c460e87df00ae14649598545040612ec1db934880af015c9c08f1f20b9015e6728e0119b1012600e807100de035c0b1834f224e007cae6851100923fcc76b8323274222247f5886902f2153484796e50bfa1d1402b417998be50a4639416381ae012403793410b9e4e4c443887f111221a44078feb2b9a0d3c28c84b504d63fcc2fe908f18ea2c345888c7329ca026c0d78bbd170e55242a58547148e232431984632cdd055e2a7939e81af01bc00e81fd02fe035c0ab95cd1fe6012400e816303720ac20b1cc5f1eee31ca06bc51101ae461c0e481aa82b73efc0fe406f803a01240378cce82af012464f406f8092315c28c806f009201f601b96bf193d01c60248cce80df00740248ccf00de09cc0ad807d09c600dc28c834f0092192c587801d061601c40df81570c7e0c2c9d681df033101c631f802300e20bac8c9944c82b700dc28c80491202055e2e7854280fb4d4c44487df006e3f3c1788049001618fc9c1853880df012462b405983aa047202bc63f0e5501260da8019069e056c02b806f01f2449c00f80492b9a0bbc272801d0c96016415b82531aba448431f8ff305d6219c0bc847080df006428c84e500624acc60e80570a9a59ac00c8c1d00ae06d4671405989ca360c6ea91e92241015e00c8057069e09ac2fe86f680af) (q (ReplayFast.packedGroup 6 0x2844438ed10002002432280ab179e17bc05b40abad1e3192050c019011600c402482f511121f7c01780a081370064045803100920bd429788890fbe028c0178b97013614042d285a306ce0064045803100920bd429788890fbe028ca868009005e518c1968b1b0ab2326204dc02f0032022c01882f50a5e22243ef80a3172e0064045803129ce00cc17a802f28c60efa037c06f0032022c018804905ea14bc44487df001200bc04d80a1a146324204dc06d0d2901be00c808b0092002404e809a8013173c28b80ab0032022c024803105ea025c017806f11121f7c05080092a9e31c428d802f00620064045806f05ea025c44487df01420024aa78c71179e0c8c04e816329f22122055c019011600c402494e700660024a868097005e553c59d8b39195e320c036862080930124055802f18ad035e278944a81570064045834f00e3247c275404989e200bc018864b0092315c826848e809300bc0558c56805f006404580310cbe00bc038804881370d3c73640758d4e061a017c0310032022c32f807500e20064045803119c6015401782c52742351c4438ed1293e4cf2017c07500e20064045834f01d200bc16a95a500fa068c2f185cf12e501d603a809b0062006404582f5064d026e03a806d00e200c4278935927f6145c2e7939f0aca187c447888702ae236c43f81d508860c8c592903d1a8d01d6271935928021494036802f00e20064045834f00ea01441288027029a14fc04d8f79068e3cf481e8601222a07c411281070aba3d8a04dc0d700560064045834f0062192c353809a81af138c9fd861f00e200c428b85cf2742223c44388db10fe110c1918b25068e351a04dd50104fd01d601880190116002c17995a509c6145c2e780f6805f00bc03880310032022c03a809b01ae34546ba82f507bd035e0388019011600c47c988890fbe05c40908ce2813701d4038801901160d3c07780310c964a5c1a386a7085101d6017805104b20d9c0388019011600c4325809b00ea035c02a81211a2a0bd435a960d293e397a090c0710032022c2ee955502f20484015815a81af01c4671802b01ad01d601780510032022c018864b00e20d9c12c809b00ea035c0bf8d1505ea04fa0bfc02f00a2006404580310c9601c41b38259013601d406b81798a3601c400c808b2d7e1774aaa812102b7341cb478d4681af01c400c808b0062338c6ba82f5014206ecb5f85dd052d026e271834f01de01b4292940111fa4a5c9ac93fb2a9a0a9c0a5838b27d20d3c04d89772b623e2c3aa409b80ee250c20183f50ea900be038801901160d3c07780310c9601f43538f79001600bc179809b01ae345409fc5cf1c0d035e02a95a8813701c40188ce3000635d2038c17901ae056c28d805500e2026c00c80310c96073c18d8fed0a0604fc6f28ff31c4606cc209413f82e604fa0bcc0d702b601c404d80191ca25554b478e2281af035c038815b02f2006404595a5069e0b5428d8055013600c400582f3005e20dc9e4832309c6191460c81cf06123fcc4ff902b05ce388c2078025003e06cc13187d31bc905e6018864b0c32006404595a5069e0b5402a80ed12ea56a415f415b80e2035c00c8d90827f148c35f96f70742008401295670c2a3d14a01932c80e304fc06b801901160d3c03895a50016056c01793c9123e35d20adc91f09c63b049b580310c9642f436d80d7013659ec20f413f8032022c1a780d7040213aa06bc06d01362c8c00c80d71ca2026c82685dd01ae01b404d80310032022c1a7864b05aa569430c800b05e619141a3903d1fe60c2417481d51c46296c494892714b2295c20381af03461e9c0c78a5d1026193416b40d7813641342b18030815700c432580d68137026c055815b0032022c01882c51b2102ae04d804b0a1e13c4265855b027e478c055413f8062192c00c808b069e1a9c13f877b0a1e012c26684cb05aa569403e861d01da1dc43ae85d507c629da04dc0310c96035c09f815b00325aac21d888f110e236c018862d0a32006433e8e51182e17747f98e23013606bc843844508c242120adc0191d4d04fe018864b0032022c1a780d70d4e0b54ad2892d1256091475340d78a4a01b4025850f09e24794247956b09b102c609f8a8c81574dac2a2801901160d3c2c34057839e0c24aa180b08063015c0188ccc80af015c01880ab0032022c1a780d702b502ae00e805700620064045834f0156069400c808b003a31a4661832528524eb464641638032058c04540ab8062173c055416398e2316cb598cae8157145c62b801901165434005406f8a5e4e4c28d8c7080af01bc01880191982015c0558ca109e22ee49b58c810a8a3df2037c06f00ad056e00c8cbe80af2c3c0188057199904fe8e38a9080af015c00c8c53027e0064a00806d003a330c28c8525060e4df42e793a918f60764304860f222236a42cb413f8032022c6298bc7194d04de27893590ad2430c286806d0a4a064426640f7a742223c443883b10fe0d74060c323088501c61828f0b123e03b2018c0310182012c28780f700e213c48f284cb0a8a368402a8df52bce247c72e40f7806203dc18280c11e160354826801901160d3c7f9845e81ef01c4018849f018300647528071806201c400c808b069e030406bc04b224d030600c808b069e0c3453d863f1fe6449c00f8ed705d6) (ReplayFast.packedGroup 6 0x3b440f0931f064654cc94e413582c602ec0818009029a00a41b3803f17ae12d40338e491aea2f4c04c84f52d860b143158e5f2002405c1a2856b0779040e0a6800917ae000c30c95a30016055c7c288891fd61e84434922102065bec17994c30cb620f409a4103801600240a68bd702ae3e1444488692442568c3d0888710fe3b442eb8517096a02640f095a903ba4c7c02e81032d8604fc2a385c90c62159c233889911360b6c485832b25d24a820abc0090052002c7248d7506de397cb178565027e3fcca34414d82b6055c00480e117ae000c30c95a3029a2e7c00480e1030e05fc6ac4187973e370a0a6c14d0bae29820bfc1e1030d05360048d750b9e581cb3e8e04817700240b18bd70a2e05340bf834f0052338c68a81e11f0a029c4438d471da2527c05d417f9a56058c0048bd7029a0b2c0bf851719c634540f08a950bae14bc67a8889110e203c768873d29f602ea0bfc14d001203940bcc04320e50536004816317ae000c30c932702f20d3c0149585029a1a9c00592871a2a138c67181e11e7a019cb1789651dc215ac00f936e82f334ac0b1800917ae12d40bc85cf19c6345404c954f1eee12146a3417982c60024993837701ca05f40bc84e327c22d8cacc85cf19ea22940d981a91a0e1294a4a417982c6002ca578ef482c705fc0bc80090982064c2eb8162832700241a780290323000c728417f82f2000c74580091dfa05fc0018e511b223ddcb3e8e22830f2594b3e81f682ff002400196a5010d05e60018d3482c7145c29788871da2222440780031b2219fcb40414f8636053a0adc5310011056688884e082af5a94004414d80060fc20a1c0291cb904fe2a793a0826f1d14a844003801204dc2e7800309e6145c9d0888710fe0d1c22141378012019c27981bf026e00a41b3813f0006051c0759089202e050c8d441478a463edc311806709e606fc80b80450a1e3b049b586130a6e14ccb1e81468287050c1ff845a828f2ee4243413f800600242918fb70c4613cc09b8029003a011476f90bf0a1e03aa09bc00900ce13cc0df8003202e2e5402280c1024315ac482841881ef54444c240c185fa103caef40b783c2139a050c1c30fb5026e18b84a509ee5b5411c93e1257250742024091847247243a995ae810300d4b5f404981ca01140be84f7273217fca888f3b02d212ac1979615206500be25282fd0579000e024802f06ce00240228091013a000c0af813701d5000e040802f06ce002402280a10bba024404e802f0092000c28b96bf27520fac9f88005006a03ac44486a71fd6203c13f910b10a205642a28e371d0a0edc6fd4091805e0d9c00480450136024409b8009013602440af802f009203ac02295d70136024400482e12b8502ae24a8417088e0954a3e844c812300bc0248003001213cc68b8e4b1cc2173c96e86a7272602441888d76813700bc1b38009008a026c050c137001200bc02295c302be0124075854508d2462204dc02f0006002404d8d4b25ba369c7bb8ff31c6d026e024809b0d4e158204dc5170bba0124297800909e6026c19186a708da09fa04dc02f0006145c2ee8049001213cc1f5852f01d622249b586a71fd6151413f94e50ef61794555809b0a0a311c0d481b91f2202844e681f72ba2292a050cd5b064a377a04dc4f326d63b040338fb709b65224a3b4049801200bc1b38049012b13cc28690530c1a181c0af95c300ce06fc1468045060214dc03786dd295a15d47dc836b06f604cc39b819680930124040c02f00063972024c04900120204ae185450376311a045d59d2b85020602480091dfa00bc0018da100123bf404a836700ce13cc04d800b006a1272024c009012a00bc68a8009012a00bc77e80031a8a338c00484f32b8615148db954b161100be004806700335b3c01440038006145c00c864b005e25a429788891fd60fac075864b0d4e09fc00484f326d615148c840319e760204173402f80060124017800909e6019c04a91a9001200c41b3808a805f028472f9423005d028600480951a8d0126004809500060d9c03384f30092026e8d4803101170c3c2798067037e01141288da90116142c848404980120d9c32584f31e76173c02482ef0102022a04ac4f301c23b04ad6936a811713cc03381bf22f20b9c197924123b20dac7dc408189e6095c9ea84ff2ae101be151917922210126004806709e656e42fe9053273600c427f85451f72438c26d837506f62a62018c06709e642d2017d4110fbe22242ee852f09f200ba001c0190c96002477e92dd0a2e1a9c4b4852f04fe152401880031c9900c60048efd12d214bc32585af04fd006600c834f0c9600c407583ea8063145c1a7864b001213cc760936b0bfa1514353827f0b9e210c3a4809505de22247c88feb0b71006628b864b069e1a9c13f877b0bca173c00492dd00620bd4a868a9b01020c0c00c4031801213cc9fd861f174a159496e836700ce06fc2e7852f111e221c46d887f00de0bcc02480310c5a030434040319a465324018406f869e192c0378081038101be1a7800909e64b742e7852f110e21fc3258d1908860c8c1bc81c0809313cc03381bf1a1e23e43108063028d00c60318d0a805f0024022941103764bda00ccd2328c6390a004c019001200bc65f40098a2e173c037809b00620064045802f0092539c17a852f2a1a))) (q (ReplayFast.packedGroup 6 0x5f40374081801e00240408c4101020024046834f0052058c28c805f001e35d49f888891fd6530cb354081801202341a7802902c61464007801d0102018468a85dd27e2222444384f50a4a3fac43f935927aa530c2b28cf529920104b878d0681630024021800f003a3c8c7838270811b003c00480b118820232058c0092d160202046c00f00be002404091f91b11020602f8ce280eb0bac9f7802680cb003c620800880bf023404e800900be010c059800f0c962c3c00e80b1069e00a4075807500ca3c8c04083fb2bee17f41a681bb07b256d48b4406580ea02cc046809d001202c41a7802901d6019402f800f003a000c03384f52b32041a03ac00901620d3c014806500e902c6046809d00be02cc00480b10402019c27a91a902a203e42ee81bb255e1f8c40d91ae81f30234032805f001e007400180091d1e0b2c09a40b180ca017c007801d0012019c27a80f9001e0074058800881f3515472f40b180523932053c24f0161023600780a72b9a0234032800f003a03e409d8df681f30234032814c814f03e4032c0a700c90206004805f008602cc007801d09d90196004805f016602040338065013a13d48d48177020657c46e1410381020642043c0eb0aee023a040c0030012021c072817900bd019600780b301020024014810301d65734004808100520194007805f0166040c075918b0352370c2a68c4680cb003c02f80b301020024014810301d6462c021801d00063914192942900c9040e00480810052017c0078f0d1a290206004800f23f202040728d148103017c5ed800880cb0194702405f80be080428d80b30006002404081030bba04fc04e814301d65434acc9225029104fe02f81030bba146c007801d0012053409f852f11123fac7bb94c32b9a5c946db414d801e007400180091a723ddc01f96171c4d0526007801d0012568415541438166080404e80eb0a36003c00e80092b3207847c2814d1bc104fe08180f981f2003a040c05f0a3602048ba81030012003c8fc80f88103002400791f900be146c00e8003020634e40408e748207017c053c51b0529017e053808d027e002c081800f00be01d47248bd10f2e519c1928205056a1f943ee883b1da20d7c9078ee708ba124c42e81e52521040e046813f006e029c08184e30012019c0df809d0a36003c3258b0f0c7e0c042e793a9162e370c0ef9600827f0644053c0a70119040e0598112814f029c004817d0006021c07280b30226138c03740a78006002404380e50a36040c01a80a7221214bc58b88871da200240be8003010e0394acc81a90006002404380e5001e241c252824103aa0f9498f40a780060024043800f0d42029a081c00300125664ba340a78012000c04385e309624bc400780e5003a0c041c1832f222e586c0bd87590669023604680a7020604fc03a8e49064a003c004803f231206a462394290a9a38148ef8dc2827f002401f800f003a000c7298e45064a50a4b0b8e048207023468a40a7811a002400791f91a2902360018009010e03940be84f500df4f84a888009058e0b3c03384f5037e003c3258b0f003a18fc180914306da0cbc0a48905117a15ac03794ac80eb003c00e8e5e801f003c03a808d069e5a24081800909ea02340078f85014e221c75b8523289504ee2a68f7c8207003c004808d069e050a05dc1c7107d023604680bb001201d45eb800f020636840048075001e37d4020817726b638c40e380fd2b3a04a2081c08d01763e5c3f18ef7298601d2046c08d001e3a5a046c0bb0012040c070808d02760022046c08d00ea00245eb800f1b41023603a80092426138c081803f01c2019c046815103c257a209dd599027502ee0078e5d00ea002409f80bb001e0394acc95f11be904fe05d800900ea2f5c007810301c20c54b3e8b9f2d4a58247028dc51aee06a4079854d23a504ee0078df48207003c6a240bb801e00240148e4a80eb003c0018ea4801f02ec09d8075020600245eb800f013a019c09f84f5235205dca878d58827f02ec09f813b801202ec03a810317ae003c6ba4103800600240a2808680eb040c7ef81030176589403a4103832601d6001800900ea3bf4295407580063644007c009020602cc05d809d001e0d3c014836700ce13d48d481bf030205b422d80bb001e002408180b3013a0d3c01480eb00e9040e05d800f020655743f288cf0a3600dca7382f52b4606c42d4816e820702cc05d809d001e0d3c004802901d65664007851b0176000c91294e70bae000c0078009069e00a4728400f817602cc04e800900ce003c081802901d6392427a9599235204ec6ee414d836e3bfa09ac2010012019c059809d000613d454a8107a35204ec6f441038012003c165804300060bec47c834909ea2a5491b86d90c8e05b49c18106801f003c00480290176002c09a8e48801f02ec081851b028a00dc00480732b46002c76482f724f61f943ee87df10463b4443f8889029a07742f0916703c2175c007805d263e208413683e10582209499085c8829b49ec3ee8ec91cbe2fbcb3241038176040c09fc00b026b3f7c93d41038006040c00480670176002c27a8e51006a02cc04e8003001203947fa96b51d524c540e192f08207508c05dc00902c62f5c05d814d020604d47c288891fd604fc5bc94c3029e356209fc13502c602ec0818f85110e) (q (ReplayFast.packedGroup 6 0x15e0478ff302e60d141958055011e011c18486450396147c093802501e2015c1758323080e02e48c087eb02de05fc40f8869245a0bcc15b8226824f023c09481270a8a0e6c1cc800b0c06488417982b71dd50e6609a816f08264882195c08f008e0c2432281cb00520e6401280f100ae0bac191840706550e66083860302860bcc09481270a8a0e6c910886f1046000c0034345811e19147f9802902e63f74a7887d92dee40bc19185fd0a8a03c4203832b00aa58e44338ed10a3e02e2195c17903c65272133c08f01525a6403740a98152096206fd5a301bd02a600e815b00de02a433b8ff3054a514c3f788af0fd6203c7f5851f032e174c9e295492072102a08cc4b5110902a600e808f016601bc1338119029203b40f080a903ee05e40e881af12890466047867701663fcca3481f706560a340c082830a3e06bc2e98f4b103254940e8889f043204644fa94e510b20fa4241829304fe1ea43cf854b13f627f470187188657056c0598ff303ee51a4047817703a20e842e9832b0c32568c52989f713b629243d78a448657100ca5a94f084cf023c0598267029207842e983fb03ee05e40d781d113ea179434f89f884cf023c0708b9e811f007412c82a505664ab404782b28487147c2e9945303c21fac3f78feb101e22bc2e48ff3030e40e420593c4811f023c0378ff30732065a090c7230b4104660f094e081bf186400182d512e9023e12c82a5011e037c15995a32305037e0b1825901be13d4159802902b6148c1a240df865658bc291806722ae2614060801f0241023e94c826702c6027429180b30052019c8ab808f048613d4b178f3d01be46a2047c08f005202cc033809d09ea46a479e962f0a46455c58780de811f010c04e80b3005203ac03384f5011e0ab4b1791a91e7a148c8ab83bd2aba0bd43f2883b06ba046406f43bdac5e00a40598067013a13d48d48f3d0a46455c60380df81be4762133c26702c50d16a2594da84cf148c03391570656010cb17856b077a037e322834501be3ef2052c2f1014a099a1f2c0b307c9104e5a188668823568c12c440f8052050a1f8c2f707e1103602a971c88134a6408144058ff64692201c645205a0e546e443fb81660f6a1f8d299020d028e7a480a287df4634a0c42a18c7e0c2c20a96dd05423b8a1f6c2bd006e0d921f5c2ad2a5d0f9e0d781bb05710f96028861109d90f8e0d083e1864a1e5c1e743db85fa105495581c70a124c44175801f05fa03f49558ebd0dae071c20a85090b460cbc8b5944105d60f6c472418b836e0ca204ac34f031602521efc2eb0d1e0b921dfc42f09a10eee3018654875759a43f59252874f0524059967b161605e21d1c20308224f2a1c7c2032c0e05e21adc35b05790e2e0f194f722c2004485c43818f3a102203ec07300f906669d6819886f700d4a604063a966018a1bcd4b307dd051eaac8146855309548bc42398b4614a210ac5a326e9071657d82a880b70a1c02d81be834b19dc0d2814306ca0a5c01988d1042a080a02dc1c50472016a1b7c5a52dbd0d8625a8521013218b41b04367806a48e41b3436d8ec6115a1b3d4c11d350d960a1813f0622016c14b43619eea48821afc055176e065cb2587dc86b70a5c0a2826c86a70394081435184b205141524349852e0a1c27d81808007000cb81433580065c9a196c0031e990cae00188ca8653000cb014327800645c218fc00318010c6e001931c8623000c594430f80063ac217fc0031d590bee0018c2685c3000c61442db80062cba16bc00317650b360018c2e858f000c6a042c5800634fa160c0031cb10afe0018b8c857b000c62a42bb8006344a15cc0031a090ad60018d428567000c6f642b1800630d2155c00318650a9e0018bca854b000c75542978006331a14ac0031cf50a4e0018eb2851b000c72b4287800637ba141c0031d250a060018e8884f3000c74a42738006300a136c003197909ae0018e9e84cb000c751425980063a72129c0031c9d093e0018d8e848b000c6f142438006304a11cc003171d08960018df08407000c63e41fd800633ca0f7c0031be507960018b908393000c6e041c580062e2a0dfc0031bb506d60018ea08363000c66441ab80063ad20d0c0031c8d065e0018e288327000c72d4191800638820c3c0031b6106060018e2a82ff000c70641798006323a0b7c0031c3105b60018e9082c7000c662415b800639520abc0031d5d053e0018c24829b000c6154149800632720a1c003196904fe0018b2c8277000c73741358006399a083c0031951040e0018e3c81f3000c6e740b18006347a046c0031cf902060018be680df000c69e406580062d6a02fc0031aad003e0018d988013000c0148e468007017c007801d000600240378ea71b46018477e80291cbe14940328d47006e49942ee87dd0fc621fc77b84f526b24f5428b94c30aca37dca6497491c650196037800f003a017c0328da280df1464040808d006e5afc004808d00de0d3c01480810a32173c23e408d801201bc1a780290102146402f80031b22306c27a961d26b24feca86856b0162002a037c0810a32003c00e8009011a00dc03780611dfa00a472484f50a4a4f542eb93031c365d241218ddc80df0234040805f0006362437384e300de017c04080370a3212fa037c06f0011023602f800300120d6c6c8406f81ca) (ReplayFast.packedGroup 6 0xce019808b0267148493287dd1da221fc2e981e1253a19ec91d408b814a05a400c80490582022c0d840a5803201240198055026604e40a581b702aa05ec0468279056e02920bdc13302da0124099814b02aa04e402a80331dce1fb43eb95a500f1052e00c82c1034214841f04139826605a400c83e4826701240ad8dd100320bfc2909013207e0c8c0ea834f0d92012404e80b300e6039c0b48033037a4adc3ee87e10fc63b343eb881b027218fc180914302660aa400f8257080e0e2487594a70d4205ec153814b1c0905ee180805502aa01e4156837d0902135410e4169854a006417f804902b618b47cb929d0fb9053e197946c80f70064354827f05060c941b6404980320bfc0bd816906460124192814f029a0b840b692b702fa01ec00584e300a241e4b79837082fb148402492b70fba3b4481f81d502d20c940b6832304de05f4152835f009105f60b4832502da0534364852102f60c8c024863f060204cc8a192b7080e007c12b87dd21d63b44766903f03aa052c0de9083032d052e286814b09de1b720bdc25902d205ec0ec83250646012402a8033013212d495b816d0fba0c048a1863f049a1ef4079938f032d05ee024805500660064152835105fe2be40b641698092076429093c12025052e36186d3084210e2096c4b5073d047620a8fcd112902ae0de889281432f14185863f0aaa026c05090f723e245fc12b83ee81430c2c31f855b0ea6125405582551e7e0ec204dc30b0c7e1434a26844726e101260b18049003a052c0848029069e1b2405082ab013606d2050c14b009209640148317094a05f41a786c901ca0424b6a84f7013657cc38885ff283a05ec0de85cd0562063405082d6809300cc0ec8677023a04b40a5816304b218b4290817d01ca13dca8881e91e7601141a786c90092178c1699471248a05a4191838b05ad04b601981d90cee04740a58297059a09ac072817d03d213dc95c95111e7604b40c0917d065e51220ecc01905fd052e0b1802903b205f407281450976015c0a59511054a065c7b684952c0e17443bc817b02ad0766072817d094a070c120834f0d92053483393e10297138cab4411d80520d940d840fd81fa0cc41808b21233654649be821b032a007c845411b85760b1400982c681ef3bf40a4802b2e35037ea0085251642466ca8c847503f20f1c0a582a30aa502de0de90c880fb06e406f4075861601d2027c04d03b201a41384019803a0a9407b811d016e015c3e88291004a006417a82f7130a04d200cc01903c6147c26f811c8033015c05b80f70522008400c80ff004a15740b981cd02560e843e8804f118a047403e82d702fe05e428f864105ee0f3c191842a81ef047408d833503da03dc10687050405083608e80b71d9608348be40f7816e015c0be802901ca13dc07b41ed80fa065a08dc11d00fa02dc02b81e903da046c20682028237015c05b81e9023a046c765820d85ea0fc4207411b823a425c3ee8ecd0236529a0f6c18702f207b417a929902dd07b684b87dd1da2527c8a841e99d9e00a20e5c2fd2bbd07164ac84491391047603780b7123e015a03ec01d054a02cc08e809d016e486c01480e900ae566c00e81c500fa1dec13f828b09e2148c57d8f3d0bc6070c254858c80fb027401480e9034609fc3a489c9038625640de81bf070201f20e2c0b7243600a40b1414782e25bd2096c2cd02fa039495c90c71dd104767f9806e822715a410a40d7825a024c1d2972c816f056c05b80d7003a015c08e80a303c2147c00e8277052e05e426f82f507e2050a051c1bb01fa07842ae82770ba60a5c0e383b71f5a041c0a882f70145035e0ad80b70226015c13b8203256e1f7429180d6822702dc00e811d03920a3408994691c0a238417a82f708120682089c0b700ae02740598112823b047405b4113ad1e486c089411d80ae011427b8d210a8a132c27f95c12c5d044e0758ede816f015c05b855d00de4e2c05980570a1e5a7c0768f0e816f02dc263815b00e6007402b867702260d246048242822701cc02b80b32cf502de02b852309e202dc15e8149297a080c025850f26d63b040dc851f03c213bc2a2855b2396227c766887f063e23d42b281c4816f007402b9023016e143c0a39570816f58bc2b2805703fa0aec0dc851f03c2174cadd82b90576147c0f088f5115a3fac8e585452176140c45987f3016602dc91d81510646438c9ec80ea81bf06bc0c3408f8132147caf2811880af096402b803702260274047801d01be01cc02a81cb2b1e089c1668b0f050608340c0811d03aa07b40f4838715964702113c05701be072c089808f003a089c02a8037041a065a113c073013a563c08e81d5070e0bd417b96fd0269072e02b801d06a2044a06fc01d0226015c04e808f0396103c014958f297a0b6c14b955d0fba2fbc0bc811d03da07a456580de839741dc1ad411384b2049c02b81cb0166089c271811302da55743ee815b02c63b44a29422782b6089c02b4263929a23744ad42278a464b9ca2587dc8397096402b81cb2c5e159427a8523003a56fc14641cb811e015c0e58205ab3202cc04e80ea8397192c27a808f152a566402b834f059e0b2c1ba837704c61864ad181cb0836577a0e5c0b303ee51a452082f706a64d6c0bf40a9a5ce081202bc0a904ce01bc12c801d00ae0a92093c01d0549)))) (q (q (ReplayFast.packedGroup 6 0x4400b803309762e7c02380f9239e219c208908e808f00cc00c803101c62e7c18a81cf24fa140c27f801103b218b41a786c90a4202644228361118e219c2a683bb1dea07bc271814f055244fc118403f803242a40184033803200c48548011006200640ec90a7048a0e7c7f988152e62064200bc0192d5a00c2008c4b503b2148400c8031214e005c00880e301660c545cf81cf277e49f4122801f0a063fcc0c881b30636219440987ef017a0b9a018cff3008e00640ec85210132014c0e4818700fa174c0188203041244ec02481610fd6005c02d81ef0a220c6401940319fe6011c02981c900fa061c00c81d90a42026401f91f901c2478414382450c5a12d408c91030fe620545f9800d062a02b4281803080a73fcca3481d90a42014c70290e1102620543f7805d207e052202ec01903b247e48f0828d025a094a029cff3008e01f405981f728d200640ec852100a647848fc85d30a6201746d58a610302180c0bf405d832209ac31690f90822186449140539812174c7f9804700fa51a400c834f03b2148418f8179027e0c441c788131d9a06348b180530fde205c3b3925303ba08641d3805d07d247da02dc28718120a5a029c245181209b2023c019008e57340e88b9f2d3e03840ad8ff303b2014c31680490322023c0bc4055825204ac07d938480a707642908297030201540d791b1235a47b4078921680930124008852100b60122019c6a124dd00667f9805300660764290809900e21fcc0338019030218b408c95c70321006600c806703b2014c03887ef115e14840f1887b038101c619290a5241e45dc0bc802928d1019eae6803280a700cc0ec85212b9a3fccae3828302de0a0431684b52cd201243f581a1269a103a024c62d0a420eac1cf800d102a2fca019c1d902da0c940248ff300660d040e440339fe600cc0ec816d064a014c14392790301014e0e78ff302da0064059832125b25a9c7c8801f092a3b5c08589c528320d341eb802903b20c942908019013202cc3bc81ff00a6061c10180f9048a45dc0f182b7096a1fac51e9649147d014e0ec832524f2065a024cff3006608040ec816d064a1484059807d28d2483c3f587ef1fd6203c4578053050e061c97f93c50ba6003407a9525016a17241f484830eca4854400815d00e603b4024405380660804a3480190166435c0c082d71812530c18f8191224a13dc050938a806705b403380710066014a038c1d92472148404c80b30052488c038826c80cf05b403380291fe6076403d817f02f2478c13e819080f7076431683250a42026403d91e322ee49e43f98119048901ee93c80f880cf014c0b6803383b218b4192852124f20724019801100b7005c8d84057a03a0dfc36e40539fe6065a024cff32b9a18fc18685112b1a3c2c0578ed705d60c8c20380b917021fac2fe880f10d24f140c3908f032100ce0eb96690c1500c62038189240500260d980f301c6073c2528247049607540a887ce800300040ec804900a6006400484f5152a56641ba836b006200cc01a804900125664072813302b500ce024959900a6002409d803306a500c68db803080a701248498008806700dc099400980b6014c01480090976015c0198225039206fc07c94090fba3b44af0405b80520812029c4f500ce00a40218053001212ec02b809d0166021a029c0290012014c04e95852b31014e00484bb00ae00dc019805b04490026019809d0166006401480eb001201ec12981c90f2e0b0496984f702ee014c1f5809280f7002400c803300f6089412295e10fd61f7c69081332822151419a82f522320a1a03dc0b3013a00a4075825902ee0104b2e92d309ee157401080d6801302cc04e802901d6147c0198009037e0a040f0965d25a6596c09a80530352588202cc557022500be1f981de800300bc0cb840d0001012601982b2805f000413b81d90a4200bc1f181d90002012404e80b301d200ac02a867703865bf40b992d7054201ec57c8367026901260158677006602cc0cc805a805f000413b81d90cee00cc04e80b300b2075401780490ec6174404581c31dc60b4a045c0e70392179436b8771138500be1a786c9006602cc01783db039100be00081d90a4200cc0e186b302e600bc1e7832304dd00be0f281c305de00ba02cc00103b214845dd87ef115e21ec024808b0bc60162045c52121b600cc05983db065101660ec80010a422eec3f788af10f601243f587df1fa60bbc86d81a9069e1b24019805903ca00be01784150eae08e4144901d220901660ec80010a422eec3f788af10f6012425384d70e6a3af41b987b8809309dc019819303de0ac439a4001809205240f080b300b2050c019820307b605e40d68f4b0fba499416e80010fd6468a024c059028652f4019820305b6022c136855d02e60a4417e81cd0742009407f80fb02564074a3883a50091022e02c8143297a00cc10182db013a12ec01b835b0c7e0c040ef95b302f10166045809d01660d3c07480330406076404a87dd1da22fbc907805902f102561a780330166502408381a504da0e8c957408b869e00cc10181d9013a0524af087eb0fbe022c1f6829704da4bac051817881170764af087eb0fbe00cc10190c325ce09b2024c2a907b900ce019804902b500ce01982e304b100ce05281690032012404e80b3006605240af809501d5) (q (ReplayFast.packedGroup 6 0x96401392ae806b003c5e2814d006900560378163002a001c2a2800f17ae09642ae8335002d00d627b80610122472404d830b26fa11ec0639240800b01bc1f3801502c6001c2a291cb0402227c4548ecd0fce001200bccab221500560b180070a8a003c77e803d002a2f5c12c855d002e00d40b78bf1037d00d60b18007001e2f5c12c855d007600d477e9247038100d6003854504020a1c01a92c2802f058c0078015000e00f42a28efd002e0b343338272802f058c031800e802b058c892814d002a005c0b1403d82c600f4007806500c500f615c803b058e058c0038545001e0f9c27a93590aca14748e581db0ba647fa01dc163001e00745eb825900760c9c03784f71fca504a01dc03b02c6003c00e8bd704b2001c2ae82b28077058c003854528d5009e3f18ef72215005e2a0800e802b0944021800f00c2001c12c8027060e2f5a004c00f002a3fcc000c00104b20024171806e8013002402681fd255e1f8c77b800da3961514003803c8013020c00982a480030964004805b0001002612c854d002e01540048163098251ac163400980aa01b4292854d007606e40aa85d32396229445188a90bfa1f5c3fd87e70012045c933800d07360b1caf4807903aa0ab413080cb011a09d4ac3401784b200740078bd70106058c19e81551ee20754af4401584b20054007801700b7089400e8bd7005d005e0cb854d17e100560cb82b3002e058c12c807d0cee00542a2805b00764abc47192c30fc2082c202405b84b2005c0b1800f17ae31040374017802e532c12c807300b5005e12c80730a9a00bc00b405b805e0002013c0270a760e3202cc5d30e7a076c14740578bc607ac322903d11ee4154034806b0836066c2a840018002017a02ac0011b4500de0008b76800f001c00a800f003a00da020c03902ad00de5eb8258802b001c12c800f1dfa015c00a81a900aa00a45eb8037008201d402c91eb255d016603881028083015c02c82f1001e3bf40148055002a00dc0e9805b17ae0104185805d13021534159405d801e2f5c77e80290c7e0c2cadb897d0e8a1d6426a822c8083016400a81a900aa015c1b487e31dee0bc40078efd005200dc0e9805b17ae072431f830b0a9a26042db95b70e8a25f201bc00f17ae0c2c9be805b1dfa05dc8258015038e010402b80370352016403092af0fca1f7441d88231d9a13d479582ad00ce05fc02e974d26bd019e18582f100ce5134191835c80cf09348ed935e80b7003c5eb830b002a06a402b8059001e3bf42fe802922d2138c8c18bd700aa018403382f100b601d607c80718c7e08f2033c0570bfa003c77e8029002a06a48b484e323062f5c02a806100ce074c15f81e5082a18fc11e937d2caa0bac07c91d9049a007c0ba4067801e00540d480570bfa45a4271806100b73caca4493fa80af0154037401580aa01bc0038259001e3bf4014805700a6005402c800f17ae18fc18581972dba4e0c77180c312a625242a682f101f1005602b805900aa003c77e8029030a33a400a8bd700b61e5c0e4830b1419016e05487dd0fc63b3440d8ef706162e1c0ed85d310b2101c3e0821880af001c12c805500de003c0bb812b17ae468401291ab00c201047d4816500ae0e9402d8037001e2f5c03080411dfa00a4b8d87dd1d9a017631f807480b70b5c31f9041085501660078efd02d9015e0078efd00522e0ca6f805280ab003c00a8c4117ad005612c8007801e0054a7e800680a706f419440358ba60a3200ac045001e13dc265850309fe001c01a804509ee4e0c00a403589ee0de40bb87150e1e167200ac00f00c21362003d38b008a001c7c684f702a618740078efd0d4e00a40e0877b09aa1794a3a82f8800f01bc27b800f1dfa00a40ad800b006a007402284cf0bfa003ca8581d500c20d1c77e81bb24ca1f943ee87e3119e21fc40d8ef70ba6472c10b81510dd20ab4003828326fe110a003c00f00c206ec01a92650fc6206ca8581d5042e05443ee8ecd0fca208c1a382f104d2001c00a824d0736044490c80271faa40dc0ce84310256061a026c18b037207f2024d4fd001f00040074005ae36001401a91bf02fd011e9e982012336008c590801d0a4a546423a8390807b00bc12c90c3056500c63ce8258805f00c40b1803d056605b4041801d013a03bc02380a90fba3b3401782b705e20c2c886402f803a011c081801d008e0c2c0dd8081280200bc036852501960754229817f09c2063c151840707bd011e292806d019a0cfca00830704a201345c4970f009e114c0ac403d80620acc04195cd00dd00c601e82b328020d3c3648331024e0a9459083010062037a01ec2b3008e00f43f192af1f7e01ba023cfbf008e0aeca7483e6808f53a45c1403da9d2192c7df84b5007a046c04b8047058215fc07b40479f7e00fe00982fe807b3f94198951903aa056c019c6451dee206c1a786c90ba6472c10b854502a20bf492281cb01820aa400f935f085a0152018c05901fa10842af8056805b008c8ac4009805a002200ccfef04c9005e000805f0a9a093a004c15502290006000800900dd004631690608013002400c96a30061002601f8017006600f4008803100320a1c2a68ff3030200242e696068067006401880e3183e00440188019214e09aa00bc0190062004407196a310da0a52008c0190062038c0ec80990c5a) (ReplayFast.packedGroup 6 0x1d2416240198a0213fc074803d143e006405680bf01823ce401640198032143407a80a50a06012c54980eb0eee2b5409a82f50ec60c3a09ad4c7058d012e28080e9007a287c00c850d01ea112421889a50a0613fc10f823501e250b480680b68033144c01c804b056a099400c830b04b504ce1e483d5015103c6078839d0f1a1e1c583412d950a29dc3c3835681e30e7456a877f15a5021e4c687830f0e1dfc4c4897f0de2262a031c063010e03c2095ca371e7202f2020c0270081032619180c8802b569400a40df85360282066c0df095e0332094c3c1079602a2093c3f90141049655788dd15a1048e14f84010141048605d811f800a0aea039c073030502ee03980ba814301cc050409b80e6026a04cc073013102260448162810b02140b1409789ee058a013c02702c50116022816280fb025c0b1406580fa058a030c06102c5018e05a806480af1dec0314037806e015a07ec00301f9012e001804a8033000c00c410b8216029208ec08f023900f6001803c823700d49774119806a4f5208bc08f06dd0456056902a8227000c159411180060a1a084c0030449041e00181fc81f3000c0e4408b800603e2041c06d006a1382027c005051900be9a5942d0125001e0b1806101a1000e001808304b2001c001802f020e02ec06480f70ef602b407f402f800615b402140038006430c12c8109005e000c020c00502b5000e86181cd009e01042f180270116000c04c87590b79022eab78040809f0074045804f0081022e092811f00da0ecc045404f820e013c037408b80da00d4a02404f829a151417d8111004e022c12c894b0bfa013c00180270132178c185875913fe295c2d68a5c8117178c0b9801d05de12a49668759034e01fc04592ef0f6904460b992d682171e5c15d41078012020cae38258805f01cc017405f804e1a340b1404181660102021c08304b1001e2ae8006802b00541d4400f80be003a006c00d001d0006000804280af015c007402d805a003a02ec05d001d040e12e800e805f00bc00740ff80020702027c04f001d03f6000814681f700047ac40f78002048a07ac00104fd03ce7cf800e81e353bc00740efada6003a076d37b001d000e000800281d7595400740e9ac7e003a02ac055001d039e000943681cb3d1c00740e380023d92070d37d001d037e3d5800e81bb000435540db8282003a06cd3fb001d035e58c800e81ab44d400740d3a6b2003a041c00f0002020a068cfa1001d033e826800e819b265400740cba7fa003a064d297001d031e9ff800e818b4e8c00740c391fa003a060d115001d02fe42b800e817b23dc00740bb800203ba05ccec5001d02de068800e80d701ac00740b58a4e003a059c001034502be19f800e815b0d1c00740a9800212ca052c00102d9028e1a1800e8143000416c409b80020b42030c061001d026600082d4812f0364007409581aa003a049c0cf001d0246065800e811f07ac007408b817e003a043c1f1001d0206061800e80ff0314007407d81a6003a03dc0c7001d01b6036800e80ef24fc4d0807712dd016e00086a4807f4104007403380020f141e884b2802740dc0074001801e41fc0ad80130002065a009c033003a004c17f4033807e01ec007805b035a3bf40b1802b013e076c3f1833d029a00ca03dc00f00b606b477e81630056027c3ee8ecd0e7a0aca009c00f00b6027400982a50cee0d3c364800f0002037a038c95500e224ea03ccfe5001d016e02d806e801714d40074001a436016c007800b00024f4c08d4001a4360002034c00f0b065412000c00f28b6003c04e80011dfa058c2f284d500f21a8c03483ad0ec60b0418787490bd901e69e9800e80d3003c000819300d206aa03ad53700ea1e343c48ad080eb2b4c3c78b02802f00ac00b406980260a4a023c93b1282084449f400180160004152800f008e056a005d45b001d0006007806900b6002c469800f069e1b240a6807503e607d4161800f0c96056c05d800080eb003c0ad801305fe0cf47b8400b80d2016c007834f0d920534037800b04b205140ad82f701b6000400983b509c60bfc2a2806d1e7a0cf41a5821b02ce01d2034c07b00f2486c0344079801e0d3c36480dd03d612c42f180c90f7209240b5833900f20e0c1c280cf00a209ec27f84d10b161332034c06902b600fe02d82a5007e003a034c14d069e1b24034800f0a1a1494278825d0ad215bc19984c880d3003c03d814d0a1a0d3c364852509e209749fd856b0ad21244199866f22aa13240f385a521ee07d4312806880f71a7c0078525101901e60078efd0672126c78e4075874a443a038c21312a101a61ee84ad0e46445a033d68d001d01962788627046205ac0904063a08a39fa02fc1eb075d017681b843322b1016e7df800e80ab0d1c7d086450612489a026c4d10bf643da025c1ef037a0ad2021c1a3291e28ca01ec0b70659005600a878d0f0e2a2a01bc397072a456401b402982aa4082013c027005100ee004806e806b14940074009801e144400484b900960c849a095cd1882585c01d9365006a18f431d814d171243da01dc16302b6065c308800300760acc2a284cb02aa138c03f87d5101e1cf201dd4cb056500d6103866e8013003c9a095cd0012056a013cefd001d0056535877f14d100160b1800f098200140b180070a8a01bc0dd8015006a))) (q (ReplayFast.packedGroup 6 0x42010c019002a031c052800f0ef602ccad28021150a08fc11d8235011a07ec4ef8a0911be04345314021825a000200cc0010ef63d3a00ac00f009602640304001801e1dec000801507f2006403e8229047e08cc010802b013601ac14d80b70172141486980cb018500ae3bd8019001e02540108043002a08cc11f822900fa00041fc80510142037c03583d9079a0a6414f829d016e02e427f850721a6030c01e8117020a424402640218042003c00c807d01320002010c00f002a006411480010ef60c74010806b0536025c05b4021801e005400c807d024e000200cc77b002a04cc019800107f2038c094806100be026a00ac01500120004007877b0166013c03e8039013200ac2868611027a0c744e98056802b00bc04e804f00321dec059802f013a0004007807d002a008401e807e80331dec059802f0086029400c848b0002003c73f80f1282e163c2c280451f1e012e04c807c808b0274021800f01760a3407c810b010a548c157402f8002003c0178089008a15f40918082805f00043bd8045282e00bc03740458ef602cc00c8001001e44a403a85cd008a019404c802b019e36a43b94045801e1dec0258121086a005401e40198ef602cc00c402f9d82010a00cc0190ba22b1a00cc069008600bc007877b26d62b4c0258081099e13240228019017502060018001001e1deca0b941d1cfe020423b822f089d02063bd94170006507405282ad01020c8c7828124810302d43bd806d018a1792017c001005e003c0448ad30e9204442c18591158a27a40878155143e08d4146402f80ea16245698ac70b522b12015c3d107860282010c4010e4a028436183d10ee9005604781c3022e0082000c77b01660004007802f00fa029404a80150ef606a401e808f022e008473f823f00560354ad240219e721dc43ba819f004203ba000c00f005e1dec0598015010208d411f8000810300bc00a800f00ea08ccac0407f800208d403a4031835203cc01e402f802a00bc3bd8031016601d2017c02f00c21dec00a800f013e02ec00480431f22109c05e805b0bca135486983b880c30184007402f801e00bc030c065009d00c63bd85e4805f1dec23780e3005e3fcc0fc402f8176003a00ac00f0ef600bc00a8229010d0056007802f010202943bd8015012a087c047803d0166285a00ac061001e00bc03f8081014a1dec021804f0bca1354032850f014e00c4182801480c30074063802f001e1dec115934b01a100be3bd802f1e7202f43bd82c9005d013e06380a5001e02ec08f806105ea013a063c00f001202ec03d40bf8072010a030c00f000a01f403082bb037a03e2017c77b005e02a605980be805f003c3bd807b005e02a4063823501a302cc07840c7801e025406380a500061dec0688a1700b63c8c185813081a31dec46f82de818f000c0d4803d01aa04741fb82de815301ec007877b01761794004805b01e101ee001800f000a009c03282bb0216014c030402f81a2003c05485050a0e01ec01780c7018610f421382e881a3003c3bd823f0bc9031e283830b018e1bd44e9402f801e1dec065802f013e03aa065c09501d102a61fe870f001e1dec054802f012a08cc065803d01ae10540728101033d032e1fe877b005e003c11980e7018618fc18580b3018f00e4286867081871dec02d8a2714661dfc51a40a98e1e0f4c1e583d1014611ac05b802305ca125c04fc00f061202ea043c3fd01f5017e1288303018d00c609584c4805f0ff4054402b84be281a00dc0db07fe01ca007c77b001e006c015802f010e003c015801b003a017c018877b005e263404681bd1292260c11b897f0f023bea046c763021100be00e802e8063017c00d80090122006c004801d00be1744057802b001e1dec061934b1426088c54f402b80be006c0048091005500be0178f4f01ba41ba015c05f00360074013800f0ef60cec01580b3139500ae004801d014a02bc178802b013e1f8c77b85d10ec616cc084808d0a9a00c2057c763058d025e059906e80bf1dec07b401b8036003c3bd809700b60c3c3b189cb1e7250b4aed82e88037006c00780a50e9202bc08382f5248e03e402f862d012e0422057c749003602bc00780a50ef617442f28983021606e4002848b02aa2282057c01b001e024404b80118022477204bc01300460342008c011004d02460d48091007900462e88749014a229c45488cf11b6220c3f38171058e12f400887630f25006e0078f0b0085003e00d800f00123c5c021400f801e006c4ac877b0165003e00d803d001e041c0dc82bb0123023c20a97050121003e01e830b001e0bbc0de8fd302221f943a488cf0cb2042420a802c80370c2c00d4077815a024a00dc01b086200b601680d080371dec00780430352016c21e801b0271003e184877b00ee0bbc00781a9004e01863bd80af000a047c07c90970fc63bec9448ef70e9209642d9804f008a025ca17400f8ef602bc18580610ef6003c068805a801f00140308003144e00f4007843f084a2bcc02592770123032c0478505012102be01384d4801f0014001803d001e49dc08f4077804e179200dc01b0e8a071200dd081014a1dec2f2858f0b0a164c00d835500ee02b43bd942d2d0e071200dc401282e133c2648f8f003613fc04d80af018904e64d281c50f1a26f2074c0e9007904d60158f008097) (q (ReplayFast.packedGroup 5 0x4e00080a5000e1e7400580992b4a25ba003c001001201bc009800b014a00040898259037a4adc2a6825b0fca0bbc18380068027000400e828b0166003400982ef000a0534089825901c20b8c01a815b019a003a009c001001201bc00580a5022606f40648134801b0004004806f001602940008113256e1e7400887e5000f569491e40058076000600080ff000e0154037800b001a00140ad81130ba600a2006c00d0085001e0218007001b000407f80490002002c07f80ad0042001405a80f50166029404c95a5001a045400980250046007c06080ed002a00c4501401580f202d42808037050a41441df85a6801b002c05295a505de0d8c41c9131004d001e000800501fe02ec184850f00ce033c05a81151f220a140cd9051091a169a002c005000e01f40ad40078002001c07f400b822600540028201001602ec7f98197002a0164002400b8036002403780150036002401980050402499c3f18ef7001a00540028017002a0014052801b00321d642a2854d04b24464ad2809912f624f42d4800b12e5006e00081570002006c05a80fe8037000407f80150402010cb1d80030036074c03b81950059006e00080432c7603d4019801b00561ea43cf87a7005d00ce001951f002900be0008015014a010cb1d800509061224489891112761c744af895d02aa23a40888107120603f42bf92948037005400280a50006080400d80db128e01cc15b872307ea098a015c0150902011c1078070802b056c00a803b004f000407f806f0043025402a401582b600540898001003a03d4059848100420a2c2f1806d029a13c406c80630a8a046c09b80aa80430074021401582b6120400a800f800200642f180a5029a03fc17d811305fe096495b851d0a9a44bc3f280ab09c6236c3a2811901a603642b5861f001e1ed43af911305da1a12007c5e3004e1c8c091803f1e46569400740198002055a00ac00102ae00040ad85e3004e053407f84810c7e13c4081879d023203642b5809929ae1b442c092a5007e028c2b985750da61de4b5c4011814a0bc4189400f80da00d408d80c10b79000600783030022003c000877b00321bf400a4019801e0064008804300a24d7200cc011001e00043bd86f9002b36a43ae4011801e0004097800f00021dec00e80b300223d3c05f96e70bbd00463bd800f063a0cdc000400f801e02d4000877b00ba02b401180b70b3e02a2007c07b002a00043bd8019014a008402d800f09aa1794027804306123e442208392801f003c04a80110222041c084837b0115004600780950ef6016c052802b150a0adc0588011052900ae0078095015e1d8c1878011837a) (ReplayFast.packedGroup 2 0x208001001201bc0008009000602ec006801d003212a40074003800600040528007000a004c008800b00a61e7404c95a5128e10f44b5400b814a0014000800700223f4c3f2883b00260024048879d00160264ad2894704420d6419180350125)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39727 : (runProg 6 (evenMask 217) (s39727,get4 s39727 0) p39727).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3977 := (m.poolC true [7, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 49] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h46 h47 h52 h56 h85 h94 h99 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u45 := (R u47 (R u46 (R u37 Z2278 37) 46) 47)
  have u110 := (R u46 Z2329 46)
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s39727 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3432,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z777,Z5075,Z777,Z777⟩,⟨(R u91 Z1429 91),(R Z6461 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2558,Z7295,Z2558,Z2558⟩⟩,⟨⟨(R Z167 u8 8),Z3666,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z927,(R Z5412 u56 56),Z927,Z927⟩,⟨Z1606,Z6761,Z1606,Z1606⟩,⟨(R Z2829 u56 56),(R (R Z7562 u52 52) u116 116),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u65 Z443 65),Z3879,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1125 85),(R Z5859 u56 56),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1891 101),Z6920,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u108 Z611 108),(R Z4804 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1250,Z6173,Z1250,Z1250⟩,⟨(R u108 Z2259 108),Z7092,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3268⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3491,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z806,(R Z5153 u56 56),Z806,Z806⟩,⟨(R u85 Z1493 85),Z6564,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R (R Z2618 u35 35) u52 52),(R Z7354 u104 104),(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3743,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z973 91),(R Z5495 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u94 Z1644 94),Z6790,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2900,(R Z7746 u104 104),Z2900,Z2900⟩⟩,⟨⟨Z495,(R Z4175 u56 56),Z495,Z495⟩,⟨(R u94 Z1141 94),Z5981,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u37 Z1974 37),(R (R Z6955 u52 52) u116 116),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u108 Z3094 108)⟩,⟨⟨(R Z666 u69 69),(R Z4849 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1331,Z6232,Z1331,Z1331⟩,⟨(R u108 Z2275 108),(R (R Z7167 u52 52) u116 116),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3299⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3569,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z824,Z5216,Z824,Z824⟩,⟨(R u94 Z1542 94),(R (R Z6694 u52 52) u116 116),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u101 Z2738 101),Z7408,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z332,Z3792,Z332,Z332⟩,⟨(R Z1014 u52 52),(R Z5694 u56 56),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1734 u38 38),Z6845,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u91 Z546 91),(R Z4744 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u85 Z1187 85),Z6037,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u121 Z2109 121),(R Z7014 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z3150 121)⟩,⟨⟨Z699,(R Z4887 u8 8),Z699,Z699⟩,⟨(R u91 Z1378 91),Z6301,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u47 Z2401 47),(R Z7194 u104 104),(R u47 Z2401 47),(R u47 Z2401 47)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3618,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z898,Z5345,Z898,Z898⟩,⟨(R u27 Z1565 27),Z6732,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2791,Z7486,Z2791,Z2791⟩⟩,⟨⟨Z391,Z3835,Z391,Z391⟩,⟨(R u85 Z1072 85),(R Z5784 u56 56),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u99 (R Z1817 u97 97) 99),(R Z6893 u104 104),(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z591 u44 44),(R Z4776 u8 8),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z6087 u52 52) u116 116),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2163,Z7056,Z2163,Z2163⟩,(R u47 Z3214 47)⟩,⟨⟨(R u47 Z733 47),Z4960,(R u47 Z733 47),(R u47 Z733 47)⟩,⟨(R u27 Z1396 27),Z6362,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2455,Z7236,Z2455,Z2455⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3437,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z783,(R Z5084 u56 56),Z783,Z783⟩,⟨(R (R Z1468 u21 21) u30 30),(R (R Z6479 u52 52) u116 116),(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,⟨Z2574,Z7308,Z2574,Z2574⟩⟩,⟨⟨Z186,Z3690,Z186,Z186⟩,⟨Z932,Z5416,Z932,Z932⟩,⟨Z1623,Z6765,Z1623,Z1623⟩,⟨Z2839,(R Z7644 u104 104),Z2839,Z2839⟩⟩,⟨⟨Z459,Z3883,Z459,Z459⟩,⟨(R u94 (R u85 Z1129 85) 94),Z5874,(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨(R u101 Z1901 101),Z6929,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z630,(R Z4810 u8 8),Z630,Z630⟩,⟨Z1254,Z6194,Z1254,Z1254⟩,⟨(R u108 Z2263 108),(R (R Z7114 u52 52) u116 116),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3276⟩⟩,⟨⟨⟨Z35,Z3510,Z35,Z35⟩,⟨Z811,Z5175,Z811,Z811⟩,⟨(R u94 Z1530 94),(R (R (R Z6615 u52 52) u104 104) u116 116),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R Z2642 u116 116),(R (R (R Z7373 u52 52) u104 104) u116 116),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R Z294 u69 69),Z3749,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u91 Z982 91),Z5535,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u94 Z1648 94),(R Z6798 u104 104),(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R Z2909 u104 104),(R (R Z7765 u52 52) u116 116),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z507,Z4255,Z507,Z507⟩,⟨Z1168,(R Z5997 u104 104),Z1168,Z1168⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z6974 u104 104),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,(R u57 Z3106 57)⟩,⟨⟨Z671,(R Z4857 u8 8),Z671,Z671⟩,⟨Z1349,Z6245,Z1349,Z1349⟩,⟨(R u46 Z2341 46),Z7173,(R u46 Z2341 46),(R u46 Z2341 46)⟩,Z3307⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3577,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z828,Z5292,Z828,Z828⟩,⟨(R u94 Z1546 94),Z6703,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7430 u52 52) u116 116),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R Z347 u69 69),Z3811,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1026,Z5735,Z1026,Z1026⟩,⟨(R Z1759 u97 97),(R Z6861 u104 104),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u91 Z555 91),(R Z4753 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1193,Z6045,Z1193,Z1193⟩,⟨(R u46 Z2124 46),(R (R Z7033 u52 52) u116 116),(R u46 Z2124 46),(R u46 Z2124 46)⟩,(R u46 Z3172 46)⟩,⟨⟨(R u94 Z705 94),(R (R Z4899 u8 8) u56 56),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u91 Z1382 91),(R Z6318 u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u47 (R Z2406 u45 45) 47),Z7201,(R u47 (R Z2406 u45 45) 47),(R u47 (R Z2406 u45 45) 47)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3633,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z906,Z5371,Z906,Z906⟩,⟨(R u27 Z1572 27),Z6738,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2797,(R (R Z7508 u52 52) u116 116),Z2797,Z2797⟩⟩,⟨⟨(R Z402 u104 104),Z3858,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z5813 u56 56),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R (R Z1840 u35 35) u44 44),Z6901,(R (R Z1840 u35 35) u44 44),(R (R Z1840 u35 35) u44 44)⟩,(R u57 Z2952 57)⟩,⟨⟨Z596,(R Z4783 u8 8),Z596,Z596⟩,⟨Z1232,Z6098,Z1232,Z1232⟩,⟨(R u108 (R u99 Z2198 99) 108),Z7065,(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩,Z3233⟩,⟨⟨Z751,(R Z5008 u56 56),Z751,Z751⟩,⟨(R u27 Z1400 27),(R Z6371 u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u57 Z2490 57),Z7255,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3445,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z793,(R Z5098 u56 56),Z793,Z793⟩,⟨(R u94 Z1476 94),Z6487,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2586,Z7317,Z2586,Z2586⟩⟩,⟨⟨Z191,Z3696,Z191,Z191⟩,⟨Z936,Z5457,Z936,Z936⟩,⟨(R Z1629 u30 30),(R (R Z6775 u52 52) u116 116),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2850,(R (R (R Z7663 u52 52) u104 104) u116 116),Z2850,Z2850⟩⟩,⟨⟨Z475,(R Z3977 u8 8),Z475,Z475⟩,⟨Z1133,Z5963,Z1133,Z1133⟩,⟨(R u101 Z1941 101),Z6936,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z643 u45 45),(R Z4819 u8 8),(R Z643 u45 45),(R Z643 u45 45)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6204 u104 104),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2267 108),(R (R Z7133 u52 52) u116 116),(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R Z3285 u56 56)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3536,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z816,(R Z5187 u56 56),Z816,Z816⟩,⟨(R u94 Z1534 94),(R Z6622 u104 104),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u37 Z2708 37),(R (R Z7392 u52 52) u116 116),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z298 u69 69),Z3756,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z992,(R Z5613 u56 56),Z992,Z992⟩,⟨Z1652,Z6805,Z1652,Z1652⟩,⟨(R u57 Z2917 57),(R Z7815 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z511,(R Z4355 u56 56),Z511,Z511⟩,⟨(R u85 Z1177 85),(R (R Z6013 u52 52) u116 116),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z6981,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R u121 Z3132 121)⟩,⟨⟨Z676,(R Z4866 u8 8),Z676,Z676⟩,⟨Z1357,(R Z6262 u104 104),Z1357,Z1357⟩,⟨(R u46 (R (R Z2350 u38 38) u45 45) 46),(R Z7180 u104 104),(R u46 (R (R Z2350 u38 38) u45 45) 46),(R u46 (R (R Z2350 u38 38) u45 45) 46)⟩,Z3311⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3591,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z5297,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u94 Z1550 94),Z6716,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2762,(R (R Z7449 u52 52) u116 116),Z2762,Z2762⟩⟩,⟨⟨(R Z352 u69 69),Z3817,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1036,(R Z5747 u56 56),Z1036,Z1036⟩,⟨(R Z1763 u97 97),(R (R Z6880 u52 52) u116 116),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u121 Z2938 121)⟩,⟨⟨Z565,(R Z4757 u8 8),Z565,Z565⟩,⟨Z1202,Z6055,Z1202,Z1202⟩,⟨Z2137,Z7039,Z2137,Z2137⟩,(R u94 Z3188 94)⟩,⟨⟨(R u94 Z714 94),(R Z4903 u8 8),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u91 Z1387 91),(R (R Z6335 u52 52) u116 116),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u47 (R u46 Z2438 46) 47),(R (R Z7211 u52 52) u116 116),(R u47 (R u46 Z2438 46) 47),(R u47 (R u46 Z2438 46) 47)⟩,Z3343⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3641,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z911,Z5383,Z911,Z911⟩,⟨(R u91 Z1586 91),Z6746,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2803,(R (R Z7527 u52 52) u116 116),Z2803,Z2803⟩⟩,⟨⟨Z406,Z3862,Z406,Z406⟩,⟨Z1107,(R Z5847 u56 56),Z1107,Z1107⟩,⟨(R u108 (R u99 Z1846 99) 108),Z6907,(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,(R u121 Z2973 121)⟩,⟨⟨Z603,(R Z4791 u8 8),Z603,Z603⟩,⟨Z1236,Z6130,Z1236,Z1236⟩,⟨(R u108 Z2251 108),Z7072,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R Z3258 u111 111)⟩,⟨⟨Z758,(R Z5052 u56 56),Z758,Z758⟩,⟨(R u27 Z1404 27),(R (R Z6387 u52 52) u116 116),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u121 Z2516 121),(R Z7270 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3470,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z801 u8 8),(R Z5123 u56 56),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u94 Z1483 94),(R (R Z6554 u52 52) u116 116),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R Z2590 u116 116),(R Z7335 u104 104),(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3721,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z964 91),(R Z5477 u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1640,Z6779,Z1640,Z1640⟩,⟨Z2858,(R (R Z7683 u52 52) u116 116),Z2858,Z2858⟩⟩,⟨⟨Z484,(R Z4023 u8 8),Z484,Z484⟩,⟨Z1137,Z5970,Z1137,Z1137⟩,⟨(R u37 Z1961 37),Z6944,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R Z3074 u52 52)⟩,⟨⟨Z650,(R (R Z4834 u8 8) u56 56),Z650,Z650⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6221,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2271 108),(R (R (R Z7148 u52 52) u104 104) u116 116),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3293⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3546,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z820,Z5191,Z820,Z820⟩,⟨(R u94 Z1538 94),(R (R Z6690 u52 52) u116 116),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u101 Z2729 101),Z7399,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z323 u8 8),Z3776,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1003,(R Z5648 u56 56),Z1003,Z1003⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6826,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u57 Z2925 57),(R (R Z7850 u52 52) u116 116),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4659 u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1182,Z6022,Z1182,Z1182⟩,⟨(R u121 Z2096 121),Z6999,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u46 Z684 46),(R Z4882 u8 8),(R u46 Z684 46),(R u46 Z684 46)⟩,⟨(R u27 Z1368 27),Z6282,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u46 (R Z2355 u38 38) 46),Z7187,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,Z3315⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z883,Z5321,Z883,Z883⟩,⟨(R u27 Z1554 27),Z6728,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z7466 u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z384,Z3823,Z384,Z384⟩,⟨(R Z1040 u116 116),Z5771,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u99 (R Z1812 u97 97) 99),Z6885,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z587 u44 44),(R (R Z4764 u8 8) u56 56),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1222 u8 8),(R Z6070 u104 104),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2152,(R (R Z7049 u52 52) u116 116),Z2152,Z2152⟩,(R u94 Z3199 94)⟩,⟨⟨Z727,(R Z4917 u56 56),Z727,Z727⟩,⟨(R u91 Z1391 91),Z6339,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u47 Z2445 47),Z7228,(R u47 Z2445 47),(R u47 Z2445 47)⟩,Z3355⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3660,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z920,Z5400,Z920,Z920⟩,⟨(R u91 Z1596 91),Z6752,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2817,(R (R (R Z7542 u52 52) u104 104) u116 116),Z2817,Z2817⟩⟩,⟨⟨Z429,Z3868,Z429,Z429⟩,⟨(R (R Z1117 u21 21) u30 30),Z5851,(R (R Z1117 u21 21) u30 30),(R (R Z1117 u21 21) u30 30)⟩,⟨(R u37 Z1880 37),Z6915,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u108 Z607 108),(R Z4796 u8 8),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1245,(R (R Z6156 u52 52) u116 116),Z1245,Z1245⟩,⟨(R u108 Z2255 108),Z7080,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R Z3263 u111 111)⟩,⟨⟨(R Z773 u111 111),(R Z5069 u56 56),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u91 Z1425 91),Z6391,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 Z2529 121),(R (R Z7289 u52 52) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3433,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z778,Z5077,Z778,Z778⟩,⟨(R u91 Z1430 91),(R Z6464 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2560,Z7297,Z2560,Z2560⟩⟩,⟨⟨Z178,Z3668,Z178,Z178⟩,⟨Z929,(R Z5413 u56 56),Z929,Z929⟩,⟨Z1614,Z6762,Z1614,Z1614⟩,⟨(R Z2830 u56 56),(R (R Z7563 u52 52) u116 116),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u65 Z447 65),Z3880,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 (R u85 Z1126 85) 94),(R Z5869 u56 56),(R u94 (R u85 Z1126 85) 94),(R u94 (R u85 Z1126 85) 94)⟩,⟨(R u101 Z1892 101),Z6922,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2982 121)⟩,⟨⟨Z612,(R Z4806 u8 8),Z612,Z612⟩,⟨Z1251,Z6176,Z1251,Z1251⟩,⟨(R u108 Z2260 108),Z7093,(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3270⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3495,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z807,(R Z5161 u56 56),Z807,Z807⟩,⟨(R u94 Z1527 94),Z6568,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u99 Z2632 99),(R (R Z7358 u52 52) u116 116),(R u99 Z2632 99),(R u99 Z2632 99)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3745,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z977 91),(R Z5503 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u94 Z1645 94),Z6791,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7747 u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z501,Z4231,Z501,Z501⟩,⟨Z1148,Z5982,Z1148,Z1148⟩,⟨(R u101 (R u99 Z1996 99) 101),Z6957,(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩,(R u108 Z3097 108)⟩,⟨⟨(R Z668 u69 69),(R Z4852 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u94 Z1344 94),Z6233,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u101 Z2320 101),(R (R Z7168 u52 52) u116 116),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3301⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3572,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z825,Z5251,Z825,Z825⟩,⟨(R u94 Z1543 94),(R (R Z6695 u52 52) u116 116),(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨(R u101 Z2740 101),Z7409,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z334,Z3801,Z334,Z334⟩,⟨Z1016,(R Z5713 u56 56),Z1016,Z1016⟩,⟨(R Z1735 u38 38),Z6846,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u91 Z548 91),(R (R Z4747 u8 8) u56 56),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u85 Z1188 85),Z6038,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2112 u97 97),(R Z7015 u104 104),(R Z2112 u97 97),(R Z2112 u97 97)⟩,Z3155⟩,⟨⟨(R u94 Z700 94),(R Z4888 u8 8),(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u91 Z1379 91),Z6303,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u47 (R Z2403 u45 45) 47),(R (R Z7198 u52 52) u116 116),(R u47 (R Z2403 u45 45) 47),(R u47 (R Z2403 u45 45) 47)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3619,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z901,(R Z5348 u56 56),Z901,Z901⟩,⟨(R u27 Z1566 27),Z6733,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2792,Z7487,Z2792,Z2792⟩⟩,⟨⟨Z393,Z3839,Z393,Z393⟩,⟨(R u85 Z1073 85),(R Z5785 u56 56),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1818,(R (R Z6897 u52 52) u116 116),Z1818,Z1818⟩,(R u57 Z2949 57)⟩,⟨⟨Z592,(R Z4777 u8 8),Z592,Z592⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z6088 u52 52) u116 116),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z2168 u110 110),Z7058,(R Z2168 u110 110),(R Z2168 u110 110)⟩,(R u47 Z3219 47)⟩,⟨⟨(R u47 Z739 47),(R Z4962 u56 56),(R u47 Z739 47),(R u47 Z739 47)⟩,⟨(R u27 Z1397 27),Z6364,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2480 108),(R Z7249 u104 104),(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3439,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z784,Z5086,Z784,Z784⟩,⟨(R (R Z1469 u21 21) u30 30),(R (R Z6480 u52 52) u116 116),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2577,Z7310,Z2577,Z2577⟩⟩,⟨⟨Z188,Z3691,Z188,Z188⟩,⟨Z933,Z5417,Z933,Z933⟩,⟨Z1626,Z6767,Z1626,Z1626⟩,⟨Z2841,(R (R Z7648 u52 52) u116 116),Z2841,Z2841⟩⟩,⟨⟨Z463,Z3885,Z463,Z463⟩,⟨(R u94 (R u85 Z1130 85) 94),Z5954,(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z6930,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z639,(R Z4811 u8 8),Z639,Z639⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6201 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2264 108),Z7115,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3277⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3512,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z812,Z5176,Z812,Z812⟩,⟨(R u94 Z1531 94),(R (R (R Z6616 u52 52) u104 104) u116 116),(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2700,(R Z7374 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R Z295 u69 69),Z3750,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z985,(R Z5568 u56 56),Z985,Z985⟩,⟨Z1649,(R (R Z6802 u52 52) u116 116),Z1649,Z1649⟩,⟨(R (R Z2910 u104 104) u116 116),(R (R (R Z7812 u52 52) u104 104) u116 116),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨Z508,(R Z4297 u56 56),Z508,Z508⟩,⟨(R Z1170 u21 21),(R Z5998 u104 104),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6978 u52 52) u116 116),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u57 Z3110 57)⟩,⟨⟨Z672,(R Z4858 u8 8),Z672,Z672⟩,⟨(R u94 Z1350 94),Z6247,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u46 Z2342 46),Z7174,(R u46 Z2342 46),(R u46 Z2342 46)⟩,Z3308⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3578,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z829,(R Z5294 u56 56),Z829,Z829⟩,⟨(R u94 Z1547 94),Z6713,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2753,Z7431,Z2753,Z2753⟩⟩,⟨⟨(R Z348 u69 69),Z3813,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1027,Z5736,Z1027,Z1027⟩,⟨(R Z1760 u97 97),(R Z6862 u104 104),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u91 Z557 91),(R Z4754 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1194,Z6046,Z1194,Z1194⟩,⟨(R u46 Z2134 46),Z7034,(R u46 Z2134 46),(R u46 Z2134 46)⟩,(R u46 Z3175 46)⟩,⟨⟨Z708,(R (R Z4900 u8 8) u56 56),Z708,Z708⟩,⟨(R u91 Z1383 91),(R Z6320 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u47 Z2407 47),Z7203,(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z907,Z5372,Z907,Z907⟩,⟨(R u91 Z1580 91),(R Z6740 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2800,Z7509,Z2800,Z2800⟩⟩,⟨⟨(R Z403 u104 104),Z3859,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z5819 u56 56),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R Z1841 u35 35) u52 52),Z6902,(R (R Z1841 u35 35) u52 52),(R (R Z1841 u35 35) u52 52)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u108 Z598 108),(R Z4784 u8 8),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1233,Z6100,Z1233,Z1233⟩,⟨(R u108 (R u99 Z2205 99) 108),Z7066,(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩,Z3239⟩,⟨⟨Z752,(R Z5017 u56 56),Z752,Z752⟩,⟨(R u27 Z1401 27),(R Z6372 u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u57 Z2493 57),Z7256,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3446,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z796,Z5101,Z796,Z796⟩,⟨(R u94 Z1477 94),(R Z6538 u104 104),(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2587,Z7318,Z2587,Z2587⟩⟩,⟨⟨Z192,Z3708,Z192,Z192⟩,⟨(R u27 Z938 27),(R Z5460 u56 56),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1631,Z6776,Z1631,Z1631⟩,⟨Z2853,(R Z7664 u104 104),Z2853,Z2853⟩⟩,⟨⟨Z480,(R Z3979 u8 8),Z480,Z480⟩,⟨Z1134,Z5965,Z1134,Z1134⟩,⟨(R (R Z1957 u104 104) u110 110),(R Z6938 u104 104),(R (R Z1957 u104 104) u110 110),(R (R Z1957 u104 104) u110 110)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z644 u45 45),(R (R Z4822 u8 8) u56 56),(R Z644 u45 45),(R Z644 u45 45)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6217 u52 52) u116 116),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2268 108),Z7134,(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R Z3288 u56 56)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3538,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z817,(R Z5188 u56 56),Z817,Z817⟩,⟨(R u94 Z1535 94),(R Z6624 u104 104),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u37 Z2712 37),(R (R Z7393 u52 52) u116 116),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z300,Z3757,Z300,Z300⟩,⟨Z995,(R Z5621 u56 56),Z995,Z995⟩,⟨Z1657,Z6819,Z1657,Z1657⟩,⟨(R u57 Z2918 57),(R Z7816 u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z512,Z4527,Z512,Z512⟩,⟨(R u85 Z1178 85),(R (R Z6014 u52 52) u116 116),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2064,(R Z6993 u104 104),Z2064,Z2064⟩,(R u121 Z3136 121)⟩,⟨⟨(R u46 Z678 46),(R (R Z4872 u8 8) u56 56),(R u46 Z678 46),(R u46 Z678 46)⟩,⟨(R u27 Z1362 27),(R Z6264 u104 104),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u46 (R (R Z2351 u38 38) u45 45) 46),(R (R Z7184 u52 52) u116 116),(R u46 (R (R Z2351 u38 38) u45 45) 46),(R u46 (R (R Z2351 u38 38) u45 45) 46)⟩,Z3312⟩⟩,⟨⟨⟨Z88,Z3593,Z88,Z88⟩,⟨(R u65 Z866 65),(R Z5299 u56 56),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u94 Z1551 94),Z6721,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2771,Z7451,Z2771,Z2771⟩⟩,⟨⟨Z380,Z3818,Z380,Z380⟩,⟨(R Z1037 u116 116),(R Z5748 u56 56),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u99 Z1799 99),Z6881,(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R u121 Z2939 121)⟩,⟨⟨Z570,(R Z4759 u8 8),Z570,Z570⟩,⟨Z1203,Z6062,Z1203,Z1203⟩,⟨(R Z2141 u44 44),Z7041,(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u94 Z3193 94)⟩,⟨⟨(R Z719 u110 110),Z4908,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u91 Z1388 91),(R (R Z6336 u52 52) u116 116),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u47 (R u46 Z2439 46) 47),Z7212,(R u47 (R u46 Z2439 46) 47),(R u47 (R u46 Z2439 46) 47)⟩,Z3351⟩⟩,⟨⟨⟨Z141,Z3652,Z141,Z141⟩,⟨Z913,Z5388,Z913,Z913⟩,⟨(R u91 Z1590 91),Z6748,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2804,Z7528,Z2804,Z2804⟩⟩,⟨⟨(R u1 Z411 1),Z3863,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1108,(R Z5848 u56 56),Z1108,Z1108⟩,⟨(R u99 Z1848 99),(R Z6909 u104 104),(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u108 Z604 108),(R Z4792 u8 8),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1237,(R Z6138 u104 104),Z1237,Z1237⟩,⟨(R u108 Z2252 108),(R Z7074 u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3259⟩,⟨⟨Z761,(R Z5053 u56 56),Z761,Z761⟩,⟨(R u91 Z1422 91),(R (R Z6388 u52 52) u116 116),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u121 Z2519 121),(R Z7271 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3472,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z802 u8 8),Z5124,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u85 Z1487 85),(R (R Z6556 u52 52) u116 116),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R Z2591 u116 116),(R (R Z7339 u52 52) u116 116),(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3722,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z967 91),(R Z5490 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1641,Z6781,Z1641,Z1641⟩,⟨Z2887,(R (R Z7684 u52 52) u116 116),Z2887,Z2887⟩⟩,⟨⟨Z485,(R (R Z4033 u8 8) u56 56),Z485,Z485⟩,⟨(R u94 Z1138 94),Z5972,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u37 Z1962 37),Z6947,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z654,(R Z4835 u8 8),Z654,Z654⟩,⟨Z1307,Z6222,Z1307,Z1307⟩,⟨(R u108 Z2272 108),(R Z7149 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3294⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3550,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z821,Z5192,Z821,Z821⟩,⟨(R u94 Z1539 94),(R (R Z6691 u52 52) u116 116),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u101 Z2732 101),Z7401,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z324 u8 8),Z3780,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1006,(R Z5649 u56 56),Z1006,Z1006⟩,⟨Z1712,Z6827,Z1712,Z1712⟩,⟨(R u57 Z2927 57),(R (R Z7851 u52 52) u116 116),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4733 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1183,Z6024,Z1183,Z1183⟩,⟨(R u121 Z2100 121),Z7000,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u46 Z686 46),(R Z4884 u8 8),(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R u27 Z1369 27),Z6286,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u47 Z2388 47),Z7188,(R u47 Z2388 47),(R u47 Z2388 47)⟩,Z3316⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3615,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z887,(R Z5323 u56 56),Z887,Z887⟩,⟨(R u27 Z1558 27),Z6729,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7467 u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z385,Z3824,Z385,Z385⟩,⟨(R Z1041 u116 116),Z5772,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u99 (R Z1813 u97 97) 99),Z6887,(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z588 u44 44),(R Z4765 u8 8),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1223 u56 56),(R Z6072 u104 104),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u108 Z2157 108),Z7050,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u94 Z3202 94)⟩,⟨⟨(R u47 Z728 47),Z4931,(R u47 Z728 47),(R u47 Z728 47)⟩,⟨(R u91 Z1392 91),Z6342,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u46 Z2449 46),(R Z7230 u104 104),(R u46 Z2449 46),(R u46 Z2449 46)⟩,Z3359⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3661,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z922,Z5401,Z922,Z922⟩,⟨(R u91 Z1597 91),Z6754,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2821,(R Z7543 u104 104),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z434 65),Z3874,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 Z1122 85),Z5852,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z1881 37),Z6916,(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u121 Z2978 121)⟩,⟨⟨Z608,(R Z4797 u8 8),Z608,Z608⟩,⟨Z1246,Z6169,Z1246,Z1246⟩,⟨(R u108 Z2256 108),Z7085,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3264⟩,⟨⟨(R Z774 u111 111),Z5070,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u91 Z1426 91),Z6394,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2537 u97 97),Z7290,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3434,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z780,Z5079,Z780,Z780⟩,⟨Z1446,(R (R Z6477 u52 52) u116 116),Z1446,Z1446⟩,⟨(R Z2563 u52 52),(R (R Z7303 u52 52) u116 116),(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨Z179,Z3670,Z179,Z179⟩,⟨Z930,(R Z5414 u56 56),Z930,Z930⟩,⟨Z1615,Z6763,Z1615,Z1615⟩,⟨(R Z2831 u56 56),Z7564,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u65 Z450 65),Z3881,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1127 85),(R Z5870 u56 56),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1895 101),(R Z6924 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2998⟩,⟨⟨Z618,(R Z4807 u8 8),Z618,Z618⟩,⟨Z1252,Z6178,Z1252,Z1252⟩,⟨(R u108 Z2261 108),Z7108,(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3271⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3508,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z808,Z5172,Z808,Z808⟩,⟨(R u94 Z1528 94),(R (R (R Z6613 u52 52) u104 104) u116 116),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u99 Z2636 99),Z7359,(R u99 Z2636 99),(R u99 Z2636 99)⟩⟩,⟨⟨(R Z272 u38 38),Z3746,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u91 Z979 91),(R Z5504 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u94 Z1646 94),Z6794,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R Z2907 u116 116),(R (R Z7763 u52 52) u116 116),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z503,(R Z4239 u56 56),Z503,Z503⟩,⟨Z1158,Z5984,Z1158,Z1158⟩,⟨(R u101 (R u99 Z1997 99) 101),Z6958,(R u101 (R u99 Z1997 99) 101),(R u101 (R u99 Z1997 99) 101)⟩,(R Z3100 u116 116)⟩,⟨⟨(R Z669 u69 69),(R (R Z4855 u8 8) u56 56),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u94 Z1345 94),Z6237,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u101 Z2322 101),(R (R Z7169 u52 52) u116 116),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3303⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3574,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z826,Z5262,Z826,Z826⟩,⟨(R u94 Z1544 94),(R (R Z6697 u52 52) u116 116),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7424,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z335,Z3803,Z335,Z335⟩,⟨Z1018,(R Z5721 u56 56),Z1018,Z1018⟩,⟨(R Z1737 u38 38),(R (R (R Z6859 u52 52) u104 104) u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u91 Z550 91),(R Z4751 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u85 Z1189 85),Z6040,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2117,(R (R Z7031 u52 52) u116 116),Z2117,Z2117⟩,Z3158⟩,⟨⟨Z702,(R (R Z4890 u8 8) u56 56),Z702,Z702⟩,⟨(R u91 Z1380 91),Z6310,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u47 (R Z2404 u45 45) 47),Z7199,(R u47 (R Z2404 u45 45) 47),(R u47 (R Z2404 u45 45) 47)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z904,Z5366,Z904,Z904⟩,⟨(R u27 Z1570 27),Z6734,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2793,Z7502,Z2793,Z2793⟩⟩,⟨⟨Z396,Z3841,Z396,Z396⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5798 u56 56),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1831,Z6898,Z1831,Z1831⟩,(R u57 Z2950 57)⟩,⟨⟨Z593,(R Z4778 u8 8),Z593,Z593⟩,⟨Z1228,Z6090,Z1228,Z1228⟩,⟨Z2170,(R Z7060 u104 104),Z2170,Z2170⟩,(R u47 Z3225 47)⟩,⟨⟨(R u47 Z742 47),(R Z4998 u56 56),(R u47 Z742 47),(R u47 Z742 47)⟩,⟨(R u27 Z1398 27),(R Z6369 u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R (R Z2485 u104 104) u110 110) u111 111),(R (R Z7253 u52 52) u116 116),(R (R (R Z2485 u104 104) u110 110) u111 111),(R (R (R Z2485 u104 104) u110 110) u111 111)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3441,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z787,Z5093,Z787,Z787⟩,⟨(R Z1470 u30 30),Z6481,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2584,(R Z7312 u104 104),Z2584,Z2584⟩⟩,⟨⟨Z189,Z3692,Z189,Z189⟩,⟨Z934,Z5424,Z934,Z934⟩,⟨(R Z1627 u30 30),Z6769,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2842,Z7649,Z2842,Z2842⟩⟩,⟨⟨Z471,Z3886,Z471,Z471⟩,⟨(R u85 Z1131 85),Z5961,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1937 101),Z6931,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z640 u45 45),(R Z4812 u8 8),(R Z640 u45 45),(R Z640 u45 45)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6202 u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2265 108),Z7116,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3280⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3515,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z813,Z5177,Z813,Z813⟩,⟨(R u94 Z1532 94),(R Z6618 u104 104),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u37 Z2703 37),(R Z7375 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z296 u69 69),Z3752,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z989,(R Z5583 u56 56),Z989,Z989⟩,⟨Z1650,Z6803,Z1650,Z1650⟩,⟨(R (R Z2911 u104 104) u116 116),(R (R (R Z7813 u52 52) u104 104) u116 116),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨Z509,(R Z4299 u56 56),Z509,Z509⟩,⟨(R u85 Z1175 85),(R Z5999 u104 104),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6979,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,(R u57 Z3112 57)⟩,⟨⟨Z673,(R Z4861 u8 8),Z673,Z673⟩,⟨(R u94 Z1351 94),Z6254,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u46 Z2345 46),Z7176,(R u46 Z2345 46),(R u46 Z2345 46)⟩,Z3309⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3579,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z830,Z5295,Z830,Z830⟩,⟨(R u94 Z1548 94),Z6714,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2758,Z7432,Z2758,Z2758⟩⟩,⟨⟨(R Z349 u69 69),Z3814,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1029,Z5737,Z1029,Z1029⟩,⟨(R Z1761 u97 97),(R (R Z6878 u52 52) u116 116),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u91 Z558 91),(R Z4755 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1199,Z6047,Z1199,Z1199⟩,⟨(R u46 Z2135 46),Z7037,(R u46 Z2135 46),(R u46 Z2135 46)⟩,(R Z3180 u30 30)⟩,⟨⟨(R u94 Z709 94),(R Z4901 u8 8),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u91 Z1384 91),(R (R Z6333 u52 52) u116 116),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2435,Z7205,Z2435,Z2435⟩,Z3340⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3637,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z908,Z5375,Z908,Z908⟩,⟨(R u91 Z1584 91),(R (R Z6744 u52 52) u116 116),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2801,Z7510,Z2801,Z2801⟩⟩,⟨⟨(R Z404 u104 104),Z3860,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z5834 u56 56),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R (R (R Z1842 u35 35) u44 44) u52 52),Z6903,(R (R (R Z1842 u35 35) u44 44) u52 52),(R (R (R Z1842 u35 35) u44 44) u52 52)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u108 Z600 108),(R Z4787 u8 8),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1234,Z6114,Z1234,Z1234⟩,⟨(R u99 Z2211 99),Z7068,(R u99 Z2211 99),(R u99 Z2211 99)⟩,Z3246⟩,⟨⟨Z753,(R Z5038 u56 56),Z753,Z753⟩,⟨(R u27 Z1402 27),(R (R Z6385 u52 52) u116 116),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u57 Z2497 57),(R (R (R Z7268 u52 52) u104 104) u116 116),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3449,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z798 u8 8),Z5108,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u94 (R u85 Z1481 85) 94),(R Z6540 u104 104),(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨(R Z2588 u116 116),Z7319,(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨Z193,Z3716,Z193,Z193⟩,⟨(R u27 Z941 27),Z5466,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u94 Z1634 94),Z6777,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2855,(R Z7665 u104 104),Z2855,Z2855⟩⟩,⟨⟨Z481,(R Z3989 u8 8),Z481,Z481⟩,⟨(R u94 Z1135 94),Z5966,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z1958,(R (R Z6942 u52 52) u116 116),Z1958,Z1958⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z647,(R Z4827 u8 8),Z647,Z647⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6218 u52 52) u116 116),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2269 108),Z7135,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3291⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3540,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z818,(R Z5189 u56 56),Z818,Z818⟩,⟨(R u94 Z1536 94),(R Z6628 u104 104),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u37 Z2714 37),(R (R Z7394 u52 52) u116 116),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z321 u8 8),Z3763,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1000,(R Z5634 u56 56),Z1000,Z1000⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6821 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u57 Z2923 57),(R Z7817 u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u27 Z515 27),(R Z4539 u56 56),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1180,(R (R Z6016 u52 52) u116 116),Z1180,Z1180⟩,⟨(R u57 Z2067 57),(R (R Z6997 u52 52) u116 116),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u46 Z680 46),(R Z4876 u8 8),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u27 Z1365 27),(R (R Z6277 u52 52) u116 116),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u46 (R (R Z2353 u38 38) u45 45) 46),Z7185,(R u46 (R (R Z2353 u38 38) u45 45) 46),(R u46 (R (R Z2353 u38 38) u45 45) 46)⟩,Z3313⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3596,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z5309 u56 56),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u94 Z1552 94),(R Z6723 u104 104),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R (R Z7464 u52 52) u104 104) u116 116),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z381,Z3820,Z381,Z381⟩,⟨(R Z1038 u116 116),(R Z5749 u56 56),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u99 Z1801 99),Z6882,(R u99 Z1801 99),(R u99 Z1801 99)⟩,(R u121 Z2940 121)⟩,⟨⟨Z576,(R Z4761 u8 8),Z576,Z576⟩,⟨Z1206,Z6064,Z1206,Z1206⟩,⟨(R u108 Z2145 108),Z7043,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3195⟩,⟨⟨Z724,Z4910,Z724,Z724⟩,⟨(R u91 Z1389 91),Z6337,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u47 Z2443 47),Z7213,(R u47 Z2443 47),(R u47 Z2443 47)⟩,Z3352⟩⟩,⟨⟨⟨Z157,Z3656,Z157,Z157⟩,⟨Z916,Z5397,Z916,Z916⟩,⟨(R u91 Z1591 91),Z6749,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2805,Z7529,Z2805,Z2805⟩⟩,⟨⟨(R u1 Z417 1),Z3864,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1111,(R Z5849 u56 56),Z1111,Z1111⟩,⟨(R u108 (R u99 Z1853 99) 108),(R (R Z6913 u52 52) u116 116),(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,(R u121 Z2975 121)⟩,⟨⟨Z605,(R Z4793 u8 8),Z605,Z605⟩,⟨Z1239,(R (R Z6153 u52 52) u116 116),Z1239,Z1239⟩,⟨(R u108 Z2253 108),(R (R Z7078 u52 52) u116 116),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R Z3260 u111 111)⟩,⟨⟨Z764,Z5066,Z764,Z764⟩,⟨(R u91 Z1423 91),Z6389,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 Z2523 121),(R (R Z7287 u52 52) u116 116),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3475,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z803 u8 8),Z5141,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u85 Z1488 85),Z6558,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R Z2593 u116 116),Z7340,(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨Z247,Z3724,Z247,Z247⟩,⟨(R u91 Z970 91),Z5492,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1642,(R Z6785 u104 104),Z1642,Z1642⟩,⟨Z2889,(R (R (R Z7744 u52 52) u104 104) u116 116),Z2889,Z2889⟩⟩,⟨⟨Z486,(R (R Z4035 u8 8) u56 56),Z486,Z486⟩,⟨(R u94 Z1139 94),Z5973,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u47 (R u37 Z1972 37) 47),Z6949,(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨Z656,(R Z4837 u8 8),Z656,Z656⟩,⟨(R Z1329 u30 30),Z6223,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u108 Z2273 108),(R Z7150 u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3297⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3563,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z822,Z5203,Z822,Z822⟩,⟨(R u94 Z1540 94),(R (R Z6692 u52 52) u116 116),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u101 Z2734 101),(R Z7403 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z326,Z3789,Z326,Z326⟩,⟨(R Z1011 u52 52),(R Z5668 u56 56),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1726,(R Z6840 u104 104),Z1726,Z1726⟩,(R u57 Z2928 57)⟩,⟨⟨(R u91 Z541 91),(R Z4735 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1184,Z6030,Z1184,Z1184⟩,⟨(R u121 Z2102 121),(R (R (R Z7012 u52 52) u104 104) u116 116),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u46 Z689 46),(R (R Z4885 u8 8) u56 56),(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R u27 Z1372 27),Z6293,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u47 Z2389 47),Z7190,(R u47 Z2389 47),(R u47 Z2389 47)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3616,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z894,Z5325,Z894,Z894⟩,⟨(R u27 Z1559 27),Z6730,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2784,(R (R Z7483 u52 52) u116 116),Z2784,Z2784⟩⟩,⟨⟨Z387,Z3830,Z387,Z387⟩,⟨(R u85 Z1069 85),Z5773,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u99 (R Z1814 u97 97) 99),Z6889,(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z589 u44 44),(R Z4766 u8 8),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z6085 u52 52) u116 116),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2158 108),Z7051,(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R Z3205 u110 110)⟩,⟨⟨Z729,Z4937,Z729,Z729⟩,⟨(R u91 Z1393 91),Z6343,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u46 Z2450 46),(R (R Z7234 u52 52) u116 116),(R u46 Z2450 46),(R u46 Z2450 46)⟩,Z3372⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3663,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z924,Z5402,Z924,Z924⟩,⟨(R u91 Z1598 91),(R Z6756 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2827 u56 56),(R Z7544 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u65 Z437 65),Z3875,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 (R u85 Z1123 85) 94),(R Z5857 u56 56),(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨(R (R (R u37 Z1888 37) u38 38) u45 45),Z6917,(R (R (R u37 Z1888 37) u38 38) u45 45),(R (R (R u37 Z1888 37) u38 38) u45 45)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u108 Z609 108),(R Z4801 u8 8),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1248,Z6170,Z1248,Z1248⟩,⟨(R u108 Z2257 108),(R Z7087 u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3265⟩,⟨⟨(R Z775 u111 111),Z5072,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u91 Z1427 91),Z6395,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2541,Z7291,Z2541,Z2541⟩,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3436,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z781,Z5081,Z781,Z781⟩,⟨Z1447,(R (R Z6478 u52 52) u116 116),Z1447,Z1447⟩,⟨Z2573,Z7304,Z2573,Z2573⟩⟩,⟨⟨Z184,Z3689,Z184,Z184⟩,⟨Z931,Z5415,Z931,Z931⟩,⟨Z1616,Z6764,Z1616,Z1616⟩,⟨Z2837,Z7565,Z2837,Z2837⟩⟩,⟨⟨Z455,Z3882,Z455,Z455⟩,⟨(R u85 Z1128 85),(R Z5871 u56 56),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 Z1896 101),(R (R Z6928 u52 52) u116 116),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z621,(R (R Z4809 u8 8) u56 56),Z621,Z621⟩,⟨Z1253,Z6185,Z1253,Z1253⟩,⟨(R u108 Z2262 108),(R Z7110 u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3274⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3509,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z809,(R Z5174 u56 56),Z809,Z809⟩,⟨(R u94 Z1529 94),(R (R (R Z6614 u52 52) u104 104) u116 116),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u99 Z2639 99),Z7360,(R u99 Z2639 99),(R u99 Z2639 99)⟩⟩,⟨⟨Z287,Z3747,Z287,Z287⟩,⟨(R u91 Z980 91),(R Z5505 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u94 Z1647 94),Z6796,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R (R Z2908 u104 104) u116 116),(R (R Z7764 u52 52) u116 116),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨Z506,Z4253,Z506,Z506⟩,⟨Z1167,Z5990,Z1167,Z1167⟩,⟨(R u101 Z2000 101),Z6972,(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z3105⟩,⟨⟨(R Z670 u69 69),(R Z4856 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1347,Z6238,Z1347,Z1347⟩,⟨(R (R Z2325 u110 110) u111 111),Z7170,(R (R Z2325 u110 110) u111 111),(R (R Z2325 u110 110) u111 111)⟩,Z3304⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z827,(R Z5273 u56 56),Z827,Z827⟩,⟨(R u94 Z1545 94),Z6702,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7426 u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z336,Z3810,Z336,Z336⟩,⟨Z1021,(R Z5734 u56 56),Z1021,Z1021⟩,⟨Z1755,(R Z6860 u104 104),Z1755,Z1755⟩,(R u121 Z2933 121)⟩,⟨⟨(R u91 Z554 91),(R Z4752 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u85 Z1190 85),Z6042,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u46 Z2122 46),(R (R Z7032 u52 52) u116 116),(R u46 Z2122 46),(R u46 Z2122 46)⟩,(R u46 Z3166 46)⟩,⟨⟨(R u94 Z703 94),(R (R Z4898 u8 8) u56 56),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u91 Z1381 91),(R Z6317 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u47 (R Z2405 u45 45) 47),Z7200,(R u47 (R Z2405 u45 45) 47),(R u47 (R Z2405 u45 45) 47)⟩,Z3331⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3632,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z905,(R Z5369 u56 56),Z905,Z905⟩,⟨(R u27 Z1571 27),Z6736,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2796,(R Z7504 u104 104),Z2796,Z2796⟩⟩,⟨⟨(R Z401 u104 104),Z3854,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z5812 u56 56),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R (R (R Z1839 u35 35) u44 44) u52 52),Z6899,(R (R (R Z1839 u35 35) u44 44) u52 52),(R (R (R Z1839 u35 35) u44 44) u52 52)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u108 Z595 108),(R (R Z4780 u8 8) u56 56),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1230,Z6094,Z1230,Z1230⟩,⟨(R (R Z2194 u35 35) u44 44),(R (R Z7064 u52 52) u116 116),(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,(R u47 Z3231 47)⟩,⟨⟨(R u47 Z744 47),Z5005,(R u47 Z744 47),(R u47 Z744 47)⟩,⟨(R u27 Z1399 27),(R Z6370 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2488,Z7254,Z2488,Z2488⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3443,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z789,Z5096,Z789,Z789⟩,⟨(R u94 (R u85 Z1475 85) 94),Z6483,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨Z2585,(R (R Z7316 u52 52) u116 116),Z2585,Z2585⟩⟩,⟨⟨Z190,Z3694,Z190,Z190⟩,⟨Z935,(R Z5439 u56 56),Z935,Z935⟩,⟨(R Z1628 u30 30),(R Z6771 u104 104),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2845,Z7650,Z2845,Z2845⟩⟩,⟨⟨Z472,Z3891,Z472,Z472⟩,⟨(R u94 Z1132 94),Z5962,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u101 Z1938 101),Z6932,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z642 u45 45),(R Z4815 u8 8),(R Z642 u45 45),(R Z642 u45 45)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6203 u104 104),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2266 108),(R Z7129 u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3283⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3531,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z814,(R Z5179 u56 56),Z814,Z814⟩,⟨(R u94 Z1533 94),(R Z6620 u104 104),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u37 Z2706 37),(R Z7376 u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R Z297 u69 69),Z3754,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z990,(R Z5604 u56 56),Z990,Z990⟩,⟨Z1651,Z6804,Z1651,Z1651⟩,⟨(R u57 Z2915 57),(R (R (R Z7814 u52 52) u104 104) u116 116),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z510,(R Z4353 u56 56),Z510,Z510⟩,⟨(R u85 Z1176 85),(R Z6000 u104 104),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6980,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u46 Z675 46),(R (R Z4864 u8 8) u56 56),(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R u94 Z1352 94),(R Z6261 u104 104),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u46 Z2348 46),Z7178,(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3589,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z859 65),Z5296,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u94 Z1549 94),Z6715,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2760,(R Z7445 u104 104),Z2760,Z2760⟩⟩,⟨⟨(R Z350 u69 69),Z3816,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1032,(R Z5739 u56 56),Z1032,Z1032⟩,⟨(R Z1762 u97 97),(R (R Z6879 u52 52) u116 116),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u121 Z2937 121)⟩,⟨⟨Z560,(R Z4756 u8 8),Z560,Z560⟩,⟨Z1201,Z6053,Z1201,Z1201⟩,⟨(R u46 Z2136 46),Z7038,(R u46 Z2136 46),(R u46 Z2136 46)⟩,Z3186⟩,⟨⟨(R u94 Z711 94),(R Z4902 u8 8),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u91 Z1385 91),(R (R Z6334 u52 52) u116 116),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u47 (R u46 Z2437 46) 47),(R Z7207 u104 104),(R u47 (R u46 Z2437 46) 47),(R u47 (R u46 Z2437 46) 47)⟩,Z3341⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3639,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z909,(R Z5378 u56 56),Z909,Z909⟩,⟨(R u91 Z1585 91),Z6745,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2802,(R Z7523 u104 104),Z2802,Z2802⟩⟩,⟨⟨(R Z405 u104 104),Z3861,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1095,(R Z5839 u56 56),Z1095,Z1095⟩,⟨(R (R Z1844 u44 44) u52 52),Z6905,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R u57 Z2956 57)⟩,⟨⟨Z602,(R Z4788 u8 8),Z602,Z602⟩,⟨Z1235,Z6129,Z1235,Z1235⟩,⟨(R u108 Z2250 108),Z7070,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3252⟩,⟨⟨Z755,(R Z5043 u56 56),Z755,Z755⟩,⟨(R u27 Z1403 27),(R (R Z6386 u52 52) u116 116),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u57 Z2499 57),(R Z7269 u104 104),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3469,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z799 u8 8),(R Z5111 u56 56),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u94 (R u85 Z1482 85) 94),(R (R Z6553 u52 52) u116 116),(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨(R Z2589 u116 116),Z7333,(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3719,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u27 Z945 27),(R Z5469 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u94 Z1635 94),Z6778,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2856,(R (R Z7682 u52 52) u116 116),Z2856,Z2856⟩⟩,⟨⟨Z482,(R Z3991 u8 8),Z482,Z482⟩,⟨(R u94 Z1136 94),Z5969,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u47 (R u37 Z1960 37) 47),Z6943,(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,Z3052⟩,⟨⟨Z648,(R Z4831 u8 8),Z648,Z648⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6219 u52 52) u116 116),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2270 108),Z7136,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3292⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3545,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z819,Z5190,Z819,Z819⟩,⟨(R u94 Z1537 94),(R (R Z6689 u52 52) u116 116),(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R Z2722 u21 21),Z7395,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R Z322 u8 8),Z3775,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1001,(R Z5639 u56 56),Z1001,Z1001⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6825 u52 52) u116 116),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u57 Z2924 57),(R (R Z7849 u52 52) u116 116),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4657 u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1181,Z6018,Z1181,Z1181⟩,⟨(R u121 Z2093 121),Z6998,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z3138 121)⟩,⟨⟨Z682,(R (R Z4879 u8 8) u56 56),Z682,Z682⟩,⟨(R u27 Z1367 27),(R (R Z6278 u52 52) u116 116),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u46 (R (R Z2354 u38 38) u45 45) 46),Z7186,(R u46 (R (R Z2354 u38 38) u45 45) 46),(R u46 (R (R Z2354 u38 38) u45 45) 46)⟩,Z3314⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3613,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z5320,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1553,(R (R Z6727 u52 52) u116 116),Z1553,Z1553⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z7465 u104 104),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z382,Z3822,Z382,Z382⟩,⟨(R Z1039 u116 116),(R Z5770 u56 56),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u99 Z1811 99),Z6884,(R u99 Z1811 99),(R u99 Z1811 99)⟩,(R u121 Z2941 121)⟩,⟨⟨Z582,(R Z4762 u8 8),Z582,Z582⟩,⟨Z1212,(R Z6069 u104 104),Z1212,Z1212⟩,⟨(R u108 Z2147 108),(R Z7045 u104 104),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u94 Z3197 94)⟩,⟨⟨Z726,Z4914,Z726,Z726⟩,⟨(R u91 Z1390 91),Z6338,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u47 Z2444 47),Z7214,(R u47 Z2444 47),(R u47 Z2444 47)⟩,Z3353⟩⟩,⟨⟨⟨Z161,Z3658,Z161,Z161⟩,⟨Z918,(R Z5399 u56 56),Z918,Z918⟩,⟨(R u91 Z1592 91),Z6750,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2806,Z7530,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z424 1),Z3866,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1114,Z5850,Z1114,Z1114⟩,⟨(R u108 Z1859 108),Z6914,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u108 Z606 108),(R (R Z4795 u8 8) u56 56),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1240,(R (R Z6154 u52 52) u116 116),Z1240,Z1240⟩,⟨(R u108 Z2254 108),Z7079,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R Z3262 u111 111)⟩,⟨⟨(R Z772 u111 111),Z5067,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u91 Z1424 91),Z6390,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u121 Z2525 121),(R (R Z7288 u52 52) u116 116),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z805,(R Z5144 u56 56),Z805,Z805⟩,⟨Z1489,Z6562,Z1489,Z1489⟩,⟨Z2594,Z7341,Z2594,Z2594⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3742,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z971 91),Z5493,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u94 Z1643 94),(R (R Z6789 u52 52) u116 116),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2894,(R Z7745 u104 104),Z2894,Z2894⟩⟩,⟨⟨Z492,Z4161,Z492,Z492⟩,⟨Z1140,Z5974,Z1140,Z1140⟩,⟨(R u47 (R u37 Z1973 37) 47),(R Z6951 u104 104),(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,(R u108 Z3090 108)⟩,⟨⟨(R Z665 u69 69),(R (R Z4845 u8 8) u56 56),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1330 u30 30),Z6224,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u108 Z2274 108),(R Z7151 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3298⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3564,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z823,Z5207,Z823,Z823⟩,⟨(R u94 Z1541 94),(R (R Z6693 u52 52) u116 116),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z7407 u52 52) u116 116),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z331,Z3791,Z331,Z331⟩,⟨(R Z1013 u52 52),(R Z5689 u56 56),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R Z1733 u38 38),(R (R Z6844 u52 52) u116 116),(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u91 Z544 91),(R Z4740 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u85 Z1186 85),Z6034,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u121 Z2106 121),(R Z7013 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z3149 121)⟩,⟨⟨Z698,(R Z4886 u8 8),Z698,Z698⟩,⟨(R u27 Z1377 27),Z6295,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u47 Z2392 47),Z7192,(R u47 Z2392 47),(R u47 Z2392 47)⟩,Z3319⟩⟩,⟨⟨⟨(R Z113 u35 35),Z3617,(R Z113 u35 35),(R Z113 u35 35)⟩,⟨Z896,Z5333,Z896,Z896⟩,⟨(R u27 Z1560 27),Z6731,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2790,(R (R Z7484 u52 52) u116 116),Z2790,Z2790⟩⟩,⟨⟨Z390,Z3833,Z390,Z390⟩,⟨(R u85 Z1070 85),(R Z5783 u56 56),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6891,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z590 u44 44),(R Z4767 u8 8),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z6086 u52 52) u116 116),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2159 108),Z7054,(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3211⟩,⟨⟨Z732,(R Z4948 u56 56),Z732,Z732⟩,⟨Z1394,Z6355,Z1394,Z1394⟩,⟨(R u46 Z2451 46),Z7235,(R u46 Z2451 46),(R u46 Z2451 46)⟩,Z3373⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3665,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z925,(R Z5404 u56 56),Z925,Z925⟩,⟨Z1603,(R (R Z6760 u52 52) u116 116),Z1603,Z1603⟩,⟨(R Z2828 u56 56),(R (R Z7561 u52 52) u116 116),(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨(R u65 Z441 65),Z3876,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u85 Z1124 85),(R Z5858 u56 56),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1889 101),Z6918,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u108 Z610 108),(R Z4802 u8 8),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1249,Z6172,Z1249,Z1249⟩,⟨(R u108 Z2258 108),(R (R Z7091 u52 52) u116 116),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3267⟩,⟨⟨(R Z776 u111 111),Z5073,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u91 Z1428 91),Z6456,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2547,Z7293,Z2547,Z2547⟩,Z3420⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39727 ok39727)
