import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s41390 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2039929) (lf 9445525687243228184608) (lf 57349)) (node (lf 1302559) (lf 3506547) (lf 1302559) (lf 1302559)) (node (lf 1564823) (lf 7895981169550786134046) (lf 1564823) (lf 1564823)) (node (lf 14430052505) (lf 7305631303900850290696) (lf 14430052505) (lf 14430052505))) (node (node (lf 1122313) (lf 70927023808609) (lf 8191246178216592326704) (lf 1122313)) (node (lf 12953329821) (lf 954870333990141982) (lf 12953329821) (lf 12953329821)) (node (lf 8523358271) (lf 1071931485487259656) (lf 8523358271) (lf 8523358271)) (node (lf 8265136760400524181660) (lf 84671790792716) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 10403094675) (lf 3195163) (lf 15972810832) (lf 10403094675)) (node (lf 26940786663433) (lf 1008913531800387648) (lf 26940786663433) (lf 26940786663433)) (node (lf 56630687899719) (lf 12013748250) (lf 56630687899719) (lf 56630687899719)) (node (lf 8634112179769926238370) (lf 9445453619753585475598) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 88520954912905) (lf 3457353) (lf 88520954912905) (lf 88520954912905)) (node (lf 131403519221903) (lf 8412426952121298173980) (lf 131403519221903) (lf 131403519221903)) (node (lf 6510223439) (lf 135804450734160) (lf 6510223439) (lf 6510223439)) (node (lf 1076488969238724782) (lf 9932603412) (lf 1076488969238724782) (lf 1076488969238724782)))) (node (node (node (lf 1597573) (lf 17114833147) (lf 8191345248612301635616) (lf 1597573)) (node (lf 86441664369572614550798358) (lf 3539325) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8120639513) (lf 9298167911833444024360) (lf 8120639513) (lf 8120639513)) (node (lf 1117015867253129368) (lf 96766150443016) (lf 1117015867253129368) (lf 1117015867253129368))) (node (node (lf 106507) (lf 141304358969537) (lf 108857020432444) (lf 106507)) (node (lf 1859747) (lf 1116999921246863400) (lf 1859747) (lf 1859747)) (node (lf 17114325151) (lf 76973800554508) (lf 17114325151) (lf 17114325151)) (node (lf 105785658228184424664121374) (lf 7231916387398939181068) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 83418980840616371656237060) (lf 3227941) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 6789194545579406164104) (lf 1026937276360065108) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 44535120437257) (lf 98417297195044) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 1071934784022216718) (lf 1892455) (lf 1892455))) (node (node (lf 85232590957989897477251082) (lf 3359063) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362477609) (lf 7379472334386467536924) (lf 4362477609) (lf 4362477609)) (node (lf 51132995624981) (lf 16577708126) (lf 51132995624981) (lf 51132995624981)) (node (lf 1007699) (lf 1071938082557263892) (lf 1007699) (lf 1007699)))) (node (node (node (lf 2483200005) (lf 8389566525) (lf 8781442902787499622436) (lf 2483200005)) (node (lf 122606218043535) (lf 954870333587488792) (lf 122606218043535) (lf 122606218043535)) (node (lf 11585104751532957909018) (lf 8412553066105004310580) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14832853147) (lf 108860778528776) (lf 14832853147) (lf 14832853147))) (node (node (lf 9961448981879698046982) (lf 3326211) (lf 8781541999571487998020) (lf 9961448981879698046982)) (node (lf 125906229436579) (lf 878300895061114926) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197744801) (lf 98415820800014) (lf 141300197744801) (lf 141300197744801)) (node (lf 53332690051105) (lf 8781541968785162420236) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 1237015) (lf 3522869) (lf 1237015) (lf 1237015)) (node (lf 33538393350181) (lf 1035953271707844708) (lf 33538393350181) (lf 33538393350181)) (node (lf 1695949) (lf 1071953475719815216) (lf 1695949) (lf 1695949)) (node (lf 8255299691) (lf 9445723835731228196878) (lf 8255299691) (lf 8255299691))) (node (node (lf 51129505521691) (lf 3277151) (lf 51129505521691) (lf 51129505521691)) (node (lf 1482931) (lf 8412526031313100505116) (lf 1482931) (lf 1482931)) (node (lf 14832804037) (lf 76974940848136) (lf 14832804037) (lf 14832804037)) (node (lf 1859763) (lf 7231916395095520575514) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1543577607) (lf 141304358985951) (lf 1071946878650286116) (lf 1543577607)) (node (lf 53328528777241) (lf 900827138327379996) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723839311925) (lf 693629117391912968) (lf 68723839311925) (lf 68723839311925)) (node (lf 12839366271999406669852) (lf 6051171644292049518604) (lf 12839366271999406669852) (lf 12839366271999406669852))) (node (node (lf 11879424137) (lf 3211535) (lf 13288210502) (lf 11879424137)) (node (lf 3154452519) (lf 1026927929504596020) (lf 3154452519) (lf 3154452519)) (node (lf 1630403) (lf 990890334245060628) (lf 1630403) (lf 1630403)) (node (lf 15101321377) (lf 7231790287708884205582) (lf 15101321377) (lf 15101321377))) (node (node (lf 13745439023113) (lf 3408193) (lf 13745439023113) (lf 13745439023113)) (node (lf 26941189316623) (lf 6641539518842936737816) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436465223) (lf 13154803780) (lf 5436465223) (lf 5436465223)) (node (lf 7449960551) (lf 87970862596116) (lf 7449960551) (lf 7449960551))) (node (node (lf 51131384569869) (lf 3457383) (lf 51131384569869) (lf 51131384569869)) (node (lf 1098977826827436180) (lf 9298113862040845713436) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14967038163) (lf 7305577260705321746440) (lf 14967038163) (lf 14967038163)) (node (lf 16712114357) (lf 999883785980477466) (lf 16712114357) (lf 16712114357))))) (node (node (node (node (lf 548869) (lf 1693423836756623416) (lf 7305793446681575456800) (lf 548869)) (node (lf 18144022421519) (lf 3408249) (lf 18144022421519) (lf 18144022421519)) (node (lf 2023575) (lf 9371720695450234617886) (lf 2023575) (lf 2023575)) (node (lf 15101239449) (lf 87970057289736) (lf 15101239449) (lf 15101239449))) (node (node (lf 9740205152082650513412) (lf 8658067577) (lf 999895880608383024) (lf 9740205152082650513412)) (node (lf 15100813465) (lf 1035935127282958366) (lf 15100813465) (lf 15100813465)) (node (lf 4228243487) (lf 1153019920025387016) (lf 4228243487) (lf 4228243487)) (node (lf 9298167940976408625308) (lf 8117288045344570212364) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 7748434236364146507923) (lf 3326235) (lf 9445732885811436437596) (lf 7748434236364146507923)) (node (lf 10920724719606218145828) (lf 1135014321366990912) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 98531217821732469624815622) (lf 1153006175593095194) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 738668409583337486) (lf 7852564549) (lf 7852564549))) (node (node (lf 10268876937) (lf 3260747) (lf 10268876937) (lf 10268876937)) (node (lf 16040583343) (lf 6346436651858344083484) (lf 16040583343) (lf 16040583343)) (node (lf 6107603027) (lf 974928) (lf 6107603027) (lf 6107603027)) (node (lf 1056879) (lf 107762072190996) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1335443) (lf 17114816747) (lf 122056528871456) (lf 1335443)) (node (lf 105014166282395) (lf 3473791) (lf 105014166282395) (lf 105014166282395)) (node (lf 16711622837) (lf 7084360466799689891884) (lf 16711622837) (lf 16711622837)) (node (lf 6241869907) (lf 999873890375663624) (lf 6241869907) (lf 6241869907))) (node (node (lf 1206980094170578948) (lf 141304224555201) (lf 122052099571772) (lf 1206980094170578948)) (node (lf 29140078370853) (lf 878304193461829676) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738222010401) (lf 999897532962947084) (lf 35738222010401) (lf 35738222010401)) (node (lf 140202833862815) (lf 8191147079233580695564) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 86321931657349) (lf 3457321) (lf 86321931657349) (lf 86321931657349)) (node (lf 828759099802157192) (lf 1144030866671910996) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1477224663142137864) (lf 11006271524) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 131407143526599) (lf 9445615749340171108366) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 120409073885339) (lf 3490135) (lf 120409073885339) (lf 120409073885339)) (node (lf 106114751783081) (lf 6862972507520915324956) (lf 106114751783081) (lf 106114751783081)) (node (lf 64327672045589) (lf 15972884590) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023669) (lf 122055723565076) (lf 2023669) (lf 2023669)))) (node (node (node (lf 10000343173) (lf 141304224719069) (lf 11006345252) (lf 10000343173)) (node (lf 8191210140627843104918) (lf 1035935126880305176) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738222026805) (lf 9298185939426093072448) (lf 35738222026805) (lf 35738222026805)) (node (lf 14698569883) (lf 9127460872) (lf 14698569883) (lf 14698569883))) (node (node (lf 81605370723245044522893318) (lf 3178761) (lf 13153992772) (lf 81605370723245044522893318)) (node (lf 125905424130181) (lf 963877534318641198) (lf 125905424130181) (lf 125905424130181)) (node (lf 869299194036617376) (lf 806229005626982420) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 70925010313297) (lf 9395896332) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 5838725143) (lf 3473719) (lf 5838725143) (lf 5838725143)) (node (lf 4094042157) (lf 1117019164512288870) (lf 4094042157) (lf 4094042157)) (node (lf 1695939) (lf 1466428) (lf 1695939) (lf 1695939)) (node (lf 1925347) (lf 140747018862606) (lf 1925347) (lf 1925347))) (node (node (lf 33537051025421) (lf 3408225) (lf 33537051025421) (lf 33537051025421)) (node (lf 1482805) (lf 9150422815860589019164) (lf 1482805) (lf 1482805)) (node (lf 14295802005) (lf 5903597689503081414664) (lf 14295802005) (lf 14295802005)) (node (lf 8121131109) (lf 10335256602) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 2617368583) (lf 141304358756543) (lf 122056797306916) (lf 2617368583)) (node (lf 10625756950164884652056) (lf 1008892084880957468) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723570810925) (lf 882803942382665736) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103053766869) (lf 9445372553860781031436) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 87970460827784) (lf 3326223) (lf 122059079008326) (lf 87970460827784)) (node (lf 11342766243) (lf 1144021519816441908) (lf 11342766243) (lf 11342766243)) (node (lf 55531042054213) (lf 1112519959777230868) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345474209) (lf 81373390077966) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 31337759285257) (lf 3178821) (lf 31337759285257) (lf 31337759285257)) (node (lf 61027123585039) (lf 9298023787849274884120) (lf 61027123585039) (lf 61027123585039)) (node (lf 6375989319) (lf 1112519962998456388) (lf 6375989319) (lf 6375989319)) (node (lf 7449927727) (lf 738671708118220820) (lf 7449927727) (lf 7449927727))) (node (node (lf 86322065875085) (lf 3195245) (lf 86322065875085) (lf 86322065875085)) (node (lf 516119) (lf 8412724189696705167388) (lf 516119) (lf 516119)) (node (lf 14430036119) (lf 9445399573259522048008) (lf 14430036119) (lf 14430036119)) (node (lf 16443547861) (lf 8781641055673546145818) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 155659) (lf 2056315) (lf 9445615759235775758368) (lf 155659)) (node (lf 52231030448159) (lf 3506553) (lf 52231030448159) (lf 52231030448159)) (node (lf 3825639465) (lf 8486276985408123666472) (lf 3825639465) (lf 3825639465)) (node (lf 16711950537) (lf 738665109706276872) (lf 16711950537) (lf 16711950537))) (node (node (lf 13490004103) (lf 8658067521) (lf 120958090969136) (lf 13490004103)) (node (lf 1335331) (lf 878296496611885096) (lf 1335331) (lf 1335331)) (node (lf 12953575599) (lf 1112470481216372748) (lf 12953575599) (lf 12953575599)) (node (lf 69825498701911) (lf 9445453618654073847820) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 46731190542357) (lf 3211553) (lf 130856782774366) (lf 46731190542357)) (node (lf 10920724719606218129416) (lf 1008916280780783688) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 7896134315035445444742) (lf 1112510064977739808) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 125909316706469) (lf 7231916388498450808846) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 12416393353) (lf 3244369) (lf 12416393353) (lf 12416393353)) (node (lf 8781505959783715618958) (lf 7822176177757792567324) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430150867) (lf 140746078945331) (lf 14430150867) (lf 14430150867)) (node (lf 7449747505) (lf 8117459186528457113620) (lf 7449747505) (lf 7449747505)))) (node (node (node (lf 1089541) (lf 9372081034554964132026) (lf 140748226822176) (lf 1089541)) (node (lf 105014166282383) (lf 878287699444989976) (lf 105014166282383) (lf 105014166282383)) (node (lf 12416524441) (lf 9297996777246626889772) (lf 12416524441) (lf 12416524441)) (node (lf 8255168603) (lf 8117450172732132589576) (lf 8255168603) (lf 8255168603))) (node (node (lf 11610988677) (lf 9482770506747171569856) (lf 14764703804) (lf 11610988677)) (node (lf 88253503491431971867082756) (lf 954870334929666092) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 70922862469153) (lf 9396215820) (lf 70922862469153) (lf 70922862469153)) (node (lf 8265145767599913156766) (lf 9395732492) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 117110136316053) (lf 3440943) (lf 117110136316053) (lf 117110136316053)) (node (lf 15772115117) (lf 1117010368419266646) (lf 15772115117) (lf 15772115117)) (node (lf 13490495625) (lf 891809487940640816) (lf 13490495625) (lf 13490495625)) (node (lf 1108016365720846502) (lf 108861181181966) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 981871590655615122) (lf 3178845) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11879686313) (lf 8264925057125391384604) (lf 11879686313) (lf 11879686313)) (node (lf 12544308438262509879316) (lf 5682227753418909384712) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2007219) (lf 720660608143589402) (lf 2007219) (lf 2007219)))) (node (node (node (lf 11074117765) (lf 139105000128732) (lf 107763145932836) (lf 11074117765)) (node (lf 1318945) (lf 878288799225069596) (lf 1318945) (lf 1318945)) (node (lf 33539064504365) (lf 9298185943824139583560) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332555817045) (lf 8781641045777941495816) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 927837191354310790) (lf 3326217) (lf 9445723865418042146884) (lf 927837191354310790)) (node (lf 125906229436549) (lf 1135014320159031342) (lf 125906229436549) (lf 125906229436549)) (node (lf 9445602264933327044768) (lf 882803943187972116) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 12987084341976450695248) (lf 122055186694156) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 14429659287) (lf 3440955) (lf 14429659287) (lf 14429659287)) (node (lf 3020201997) (lf 1144050657881211000) (lf 3020201997) (lf 3020201997)) (node (lf 1925315) (lf 1112497972765573188) (lf 1925315) (lf 1925315)) (node (lf 876589) (lf 693635711844433940) (lf 876589) (lf 876589))) (node (node (lf 33537319477269) (lf 3514795) (lf 33537319477269) (lf 33537319477269)) (node (lf 93091568007182266614972436) (lf 8265006121918684200988) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 134704470204565) (lf 8190993954647226564616) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389566549) (lf 8781532969282489057306) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 11208302727) (lf 9445881521099733975230) (lf 11811651632) (lf 11208302727)) (node (lf 10805829789) (lf 1116999920441557020) (lf 10805829789) (lf 10805829789)) (node (lf 95509714830349899919687708) (lf 74774777298952) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 123709890928797) (lf 8117234002149041668108) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 96767761809544) (lf 3277077) (lf 9445804931310846591046) (lf 96767761809544)) (node (lf 11745419427) (lf 1008913531397734458) (lf 11745419427) (lf 11745419427)) (node (lf 11953940565910645915652) (lf 806241100657721370) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7181492323) (lf 7305604285601620901902) (lf 7181492323) (lf 7181492323))) (node (node (lf 10330428896601853558792) (lf 3293509) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11879702695) (lf 6420178592157042720796) (lf 11879702695) (lf 11879702695)) (node (lf 6375989263) (lf 990900781685899334) (lf 6375989263) (lf 6375989263)) (node (lf 69826438291503) (lf 792714903646765076) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 121506840682645) (lf 3309935) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564857) (lf 9150611967044938924060) (lf 1564857) (lf 1564857)) (node (lf 15101255893) (lf 693629114774667272) (lf 15101255893) (lf 15101255893)) (node (lf 991351) (lf 140747824168986) (lf 991351) (lf 991351))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8523833451) (lf 999887084515360800) (lf 77978150488493595035746308)) (node (lf 52228882915343) (lf 3375485) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362543129) (lf 8265096200508301541416) (lf 4362543129) (lf 4362543129)) (node (lf 1117015867253227720) (lf 7231916385199915925512) (lf 1117015867253227720) (lf 1117015867253227720))) (node (node (lf 11342651529) (lf 141304359002361) (lf 140749300564016) (lf 11342651529)) (node (lf 11208532131) (lf 900827139132686376) (lf 11208532131) (lf 11208532131)) (node (lf 12819325087) (lf 882803942651101196) (lf 12819325087) (lf 12819325087)) (node (lf 69825364418591) (lf 8191093036038052151308) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 83418980732527781374738436) (lf 3457315) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101716705222821) (lf 1135017070347386952) (lf 101716705222821) (lf 101716705222821)) (node (lf 1646665) (lf 16577200160) (lf 1646665) (lf 1646665)) (node (lf 125909249589412) (lf 96766553096206) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 32437673615379) (lf 3375445) (lf 32437673615379) (lf 32437673615379)) (node (lf 35737416622121) (lf 9297915703657241051164) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430134419) (lf 1112511168515915868) (lf 14430134419) (lf 14430134419)) (node (lf 8657707057) (lf 9445624759837960749076) (lf 8657707057) (lf 8657707057)))) (node (node (node (lf 4630585349) (lf 8658067549) (lf 792723699739787300) (lf 4630585349)) (node (lf 122606218076311) (lf 878300893584719896) (lf 122606218076311) (lf 122606218076311)) (node (lf 67624059232283) (lf 9298167914032467279916) (lf 67624059232283) (lf 67624059232283)) (node (lf 104576584825608357357961242) (lf 9445615746041636225032) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 95118293049477) (lf 3162371) (lf 891820483728162884) (lf 95118293049477)) (node (lf 88255274414894044227608580) (lf 1035935128222482476) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 96718788228421268019740704) (lf 1153019920293822476) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 9371950412022486253726) (lf 9445615748240659480588) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 7822230220957885309074) (lf 3309873) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 128655344124076) (lf 1035951072684589152) (lf 128655344124076) (lf 128655344124076)) (node (lf 647179) (lf 96765009854512) (lf 647179) (lf 647179)) (node (lf 1925227) (lf 9530114062) (lf 1925227) (lf 1925227))) (node (node (lf 1286173) (lf 3293533) (lf 1286173) (lf 1286173)) (node (lf 434227) (lf 9371729701549977747484) (lf 434227) (lf 434227)) (node (lf 14295916741) (lf 7305541231908302716936) (lf 14295916741) (lf 14295916741)) (node (lf 2056419) (lf 7231862351899992031258) (lf 2056419) (lf 2056419)))) (node (node (node (lf 13221798021) (lf 115457138711704186634747966) (lf 8781541981979301953572) (lf 13221798021)) (node (lf 35736342749209) (lf 878300893853155356) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723570860077) (lf 630578722608611336) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555767837) (lf 9445732839631948070920) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 10805698697) (lf 3260685) (lf 140750642741316) (lf 10805698697)) (node (lf 8412526037914533249156) (lf 900827139937992756) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 581699) (lf 81369229582356) (lf 581699) (lf 581699)) (node (lf 15101321437) (lf 140746884644876) (lf 15101321437) (lf 15101321437))) (node (node (lf 14429708439) (lf 3277117) (lf 14429708439) (lf 14429708439)) (node (lf 11611185293) (lf 7084252369413516525592) (lf 11611185293) (lf 11611185293)) (node (lf 13758931085) (lf 135802840023108) (lf 13758931085) (lf 13758931085)) (node (lf 827437) (lf 9445426601454356086804) (lf 827437) (lf 827437))) (node (node (lf 51131384602653) (lf 3457381) (lf 51131384602653) (lf 51131384602653)) (node (lf 828761849185206420) (lf 9298059818845317169180) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 52232641372183) (lf 5682263782215928414216) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852433461) (lf 108861986488346) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 13355835527) (lf 70927023841401) (lf 107763951239216) (lf 13355835527)) (node (lf 12953329823) (lf 878296495940796446) (lf 12953329823) (lf 12953329823)) (node (lf 1564735) (lf 9127223304) (lf 1564735) (lf 1564735)) (node (lf 139103053717709) (lf 5903651734897633214476) (lf 139103053717709) (lf 139103053717709))) (node (node (lf 5570207763) (lf 3424537) (lf 1153042459476590672) (lf 5570207763)) (node (lf 15503515783) (lf 1144021520219095098) (lf 15503515783) (lf 15503515783)) (node (lf 8412634141899923931268) (lf 98416626106394) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15772459235) (lf 6493974567954688507918) (lf 15772459235) (lf 15772459235))) (node (node (lf 10268893333) (lf 3227975) (lf 10268893333) (lf 10268893333)) (node (lf 97318524477583) (lf 7379409283991684235292) (lf 97318524477583) (lf 97318524477583)) (node (lf 13893165199) (lf 1071965574978715718) (lf 13893165199) (lf 13893165199)) (node (lf 140203773452463) (lf 8781442893991406600212) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 990879889489084564) (lf 3359091) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1564851) (lf 9372062967922403770396) (lf 1564851) (lf 1564851)) (node (lf 15101255881) (lf 8781343808202534502408) (lf 15101255881) (lf 15101255881)) (node (lf 2040055) (lf 90170691190816) (lf 2040055) (lf 2040055)))))) (node (node (node (node (node (lf 90117) (lf 1693423836756623476) (lf 891800691847692320) (lf 90117)) (node (lf 18144022454295) (lf 3539315) (lf 18144022454295) (lf 18144022454295)) (node (lf 2023615) (lf 8264916051025648255006) (lf 2023615) (lf 2023615)) (node (lf 16711868569) (lf 720650712538939400) (lf 16711868569) (lf 16711868569))) (node (node (lf 40134926082057) (lf 70927023808577) (lf 108863462883376) (lf 40134926082057)) (node (lf 15100813469) (lf 963877533244899358) (lf 15100813469) (lf 15100813469)) (node (lf 4228341807) (lf 1071955126732570632) (lf 4228341807) (lf 4228341807)) (node (lf 9298167940976811344028) (lf 8781343810401557757964) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 14161191059) (lf 3244315) (lf 17180917840) (lf 14161191059)) (node (lf 26940786647049) (lf 1026927930309902400) (lf 26940786647049) (lf 26940786647049)) (node (lf 98531217821735768226848834) (lf 16577151002) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1876069) (lf 6493992582353198022670) (lf 1876069) (lf 1876069))) (node (node (lf 101715631349909) (lf 3490121) (lf 101715631349909) (lf 101715631349909)) (node (lf 11745419407) (lf 9150296715071022415900) (lf 11745419407) (lf 11745419407)) (node (lf 6510223433) (lf 122057803939920) (lf 6510223433) (lf 6510223433)) (node (lf 1144045712696787118) (lf 7305793440084505690132) (lf 1144045712696787118) (lf 1144045712696787118)))) (node (node (node (lf 1204359) (lf 16980599019) (lf 120957017227296) (lf 1204359)) (node (lf 86441664369572614550765582) (lf 3359103) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12953526453) (lf 9298185926231953539112) (lf 12953526453) (lf 12953526453)) (node (lf 1117015867118911640) (lf 8781442887394336833544) (lf 1117015867118911640) (lf 1117015867118911640))) (node (node (lf 122891) (lf 141304358772929) (lf 990900775847247932) (lf 122891)) (node (lf 1351717) (lf 1135014319756378152) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 135799081926668) (lf 1581121) (lf 1581121)) (node (lf 105785658228184424395685918) (lf 7305703363693911605260) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 86321931657363) (lf 3309861) (lf 86321931657363) (lf 86321931657363)) (node (lf 828759099802173604) (lf 1035944475614822484) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1477224663142154308) (lf 135800692539428) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 61029808365639) (lf 7305793436785970806798) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 85232590957988797898440714) (lf 3408215) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11215908654132681343016) (lf 7822194192156302082076) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 46734814781461) (lf 1071978769118249054) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007667) (lf 1153002877057892372) (lf 1007667) (lf 1007667)))) (node (node (node (lf 4630683653) (lf 8389369917) (lf 9445525689442251440164) (lf 4630683653)) (node (lf 122608365592719) (lf 963877532842246168) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819325083) (lf 9297996781644673400884) (lf 12819325083) (lf 12819325083)) (node (lf 14967070931) (lf 8781541966586139164680) (lf 14967070931) (lf 14967070931))) (node (node (lf 9961593097067773902854) (lf 3514795) (lf 9445624786226239815748) (lf 9961593097067773902854)) (node (lf 99517413531813) (lf 878307492130979886) (lf 99517413531813) (lf 99517413531813)) (node (lf 141300197695665) (lf 1112510063769780238) (lf 141300197695665) (lf 141300197695665)) (node (lf 70925010329681) (lf 9445624755439914237964) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 1677910035) (lf 3359031) (lf 1677910035) (lf 1677910035)) (node (lf 26941055082509) (lf 1117018065000661092) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679555) (lf 108863664209980) (lf 1679555) (lf 1679555)) (node (lf 16040943843) (lf 122055320911886) (lf 16040943843) (lf 16040943843))) (node (node (lf 15944730714125) (lf 3318163) (lf 15944730714125) (lf 15944730714125)) (node (lf 1532083) (lf 9297969746852769595420) (lf 1532083) (lf 1532083)) (node (lf 16443482325) (lf 8781280757807751200776) (lf 16443482325) (lf 16443482325)) (node (lf 9224480056518695862450) (lf 792718202181648410) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 2617319431) (lf 141304358985919) (lf 1153011673150914596) (lf 2617319431)) (node (lf 53330676293661) (lf 954870333855924252) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723839311917) (lf 806234502379896840) (lf 68723839311917) (lf 68723839311917)) (node (lf 12839492374438441861148) (lf 8190993956846249820172) (lf 12839492374438441861148) (lf 12839492374438441861148))) (node (node (lf 11879587981) (lf 3244303) (lf 1071965570347958342) (lf 11879587981)) (node (lf 6912548903) (lf 1035935128759353396) (lf 6912548903) (lf 6912548903)) (node (lf 1728707) (lf 999897533499818004) (lf 1728707) (lf 1728707)) (node (lf 141302345490593) (lf 7305577264003856629774) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 18143619768329) (lf 3440961) (lf 18143619768329) (lf 18143619768329)) (node (lf 34637904994319) (lf 6862900447727854010392) (lf 34637904994319) (lf 34637904994319)) (node (lf 6376005711) (lf 13154312260) (lf 6376005711) (lf 6376005711)) (node (lf 8523735147) (lf 8781370836397368541204) (lf 8523735147) (lf 8523735147))) (node (node (lf 88521223397525) (lf 3506535) (lf 88521223397525) (lf 88521223397525)) (node (lf 516153) (lf 9371900838335818137628) (lf 516153) (lf 516153)) (node (lf 14430134471) (lf 666607517010395144) (lf 14430134471) (lf 14430134471)) (node (lf 16980549861) (lf 10335420442) (lf 16980549861) (lf 16980549861))))) (node (node (node (node (lf 155655) (lf 17249018101) (lf 882793493264105504) (lf 155655)) (node (lf 52229017165847) (lf 3424633) (lf 52229017165847) (lf 52229017165847)) (node (lf 9076653869361316282518) (lf 8412724190796216795166) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711852233) (lf 8781370829800298774536) (lf 16711852233) (lf 16711852233))) (node (node (lf 9740205152083657170950) (lf 70926889590881) (lf 11811815472) (lf 9740205152083657170950)) (node (lf 123708011454617) (lf 1116999920575774750) (lf 123708011454617) (lf 123708011454617)) (node (lf 8523341871) (lf 1152996279988445192) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 8191075021639542636556) (lf 1826911) (lf 1826911))) (node (node (lf 1220629) (lf 3440927) (lf 130856648556636) (lf 1220629)) (node (lf 10920688686960707141640) (lf 1144021520621748288) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 98531217821735768159698950) (lf 135800423940128) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852564517) (lf 8191093037137563779086) (lf 7852564517) (lf 7852564517))) (node (node (lf 12416393365) (lf 3342667) (lf 12416393365) (lf 12416393365)) (node (lf 16040452239) (lf 6420223628153316507676) (lf 16040452239) (lf 16040452239)) (node (lf 5704933395) (lf 2023504) (lf 5704933395) (lf 5704933395)) (node (lf 909393) (lf 8781532965983954173972) (lf 909393) (lf 909393)))) (node (node (node (lf 1597587) (lf 17114816731) (lf 8781650066171335786528) (lf 1597587)) (node (lf 122606352326811) (lf 3506559) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953526441) (lf 8412526040109193527340) (lf 12953526441) (lf 12953526441)) (node (lf 8255152219) (lf 9127297032) (lf 8255152219) (lf 8255152219))) (node (node (lf 1206988890263601156) (lf 141303956119745) (lf 655420) (lf 1206988890263601156)) (node (lf 55528357437477) (lf 864785690951942188) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738221944865) (lf 1112511163147206668) (lf 35738221944865) (lf 35738221944865)) (node (lf 140202699612319) (lf 96766418878476) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 99516339658901) (lf 3522857) (lf 99516339658901) (lf 99516339658901)) (node (lf 11745468579) (lf 1008923977362178134) (lf 11745468579) (lf 11745468579)) (node (lf 13490512069) (lf 12013830180) (lf 13490512069) (lf 13490512069)) (node (lf 127008828350631) (lf 891790796914212878) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 102815008776339) (lf 3539287) (lf 102815008776339) (lf 102815008776339)) (node (lf 11879702697) (lf 7379481341585722294300) (lf 11879702697) (lf 11879702697)) (node (lf 64327135043605) (lf 16577839214) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056437) (lf 8781650059574266019860) (lf 2056437) (lf 2056437)))) (node (node (node (lf 11074084997) (lf 140754468946164) (lf 1071946878650122276) (lf 11074084997)) (node (lf 8191210140627843104910) (lf 1116999920173121560) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738222026797) (lf 9298276011418640646208) (lf 35738222026797) (lf 35738222026797)) (node (lf 16846119067) (lf 1071931485487497224) (lf 16846119067) (lf 16846119067))) (node (node (lf 10671480967) (lf 3211529) (lf 1071964470836330564) (lf 10671480967)) (node (lf 99517413499013) (lf 1026927929101942830) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231119024) (lf 806234503185203220) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 53332555735073) (lf 1152998479011381260) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 10268893331) (lf 3506487) (lf 10268893331) (lf 10268893331)) (node (lf 3288702989) (lf 1135033563021803622) (lf 3288702989) (lf 3288702989)) (node (lf 1794255) (lf 2023484) (lf 1794255) (lf 1794255)) (node (lf 2056427) (lf 9445804900524521013262) (lf 2056427) (lf 2056427))) (node (node (lf 51129237069837) (lf 3440993) (lf 51129237069837) (lf 51129237069837)) (node (lf 33538661720085) (lf 9297996768450533867548) (lf 33538661720085) (lf 33538661720085)) (node (lf 16443416725) (lf 6493893499862860808200) (lf 16443416725) (lf 16443416725)) (node (lf 8121131093) (lf 7305793443383040573466) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 4764852231) (lf 140204578824415) (lf 130852890460196) (lf 4764852231)) (node (lf 10625756967207516225564) (lf 1008913529384468508) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723570810909) (lf 891811141637423112) (lf 68723570810909) (lf 68723570810909)) (node (lf 121510733455517) (lf 5682263784414951669772) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 96766553849992) (lf 3178773) (lf 8781650087062056714310) (lf 96766553849992)) (node (lf 11745435815) (lf 878307492936286266) (lf 11745435815) (lf 11745435815)) (node (lf 11953940565910847266882) (lf 1153002877057654804) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 17248821409) (lf 8781316789903305113614) (lf 17248821409) (lf 17248821409))) (node (node (lf 31338296188937) (lf 3195205) (lf 31338296188937) (lf 31338296188937)) (node (lf 11142328850567662002214) (lf 8265042148516679974936) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7449731143) (lf 1153029268759904324) (lf 7449731143) (lf 7449731143)) (node (lf 8523735087) (lf 8191093040436098662420) (lf 8523735087) (lf 8523735087))) (node (node (lf 121506572230805) (lf 3244397) (lf 121506572230805) (lf 121506572230805)) (node (lf 319511) (lf 9150593952646429409308) (lf 319511) (lf 319511)) (node (lf 122609976631495) (lf 6493947543058389352456) (lf 122609976631495) (lf 122609976631495)) (node (lf 16443547829) (lf 122056126218266) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 286739) (lf 8523849851) (lf 891800692518862880) (lf 286739)) (node (lf 17044242358287) (lf 3539321) (lf 17044242358287) (lf 17044242358287)) (node (lf 3825639449) (lf 9297933724652820332584) (lf 3825639449) (lf 3825639449)) (node (lf 15101141145) (lf 7305649318299359805448) (lf 15101141145) (lf 15101141145))) (node (node (lf 110511187370119) (lf 8658034785) (lf 9445723854422925869104) (lf 110511187370119)) (node (lf 2617548835) (lf 878297596123529256) (lf 2617548835) (lf 2617548835)) (node (lf 12953575583) (lf 1112477078286237708) (lf 12953575583) (lf 12953575583)) (node (lf 53332690001951) (lf 738667308729532428) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 46732801155093) (lf 3277089) (lf 140752387571806) (lf 46732801155093)) (node (lf 97318121824421) (lf 1026930679290298440) (lf 97318121824421) (lf 97318121824421)) (node (lf 8486430125394151096454) (lf 10737836064) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 134705543946405) (lf 7305703364793423233038) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 6789122479188201341064) (lf 3260753) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1450033) (lf 8264898035527627112476) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 140746079264848) (lf 14698586323) (lf 14698586323)) (node (lf 1056849) (lf 8191246162823429537812) (lf 1056849) (lf 1056849)))) (node (node (node (lf 872488965) (lf 2072701) (lf 9445804910420125663264) (lf 872488965)) (node (lf 122606352326799) (lf 878288798956634136) (lf 122606352326799) (lf 122606352326799)) (node (lf 16711622825) (lf 9298023798844391161900) (lf 16711622825) (lf 16711622825)) (node (lf 6376087579) (lf 8191237149027105013768) (lf 6376087579) (lf 6376087579))) (node (node (lf 11611119757) (lf 1157564759124213952) (lf 14898937916) (lf 11611119757)) (node (lf 88255274414894044227608610) (lf 963877534184423468) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 96718788228421268288241712) (lf 16577036300) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9371954918371161194654) (lf 1071933684510588940) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 117110136348821) (lf 3457327) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550791331) (lf 1135024766928781398) (lf 12550791331) (lf 12550791331)) (node (lf 110514207752328) (lf 891809491229130800) (lf 110514207752328) (lf 110514207752328)) (node (lf 1108012517094375590) (lf 8781541969884674048014) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 981886983952629915) (lf 3195229) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953460909) (lf 8412499009715336232988) (lf 12953460909) (lf 12953460909)) (node (lf 12544308434414017740820) (lf 5903588682303826657288) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056439) (lf 8117288053041151606810) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13221601413) (lf 140754468896988) (lf 8781532974780047196196) (lf 13221601413)) (node (lf 18144022470681) (lf 878294296783290396) (lf 18144022470681) (lf 18144022470681)) (node (lf 33539064504349) (lf 9372081032898448162936) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555816989) (lf 9445723832432693313544) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 9597722761) (lf 3178765) (lf 122058944790596) (lf 9597722761)) (node (lf 6641602578041397330052) (lf 1144021519413788718) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1153027619828400288) (lf 891794094777851924) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 12987084341976450695200) (lf 8781650055176219508748) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 10671546515) (lf 3522875) (lf 10671546515) (lf 10671546515)) (node (lf 4094009357) (lf 1144052856904466556) (lf 4094009357) (lf 4094009357)) (node (lf 1925339) (lf 107757508788275) (lf 1925339) (lf 1925339)) (node (lf 8389484645) (lf 8117261028144852451348) (lf 8389484645) (lf 8389484645))) (node (node (lf 51129505521685) (lf 3539297) (lf 51129505521685) (lf 51129505521685)) (node (lf 101716973625493) (lf 9298023790048298139676) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002017000365523092) (lf 78074452492296) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389566517) (lf 9445615755937240875034) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 13355786375) (lf 9445881518900173848766) (lf 7305793455477668479024) (lf 13355786375)) (node (lf 106113677910173) (lf 1134992876326379548) (lf 106113677910173) (lf 106113677910173)) (node (lf 95509714830349899919622172) (lf 135798813491208) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 139103322218701) (lf 81373255860236) (lf 139103322218701) (lf 139103322218701))) (node (node (lf 1204243) (lf 3326229) (lf 999920069864292432) (lf 1204243)) (node (lf 15503515811) (lf 1026927929907249210) (lf 15503515811) (lf 15503515811)) (node (lf 125908377215173) (lf 98416625942554) (lf 125908377215173) (lf 125908377215173)) (node (lf 6913024035) (lf 693632413309550606) (lf 6913024035) (lf 6913024035))) (node (node (lf 10330428900450345598984) (lf 3342661) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12819243183) (lf 6641539521041959993372) (lf 12819243183) (lf 12819243183)) (node (lf 7449731087) (lf 999907980940656710) (lf 7449731087) (lf 7449731087)) (node (lf 110621361574202983892762670) (lf 8117360107336654782484) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 121506840682637) (lf 3441009) (lf 121506840682637) (lf 121506840682637)) (node (lf 1515687) (lf 9298185919634883772444) (lf 1515687) (lf 1515687)) (node (lf 14430150857) (lf 8117261021547782684680) (lf 14430150857) (lf 14430150857)) (node (lf 1040503) (lf 6493992592248802672672) (lf 1040503) (lf 1040503))))) (node (node (node (node (lf 1106053) (lf 8523833403) (lf 10738073632) (lf 1106053)) (node (lf 52228882882575) (lf 3391869) (lf 52228882882575) (lf 52228882882575)) (node (lf 8120705081) (lf 8412670153098246389800) (lf 8120705081) (lf 8120705081)) (node (lf 1008923978503880856) (lf 792708306576998408) (lf 1008923978503880856) (lf 1008923978503880856))) (node (node (lf 13490135177) (lf 141304359002337) (lf 990899676335603772) (lf 13490135177)) (node (lf 1351843) (lf 954870334661230632) (lf 1351843) (lf 1351843)) (node (lf 17114325179) (lf 891811141905858572) (lf 17114325179) (lf 17114325179)) (node (lf 105785658228184424664186958) (lf 90169349013516) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 83418980840616371656237074) (lf 3522851) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 97318121808009) (lf 1144024269602144328) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535120453701) (lf 98417297031204) (lf 44535120453701) (lf 44535120453701)) (node (lf 1099004218327990436) (lf 8781442890692871716878) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 50031738740763) (lf 3391829) (lf 50031738740763) (lf 50031738740763)) (node (lf 3288719401) (lf 9371702679952213475356) (lf 3288719401) (lf 3288719401)) (node (lf 8043744303020015894674) (lf 14765416540) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1657395038999150640) (lf 990873288056635412) (lf 1657395038999150640) (lf 1657395038999150640)))) (node (node (node (lf 1409392645) (lf 8658067517) (lf 8117360116132747804708) (lf 1409392645)) (node (lf 105014032031887) (lf 878304192119652376) (lf 105014032031887) (lf 105014032031887)) (node (lf 11585104751533025091634) (lf 9371954890327439704108) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14967087323) (lf 891787498379329544) (lf 14967087323) (lf 14967087323))) (node (node (lf 918828892453707908) (lf 3195139) (lf 8117459212916736180292) (lf 918828892453707908)) (node (lf 99517145063587) (lf 1116999921515298860) (lf 99517145063587) (lf 99517145063587)) (node (lf 96718788228420168508112928) (lf 806229005224329230) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 1843297) (lf 891789697402585100) (lf 1843297) (lf 1843297))) (node (node (lf 7822230218758660702340) (lf 3375413) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 128655344107682) (lf 1117015865977405536) (lf 128655344107682) (lf 128655344107682)) (node (lf 876635) (lf 999897535378866224) (lf 876635) (lf 876635)) (node (lf 909419) (lf 1071934784022380558) (lf 909419) (lf 909419))) (node (node (lf 18143888236565) (lf 3342685) (lf 18143888236565) (lf 18143888236565)) (node (lf 483379) (lf 6862999529118679597084) (lf 483379) (lf 483379)) (node (lf 14295916693) (lf 630578719991365640) (lf 14295916693) (lf 14295916693)) (node (lf 2056403) (lf 738675006653104154) (lf 2056403) (lf 2056403)))) (node (node (node (lf 7231862348606289805445) (lf 115457138711704186634616894) (lf 990882084149657636) (lf 7231862348606289805445)) (node (lf 53328528793625) (lf 878304192388087836) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723570860061) (lf 806225706286743560) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057693) (lf 130851011411976) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 11879440521) (lf 3293453) (lf 9445804930211334963268) (lf 11879440521)) (node (lf 8412526040113556504708) (lf 954870335466537012) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 680003) (lf 98416223453204) (lf 680003) (lf 680003)) (node (lf 141302345490653) (lf 9445804899425009385484) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 14429642887) (lf 3309885) (lf 14429642887) (lf 14429642887)) (node (lf 97318390243469) (lf 7379400274593406222360) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832738445) (lf 990899682174271556) (lf 14832738445) (lf 14832738445)) (node (lf 1024045) (lf 6051252713483388846100) (lf 1024045) (lf 1024045))) (node (node (lf 33537050976269) (lf 3359079) (lf 33537050976269) (lf 33537050976269)) (node (lf 1098979476296319140) (lf 8265096193911231774748) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12618104422856248672278) (lf 5903624711100845686792) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980582645) (lf 8781541976481743814682) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 13355901063) (lf 8658083965) (lf 8781532981377116962864) (lf 13355901063)) (node (lf 15100813471) (lf 878300893987373086) (lf 15100813471) (lf 15100813471)) (node (lf 4362592315) (lf 12013600776) (lf 4362592315) (lf 4362592315)) (node (lf 139103053717661) (lf 693631312455745548) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 1812127763) (lf 3490073) (lf 14898937936) (lf 1812127763)) (node (lf 8486285992611741450374) (lf 900827140743299136) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670170696942895236) (lf 135800021450778) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369789603) (lf 720654011073822734) (lf 15369789603) (lf 15369789603))) (node (node (lf 88520954929289) (lf 3375433) (lf 88520954929289) (lf 88520954929289)) (node (lf 131403519221927) (lf 7822131141761518780444) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040845519) (lf 120952453726259) (lf 16040845519) (lf 16040845519)) (node (lf 140203773255855) (lf 9445525680646158417940) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 990879889489084556) (lf 3391859) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1466535) (lf 9372080982320913285148) (lf 1466535) (lf 1466535)) (node (lf 16711950551) (lf 9445426594857286320136) (lf 16711950551) (lf 16711950551)) (node (lf 2089207) (lf 7305703374689027883040) (lf 2089207) (lf 2089207)))))) (node (node (node (node (node (lf 155653) (lf 13872528070710259515448) (lf 990879885126238240) (lf 155653)) (node (lf 18144022454287) (lf 3252619) (lf 18144022454287) (lf 18144022454287)) (node (lf 1368215) (lf 8412490003615593103390) (lf 1368215) (lf 1368215)) (node (lf 15101239497) (lf 8117288043145546956808) (lf 15101239497) (lf 15101239497))) (node (node (lf 9740061028098481635332) (lf 8658083937) (lf 9445624775231123537968) (lf 9740061028098481635332)) (node (lf 123708011454621) (lf 1008913529518686238) (lf 123708011454621) (lf 123708011454621)) (node (lf 4228341791) (lf 1071931486091722760) (lf 4228341791) (lf 4228341791)) (node (lf 9298167940976811278492) (lf 720652910220017676) (lf 9298167940976811278492) (lf 9298167940976811278492))) (node (node (lf 10403111059) (lf 3277083) (lf 1153052355081388112) (lf 10403111059)) (node (lf 31338833158153) (lf 1035935129564659776) (lf 31338833158153) (lf 31338833158153)) (node (lf 98530627489893313900199942) (lf 1071955127940530202) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6778806341) (lf 738668408241160206) (lf 6778806341) (lf 6778806341))) (node (node (lf 10805780629) (lf 3162443) (lf 10805780629) (lf 10805780629)) (node (lf 16040452263) (lf 9297870667660967264284) (lf 16040452263) (lf 16040452263)) (node (lf 1513262256791076936) (lf 655411) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1144045712428351662) (lf 882786896194338836) (lf 1144045712428351662) (lf 1144045712428351662)))) (node (node (node (lf 1335431) (lf 16980599003) (lf 8781641058972081029152) (lf 1335431)) (node (lf 88521357615255) (lf 3383707) (lf 88521357615255) (lf 88521357615255)) (node (lf 12416622761) (lf 8264925065921484406828) (lf 12416622761) (lf 12416622761)) (node (lf 1794139) (lf 891787497708158984) (lf 1794139) (lf 1794139))) (node (node (lf 221195) (lf 141304224751841) (lf 13288128572) (lf 221195)) (node (lf 29139809902627) (lf 878297596391964716) (lf 29139809902627) (lf 29139809902627)) (node (lf 35738356260913) (lf 990890333708189708) (lf 35738356260913) (lf 35738356260913)) (node (lf 140202833862871) (lf 792710505600253964) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 99516071190675) (lf 3375401) (lf 99516071190675) (lf 99516071190675)) (node (lf 792726454291169416) (lf 1117009268907638868) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1477220814650114056) (lf 990890335318802468) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 61029808136231) (lf 882783597659455502) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 85232590957989897410068490) (lf 3424599) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106114751783085) (lf 8412490002516081475612) (lf 106114751783085) (lf 106114751783085)) (node (lf 64327672045637) (lf 15972810803) (lf 64327672045637) (lf 64327672045637)) (node (lf 811091) (lf 120956211920916) (lf 811091) (lf 811091)))) (node (node (node (lf 4630814725) (lf 114852675792889672658288700) (lf 882795691481989156) (lf 4630814725)) (node (lf 7010483411371519295630) (lf 1008913529116033048) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16845856923) (lf 8265105214304626065460) (lf 16845856923) (lf 16845856923)) (node (lf 16846151899) (lf 990866690986868744) (lf 16846151899) (lf 16846151899))) (node (node (lf 9961593105863866925062) (lf 3547567) (lf 990899676335702084) (lf 9961593105863866925062)) (node (lf 125905692598437) (lf 900827139535339566) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197695649) (lf 12013649934) (lf 141300197695649) (lf 141300197695649)) (node (lf 53332689952801) (lf 990868890010124300) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 2080579607) (lf 3408183) (lf 2080579607) (lf 2080579607)) (node (lf 3288703013) (lf 1135032463510175844) (lf 3288703013) (lf 3288703013)) (node (lf 1794253) (lf 135804450734140) (lf 1794253) (lf 1794253)) (node (lf 16846282987) (lf 8781650056275731136526) (lf 16846282987) (lf 16846282987))) (node (node (lf 33537051025429) (lf 3342687) (lf 33537051025429) (lf 33537051025429)) (node (lf 1466531) (lf 8264979100320919928860) (lf 1466531) (lf 1466531)) (node (lf 14832803989) (lf 9445363544462503018504) (lf 14832803989) (lf 14832803989)) (node (lf 2007157) (lf 96767358402586) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4764803079) (lf 141304358887647) (lf 120957285662756) (lf 4764803079)) (node (lf 53330676293657) (lf 963877533110681628) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723839311901) (lf 806241099449761800) (lf 68723839311901) (lf 68723839311901)) (node (lf 12839492372788973043740) (lf 78074720927756) (lf 12839492372788973043740) (lf 12839492372788973043740))) (node (node (lf 11879587977) (lf 3260687) (lf 1153030364848586822) (lf 11879587977)) (node (lf 6912532515) (lf 1116999922052169780) (lf 6912532515) (lf 6912532515)) (node (lf 1859779) (lf 12013699092) (lf 1859779) (lf 1859779)) (node (lf 17248821469) (lf 666610815545278478) (lf 17248821469) (lf 17248821469))) (node (node (lf 18143619751945) (lf 3522881) (lf 18143619751945) (lf 18143619751945)) (node (lf 61026184060943) (lf 7379409281792660979736) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449747535) (lf 16577495108) (lf 7449747535) (lf 7449747535)) (node (lf 7449960495) (lf 9445453623052120358932) (lf 7449960495) (lf 7449960495))) (node (node (lf 88521223397517) (lf 3539303) (lf 88521223397517) (lf 88521223397517)) (node (lf 466967) (lf 8265105201110486532124) (lf 466967) (lf 466967)) (node (lf 14967038151) (lf 81372987424776) (lf 14967038151) (lf 14967038151)) (node (lf 16980549845) (lf 1071941381092147226) (lf 16980549845) (lf 16980549845))))) (node (node (node (node (lf 286727) (lf 17249018041) (lf 107762877497376) (lf 286727)) (node (lf 34636831121423) (lf 3449251) (lf 34636831121423) (lf 34636831121423)) (node (lf 1515577) (lf 9298185920734395400222) (lf 1515577) (lf 1515577)) (node (lf 14295834777) (lf 9445453616455050592264) (lf 14295834777) (lf 14295834777))) (node (node (lf 9740205152083657170948) (lf 70926889590849) (lf 1071953475720052784) (lf 9740205152083657170948)) (node (lf 15101075617) (lf 1135014319085289502) (lf 15101075617) (lf 15101075617)) (node (lf 8523341855) (lf 1112467182681440268) (lf 8523341855) (lf 8523341855)) (node (lf 53332690034775) (lf 87970325725196) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 46730922074131) (lf 3473695) (lf 140752253354076) (lf 46730922074131)) (node (lf 10920724715757726105608) (lf 954873085252239432) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 127008023060679) (lf 98417028759584) (lf 127008023060679) (lf 127008023060679)) (node (lf 6778560549) (lf 90169483231246) (lf 6778560549) (lf 6778560549))) (node (node (lf 10805780617) (lf 3178833) (lf 10805780617) (lf 10805780617)) (node (lf 131403384938639) (lf 6862945485923151052828) (lf 131403384938639) (lf 131403384938639)) (node (lf 6107619411) (lf 130853897093200) (lf 6107619411) (lf 6107619411)) (node (lf 909361) (lf 9445615752638705991700) (lf 909361) (lf 909361)))) (node (node (node (lf 1597603) (lf 17114816699) (lf 9445732852826087604256) (lf 1597603)) (node (lf 88521357582479) (lf 3539327) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953526425) (lf 9297969755648862617644) (lf 12953526425) (lf 12953526425)) (node (lf 6241869851) (lf 1071931485487333384) (lf 6241869851) (lf 6241869851))) (node (node (lf 1206988891270258698) (lf 1157564759124410592) (lf 130849266335804) (lf 1206988891270258698)) (node (lf 55528894308389) (lf 878307491996762156) (lf 55528894308389) (lf 55528894308389)) (node (lf 70922862567473) (lf 9395658764) (lf 70922862567473) (lf 70922862567473)) (node (lf 140202699579551) (lf 891789696731414540) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 117108525703317) (lf 3359023) (lf 117108525703317) (lf 117108525703317)) (node (lf 12550791341) (lf 1026938375871692886) (lf 12550791341) (lf 12550791341)) (node (lf 110514274869385) (lf 11006828580) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407143297191) (lf 8117459183229922230286) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 120409073901723) (lf 3473755) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953460911) (lf 7822203199355556839452) (lf 12953460911) (lf 12953460911)) (node (lf 12544308438262509879364) (lf 5239505895649074839560) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2007267) (lf 130851816718356) (lf 2007267) (lf 2007267)))) (node (node (node (lf 13221568645) (lf 1153060609606975708) (lf 882795692287361060) (lf 13221568645)) (node (lf 8191210140627843072142) (lf 1135014318682636312) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738222026781) (lf 9372062987713613070400) (lf 35738222026781) (lf 35738222026781)) (node (lf 9224371956933029675162) (lf 1152996279988125704) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 11745222791) (lf 3227913) (lf 1153029265336959044) (lf 11745222791)) (node (lf 125906229502117) (lf 1035935128356700206) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231119008) (lf 1112485874916261908) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 70925010313249) (lf 120955675049996) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 10671562903) (lf 3522871) (lf 10671562903) (lf 10671562903)) (node (lf 33538124849165) (lf 1144040762276560998) (lf 33538124849165) (lf 33538124849165)) (node (lf 1925327) (lf 130853897093180) (lf 1925327) (lf 1925327)) (node (lf 876645) (lf 6493947549655459119124) (lf 876645) (lf 876645))) (node (node (lf 51131384569883) (lf 3473761) (lf 51131384569883) (lf 51131384569883)) (node (lf 93091568025198314593337380) (lf 9371783744745506291740) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134705007206597) (lf 639585917903945736) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121131061) (lf 882790194729222170) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 9597689991) (lf 140203773386943) (lf 140748495257636) (lf 9597689991)) (node (lf 10625756967207516209176) (lf 1026927927893983260) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 68723570745373) (lf 74772159815688) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103053766813) (lf 666609714691473420) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 96767761825932) (lf 3195157) (lf 130855172161606) (lf 96767761825932)) (node (lf 11342766215) (lf 900827140340645946) (lf 11342766215) (lf 11342766215)) (node (lf 11953868501719538221060) (lf 1153002877058211860) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1153045214564941984) (lf 9445399576558056931342) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 10330320810210796666888) (lf 3227973) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11142328850567662002190) (lf 6198817663272125448220) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 5302181903) (lf 108863664291910) (lf 5302181903) (lf 5302181903)) (node (lf 61030076833839) (lf 90169885884436) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 121506572230797) (lf 3309933) (lf 121506572230797) (lf 121506572230797)) (node (lf 93696104730989123072213014) (lf 9298167905236374257692) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 122609976533143) (lf 693629113432489992) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443416757) (lf 8781650062872800903194) (lf 16443416757) (lf 16443416757))))) (node (node (node (node (lf 548883) (lf 8389615707) (lf 108862389141536) (lf 548883)) (node (lf 52228882915351) (lf 3187075) (lf 52228882915351) (lf 52228882915351)) (node (lf 8120639541) (lf 7084360464600666636328) (lf 8120639541) (lf 8120639541)) (node (lf 16711950489) (lf 738665111048454152) (lf 16711950489) (lf 16711950489))) (node (node (lf 110512261111943) (lf 8658034753) (lf 122057602613296) (lf 110512261111943)) (node (lf 6644080675) (lf 878300894658461736) (lf 6644080675) (lf 6644080675)) (node (lf 17114341567) (lf 98415686418444) (lf 17114341567) (lf 17114341567)) (node (lf 69825498701855) (lf 7305649320498383061004) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 46732801187861) (lf 3326241) (lf 140753461313646) (lf 46732801187861)) (node (lf 92919941079177) (lf 1035937878545055816) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486466154191170060422) (lf 12013797408) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 134155788370116) (lf 792711605111881742) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 1269787) (lf 3342673) (lf 1269787) (lf 1269787)) (node (lf 26941189365801) (lf 8412471988117571960860) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916691) (lf 140754065293392) (lf 14295916691) (lf 14295916691)) (node (lf 1056817) (lf 108861583835156) (lf 1056817) (lf 1056817)))) (node (node (node (lf 1409359877) (lf 8389615709) (lf 7231916400593078714404) (lf 1409359877)) (node (lf 122608365609119) (lf 878294296514854936) (lf 122608365609119) (lf 122608365609119)) (node (lf 16711622809) (lf 9371909854331165917228) (lf 16711622809) (lf 16711622809)) (node (lf 6107586587) (lf 107761266884616) (lf 6107586587) (lf 6107586587))) (node (node (lf 13758603405) (lf 1157564758855778496) (lf 15972810812) (lf 13758603405)) (node (lf 88255274378863047984037892) (lf 1008913530458210348) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 96718788228421268288241696) (lf 1071955127001006092) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9371954918371161129118) (lf 882782498147827724) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 6641530511650192507012) (lf 3522863) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 102266259734690) (lf 1144031966183538774) (lf 102266259734690) (lf 102266259734690)) (node (lf 745551) (lf 96762392371248) (lf 745551) (lf 745551)) (node (lf 1108016365720617126) (lf 9445624756539425865742) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 981886983818403986) (lf 3244381) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953460905) (lf 9150368772665060474908) (lf 12953460905) (lf 12953460905)) (node (lf 12544308438262509764628) (lf 6051162634893771505672) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2023651) (lf 87971265249306) (lf 2023651) (lf 2023651)))) (node (node (node (lf 11074183301) (lf 2089087) (lf 891802891542118436) (lf 11074183301)) (node (lf 35736342749213) (lf 878296495806578716) (lf 35736342749213) (lf 35736342749213)) (node (lf 68723570860085) (lf 630578718045208584) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718605909) (lf 122054918258696) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 10805698701) (lf 3195149) (lf 8781650085962545086532) (lf 10805698701)) (node (lf 8412526040113757855906) (lf 878304193998700596) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1597507) (lf 891811142442729492) (lf 1597507) (lf 1597507)) (node (lf 12987084341976450596896) (lf 9445732841830971326476) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 14429642899) (lf 3178813) (lf 14429642899) (lf 14429642899)) (node (lf 11879686309) (lf 5829873772398985314328) (lf 11879686309) (lf 11879686309)) (node (lf 1053962173398220994) (lf 107764152664132) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 8389484589) (lf 8191048004439824875540) (lf 8389484589) (lf 8389484589))) (node (node (lf 33537319477261) (lf 3228003) (lf 33537319477261) (lf 33537319477261)) (node (lf 134702591025301) (lf 7822320292945868685340) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 8781289765007005958152) (lf 1761367) (lf 1761367)) (node (lf 7852564565) (lf 891797393983979546) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 10134610055) (lf 9408965512754617893054) (lf 882802289357127728) (lf 10134610055)) (node (lf 10805829785) (lf 1135014318951071772) (lf 10805829785) (lf 10805829785)) (node (lf 95509714816837451367415836) (lf 990890333439754248) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 123709890863261) (lf 8781316788803793485836) (lf 123709890863261) (lf 123709890863261))) (node (node (lf 1543675923) (lf 3375385) (lf 14764703824) (lf 1543675923)) (node (lf 11745419399) (lf 1116999922454822970) (lf 11745419399) (lf 11745419399)) (node (lf 8412670172896167502018) (lf 882803943590625306) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 106993846205060452603936802) (lf 84671925010446) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 10330428900450345582600) (lf 3162439) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11879702671) (lf 6862900449926877265948) (lf 11879702671) (lf 11879702671)) (node (lf 14966972615) (lf 13289021510) (lf 14966972615) (lf 14966972615)) (node (lf 140203773485287) (lf 8191147083631627206676) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 121506572181645) (lf 3457393) (lf 121506572181645) (lf 121506572181645)) (node (lf 1515671) (lf 9371972895929856196636) (lf 1515671) (lf 1515671)) (node (lf 16711868629) (lf 8191047997842755108872) (lf 16711868629) (lf 16711868629)) (node (lf 974951) (lf 738678305187987488) (lf 974951) (lf 974951))))) (node (node (node (node (lf 1204357) (lf 8255266875) (lf 1071944679627030560) (lf 1204357)) (node (lf 52231030431759) (lf 3416479) (lf 52231030431759) (lf 52231030431759)) (node (lf 3825541145) (lf 9298113868637915480104) (lf 3825541145) (lf 3825541145)) (node (lf 1117015867253227672) (lf 8117360100739585015816) (lf 1117015867253227672) (lf 1117015867253227672))) (node (node (lf 13490266249) (lf 141304359002305) (lf 13153894460) (lf 13490266249)) (node (lf 15235063971) (lf 1008913530189774888) (lf 15235063971) (lf 15235063971)) (node (lf 12819226783) (lf 76971183071244) (lf 12819226783) (lf 12819226783)) (node (lf 105784551419033653416149022) (lf 8781388846397831544844) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 83418980840614172431630340) (lf 3178789) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716168319113) (lf 963886881576763476) (lf 101716168319113) (lf 101716168319113)) (node (lf 40136939708425) (lf 882803944261713956) (lf 40136939708425) (lf 40136939708425)) (node (lf 1099004218327990436) (lf 891790796243042318) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 85231410240267290920763402) (lf 3490133) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362477615) (lf 6641602571436743295004) (lf 4362477615) (lf 4362477615)) (node (lf 1744981) (lf 16577691740) (lf 1744981) (lf 1744981)) (node (lf 958547) (lf 999880487445594132) (lf 958547) (lf 958547)))) (node (node (node (lf 2483134469) (lf 70926889361469) (lf 8191147092427720228900) (lf 2483134469)) (node (lf 122606218076303) (lf 878307490654584856) (lf 122606218076303) (lf 122606218076303)) (node (lf 94905178124558541550665754) (lf 9298185928430976794668) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832853203) (lf 8117459179931387346952) (lf 14832853203) (lf 14832853203))) (node (node (lf 1171471) (lf 3227907) (lf 8191246189211708604484) (lf 1171471)) (node (lf 125905424130211) (lf 1135014320024813612) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115691323553) (lf 806241099852414990) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690051153) (lf 8191246158425383026700) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 7822230220957683957892) (lf 3391797) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 128655344124066) (lf 1135030264486920288) (lf 128655344124066) (lf 128655344124066)) (node (lf 745483) (lf 12013928496) (lf 745483) (lf 745483)) (node (lf 876643) (lf 1152999578523009038) (lf 876643) (lf 876643))) (node (node (lf 18143888236557) (lf 3162463) (lf 18143888236557) (lf 18143888236557)) (node (lf 417827) (lf 7084360458003596869660) (lf 417827) (lf 417827)) (node (lf 121510330785989) (lf 8117197971152999383048) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056371) (lf 8191093043734633545754) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1105927) (lf 115457138711701987074490430) (lf 999889283538616356) (lf 1105927)) (node (lf 53330676293663) (lf 864776894858919964) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738221977645) (lf 693629112828510216) (lf 35738221977645) (lf 35738221977645)) (node (lf 68725718556701) (lf 140746616209416) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 11879587983) (lf 3326221) (lf 990900775847329862) (lf 11879587983)) (node (lf 8412526040113757855876) (lf 963877534721294388) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 811075) (lf 81371847065620) (lf 811075) (lf 811075)) (node (lf 123710025212065) (lf 6051198666989325418510) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 7895918115861830975622) (lf 3350935) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 96768634421388) (lf 9297861658262689251352) (lf 96768634421388) (lf 96768634421388)) (node (lf 120960037978252) (lf 999906881429028932) (lf 120960037978252) (lf 120960037978252)) (node (lf 1639378441198141484) (lf 720657309608706068) (lf 1639378441198141484) (lf 1639378441198141484))) (node (node (lf 51129237020685) (lf 3408231) (lf 51129237020685) (lf 51129237020685)) (node (lf 1098979476296319124) (lf 8412670146501176623132) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12618104419007622332438) (lf 6493920521460625080328) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712114405) (lf 9445624763136495632410) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 13356032135) (lf 70927023841377) (lf 891809488611885104) (lf 13356032135)) (node (lf 10805813401) (lf 878307491057238046) (lf 10805813401) (lf 10805813401)) (node (lf 4362592303) (lf 9127780360) (lf 4362592303) (lf 4362592303)) (node (lf 139103053652125) (lf 693631313797922828) (lf 139103053652125) (lf 139103053652125))) (node (node (lf 5570256915) (lf 3522841) (lf 1071978764487606352) (lf 5570256915)) (node (lf 1384489) (lf 954870336271843392) (lf 1384489) (lf 1384489)) (node (lf 8412670172895966150788) (lf 990890334647713818) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772475619) (lf 87970459942926) (lf 15772475619) (lf 15772475619))) (node (node (lf 10805780631) (lf 3408201) (lf 10805780631) (lf 10805780631)) (node (lf 105015240155279) (lf 7895918118056491204636) (lf 105015240155279) (lf 105015240155279)) (node (lf 14966972559) (lf 120958292295760) (lf 14966972559) (lf 14966972559)) (node (lf 1144045712696983758) (lf 891794094777925652) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 990878240020267148) (lf 3424627) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1466519) (lf 8412471989217083588638) (lf 1466519) (lf 1466519)) (node (lf 15101255833) (lf 720650711196762120) (lf 15101255833) (lf 15101255833)) (node (lf 2023655) (lf 792721500716531744) (lf 2023655) (lf 2023655)))))) (node (node (node (node (node (lf 286725) (lf 1693419988264583224) (lf 10737909792) (lf 286725)) (node (lf 52229017165851) (lf 3375481) (lf 52229017165851) (lf 52229017165851)) (node (lf 2023591) (lf 8486276979910565527582) (lf 2023591) (lf 2023591)) (node (lf 16711950549) (lf 8191075019440519381000) (lf 16711950549) (lf 16711950549))) (node (node (lf 9740205143286557491204) (lf 8658083905) (lf 990888681219424304) (lf 9740205143286557491204)) (node (lf 12953329817) (lf 1026927928028200990) (lf 12953329817) (lf 12953329817)) (node (lf 8523341883) (lf 1152996279987888136) (lf 8523341883) (lf 8523341883)) (node (lf 9298154428528259072156) (lf 720652911562194956) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 14161240211) (lf 3293467) (lf 122060555403356) (lf 14161240211)) (node (lf 31339370061833) (lf 1116999922857476160) (lf 31339370061833) (lf 31339370061833)) (node (lf 98531217785703672605851654) (lf 1153006175592538138) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778806309) (lf 7231862345302922264590) (lf 6778806309) (lf 6778806309))) (node (node (lf 101715094446217) (lf 3195211) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819226767) (lf 9371657643955939688476) (lf 12819226767) (lf 12819226767)) (node (lf 5839167571) (lf 1466448) (lf 5839167571) (lf 5839167571)) (node (lf 9372022478413690945710) (lf 8117450179329202356244) (lf 9372022478413690945710) (lf 9372022478413690945710)))) (node (node (node (lf 1597575) (lf 16980598971) (lf 9445723845626832846880) (lf 1597575)) (node (lf 88521357615247) (lf 3441023) (lf 88521357615247) (lf 88521357615247)) (node (lf 12416622745) (lf 6862999537914772619308) (lf 12416622745) (lf 12416622745)) (node (lf 6376104027) (lf 990866690986704904) (lf 6376104027) (lf 6376104027))) (node (node (lf 1155085) (lf 141304224751809) (lf 1071965570347876412) (lf 1155085)) (node (lf 55528088969251) (lf 878300894926897196) (lf 55528088969251) (lf 55528088969251)) (node (lf 35738356260897) (lf 1112510063635562508) (lf 35738356260897) (lf 35738356260897)) (node (lf 123710025162911) (lf 8117360102938608271372) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 99516339626131) (lf 3424553) (lf 99516339626131) (lf 99516339626131)) (node (lf 828759099802173576) (lf 1135023667417153620) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1477224663142154248) (lf 999897534573559844) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 13208400242012121219110) (lf 107761669537806) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 102815008792731) (lf 3473751) (lf 102815008792731) (lf 102815008792731)) (node (lf 11879702701) (lf 9297933718055750565916) (lf 11879702701) (lf 11879702701)) (node (lf 51132995510293) (lf 15973376110) (lf 51132995510293) (lf 51132995510293)) (node (lf 111830139851395718072385586) (lf 9445723839029763080212) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 9463472261) (lf 141304224768221) (lf 891802890870947876) (lf 9463472261)) (node (lf 8191075032088930599054) (lf 1026927927625547800) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1126004372998078618) (lf 9298167925027583557696) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14967070875) (lf 999873890375827464) (lf 14967070875) (lf 14967070875))) (node (node (lf 9961593105864873598986) (lf 3383707) (lf 999906875724660804) (lf 9961593105864873598986)) (node (lf 125906229469349) (lf 954870335063883822) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197630113) (lf 16577052686) (lf 141300197630113) (lf 141300197630113)) (node (lf 70925010329633) (lf 999876089399083020) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 5838675991) (lf 3424567) (lf 5838675991) (lf 5838675991)) (node (lf 33538393350157) (lf 1144039662764933220) (lf 33538393350157) (lf 33538393350157)) (node (lf 1925325) (lf 122057803939900) (lf 1925325) (lf 1925325)) (node (lf 1958123) (lf 130851414065166) (lf 1958123) (lf 1958123))) (node (node (lf 51129237069845) (lf 3375457) (lf 51129237069845) (lf 51129237069845)) (node (lf 1466515) (lf 8412553052910864777244) (lf 1466515) (lf 1466515)) (node (lf 16443416773) (lf 5460875831733246869512) (lf 16443416773) (lf 16443416773)) (node (lf 8389599349) (lf 990876586591354906) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1543626759) (lf 141304358887615) (lf 8781641061171104284708) (lf 1543626759)) (node (lf 10625612834976808796184) (lf 1008892084880637963) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 33538661785629) (lf 98415417982984) (lf 33538661785629) (lf 33538661785629)) (node (lf 12839492374438441811996) (lf 8781289767206029213708) (lf 12839492374438441811996) (lf 12839492374438441811996))) (node (node (lf 792721504878035080) (lf 3293455) (lf 120959567364166) (lf 792721504878035080)) (node (lf 6912598055) (lf 1135014320561684532) (lf 6912598055) (lf 6912598055)) (node (lf 1613893) (lf 1071955127537877012) (lf 1613893) (lf 1613893)) (node (lf 15101304993) (lf 8191020979543525720078) (lf 15101304993) (lf 15101304993))) (node (node (lf 31338296188949) (lf 3547567) (lf 31338296188949) (lf 31338296188949)) (node (lf 61026049777679) (lf 9150395792063801491480) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465167) (lf 1071964475467087940) (lf 5436465167) (lf 5436465167)) (node (lf 8523735143) (lf 6493992585651732906004) (lf 8523735143) (lf 8523735143))) (node (node (lf 121506840682651) (lf 3178861) (lf 121506840682651) (lf 121506840682651)) (node (lf 516135) (lf 9371909845535072895004) (lf 516135) (lf 516135)) (node (lf 14967038103) (lf 8781316786604770230280) (lf 14967038103) (lf 14967038103)) (node (lf 16980549813) (lf 120956614574106) (lf 16980549813) (lf 16980549813))))) (node (node (node (node (lf 548871) (lf 1153058410315284664) (lf 8781532972581023940640) (lf 548871)) (node (lf 52229017165839) (lf 3473785) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362543157) (lf 8412490009113151242280) (lf 4362543157) (lf 4362543157)) (node (lf 16711852185) (lf 6493992579054663139336) (lf 16711852185) (lf 16711852185))) (node (node (lf 10268778631) (lf 8658067553) (lf 8191345257408394657840) (lf 10268778631)) (node (lf 8265006124671624773784) (lf 1144021518340046878) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12953575611) (lf 806225706555179020) (lf 12953575611) (lf 12953575611)) (node (lf 53332690034719) (lf 8781370831999322030092) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 29139004497941) (lf 3178785) (lf 9445804943405474496604) (lf 29139004497941)) (node (lf 10920724719606218145800) (lf 963880284506996808) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8486466157489772093634) (lf 135800424103968) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13134604253569890156580) (lf 8781388847497343172622) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 12416458905) (lf 3211601) (lf 12416458905) (lf 12416458905)) (node (lf 131404458745999) (lf 7379454319987958022172) (lf 131404458745999) (lf 131404458745999)) (node (lf 102157552558725185994768402) (lf 135805658841168) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8657952849) (lf 891794095449096212) (lf 8657952849) (lf 8657952849)))) (node (node (node (lf 873787397950718084) (lf 16846119099) (lf 130852622024736) (lf 873787397950718084)) (node (lf 122606352326807) (lf 138551552344075) (lf 122606352326807) (lf 122606352326807)) (node (lf 16711688377) (lf 7084387488397454164012) (lf 16711688377) (lf 16711688377)) (node (lf 6376087635) (lf 882780299124572168) (lf 6376087635) (lf 6376087635))) (node (node (lf 9887652997285959254020) (lf 1157564759124410560) (lf 140746078945340) (lf 9887652997285959254020)) (node (lf 55528894341157) (lf 900827139401121836) (lf 55528894341157) (lf 55528894341157)) (node (lf 70922862567457) (lf 12013633548) (lf 70922862567457) (lf 70922862567457)) (node (lf 9371954918371161194702) (lf 990868890009960460) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 99516071190661) (lf 3408175) (lf 99516071190661) (lf 99516071190661)) (node (lf 12550774947) (lf 1035945575126450262) (lf 12550774947) (lf 12550774947)) (node (lf 13490512009) (lf 16577232932) (lf 13490512009) (lf 13490512009)) (node (lf 1108016365720846534) (lf 8191246159524894654478) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 837756402579759250) (lf 3539291) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106114751766697) (lf 7895990175650529263644) (lf 106114751766697) (lf 106114751766697)) (node (lf 12544200348022960848916) (lf 5460866824533992112136) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2007251) (lf 720660606801412122) (lf 2007251) (lf 2007251)))) (node (node (node (lf 10000375941) (lf 140754468946140) (lf 8191237164420267802660) (lf 10000375941)) (node (lf 8191210140077751713934) (lf 1144021517937393688) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723839311931) (lf 9372081002112122585152) (lf 68723839311931) (lf 68723839311931)) (node (lf 1810525) (lf 120955406614536) (lf 1810525) (lf 1810525))) (node (node (lf 11745353871) (lf 3260681) (lf 120959433146436) (lf 11745353871)) (node (lf 125905692565637) (lf 1116999921649516590) (lf 125905692565637) (lf 125905692565637)) (node (lf 1153027620231053472) (lf 98416223289364) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 70925010214945) (lf 9445723834631716569100) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 10268893319) (lf 3359035) (lf 10268893319) (lf 10268893319)) (node (lf 4094009381) (lf 1135043458626453624) (lf 4094009381) (lf 4094009381)) (node (lf 1794243) (lf 891820490371940420) (lf 1794243) (lf 1794243)) (node (lf 1024107) (lf 693635710502256660) (lf 1024107) (lf 1024107))) (node (node (lf 18143888187405) (lf 3490145) (lf 18143888187405) (lf 18143888187405)) (node (lf 93091568025198314593337364) (lf 7379562406379015110684) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330671253) (lf 7231763262812585050120) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389566565) (lf 107762474844186) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 10134560903) (lf 9445881521099734106302) (lf 9445804912619148918820) (lf 10134560903)) (node (lf 88521357631641) (lf 1035935127148740636) (lf 88521357631641) (lf 88521357631641)) (node (lf 95507501207548606221221916) (lf 98415418146824) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 139103322218709) (lf 666609716033650700) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 96767761825928) (lf 3227925) (lf 140750776959046) (lf 96767761825928)) (node (lf 15503532199) (lf 954870335869190202) (lf 15503532199) (lf 15503532199)) (node (lf 11953940559313576148996) (lf 806234503587856410) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6913040483) (lf 6051225688587089690638) (lf 6913040483) (lf 6913040483))) (node (node (lf 10330428900450345598996) (lf 3260741) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 91277957943850287122137102) (lf 6346391615862070296604) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7449862223) (lf 135802974240838) (lf 7449862223) (lf 7449862223)) (node (lf 69826438324271) (lf 7231916391796985692180) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 88521223348365) (lf 3285391) (lf 88521223348365) (lf 88521223348365)) (node (lf 1515699) (lf 9371954881531346681884) (lf 1515699) (lf 1515699)) (node (lf 9076798001593970114710) (lf 7305604282303086018568) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298276040562678857908) (lf 130852219371546) (lf 9298276040562678857908) (lf 9298276040562678857908))))) (node (node (node (node (lf 548899) (lf 8389615675) (lf 990879885126402080) (lf 548899)) (node (lf 34636696870927) (lf 3219847) (lf 34636696870927) (lf 34636696870927)) (node (lf 4362543145) (lf 9298023796645367906344) (lf 4362543145) (lf 4362543145)) (node (lf 16711753881) (lf 90169080578056) (lf 16711753881) (lf 16711753881))) (node (node (lf 13490004101) (lf 8657838145) (lf 130853695766576) (lf 13490004101)) (node (lf 10699552943005363372067) (lf 878307491728326696) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 12819325103) (lf 135799081762828) (lf 12819325103) (lf 12819325103)) (node (lf 52232909938719) (lf 738667310071709708) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 83417800140907063963435012) (lf 3391779) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 97318121824393) (lf 1117002671837872200) (lf 97318121824393) (lf 97318121824393)) (node (lf 8486466157489704943750) (lf 10738393120) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 134155788370084) (lf 8191147080333092323342) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 32437673631771) (lf 3342675) (lf 32437673631771) (lf 32437673631771)) (node (lf 3288719405) (lf 9150341751067296202780) (lf 3288719405) (lf 3288719405)) (node (lf 14698602707) (lf 999920075568562268) (lf 14698602707) (lf 14698602707)) (node (lf 663601) (lf 8781541973183208931348) (lf 663601) (lf 663601)))) (node (node (node (lf 2483101701) (lf 8389615677) (lf 7305703376888051138596) (lf 2483101701)) (node (lf 87421577519247) (lf 878296495538143256) (lf 87421577519247) (lf 87421577519247)) (node (lf 1531963) (lf 8412724198492798189612) (lf 1531963) (lf 1531963)) (node (lf 8255135771) (lf 8781532959386884407304) (lf 8255135771) (lf 8255135771))) (node (node (lf 13758734477) (lf 1157563659344150720) (lf 17180917820) (lf 13758734477)) (node (lf 88255274414894044026257412) (lf 1026927928967725100) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 96718788228421268288176160) (lf 1071933685114978316) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 9371954918370892693662) (lf 107761535320076) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 7822122132367603810436) (lf 3211569) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 128654538801314) (lf 1026943873429831776) (lf 128654538801314) (lf 128654538801314)) (node (lf 876623) (lf 98418102501424) (lf 876623) (lf 876623)) (node (lf 9076870067985174806694) (lf 990869989521752078) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 981886983952621714) (lf 3277149) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 864788446912544936) (lf 9297942725255005323292) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14832804051) (lf 630578718649188360) (lf 14832804051) (lf 14832804051)) (node (lf 2023603) (lf 9445453626350655242266) (lf 2023603) (lf 2023603)))) (node (node (node (lf 13221666949) (lf 70927023726687) (lf 108862657576996) (lf 13221666949)) (node (lf 53328528793629) (lf 878297595318222876) (lf 53328528793629) (lf 53328528793629)) (node (lf 33539064438813) (lf 806221308240166920) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725987057749) (lf 8781650052977196253192) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 11879440525) (lf 3244301) (lf 130855037943876) (lf 11879440525)) (node (lf 8412490009117514285188) (lf 878307492533633076) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 565315) (lf 891794098066341908) (lf 565315) (lf 565315)) (node (lf 12987084341976316379168) (lf 130851279847436) (lf 12987084341976316379168) (lf 12987084341976316379168))) (node (node (lf 10671546503) (lf 3195197) (lf 10671546503) (lf 10671546503)) (node (lf 11879686285) (lf 6346382606463792283672) (lf 11879686285) (lf 11879686285)) (node (lf 14832738501) (lf 107760126132292) (lf 14832738501) (lf 14832738501)) (node (lf 1024101) (lf 84672327663636) (lf 1024101) (lf 1024101))) (node (node (lf 51129505521677) (lf 3342691) (lf 51129505521677) (lf 51129505521677)) (node (lf 134702322458773) (lf 8265042150715703230492) (lf 134702322458773) (lf 134702322458773)) (node (lf 52232641470535) (lf 9445372551661757775880) (lf 52232641470535) (lf 52232641470535)) (node (lf 7852564533) (lf 8191246166121964421146) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 11208351879) (lf 2105473) (lf 8191237171017337569328) (lf 11208351879)) (node (lf 106113677910169) (lf 1144021518205829148) (lf 106113677910169) (lf 106113677910169)) (node (lf 95509714830349899516968988) (lf 999897532694511624) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 139103322218653) (lf 9445399575458545303564) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 1812111379) (lf 3408153) (lf 1071977664975962192) (lf 1812111379)) (node (lf 15503581351) (lf 1135014320964337722) (lf 15503581351) (lf 15503581351)) (node (lf 7822338331541218279556) (lf 891811142845382682) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504023779) (lf 9445426598155821203470) (lf 15504023779) (lf 15504023779))) (node (node (lf 84122774184073) (lf 3211591) (lf 84122774184073) (lf 84122774184073)) (node (lf 16040468655) (lf 7084261378811794538524) (lf 16040468655) (lf 16040468655)) (node (lf 16040714439) (lf 16577511494) (lf 16040714439) (lf 16040714439)) (node (lf 140203773485231) (lf 96766955749396) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 720662262378037388) (lf 3482023) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 2023609) (lf 9298275991627431346204) (lf 2023609) (lf 2023609)) (node (lf 14430150809) (lf 84671522357256) (lf 14430150809) (lf 14430150809)) (node (lf 974935) (lf 8191093047033168429088) (lf 974935) (lf 974935))))) (node (node (node (node (lf 1335429) (lf 8255135803) (lf 1153009474127659040) (lf 1335429)) (node (lf 86440483642843358226989070) (lf 3441021) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 8120639529) (lf 8412724196293774934056) (lf 8120639529) (lf 8120639529)) (node (lf 1117010369560772760) (lf 8191147077034557440008) (lf 1117010369560772760) (lf 1117010369560772760))) (node (node (lf 7379454317793297612932) (lf 141304358969569) (lf 1071964470836232252) (lf 7379454317793297612932)) (node (lf 1368227) (lf 1026927928699289640) (lf 1368227) (lf 1368227)) (node (lf 17114325167) (lf 98415686582284) (lf 17114325167) (lf 17114325167)) (node (lf 105785658228184424664186910) (lf 9445471633052583362572) (lf 105785658228184424664186910) (lf 105785658228184424664186910))) (node (node (lf 83418980840616371454885892) (lf 3195173) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 101716705222793) (lf 1008922877850550356) (lf 101716705222793) (lf 101716705222793)) (node (lf 44535120453641) (lf 891811143516471332) (lf 44535120453641) (lf 44535120453641)) (node (lf 134155788124324) (lf 9529950222) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 85232590831888008332066826) (lf 3539285) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362477613) (lf 7084324429206577840156) (lf 4362477613) (lf 4362477613)) (node (lf 51132995625029) (lf 14899634270) (lf 51132995625029) (lf 51132995625029)) (node (lf 1007715) (lf 9932767252) (lf 1007715) (lf 1007715)))) (node (node (node (lf 4630618117) (lf 8389566557) (lf 96768029491236) (lf 4630618117)) (node (lf 122608365592731) (lf 900827138058944536) (lf 122608365592731) (lf 122608365592731)) (node (lf 11585104750433446281242) (lf 9150620983040286703660) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 16846135515) (lf 8191246156226359771144) (lf 16846135515) (lf 16846135515))) (node (node (lf 25840603750407) (lf 3252619) (lf 108864805060676) (lf 25840603750407)) (node (lf 99517413499043) (lf 1144021519279570988) (lf 99517413499043) (lf 99517413499043)) (node (lf 141300197744817) (lf 135799215980558) (lf 141300197744817) (lf 141300197744817)) (node (lf 70925010329693) (lf 108861046964236) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 7822230220957885309060) (lf 3506485) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1417261) (lf 1144037463741677664) (lf 1417261) (lf 1417261)) (node (lf 12175328519692063621130) (lf 16577331248) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1007723) (lf 120955809267726) (lf 1007723) (lf 1007723))) (node (node (lf 33537319477275) (lf 3211615) (lf 33537319477275) (lf 33537319477275)) (node (lf 417811) (lf 8264952078723155656732) (lf 417811) (lf 417811)) (node (lf 121510330785941) (lf 8190984947447971807240) (lf 121510330785941) (lf 121510330785941)) (node (lf 1859795) (lf 90170288537626) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1006706695) (lf 141304358985967) (lf 11006509092) (lf 1006706695)) (node (lf 35736342732825) (lf 878307490923020316) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738221977629) (lf 806229004821676040) (lf 35738221977629) (lf 35738221977629)) (node (lf 12839492374438441861204) (lf 9445804897225986129928) (lf 12839492374438441861204) (lf 12839492374438441861204))) (node (node (lf 10805682313) (lf 3162383) (lf 999907975236288582) (lf 10805682313)) (node (lf 1368103) (lf 1008913530995081268) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 135799618797588) (lf 1614019) (lf 1614019)) (node (lf 17248821471) (lf 6493920524759159963662) (lf 17248821471) (lf 17248821471))) (node (node (lf 1253401) (lf 3375425) (lf 1253401) (lf 1253401)) (node (lf 1433647) (lf 6346391613663047041048) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 13153894451) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 8191075026037589147668) (lf 1957999) (lf 1957999))) (node (node (lf 51131384569877) (lf 3424615) (lf 51131384569877) (lf 51131384569877)) (node (lf 9002839869819446395028) (lf 9150539909450900865052) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104422856248573974) (lf 666607515668217864) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712114389) (lf 990876586591518746) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 7305658333200028598407) (lf 8658083961) (lf 8117459201921619902512) (lf 7305658333200028598407)) (node (lf 106113677893785) (lf 900827138461597726) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362592287) (lf 16577003528) (lf 4362592287) (lf 4362592287)) (node (lf 9298167940976811344076) (lf 8117261023746805940236) (lf 9298167940976811344076) (lf 9298167940976811344076))) (node (node (lf 10134659219) (lf 3162395) (lf 1153043558988234832) (lf 10134659219)) (node (lf 22542605918217) (lf 963877535526600768) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630279) (lf 999897533902471194) (lf 1630279) (lf 1630279)) (node (lf 15504007331) (lf 8781370833098833657870) (lf 15504007331) (lf 15504007331))) (node (node (lf 10268893321) (lf 3424585) (lf 10268893321) (lf 10268893321)) (node (lf 131404458762415) (lf 8264852999531353325596) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040714383) (lf 120954265763920) (lf 16040714383) (lf 16040714383)) (node (lf 1144045712696983726) (lf 990873288056471572) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 990879889489035404) (lf 3473779) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1564839) (lf 6641602572536254922782) (lf 1564839) (lf 1564839)) (node (lf 16711868617) (lf 7231844327605877866504) (lf 16711868617) (lf 16711868617)) (node (lf 2023639) (lf 96767761055776) (lf 2023639) (lf 2023639)))))))
set_option maxRecDepth 524288 in
private def p41390 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcf2928c6e324a14ae643686b4a56f1eb43dc8850a56b21943c152b394a209e452f52b18fb62142947c051251d4abe27287c2a55b1d1c95452ab8c764a1a954c35923114a9e14d8334a54b0a6c1694957942e255a951c42d09914a8635f8662a53f0f2415c529d8856132a94dc3d30275481629c853524094a660129270a52f154c19e529580a24a1614d9284a527191c0db48dd92ba2372948c5c10d014a3e1ac80ba922727bc48952578e8e0cf492b8338a51b285c4d9528b8e8e1e0a944c5c50d014a1e3a38554a50b0d6416952838dbe1ad2940c0d124ff01b4078527d8c76219436d86b4a4f70e2c3a39188a4f31f94425527783b2198a4d0c149134149d60808852a4e710dc938c747067949be080926d8c8e06c2935c0b3186549a601980aaa4cf1ffc3fd86b8a4cb15142a092638ffe1fec3575261853600ba92fc7fb101a469292ec2332475496e0198088a4b306f491780f723fd24164f78904a4af0a6c1ae525585360cf2929c5e50d5d494643286b4a49f013404f524d80e614b4289524b901a1882924c29b05ad491e2e48136a48b06142e4810100ae04da921c4c1098a102a920c543247f0f1c1e2802ea47b0e243c1523b8716034291cc56321a524e64e18938a46f089c0d8523584661ac2919c9951376161429a8660a3f700fc8fd523180ae155c2e784f6a45f028401d81cf015148b611682310815445e171911693db270c4f6522b8ab202ea35bc05909f51ace35b854b0d6546863fd849b234121c63fd8870a453209c4255227809a14c427d522588660c9a911c8130fe621ec3b58858a4430f04095842707b9237e46f8a151191487e1fa83f1049d487636e86849317262c29f521b92d6263a90cc03f242f02ac90ac585242723744ae8994a423125426551d58156235c04488cd940a2332511d1d5144527a650b89e8887b25841e741978776065c21e520f87ea0fc4122520d92be482e5128a22901f1fe4219880ea41318cc10c819ea40f0a14267520581ee067a901d1f901554806470896b942e25aa8ffc19f23fb450446951fb815213b48fcc8dd12ba25ca8fbc979140a238a8fac7f5222d47ce08983ce929f28944a751f1a116420c28d9078a3df109419351ed85de1cca8f5d1bf079d47a63fc880ea3371fe48cd51e78bca1ac28f2c18d051d478e2db87c2893f127c3c051e1831204ea7bfc1151efd26863f887cb0252201c8ea89a0a2970c241f6914b124924ce11083ed1266242a8efc1e11f0147760ef8e7e92830b848e348c5918a25021e7c3b9079d476e50e899aa3b3472c0b851d78782108c3f383dca3471ff48d151d5944a281a47cc8f902dd471e20f87f1238d24a64fb8928a3a7045432c81971ea547464b18a0b941a282a8e7d03f20920d1c74d51cd82e6472e4618a1087c30f041f051c99042212a8e3c30f100e471649489f7141d470e1e0842307b9470620f87f107721f341548807079a46fe49e8a08a37b1284122424b8b8a04f2123c2470802092a8ddc269237323548dbca1712213d3e7a781cb1efd25964628964a36b125426851b391f205ca8d8c9a713c327dc4f051af8cae433a8d6c7f90fba468c1f9880ea3571fe43f08429101d27e650e88f6918f231c4fc87a6a353462c47a51a7927a23da8d2c3f307e221bc3dc8730a3471bdc399496192c224f650e893ca34320b44384943918e250c1f6519f92c6249e506892693b728944ed519d82de0fb48a588f491f323e45068962a3371f6c40749f593ee27d28ccc7bd0815465e41087c2a32b063404f51938a3631aa47dc15d0815230e46188faa3230f0c3fd882d0f850f6e1e083da87bf0f041ef518f8312027a21dc3bb087546364ed8a251249462e51289a0a3130a6c19b518792de23c64f788f090a719040d843d987820f62427c8530f56213a60ac41b082a30528c2c7e310a2460e3dc8716a3031f94428471f88fa12e41f6914b12bd1c663fe82f30dfe1cc2269c7190f5a1c7a267c4d307e2133a8bfc22b22fb04040d8517b8fd21c528bcc8a3092a21c28bbc431064d12fe26184bf081545d62f28510a2e727ac4b6ca0512d9177e3fb85dea25f014c8974933941a251a289c4e10a250dbe3f9848b10ba0dbc51489f712650ca61778734864b0c941f98328a2e30bdc37b8730a2df0ddc3c048bf8156235c45f896d09dd45b621184cca2d723648b4c9ef136d459e26b870d09dd459626b870d008a13ba8b1c2f305e21e028b0c2a10f85457e02284d709de0adc8aec9711247270c491515b8c861f0a8acc365229d455e3238554a27700f489d80aaa2ab210c3ae40ab814202aa8a9c045060614748a8c0650111453e05180c49347176c3d389a3229b28744fd4975942a25d28a5ca25128545260b28268a28f01ac062514591a6450e50a88dea283285447f513f9202285c470513d93da270c46d513b856a44e646b8921940a24824e7c9d1139d04a62c385da8247048c094802ea26f15ec3c251358ffa0bbc2055133893620b422351318afe0342164c2bd059200ba897c55909f144b623f825d097144ae3fd877922530bdc39b51278ed20b9c1b5512585de1cc2891c5ef02a2188a890c0b304fa07fa88fc3b101660d7288ec40f07720abc22e83cca23701ec28b5119881e112425951178dde1c9a401c7f110052d9e207841916cd30fe3f887f5187d) (ReplayFast.packedGroup 6 0x14124eac47b223102a605080a8815b028405640af814202ba4c4c9891f5d27462bf92da931315844fc49678af649f248bc967122d254e4b38952926b259c49a492b92ce24aa47ec96711f9257650689889233283448c48c192ba2302484c95d121123ce4ae88f291d325744744949942e252200cca170031247e50b891e935327444d4499d93a226724c1c9d113050a5e4fb8296938727dc4ec498193ee26024deca1d13f522ee50e88ba935f287450d492d944a24b24adc9c312b526165028984917b281445e4979940a25e24a3ca15128d22e650a88b8935b28544de47a794061e9a4cbca010f4d26264fe87a6930f27fc3d346f593ae1bd24c2c9d50de918e64d78638929726b431c458f932e163a29fc9890a7d25264c3853e928f261429f43ed92960fb248dc94907d924664a383ec852f246414b491792360a5a45dc917052d006645d80189183230400c48bd917a006245cc8b90031451e2b680a3228d489e02684f8a447137c91351ed8916488a8bcc7fd23d91ade26f86b6a2e31fec8bc4c15883e3052894c7fd22e10ca63fe83288a2f138428b450f89c2143a88dc4e122352d9e20d8b6690eb1fec43a486f8ff621ba2cdc4e30b3513de26f84f690e71fec4394109878e04221eec3c107b91cce3fe8732a23b1ff489447378ffa1cda397c7fd0e5d1f5e3eb911ca24b1ff489247318ffa1cc239ac7fd0e69145627085148a231384288470189ca1c0227ac4df09e913f626f84fc89f7137c27d44f989be13e22f7c7ff0bdd173626f85cca25f137c91849ef89be44ba4e0c9ef138147fe05081c301ee47fc057535180520cbc0da534f86aa46220c1c40b03060f4c09a534d92d6232a9a5c35505ad4d2616987eb2385173602c85570b9a1c4c27e53478dce4a429a2c5770aa93ec631f8fb0a68713842959230a683012c93052918aae4a4299fc57523cd4cf62a0854b0d0127c64e189f0a6770d5416a533989be170427e52358afa18ec36e9234a66f15fc99ac3810f014cc6026855709be170429884f6a65b015416b40c580d6028c26c88cb11c225dc043808901860314282814709120b84993532b807e0d4438688bea653209c19d407180de01c42055327a4b6021c20e914aa6430fb44a38a0d12620daa97ec57b0c761b74358518da31a0c228a6c59d229923464ae88d0a29b17540af861aa15f079c42950ad8fc6212a854c4df0aae170402c84f6a1431d1c1bb8336928b210c331455f80ca496a29cc5390f2e157c850856b215a1e548578569266242a216ec3ed0f4e45344a242d585ba007c16a52f78fc6214297ac4c925e3108c2168134a58708dc2054fb18c7a1f0a29cc5390f2e4bc43cb90e09f5f4b0c2b4856b21f925664ac81d525e9256674381c91f6125361f68967129914e61c9853926424bdc11980d51f5e213c99385610ad64cd497e932d10860d249949337260a10dc239895913de2364056932aa66f2e9c1408c32a65315842569102a56322cc95888b4a5ef4c841c9855f1f5e4c9c2b0856b26524cb42558349266a210c0ec84cf109e30cc97b80b317a54cd63ca90f8a5ef133c97b823d03f62e7c9829333a2664b6a7d7c55f1f5e4cc643292da9203285c48052ef86b249ea95dd2bb039a07647d852bba02e06fc7ef5005885613227d7d0051f5d4a0e3a492baa36f09b44d9d1b7136526de97789b69f5f157c7d7886526624a0c2af80cf25154cc62af855307161e0a997c35f05fa0e8a996c79522094cae3ca8ecaa6531e5480f5321a6424cac2b0879522054c86990855f26514cae990855f264e4ca63a39324a64f1e543cb90e4a64b219493e9323819e1e0a990cfaf200b15842b591009f5f1e343cb90e29d0b3ebc7428e7b03823aba7d7cfaf037a075c7e34fafa00a072c7d7531f9196235650b88d4a63b0b14192531b8b3a188a98cc4b1216d44ce1e19132a62f26dc4f7896e90e320ac4384387870e102a987c867071e1e0a73fc493261e0932223c3c30932111a73cce7903aa06fc0ec8e7e9d130e2c8984e799d1207840e68e789d133a240e48fb2a62b1b3433153138786111a988c38b0e8e0cda987c3f509913d0641d88431e814c364898266a6170d6414d833a93bf28344ef53098e8e0ce297ec1b925fa3b140e681df1cfa49bc73752fd837207240ed81e125f94c1e2c887c2a5131b64944530586ba4c0e1c593018e8e49524fdc9fb0f4d49ae9358bd2a5ff013c0f4810102794bf67ef926f1f354bee01181b6a5f3009416b52cd87161d1c96652f787164a02914c7e724514bd60df8e7ca5e74b8c3e152f18ad243ea977c9ef119d4bb611e926e8b7b155c2de48ed9196023650b88ec81170234000808aa5d7100426452e9a1d215c479845bd89be16f433f52e7894221c24e5c7ef0f8516f62e685bd25ad25fe29389cb141a25fa477ca0511dd23fe47f8a1512d1269650689a4a5cb0a6c16c52e389ca1d242aa52e18e961d243e152df84ce4b7647f8a15121d4b6e1c5928aa5b32194941521d8c76487248ac95d12294b5e9698554a5ab0e2c3c352d38e8a1d0c3e152d184664942967c4ab04d54b3619e802501a14b2e1808088a593108c26452c787a6102a962c56321d14b0e4fc90e30ade437a4fcc5650ac643aa4cdc9f913354b0607b8116a39318ec93e91c90d694afe0af8136a57b191c0d952bb8542)) (q (ReplayFast.packedGroup 6 0x21c0a389a2a9931b049dc8269298f167495f54c58d76188a4d1c4ed09de141428385a50dde268a944c63b03ea4a22a61c2cd07b551e62e49478a9831a742ea8510a5af15dc96b54bfa97213b2a5ec07309c214bc4eb51598ae64562a5dc5a727aa52e698b93b8a96f20e43668666a96b105440254b38dfa145aa58c5e50e62145aa57c96f12e623c446894aba9560462a4ec04300ca1474a4e54ad8d0a1a043f288230f8552ae0058086a953167427654a781ee517aa52c82d093621ba4cbc9cf132d528e28c89d6a943080493e549f80be010ca4ed421269a4f52a4dc49903694f5602193d4a93326b434e54978e964eeaa4ac07d0e62143aa49c20f0d8250faa48c7432775523e38182b6a91b45a429f548ba77250cca44c8e91375521e3a58554a90b0804063548386ae03baa40c05f286d51fe01a805f2842232c4648901228650daa3ec20524f951ee2e094798a5613daa3bc559251d51d61ab80baa8e71b6433f5471832205fc205546f8fc61c5aa36c56f128d51ae21383dca8d323cc4dd438789d22c0a1c1c383070d4ee636093b8a8cf07aca32c1010369518e46588d525b551860798013027a0f2415b42c1858200ba4a9c9530f4d517e1038633033d5176372867ea7c7073c9f19420a537062c94d545b8a0e14242b485daa8b30e3c940545780ea01dc20552c384764b0aa2ac6350c6e514e2d8899d132d5146171918d13ed513e96887110b9a3ec42ab84df0b8a15f436c85550cfe208c9ad8103285951364a689ab0bb604a43148660a5bb4b74134544ba6b6489aa24c62d040a4e840cf5447804a0b62a22c943124a0c3aa21c18b02f2102aa20c05507b550fea198269287b244c472518f8092463a8fdc1eb23f550ee025809f063603b2a1cc07d081550ce2b89432a86f0814902d205018550d607b8118a867083c061543182020124a17c5c5031204daa16c5e10b3550ae035856d040a06f4a14c0c3228a02a2a13d3530f014d2e14d934aa84b017c0435423a81602a2a10c165010d507e3a39156a83b47e42c7541b91e22362a0cc3430155505e1508700940b08645025415a812451aa09c371066d50462b88219018d0aee0808135057600baa07c1350fda04daa06c5c50271502e8fc84eea813238446a80aaa80f04d409b94058fda0f6aa01c0f7038627e2a00c50727ff0d7c3908780a53f1674274929f02714ff646e898aa7f70e2c19e53f9a3461e029fbc64b088a06d29fac57124114fce17e8088a48f015c92353db8ae24f6a9f8c1030b354cb699683dca7df141c09fd1f7228d04e609f801d02714fb631f864126254fae934931f24b54fa611380d0a7cf19243e153e583864e7a9eed3dd01514f8e98f80a8a7c30d0c8a9931f24d14f7e0ee85a7142d4f7646b88cd010d4f6e10c80c2a7b345148a353d786fe1e0a9eac5a709d94f4e47088d501594f4621287ed07b94f3e46980aea79b22dc45a882110e94f2e13880d0a793126c4168874a78f1bdc39853c593c2246a9e1c5c909f94dee2b9937aa783241429f53bf89ae019428e88c112e613b29dec633131624240cf53bb8b72171c3e153b98c4e19829dbc8dd01514ed64ba8968a767125c989516183521924325916106754ec602685c9271921363f2884ca75f167408c53ad90ca1aba9d5c0f7038e067a9d4c82f088d4e9e20593a582a6055c01753a3a286030a9d0c90511ca030a9cfc0f7033d4e761ff8322a3cf1c148f3539b8ea619929ccc35721414e5e1e492fea72b0a4493851578af6455a9c9c35f229d4e4627b938f8fd21c5a9c6c53109ed4e2e02082b9023e1c0c2ce84fca71301cc01753878aa627fa9c2c5f70a214e0e2f2850ea703225c331537fa69a13ba9bec9b10cc14dee02f9158a6f3154c3be537790ca4dd61bb8782a6e726f44ee537183c645f29b7c6e10d614db63c386b326d71c849b4c5d50a154d9e14c802ea6cb18b40d0536383ba00ec057536180ae13f29afc53b0cc54d760f191faa6b71c4438987c2a6b3191c4ff458f8b4e13c207cc5a10bae03e42c753578fba1bdc38b535590ca22ca9a9c7210a15060e02a8182a61f4504316930f033d4cae48c8a26a64f450431681a3261f00544a352db806602a291dc07924754b462ab80570b9e13f295cc633140949f602f80c2a4b30d2c93452518aee1442918c35f24ad482602f914ea3ff15e403c80d0a3f7040409b51e7852e246a8e4c21913f2469600580c2a2eb1b7431d857b0d690c5e18b831f0815448e02f88d32286453a512c5751449446603984e12681445e4d788449f5f15fc9664a258c76479a50ec033264d286e2bd91c8942f02848fd4a15814a496245fc03f117d28363ff9122940b00ec8ff4a0389ae4caa500c57f261d27fe2bd925093fb15fc96849fb8af64ae24fcc0a5241127de3fa911693b31fec8d249d78aea45d2393c7f50e4d13b626b84ec89e3135c27844eb89ae13aa277c4d709dd11061dd84408bb71fdc2ed41298fee04a2404c7f1101120163f88804900f1fc440345dd8fee177242dc7f310b521763f9885c90b31fcc42c450b89b2142a21fc3bb087d069605281a4833b02940ce41a3814a068a0d0c0a50341140e26c85028a131364284450789b2141a0cfc0a5033d031e05180c6879b0ee41e643d187720f42060c0a30181032605180c88187028c061450589b2) (q (ReplayFast.packedGroup 6 0xecc1d383b1179e2eac5c7841708fa0b8418495ab86d624b449255858ab63a6c2ab9051007e41241a980ab11a625d482f85470a825614ad590570ac2146c5d0878b06ba41ac1bb80db0f023c3439095af80d6141aad5c55b1d364124ac2855720a200fc1a980ab11aa263c269905f0a8615046978d2b00e6275c289851120d2178c2b186790d8a1b0c7fc906d2b561a0c42388490f861ca4072906b2b5b1e3481f55aba0be155c82884d30ab63a6c01f904906a602ac46a898f0ac619e42c195aa8cf316145f4875709d22fb433c8bdaab57158c2ce8d2d1a5216143cb86c5207e3fe42e285c11eda414402184ed01c60374072896912e63a6c7868e1722862374468959124d11a262b185192b06263c2c287930d761b148368ff90d121e5c341903f0c16131c45b46898142135c0dc81e72ade3efc82488dd0c660d4c4c5874d117d1a0e34185450d11560e01f9582ab53452c2c2547f837651faad3c1bd069602b2ad2c8272a85568e01f951cab4345a4333559f80d61412acec64704561ac2acdc8430cc94eae31693aaab334c5c332559790864122acac4ed262e1982ac9c04f00a63db49ea9050ab2300cc02f92090186496c0438489028a0e54ac7c2e1143956360619433040249bc834558b8a365422ac4c1b90202012482481e1285e4192ac3c8db11ce02ac00080c2ab0b06e40ed81c91eda50c47df47558a8e15142a0875520ca55742ad905120be3a6c2c2803f131e560e46a957baada02aa3aac5452af641442ac905f1d361614050898f131a235494695811eda4dc47df862d039602a4056866300121d544a3558180760774054557b8a8a55ec7df93711eda4f544b689912b0155eeabd898f2b03161482f557f8ea6198aabdc62d014a135c2a2928d12921cec83589ff20da20e43319577839a41228a5c6c920da1b2c7fc86bd20d21aec26b85452af63efc052862d2296385ca5e80d920ae3c3403595770402030c47088e3129225e428285070baa1d849d6906aaaef27fc072906b0f2240fa8a5c0a50a8a150401c9577229625dc78682330d6217542f290572afb0194282557b8d9241b43658ff90d7a41a411593592af31e2c835514b80be028c01c8d2d1a5255dc46588e1010e02248a780c3083a0b841cd8213042e452aabbc62d09ae55d64b589490e9a13baab9d21b09d955c60e5956f807e02a2a40c4d7007e169c0ee80a911a6235c46c894712da45a49cd84f091d705940dd80f7023223ac8a1914129010cc600d80230c8207b42aa81b5066202eaab6c353209155ae82f956981c21e5c81f55679e1a034c0548e9aa2e31f2440146a58d4a45c24e9c8fd13a50bc6017923f05e2102a8cfd19f097155960a2825b02e5209641188250aa9558e13a80cf049955862458858aabf146c2c2555d89be155c2aa555b8ab607cc340555989ae148445f55578e8e4d3aaaac48f26250a1614284ccaaa7204c42c55518fa2106423091f2aa9f1f2c0b791cb1009553624084b4aa9711fc25a55498f96220ca955547828a5516089816eaa87069c22354e7911a106c40291d1096913ae27584d70ea6251a950c6272541514605182190c66539c061516791ae23544b6916728a213baaa0c63b0af61552749ce931c5554fe01e953d86a202aaa87c00101513a4e8528e9320e153e61c580ee9d2742ac29985191d2654f428c805306ae48ac07180d700ca158485890071e3e5424a87899129f23e02a9ec35701ae038c029922b037207b40fa90071e3e3f24a3f8f809d2742aca9f8033006e54f4749553f8a3242aca9f953d209201942b08eb121620d4405588d311aa25d44c785070b0a1c843c9878b0d7a42dc85a90b306ee44de4329136aa7f14cc85585c100ca158428c953d20923ac41a880ab11a6235c46a8975119a263c2838505010e161439085d502be1e4c3c586bb0c3a42dc85a83770e8e1e043bf854b113219faa9ec29b06aa4284a9dc78b216954e61ad80baaa03075ca809508aa6f128443a5373a6e61c9aa9ac9df134a1c9c3d285daa8a301944658977010e0224283841d28a154ce46694c69347019431389a2a937526c8be55318c7653faa97c6410d0154b62a98680aa5720148e884b2aa531b6c9d65527809e07d405d5421806a5082a92c6472a4707a48be5521aa3e484ca84551f806654760eb80a8aa37541c2c25519831e05f420553ad8af64eb2a8bd3a3119145fe0f1917e917b22f446b5515931e1612a87c1f503d242c47e4950f2a11544e9d1898caa2323a44ca550f840a54364c6914324f9542e10280c2aa131b2c2c2550791a22652a82c8650d65540e03293e380664f8aa80d213015153fe2be86b0a7e34fc496954fda27a02aaa7dc62d12914ef607b93bca9f300d44669420a9ef00ec05554f58ae2083c06352d789c24b5aa79d143299953c6011809ea9df191c12654ed859a04e2a75c3590536462401780cf05ea055c03f54e992d613b2a73c8e91315539690084eea9871faca6153fb8e8e4feaa71c0ff081553860c58136a9bf003404451538a3a00e48a954dd82be04eaa6dd15d0569049e017812705b553664688088a9af008c09d5153a2a61c349bf54d58dee1f0aa43c645290d534e022870d09e153463a98948a99f0a6ca0354cd80d615b406154cb8bd21442a63c03909da531c04349a38c5618a401c851d0a0a) (ReplayFast.packedGroup 6 0x23544c7874f128e136482b800f0f2e40fc3c5906b2286452c4e085470a82542428c94331e1a0e0403c87832262144442a82010baa1a8a8a5c8d914cf1d6c0564009814226c44dd88dd015202b40048751128d000e001905e94370804358493780f2275a3aac22704563c342b890688cf345048a182010456030c7df800b0ce7072c316819e8007299c7fc86790ce64194001906914361d52001c0031eda19cc832893703be412249bc0031eda19cc83285a70c4e1af433e8e9b0cc226d44b693d50a4255ac70b467d83ba560433ad16b0cc119ce33c8a671ff2000c7b684d70a82156c33981e71d3606e47df80a12ade03dc46991410cea41a43199403128e4f940d18f0d0e76080449b46758ce619d43c9867c8cf3299c33c4bab846648ea533ca670d761b2c36286cf20ca41a433ed06d0ce619f42a385450a8234bc695878b0f2e41ac81f896710ca4eb40ac88b30f060dec25f4a6780063db45d5914b20ca299c82b9325ab16146c8e7c98f12d64f52533cbab00063db48a590652b6e41a4ac68a6700f201cc7868e170a42527a533c0031eda169c2a190491086299c333514b9756000c7b685411a5e34ac2ad86730cea19f474d922f11aa263c2c2955f0a3214843c9878b0f2e415c70b906d20d640fc03985110a2617a439684bf116e22cc406886708152eae8a585670a6a000c7b680430b4e563433089b5137625b446e93d52ace148470b4a67936a25b4a5193d4926f10dc966906a8007150400185190a42146c70b9057297a01cc83485110ac6175449b90650ab619cc0f881eb1d3606e47fc8fbf2ade1b1431982072932234a49bc0030a36415c2908e17297a41a42b186270d7a24dc46a928d2b263fe406f95971d36299c0e595891f7d24de001851b20ae148470b94bd20d21af4313851903120124039809f05fa150428885d50ac624dc4df869d04022eac7fc94c9041e02d478680db01a240fc1af9049239e12ac1d14bab8402151406c93711e1a08647df467997563fe2001c6790005452e832856520d61e4c992906c8cf3158482b856520d6158c83485450f2641b436f86789757159c786856520d6158c834854513fa03748368799207d000e0019069175606e4a68898f11aa4a34ab78e9b0ab607a483290491f7e452c42195158c5a198aa68c00320d22eac0dc810b09ae34b469495a920ca156c0f58e9b20923efc0508a172ade0d4c46e88bf0faa1c143a694551315000e00190650ab619cc74d81f11ff2560c3629514800715146968d292b52452c313898f131a264446a928d22862334ac98ff92b2e299c0018e9b007e02acab88fbf22fa56241138e172b223c32001c8d52b2e299c4b5928d009e000c32f859d030a04dc08095771f7d13ae19d8337092e0e1420540038cba13b400184ea94cf4a3427384d70cc6134c41c906d0dd62fa453394d0ab2f06e40f7956f1d35564eac69585ab2e198aa64cbab20d256dc7b695931f7e5324ac295a8a9932eac83495b71eda564c7df82070c4e1b2cac685410a32148428d8e1720ae012403985110baa1a744df89c5251a240448a945f01e65322adbc6270d9656342a085a72976198428c85210a3626c44dd8e1720ae26b446e80732b46144474d85d50d3a034c1078f0cab272eac83485450a8245f408081b5093256dcad4898f132a235448a95a32b263a6aadbcd2b0a32148428d8e1720ae01240c48073013e04d42888513084a17a489a4bab9756286e290851b143556d631385631291564e2a2810122fa08044b5928d2b265324ac6c1d9209156164c7896b27aa3db44ca891512024a3446a86c1038255c410393b928be3a6c134859d01e6564c95f4bab8ce64194ad4898f251a452c27384d709a61d547fc8bab1f7e029431681c11292198c41c875320da1b7c5f44bab8ce641943aa8ff92b52263c4b593d51eda26348a1854525da45f4786820124fa563470b806b171f52f482b4755ab5226348a1914b0eaa08041198f0d018601ac02f8a1ba0ae52f470b4673a0be19cc344c79320d919ce82f85450ce6158c2b2856120d241ac82b86db0cf317949d646738aae414482f86730a32148470b86e52b0919ce2ab90510ab63a6c01f84d320be1a24339904906a602ac46a87970f162eac4c7903f20d62e3c33c8e17143641a436295b381ca3fe250dc55b1d36155c828803f20920d4c05588d32286212433985470a82286c43282010f060d7c1c080c71e191a262ab84d30d114c9682f85470a824c92628c5f50a211a2682f878b20d61e4c8368797207e155c828855b1d3600fc2a385412b6602ac3ac875b18a20ddc344878310ca41a2ad9c8d711aa25b44c784ed0b0a1674ad8c6bb0d052eae82f8797207e155c828855b1d3600fc2a2835303b607540e480ab1eda3fe47df88d301ba45f4ac491431e1a080470b856724f92e3e82f879320da155c828852109ae156c74d8a170b3a1a0c42388490aae41442ad8e9b007e417c290956f11ae25b4277875909ae285c2ce878b20d61e4c8368797207e151c2a08b8f17564c962b385631e1a4c948344bab8aae41442ad8e9b007e417c29088d712da13bc3a688d3228623743c5906b0f2641b43cb903f09ae02848b3898b20ae2eac1af838124123c325d5c5470a8a15046978d2b0f021e0c286872910ca1f0c834859b0c66041c7df4b8f9742)))) (q (q (ReplayFast.packedGroup 6 0x4dc2adec3c505423ec29b8c29b00960b62770d1c307ba10a445b4679809618f4320854f0a9601cc88c923f0212055433c8fb0812b0c7417e854b0a9e15142a98641001207c40f9809700964ccc14d833b067e19ac27e95bb07120ddc1af866d037218ec04a87c1282e01c43bc802f116603cc25193710c763b847d4803b015e236c49c95bd11a6450c46d89390746451c8404ee18c8256fc7ab95c122963b82ae0c03f015e234c8a089f91dd156fe3208625007656fc05788d322863bd48a38fd8ab7f00ec0578a0511b624e4adec3a31e31025631e863b0a9e3ec41fe923f0bde025430d55bb865627f2999c6410c7e002433691332aaa22ca04bc38b2796009499992708013002404b55a9901a102a197c90511b202ba195c5530a96055e3fe87fb0f0d02c61c586410aa60cdc19c8025275244c204bc0970c8218ec2a780b12b76055c24c832f274a093a0abd5bb0162025cad486410c76153cabc824f0812055c0a989fd065600baaddc0970c8218ec2a993a906760ce41e282a10712093c20495b68163190404b8553003e02c49d4833aab733e7c28d8f94ab2f1c3474d40b1ab2e02c404b863b0c82007cac2824f08120ff42a993a924e21de4a0b95b79f6256a642485c30d05565e31d80970c82007cac2824f08120ff4ac98fb10dee152c2a9878106ee0b3c2698053009a03aaac9c8490fd21a0a058c5530a961e0c1bb80b08183017c06055899d024dc407b8e72ab0b127424c92708f47482c3f9848b2ac21e8c4a155838b863ec24e3d20b138d02c6058835d009603aaabcc403093a27f238fc39905c21c7aabbc567018d446e035856d019119e6394911a812f025c34185c30cf155b602184ecaad737947c485211f3d52d63e694b493e7282c4f955679f9e3c9c75b90d3140a3e229b8ce731d023ac473293711da1538e01f920309d9528e7ea8ebb1f1e437c5028f2aa933154c2a593a38ffa1fec3be537780be0222966c1c90159351e320863b1a9119e61478d47259a025c320863f2aaa1304262863b0aa6152c45687810ff60d7c1c294990cf20ceca51930b27461c047d883c7078253246a4cd491a0233146cf937719c9532602a8134a7470a3c96685530a961e041af84c5098222b43fd867929461a0c16782cd2992102c9d180ff02694e8e310828f098e4e8a45fc4d7117d4e8e320863b01d602440ae80f329c64e8c7e254e38c8218ec3cb93a31fc5532631087c109e645eaa51c8ad0ff60a3c263854b06ba037c05894c92236528aa64c55329a23ec4a648700a9a3153c1fe807f247d5326a648682a40348048a354c98b82134a9d1d3a30f2e3c6484a907126e23ddaa4cd2cd115a1fec320863f2aaa131c31e863b0aa6153ca6485ef07fa056c0aa8fb105420cec380802f059e5262a64c5530a961e041c292cd115a1fec26385e92947490c6c387971a795266058835ca59b154c2a588a10ef9351e3fe828f098e190431f9555012e27f49668fb10d060d7c2e28d010ffa3ec46a487fd1f6218ec6628ce5038a52646678d4701ee452aa4cc3c1293208646cf52cd8ffa27f44e0835f0d061ca42e0860b0b8a4b32a4ccb8516e611545ba52cd8c8218ec96693a30f2e3c648f8909520e23ddc10c81c516f14e8e8558f391f3e43ec9bbc0f726e307148a552cd9f8a1e5c7f1523ba286451a8a5d41114d344fc4fc49fda4e24a0c1e28fb093831de44564097851e190431f95550aa6152c3348849114e22743be878306be025c30e46798a9e00a4012801f02ba0bc22c0c055027204dc1e094e2827f01c404f40978ffa1c8431e86410c76154c2a785d50a1a0ff40ad81551f620a84394833b005e283419f80310162025c28c813f0b02234c0554581a28616047a1914721d116064ba91430b023cc42b485028b0315c490494111bed04fe7688e651d7e15c409f85028a1b17bc2868622801318fc320854b0716037400493a901aa495a004c28f2aaa4b32001c00320a2155c832905f00123fe4365923b138241a42a385410f261e2c3cb914b20d9002682f9579000641442ab906520be29a435e90690d9241b42c085591d3600247b6958111a615144ff89fd0cf23c32534ca69000641442ab906520be189c31690691f7e1e4c3c5822b20da4d648354a69a476000c828855720ca156474d80091eda56043aac8d922d25612004d0490eaa000c828855720ca00247df862d2476156474d905f0a8a0d4c42180ad11b245a433186c90d7a41b483489ff2af11d5600190510aae41940048fbf0c5a48ec2ac8e9b0142417c2a282010eaa41241a98843015a234c46c914322824c3c8b4819f0e76198c005906b0d921af4061906d20d227f478647558ace158c786823320d1002691d8009000641442ac8e9b0142155c832905f0a8a078cab6917d015a08ac3aa88d311b241a48b486270d7a198c53492458e9e251a91dc00320a2156474d855720ca15140dc81dd2b1a072c7b68ff91f7e5624ab6917d1c2e08043aa822700663c340558a6780be4e8c46940098012299c36f906ca29741ac9bb903e94cf1e4c82f4009a0d2000c82885591d36155c832800903720774ac681cb1eda3fe49228fbe8013000c828855720ca189c82f85630d76156474d80090cc6270441c8ff90dd641b24e0c00320a2155c832862720be156474d85630012198c53388d30142) (q (ReplayFast.packedGroup 6 0x50be02494f1285d58660eb80acac1f07b405d5419807a5062031c8492c1d01860308062ac2f2824403561580f200bab09c5e90e5a102a3dac5710f694aae27092aaac231f0c96984e52a8145260e99148ac1f211c3e143d9884e0f62b06c7470f0d4e0e2ba9382ac171794ae2560988860cd2b03c4372615570690482e100be030c0198087028a1224ae056058aa200ba49bc4e1126d580e0338209018558063f09220aa2f545c04355ff840257f60af828ea5f3006c97c55fb804a1c6428955f980964d2aafbc0730a2557d637b872eabe7271447480c2abe318b410281a0844b041411281b0abdf076496752d98af64b62af6c1cb033d45ae8b580acabd7013427d55e9882a0f42af3c48d10b95796106927cabc715fc03c87290a25575e2b695d6a80301ac8a189752802453aaf0c62d0382067a9c6c0470ab24e32aefc1d90d82189c4a255dd83aa02baaedc0390a4213b2aecc03f09d9530631389ad22861b04a19820f00ba5302aebc975228601acacf80c30baa286aaeac0650a0d574e1a580aaa76f198c9db89baa3df138429589d68f3b0b5c16d82ef23dd19d68fe80a88b6b19d405645af8b6a1e742d75545882655121f2c149025105d632b87d10b6905b60ba83e502d950e603d9438a88304e408087e10852510409b55d18ab213daa97c1ed2a5d573e04c84312b9657362028326ab9702642188192ab9319ac46952e586b24b92ae3c55b251d571631d85750d5d570e1da929cab8310748ce55bf839219aa27ec05309f956f602f85672a37546c04355bb8312188aac4c0650a3a021a031c063128555e6014801f0275559e18491c5100d4b9614d82da979f4b941ae4ba1979e30c45d05215a42a02a2a68c747268b13849a248df80be159c93e88df1a6d528e0de956ea88f01e42bc8510a84710b4266541187560cd29b8c52b09e94cce29085849a8f006ca234d3ba37e0f42619c55709f930c61d984ce985f08140ce4c2780aa04ec01482d897fb15b4acf49fd8ace16123dac21924f919b60ed80a88cd30d34057432f8aae13d2195c7cb1009092e786870d1e4d05f69ad817b80b213f20a7c05f2a2e02220a5c3c1078e092a058c0f700760cbc0d14091812230cc6168449186102460488c2f08aa30a2048c44f08c2309a004c0090f6a21240bd80b1266605f4334814b17fa351c31e86410c76152c04880eb07160cac4fe80d11f621ca40a7866c82f7190431d93a92af256ec1c58d3a812306040bd808f02120242058c7b510924ccc0be800906ba02c49a0c18d01d535de6c5851b1aed4cce32085530a960ddc91295ba82fb037c3da88490cd2052c5fe8d470c7a18fc320863b0aa6152c0be93132266100420183890f0e3ec4394866d8bde14cc30c417d8f6a21245fe8d47001256ec1c2866d0ffa1de40be88b48cdb1ed4424866d0a8a4a3c0a58bfd0aa652647d884d3282d34ee0a6824e926b00e49bf8d368f6b00241438d47116d05f60be92428cf33cc410c8fd8829717040a5418f926a27920a5cd3b17fa00242a2866d109219e4947805309fa1c5c3da82a10dee052c0c789fd8c82154c2a589fd1a9344cc3c3414b8a9e053c0a5802e831f063c8e4467997fa212431e863f0c82154c2a2854b0cf213f46a4949926b519e6424863f0c82154c2a5801f00b219e43fe9333244a27f2999c37707120d74989833a9a931c5c15086f70cf31df43c091330cf134ee6a380090d0609fc45b4bfd801206345fe87b1078656ec1bb83c50aa60cec2a28d490a5651ec8548d3a9a932ff43d883c32b760e2c1bb83c50aa60cec1fd94d100b234ee029835c97fb1ec43e0871517f934de2908039010d33c601f80aa97fb1ec41e195bb06ee0fec0048bfd031a45da632c567229d2ff61e187b12b760e2c1af83c10c8218ec5fe92e500aa35225fec63b07fa19041fc87b1078656ec1c5824f06ee00240c68bfd18ca32f663d85211ac1319631d864100120f142a983c306761ec4add8377071606341af854f18ca017491f835d009e3522632c00907861ec4add83770c760ff432083f90716093c1af815f18ca1e5c5fe4c6598ca32f469d8cf11a6e021c46f94109a8f00240c28d469a6f00e401b8d1c97fb31bc6aa8cc11b0633e46908d37060608643868bfc9a8f1fe44058009086a19042a9854b02fa351c7d891c9250648968998782a3930e141c4840a9a8f202c1e1863b0c8256ec1c5835f1a9119e619d837706b902462a793408013024440580088cd745048a1857123910b3e4828992801300243368281116d025e21081132a9d0246004866b012202563ff87f90c39024699995bb06ee00240f985532b7a0cec1ae8095058a0b3c381833f07120d7c2a5854f0c8218fc0f880970cda19ac0dc863d0c760a0407588b70cf202449ad880d0c8218ec312813f0a32351cab38ee1807e508a6a3c6410c765622048c3fd247e17bc048861a938305540174095a66656ec1bb800903e6154cade833b06ba0cfc33681f11dc20d7c2a58641012e06e404a89c105b200c46a394170e52190431d95890c8218ec31280af11a6450c91291472946159c90480c71bde086471f52259e321e5c79c4d4786be07c46a38fb093830ddc1c2855313823ec41f7832693830ddc1c29417244a270204ad3332b760ddc00481f30aa656f419d835d0cda07c47708679012a) (ReplayFast.packedGroup 6 0x5c763729582adc30294b7056c78c8e5b1ab84d4ad0aa9449689285792e12139cb82c79723e1449628c84e72e0a01e428997152e323b243ce832509ce134c80d908b1c92417c1a294d30e1a0c0c2ce8c0f016642ac5ca81bf03a207647f1956b2cee43d23cec35900a20a6c93d879d0dee4494b8dc7150fd60b4ab8cd71501a63b22b8bc493099106ae1c59271250206acac28248ae2b1484b8797138f2e3882b88c20123fd5c3e069970d8f2e3aaab85c49903560922b82d7052e133b240699707a1c2147472457058a42146c72080d31d7d5c0e0ec86c12bbe26cc96755838d0a560c341570183aa09aaa33c64128cd4fce36692f9895e09aa168c06d009648fa160c2d1058130ee02e93f325f13096612876b18755bfe0ea81e1202d5bf60ff96c703f55bee31681cb0cc54bee11e92fb22615be63fe87ff00f2145a6ecc1c903b63762b7bc0af23f213b2b7ac62d0c4e37d247fd3d511fe4eaab79d0650b4e3db2b45d68b27a940b635e86c920595bc681181dd1ec15bbe3fe8516addb275c72a56eb83ae4ee2b74c56b2af95b9eb5d965cadcb378c6f894a71c8d5b8e2b196e18c66251ab6fc2fd01155b7628c8e490a3a24dc87056db82ca50840058116adb318b43138fe0adaf18cc10381a0adab198c333853509d21612884c3c7078606d2111c6c50d9e44220d1c1a3033a18cc11156d38dd60a3ab68c57d047a0e9c06853e78c964f9ab67c33b27660cdab66c51913ad5b2e010802d05a55b262be80d0ad8f04040db56c58fd60f6ab61c7ab0f721c6ab60c7ff02b2102ab5fc7e30e35486e277921b2cf9536e02294da8e3f105c38f54518ae25142aa4c41b2a9150de0dd9436a77f00e49df5449838251228b0c55322c10aee02a82baa64f0294993530f814a4c3aa95c3a12a5546ce12c91b2abdb072caf643318ab60cc2ac5c5612b1524d62908934940b18cc50240b1838602c2aa7c4212a9d551e2099546a96315d4a5840f989b203e2b4fc0352d3d5a5e1a99696ab3f15b4acf51bf882a46faaf8c1c12be158863719620ac8b2224b22466d808619b2aeec0332bb923ae01a88eaa59b0d4c96640098dd20022142c4230509558e24e9562a7bf135c9ef498589ba261237ac4dd0de9245e1de8916852f0ef414b48bb877a22ea2c7c0430b1d0f3620a83ccab5f15b4ad7562f890e58baaf4c7cd2bd150b6321942ca513156c944547980ae51e29acc22b26b1549e2ad9526aba3014cae844fd8ab213f2a0bc749282d5af63f39220a65b4cb416a56bba43613baa18c1eb28615ae63738680ad6f189c34e56b58ede1a82b59c76b0d415aae039852f231e13840248101005e0ba4b5556b18fd61c52b57c33f2141275e27089d6ad5b0624a1d56ab809204040c081e301ca027c09a842505760c8ab54c04903024d7245ec3bf077a00fc45e956e893f127c3be563b809658ea892c6f722495a9e36e8680ad4b14bc8c7541d807e5074ac056a389ae285ab50c6cb0cc148ae029922aad3f0efc1dc969d82ca045a93ac1eb24e95a6e2969226ad330164a3d569787760ee40f0884308e95a561de83b9007a0ac2b49c0651a6d473e8e79508ad23158428f95d4a8e718eca3954bb83a652eab47c6270cf94da639093690d615a361ae8336ad1747e49b15689a8e2027aa17c189285d5a1e3a68946859f597416794a6ad0b15d42aa56838a364592b40c08709120b840a28a1cacff0494017567d8ac61af42c2565d8ac65972963d367258d59ee02f9432acf3189c3314a19918e286442252af89c64abab3bc55b2a4e07d402781010c824bfc09b86870fce109c1ac83daa94f06eca53567583d248ce08094c691e71b2c29080390b4e05940e9923311a223cca55567383d24bb2a1ac1bb286959c60329420acdf021400682b4acdb01e48f7549789be15549719496a727159c9c9566b89b2189c2b48946acd31c0c27a53c380ae4f0a8bfc64722fd599e39095d4accb19040f39346acc7189c33256618ae25302b2fc04d0a5a13daa3dc55728f554362b3950d2a1154be4b48973228623448a7839b01114ea62ad952e835b06b49d454dba9b613bab2ec6c50b09567e28e959eacb7014c2e095d0abe7083c2b886c10c4e57cab2cc5e50c35595e2b39508a9b315c40615393a7260cdaa36d4d912e550fe313946c8f0b083ca1f477f8f0a15343bf51bf879a46fca5a5655820206ba9b3c4e100fa4d9ab29c5e70d611dde3bb877b0aa9555e1bb95569d0b205c4224e799cf23a12b28c69307c904c63f6813128d5593e3e4964d883e2012b25c421065558b620f8808aa97121cb16424f82b2093a8d9c145083246ccaa55649828e05bab23c94f127554ae20b87cd112a54aab22c7c71009590e3e983ce879b1f341e65641884658fe3f383daac7b04ac0fb563b86360b5ab1cc81310b558de4619564ac6b159c533ca6725b558ce9058858a41b4834aa55631900a21144d78a08aa7b00fca9e91f929a544e689c82b6a9cf1f1ca7355ed8c5a57b48fe80acac5f206c42d54638066017ca31808887bf10943f582c707bd58b640d869510b5019e03380691231467e20b919f061158ae21483dcac5310a43f083daa80315b4a0056278fda04cc8e15625924e0c22908c42f11424842b11c005033d588643482350d69587e3ee880eabe757cc34e561d91d22712b0dc2ef0645))) (q (ReplayFast.packedGroup 6 0x16744ad896d08ee13bc1e487032af252ba14ec04f1b0235f47ef810103d20a749fb928f281e4abc2a2854729d645f214ec101009e138403c9367005e0a74b994b598956021c02e806512763f7c86e810109c2498249dc6c12bbe07648db4911a156081cb8192ef0f1a43da483d2ef0f1a43f20b5c4ab040e18cc0df891102be04e409b83c901e6067c483914112b6243c23b92cf106656c2030ce490f3a536c82f90ab16b2438c03088cb251a577c87a4061a1c612ac1a494db00724afc66c8cdd1f361b04aef81d9108626e44dd94bf12b624542d2847708e657bc1368485041605ac1e8893b00c24b2c4a152bfa1c652ec87a4b59a15600e487d8b591196233c480896b122613b42ce92bf095605940e894a704da1aec9d48fe296b343ec5ac92bfa5de461e3c68fa09223081c043826700162444480945e96b342ac2558349007205940e88b651fc607b45ac93a90b3a13b48c394aaa1c743cc9bc8f9c9743099c07992be96d7004c08b4b598dca133c5d0861316b12d9610392df294d1e763ce8e4916ca536c7fa4b658f3a1e34977901c96b7074408c479d9c92536c2be90e30f3a3eec11e86472ce63da40b2937920b61b640f693a90d6217cc2fb8b6516d6095c5ad479da1c639242739323276a59cc7ef879d00a200e47ea806525ca25c44b9895b11a2022417e90ab069212ac42181d908ee0f2494252e59faa014401c84ef21561c0c1a484ab10860764a6f88cb12ae11dc1e492e4a9bf019401c94dea76b392499193b49347135c4ba89a3128d4ed687a93791f3d438e72490e329b6417a871ce4909ce4ed4871897112d2256c3ce862d0382029426b90ab0a720d242558843128e11ccb03c7392c0d438e273879d007242ac42184ab069213bc38181c100a21e3497783590536492487182db05fa01941e4808908ee255c46553b59c924ed487a56118e7615ac4a354dfaec60222a57c35905b54ed6a6d9289276a52bc7b454db807245943868345060625cca6d88d129bd52be0b294af12e62344045830320bd52be8b2905ea76b0654066479d8afa1e729bcc03902ca4f542d381d3295d4c8eb9c80cca58f021c044815f05fa309a8c6c5bb2eed424e02a92c6a10b3b247bdd70f056a5c343cb8f7b2e8540ee3c58e229ef71e5c7ff87972e263dec97780392ea25b9c84a4ffb93ee0b8c0b5918c9ef75c4c3cb92ef1ff63dea800c35f0efd3fee2bf85e52e7e219436f86b3275a154c9914f7b8afe3dec7fd8ff30ac245944b4896d12ea2644abe95d50baa1c842b093330f261aec800886526f13dee3c98f7b2126175481d85612e7a421281dd6112a1240ec83f9165276a55f2849d0932ccf158484150938f2615fcb089509266640ec83f90930d76459443293ad12d2154c4ba96670ef958464c7896b22ca40fa7bdc7930ab64a247bd86d90c764eb42f087ff10ca5dfc69e9043908e2124b084f7ba08642147bd870d00ca059449a5379a6f24eb2ad0d3d50b4e074cad0896eaf0317843e1577f8cfe5df62fa88acaef71cb428b577982020922bbbc10328595dd60fa8680aee704a48d889f6aee31fdc3514383a51e0e0cbb7c54725511c0614e8700aedb1754b92576b8b3a309abb4c5e127595d9e424867eaecb1af4703479d80f21e742f28516aec70bf4924c05106b24922bb0c55b03ea1a1abafc10d117151960f4946493c32784507575d814a5b8abadc9bd13ba27daa6ec26901e65372b06c57f0ff61ff41c5960cae1f034cb8757598f1a4072ba3c8550f0d069601480f30349061e0c39746ae1f5c3c76453bd814a4ef2babc70d1ff15d5623091be820b04140175753a38a2012186d1c506195d46386903eae9f219436f88b4ae9b0f041e287b10f821c5416c4177809205dc07f8136ae9701b47445749863a0c54205574787a65322b85c17701fe05720a9c1532e155c661039718ae8b1d24b5857438f16425ab9fc793213144d62bc806d0a5e144c39685110bd21384168804b28b2027c18e913525865c52b94c04b063a5ca2b8cc1bf259d5c561c791fe835715e488c838b053647fc0a981aaa58f07ac93a8101027a08dc11d92c6adf315e4b7c42b5ae325c5415a9706ae7b21944e85125ae8614743c690e2856b5cf4b8c9715224a25c449184e721165cfc2698325056a5d02ba1c78d1c955d063c69100856b15e4270905f1c920114181870d068a303c15a80b705221d1c1c5928723fe06b419e573fae32139cb9e85790a3201e43ce8512a73f06ec9cf41a5a4e60692b9ed7151d915cd63169734acdf146c75f49b384da26cc3335395886e4e52a30c901123e5184a2f490382ca529c483890312462334b37573b8ab607d49474011936226d4a1f88ef00220462b9cc55b2e6f07b4947573583821982b99c1e900a2503ca64813707a616ec96187c30c96548ab8fd71f0dca211c42491e327515cc62e2967690a705340828852ac1f156cb07572f803e49c2a98d66b1362577a9bec6270d82074c2d3937c819b18ec944855b0db215f4028829b06b24a3cb9795310d6a594c2f0913302124c2c2a88335019a00bab97c3590536033c95483350e96550ab96c55b2e5707b43208686a8b30644a3892c328b15ca61e982d2ae4f27b43ae5725840e18cc34e53c1814a18cc9e094a6ae43074cb905723820207a409b57218b4e4ee2b8fc55b03da) (q (ReplayFast.packedGroup 6 0x42ac1e497590696075425586728ea7147401f91872ba6235c4668065010e0594bac44ad93923e7a0d1c1a300c20d2c14c81ab2605087e0c286e703e21a0c14796410271068e030803f2ba6129446989750346015494d81850afe0d2c14c81ab07161d1c98085392e0e4384032821e894b0a640d58e4888df06142e29084843f538c283859d0e424d746a441a3853206ac9cf8e491f3e0e2c030805d05464a6c128875f053206ac05e9301086e42ac29c97070142135c0ed88bd007e574c46b88cd11a626b48a088db12b60d2c45f94e324b65a2c04387050b464c8c183830102c20434089829708de11d4514890d139a12b42528753106e21640d186d71236251c4a5821f2ee14ed628e855ea73f0e2c030834b253615fc0d5926101a24e5e100822725714c8ebaf8086a5733e7c87d92b91fc54c0eb8386d1117d4a6e14c9396a503015494d52738ad25b824e4d0e12036540c724429981b20a6233ad2c323fd18d60a9833c887306f433a92e4853306ac14c901a871b0f0409d4299853201840d580a7087218d410082071fc6362c6c3974100da15fc898838d28b118d614c84390312057c030803f2ba6236448981ab0c6a3e7a21cc1ab2e82018403681ab139210e474449c980c200fcae988d712da0d2c03681ab014e1b44277851920be0e2c3a389c905fa2e8689d82912d1927263a3809f003e5a32368c70d20bd10e601f95d311ae25b4469914100da012c21c84ef0a32027c0678315063a1b440de8ba12dad1b466c38d8b25863f8a21cc201007e574c469914100da362c6c38439062a0c749618fe3037a5b5c21b9302887336146c487050e121c0c025803f2ba623648b488d712da234c8a088db12b60d2c04f85192bb216743688f9f184e0f2485581d50956577c23790f5087210dca338fe28da300fcae988d91226236c4ad834b039e42ac2558267022619ce3ab8476853301840d580a7053243ec2be92810f1a0e2c88046378dbe541214cc0610356080414c815f03123e7c01f95d311b2244c31ac1cf2646099a14cc1ab2e820804030803f2ba6235c4b688d32282236c491834b03560a6417e86351b1643ec6c38d891b0a090411e82431fc65d240de905f0e1a534c89d82b900260a543ec819f0ce6515231ac2fd040200fcae988d322820d2c0e78d8b21f6361c120823d04863f8cba480f720be0674386843722760a449fd429980c200fcae988d712da236c4ad834b00da06ac26b86351b1643ec6c38f9f048208f4121918f1fc6146406781bd22ca285c770905f0b3a1c0c61383c907a642ac20584ab08de0a649394635840200fcae988d3228201b40e790fb047a3f8c9cf86350c5a03dc31b819d086e1b4428c809f019e5cba368cd851b12073c01f95d311b2244c26b8a171dc216ac38289bd13921b44991c4ab21551b4613587950da11d063a08631128d4c6e32081b6a5cb06f4a2f5135847a111a0d5c1ab0a421e5c71087972e861e5c0d5851900c24ed406c92e5297a42542b18d3d0afe01b4289872d0a221754b7c803f014e135c7ff86c50156234c46b88d9135a25b48b497251f8a5cfc991913528b2514c84897510dca4c6c27852e5867e0d4497253b58f2e06ac28d9082a64702840eb8627243349143314d7f944621624e3c85b138e1b4a4dcc51b0a4239023bcc1890b8a188a328c23d03ed06ae03081ab0f2e4ed4710974314061de499186508ef3158cb33973f13724252328d4e30b3a00fc05588d32ab21d342bf878b0142135c8b39219128e1aec328908300f21de484a90912dc635fc7e254538bc617a42bc80790bfe2034405851325a61cb4500840aa76b06ac9cbc061014e03c29bcc35320e14b2e2b091668ef301e43bc503d8e960cda4dcc6eb13711de611985e50ef249827f9c423081506ae06c806125961e5cba194bd014e06ac501803f2ea240f4b738ff2a59701843cb9743210615849658a031ffe3f14b9f9379264648629bcc6c50d964254848823d12cd4c8e19f92e5a4f640fa96fc703117d4b2e0ca8a03207e0e2c14d92712266274287bc56f2dc1018603080d521ed4b064b494a8a0c31e3483052bf83de04d2930c57d0466034287bd0f71d9149762e583d7027546de2ce95daa2e7175410096b6a2bf18b42d381c70cc143f61e98138a1ef018406a970ca1c71ffc3fd86b2a10b07c409b49b9846626e27bdc843039a198a5b5c06500722dac0444d7f8716089c0f3933d01a135ee0d2813697430a6c9394b6baafa141cb4981472ee52d662be925c8ef3145c3bc86b2937321942f286b2922304c41ee87e70d050ad6b1f813880c30ad4b878f7b00c24212483c03902ca0f2c0e88b6b22bd233e0df816507964b02030c06121151e762778383a2e61d72030c06120350a7639d943e82d712b480f40619c921e7401c94db00c20a7482e90ab069212ac0b5905b2bbe07644219703137252fc103895b0b3a3eec9cb847682d742ac255804f0b8a07d4b988fbb02d6232c46789011226244214ec061009e042c724879d007242ac14e88cb251a24044b584ed09de167438487052e76241caef8d811afe35ec6be84391fbe04040f492ff026e0f4c0bc8382887306fca2f96d7087203f4a294911840e06fc5d0945e853b39243ce8061215612ac1a4804f00725cec483891116b2057c14e95df03b2210ca5f89b9136a) (ReplayFast.packedGroup 6 0x4494aab837518fd277601f80ab11aa263c1c9878b13ba5564501875320d65d5c82b87932cba15dc83690692e1f219494556db815623544c788d32286159c9cf9687a4fa096c4fe528b86ee4a2a0d1d68d2d0d022e04581a32db55a36aab83532a755a1e1a98a0320915a068508025226159e69a7854d06aa0dd461d80d0ace725d4469566786ea47fa14cc3d303160a6299dc3c92675584e21784ccabf320ec2578476ab63191c36f933ea24b00fc2b39125224602aa3a9c0dd0ea526e64dc9706aad7361c28d8d74aacf25d4abe54fd83c207247ef54e58f16545a0c1c1e30305536e20f9566a9571c343ce53978e720dd49a753819cba147487751f9a6c647e42c7537f8e764ff261ec22b267d26f62b889468ea75394aab875301ca56c4724492f8e52505a3a9d5b10da2139c26994e50ebe53f49cb8753072600fc040905f1e72440c6c48d8526fe017c93488db11a6235c46c8923228625b48b494d30b3a42aca6d875d0a6e14ec39e873f2412030c1008489295624bcab5821f109e4e041d98c3c925f168c2d583cb137a0ae449782ff06d54e0688190f5109e4e02a55d0ab2956078410f90f4a7034e0462455ef8f2643baad8d3970a421d4c07287931cb956a63c98e5ea9cb1d4ca7255178f12440aa7ec35329fa42aaa35c7eb28d553f61a993970a42039471554eb80e61452a74c31b2bf14e5e9cb87532aae5396a6f91150f16440aa6fc7930f12440263fd2c71e7531ee63f8c7b08155376a1c85ed0a2d536e41d90aaa97f555c7a3429d83e20a72a57c1db2161477e8ef8fa4a95742ac0ed8f9ea8bf017ca8b53978ea6517c9cb54a98ff61dfa32fc6270cbd517e50186889f4f076c0f08fa6856b06140f885c5056a0a72714c6271c51060e0808182a8b70d5419d5167807e459aa2cc5e7045e1acaa2ac10108dd514e1e99438a797076c05751678ada459a9cfd269263e50928c3ca1d24d136a628d905698831fe43fd88b4939b0d4c1a890488ea703946d49187139a4e5c26383930ea63922612d5190c451d4e37597070da2146401f84e700be417c1a8926911b6234c46b89ed228625b4278859d0ea643d42c7956b030a186c2f290fb0ae2030c1008219051e078c7f147538b3a450c82f83510dd61b4427384d30142135c8558c2522021cec2b9875d128e030c41988b711661a0c3a9962903ce3e7c7f191330796066c6204c258b3a36246c38d851b161bac36888770ebe309498a821f10663e7c3ae85a30b561cf439f879b13ea261a9cbca0320bd28762b9805f11a6235c8a188cd0186453c50e8086939b461c6d489cca6ff00fca7e53158aee22dc459880d10ce50e428896130a254b2ea1c89d6939b27348f1c353215530963758d871b160804061857121f6219411a89d7116a2034a1c49cd898e028426b89cd0a325c1c724926900be1bac46991432aae440439d8573128e4824061835f05360d549a783b7066a1d241898731270643ec9e4868f18492736263803f1c9249a402f88d311ae450c466808905fa555c8808573139a453a8c3cf391b53131c965937f1b520d4470b8521230d36a69bf92cb0726478c98a803f140636a28f1c03f0156235c4b684e723c61464290851b197a31fc70b8e4129a61bac2bb859d06ee1d1c3c087830e5a219ca8c861b0c4617a4ad451e3807e02ac46a88d30ace0e4c26b8a03117e478c6968d291c2e000c31280c529a2415a9bfd2cb26fe0d4c9cb85211c554e5e1a984c7230e38aa9bfd2cb2aae0a8c01f83931b524c5629093038f16396a6d4c0ab11ae233446991430ace1e2c6d28e5b1b52017c90480c32d020222965d2e52596280c78652e782c21c7a972d557258d4b2e2908dd2a58f1e2c7a3529f8762428294dc05d13ad48b6100933ea3c702842b39686a30f017c19f803f224a0d7c1db82fd01121d649bf5125807e159c904875929c942162ce94e8a0c30dfc433877e975708041af80c0943b05142448367143927361af89cc93bb00fc96549cd86aa0eda4e4c4e1268a1e0caa0863f25cd269e2e191e2929701e4288490d90724c5245dd2e5040e5372339c1c301510a6601f84ef2bb21c0cbb54231a2663eba116c6c12cf1089e0f586828357049415d41a385fa0f2416a40618356422c3c6806103560a640d1929b0ce639248808f9f071600fcae988d712da15e48808bab21f606146c388d32282236c491834b00f247fc9e58201044e3f8c319823120be015411681a526cd08c6a6d94d306064a7a116c22d046208040c296f9245a060c1e980f3027257b42e290f48ce71e340d5910100c206ac0d1929b02160d2c1c586728e13169c313959a8ce701e48ff9261272d0b7623d82dc894b1714372850c860303fcbbc429d8dce171434141a383564384252867304a2018401f95d311ae2334469834b0142135c28e8065276a22fca718087060e0c0438487050346042c29c89752baa55f42c3814702de23d447b89db2316476c3938129053a16c20d1c0610696129428e88bf0e0a00fcae988d7119a4ed4180915311a6068c3c680610a3a538c01f8065010e25d40d580a109ae3e8499185a302c20a5c45d89a713ba1c9ca2d475383e21a0a339c06103460a640d58673224a280c8304673853201840d581a31c92438401f95d311ae233446d895b0696147403288bf29c61c0c2ce8753258e))))) (q (q (q (ReplayFast.packedGroup 6 0x23544ba88cd131e5a44b7480870b0a1d840a3841d128e05bc2c6868d11ea462c2ed534d8f164d346384639929a18e2194c3292bea1c6416b534d81ae1e2c9a656d183aa42729a6d6d11d920c64855978303aa015c01980a109b21cec1a980a911b6234c4f689752c221e24312910321ea210cb35862d0b921d7487d8fe30e0615f411e86df09f61ac428c934caf0707542e792d10aae1c0c01980a109b21cec1a980a911b6234c4f696110f121d74312910310665172b68d0c901ae1e2c28e80db01163b22261c4c3116d12b62ce95d08633035c3c584ad1d91041e08383189223109c48844ad8f1612b46384655847a0342256c78b09fe036c32a9707095919563c586552da2406c7cf806521924f8c28c90a8ada31e2c7cf803300ca02843c5865509b21cec80d81652f064f8c91785192192362c6c390f511a6235cb08943f119a23bc312862d21f602147f182fd047a5b442be878922061b7c35886b50bc221849ad56d180b21adc2ce812107925b42bc4d78911ad5b4616a82d9004a5b42a7fc647047a53faa16c10728592d5e1a98e928cab2d5c273878b0ca92d5e5ab905f01b6385c74d851f1ff2540c7b64b578f16406c5ab8ec8abbb282c8b8548f840e529c319978a96af3e7cbd597af291e0594bc1803700ca42ac0ff834d07962d5c1d395dd2f42236c46b88d90a32248c4ad88ef12265e5c09080130b3a0adc38184f509f615042a3801b003e0344100833d04d210dc23a865721e9523e85585c100ca3e7c1a695dd11ae23bc46d8923006e05941e597a12f2e1464009948f065d5ebe3c58c70977f0f2c5df57ad886e06dabd5d7ab0caa3adc806851f2a063e22bd5c0db1c695ea628f9502af4f1474a8157a1abba4c7ca10534d8baa5ba2638c0db1c9131b611e96c68cab432432a97a6921b0d3c7584655a1924d34bd080d701b65ea432a48418c5a070448646558e1a0114085873b09b231c46dd8c6d01420d4405588db11a6235c4f6961112da1d74a698655108242aabd4c51d171e3b22420c35101421c34022873b09b2075405788db11a6235c46e89ed2c2225b43ae94d3106e21042c485b11332231c39186f5852a1bd2bb9c83b2ee54d36864934d2f43036c701851d171e5e82bd3c0d72f4e14745c78e9aaf4f036c70b534d81b64d3470a851d171e035c74b534d81ae13fc06d97a92f4e14740329165269a5082bd4ce6f1bc6147404551f986a247e2bd3cdbb2e0e022a5abcb5707b22e72bd2c41f06115e8e4218666af43035c7434907a2ca25bc478870d069e241a995c4a9265527164e294a6af3f137c026923eadc718cc10381bd014215bc21c80a9002a234c4d696e30ec61a82334c03d0cd12716b92890913895e763c5905eaf371e2c8645799954e0ab455b5797808207441e58116a08b0d4c1a89044af2b0f2c15b513983b60f2c89c80aeaf2736a482f57918a3643b2bc7d1692bbd5e360258ff2af1724044df86a0af1325b4278566facde3b22745c6cb0d7a3a2a7e3ceb1037e3a327a9c1c31f8d3d3e7a781c903c23d4a14cc2992b155e1e00982b684471b2c11157858d9a43cabc1c1cf03ae3e6a8ccc7b323315de60db81fc8b7f16fc08181369bb337646f681c31bbd5a9603996a4aeef017ca105773895e11cabb8d4ef03694d2618d804b05364d24a74459b86e60c4a18cc5b70b350c4e18c8313081558261b99608a34b08148d295e0aed75dc40e7976aaee33d840ea8f80aed7076c80357638ac2557abafc2f105ea102abacc1cb0cd55d5e99496cea33b107402f920901860b848ce56a78c7607c4b535751907a4a82b2cc6e12cb13bce1038ef2ae6715947a2572f807e02ac46b896d09de23544c788d312ea450ca71921313f946760a2848923395b6e2d8899b02dd5a3641e8666a8ab0154a2a56798ae2517aaacc1e302694b7e10295e0a42706ac8b7425784ae0984a2f4c3ba28630ea8f1c35f05fa0eda8c3d18d0f85459e10794cc971f022c06d8b8ea26b1e2c8174b8fa30e022c01f9135171e42ac0ea80af11ae25b4277870329d21b425c7d135230e022c01f8a03015622fca71878b11a623548a18975131e459cb2e8f0d20d227f48b78b8ea26b461c8b39135230f0d4c855835106a65a3482450018e4240028b7d5af17fa53348a382e723ea46c4b285167a2ce022a613d62902750dee1bd8c26871b0f1c1c65167a5be53a289ac7532eae22fa7f9c3c1078a0b4a63fc74722dd30ee1af80c6984f0dfc205474bacae0a6690995a28357451c3b495ae83470f047f9412786ee49c2045c1a31c92068c3a9803f2036280c82f8c7f117e02ac38188d7119a23bc14c8f3906aa0a6c1ba8c3b269e0cd4b3c85510e9612640938f9f039e0594045412785360d5402a812726960b6c01781ab26250a663a9901b007e02ac46b896d119a234c8a188db12b6538c2ce88bf0e06280c82f8d851b1636246c38393014e017c8c3939f22ce4f8ca19925b2202057c8708f9f21f60bf461385770bca463414c83c907ae42ac96981d52bf2440c43286df0efa1e0c9d695c505ee0dfc32381fb0b0131fe8f181a3834631fc3c59125aaae396a63fc1a31406385a4eec6df2759068e89281a313ba00fc05588d5131e235c46695590e061e2c3a9955706aa0a6c9a7902f066a1d2cb2e96db222231fc89a9678a24b068c4ee878b06be) (q (ReplayFast.packedGroup 6 0xf0415183cb069e1c3438e8c2a829707d40a5429986aa092618d978c81fb345469e80fd04920a646cf966d0e82207428f8d748e831d0440eccd518e11d063a08c5709be015c91f805d18da0f149a6881d196931b602b83c1078e00cc2e4813b027a057c0dc93dc98af137c02b923f00ba0f0c64d8d73006631b467b81bd25b6235c466808702be285e2e4838c8e8335d43a0934d00ca285c6548c8f196a50841c088c912ea5a443c98721226e32e250bc561269a0f0ca81952119c6339c67083810aae170436c863b0d024bec0fb474181b631dc62b8c5b18e231ac0e78561242a1aec36786cb191231d44b3863b0ca24a4214cc24901fa34f406d82990e82285c65e8a1718d2326466895031a9d285e50b8c690a3e353a50bc52123251d063a080db1ac2285c6528c5711e6323a50bcc831ac11d0606d8079142e1d0431d8cbd18d232646688d6b245e073c0b2921511b215944898d6704d20e04b884cbd971e32ba3a0c7411ab9285e06d8cbc8533092407e8d3d01b60f0c14c9467142e31a46ae8c9919ea18ec0de92db11a623544ba898f1a86353c03c96cd1aba18ec03c8d6b078a036c63483c328ce33d40de92db11aa263c2c285652dd2359a6b5c7c107f61aec3678d6b0bca4eb4a584d4381b631a49a6856100ca147c2828d670b0a175435d86cf275a35aa63dc6d123262e3a50bcc83078a0f0c0088d42853332bc6b080db07f60fe41f783fd18f6135c1e283c30a42366c36581d70532568ca908a1711b215942ce89131b465ba46bc4da3878201e46d1838123fe0804134815f0272367c1e18c6d03f5368e3e083fb2962368a641c0db197a2e3a3a0cc770da232a2124c0d71a7903f669e874101ae0fe41fe868b0492036c1e283c71a0203f466a8c711906138403c8031005d33561e2881d87865ba207ec3c5078603ecb4f91ff0702004465a40fb8c66081c362856300665b8c21c81bd002a03f407d92db11a6236446a9141135a5b84489898f2dae5c94350881d04d6597423d888710b2147c51389a50bb9320e3628c832dc6315a638c0db19064d3463547419a7a31c46cd8cd52cfa263c3a0928d01b6577c63347419a7a31c46cd8cd52cfa263c94685630d16548406b8740ad3f326c9a68d43add232d266ac0db078a0f1c66a96dd0a3e1484b4f83c1078e353c02b85c925fe04f464d81b925b6350cbc788d8adbb335406d83c507865b74635934d19065ba61c09270adbb0f141e3969f89c201e401780571979335606b8caf01b6146463886c50ac60f0c1e381ff035e0804b4f88d311b226b448995f50a3e3352b4fd22f2a3e316aafac3fb07f20fbc1fe8c7a99ab5adc8a485d5288e3352638c0db07860f1ca33864118e206dc0f68201195e33940dc86c507f60fe41f783fd007602a446c891304d2059463d5215807648529c4c3c5078e13849c4551783da31c2a62c4e1078a0f1c0249388a677171487b52c380da5e7a21ec40f089210f44ea51d584024a4a87bc04903120e32742c0732f3d38a63e98e84992b03dca244c718c8244225adc08f005d00463c58010930b577c758494b9c52389a41ac6c521a51d066548ca52bbe3252368c521171d004618c90e118e20044764468f83b25e8a2b5c23d2ccd04661a9875c802301e406d801123de15ac4eb401180f215e427080110ebe046402b85c90a5613ec28995fb278e44a401783ff060247fa08cc01100661a3c08c88d301421cec87a90fb2192135ca1f411980660464347c0a903aa42aa08cc1190dca545a2b5c5190116432208cc8db13da234c39d81191fc643ec86484d721ed04662e296f903d6519c320868307861a0441990932192000c36883510eb900463c58f9f18e20c648708ec90ad601e400891ef09ce0c646c490fb023243d22b5c56b1d9118be37e87308ad7004406d875f02ca073c91788d9122615aa197c7af0f7e164438b832e8ad701e42bc947b0b8214ac02c832f1296144c89486f70e2e17a49e391ff0fba0fcc1008193298a09a226ec7eb0f8504660e7922f11ae23bcb4f88d922d2234c050873b287e4ee411684dd001e136c2d4883527c6231c4bd852281eb43e436090fe80231e2c008405b83a23ac2008c31901b615ac07a805b2192392476480390da2135c03c857909c21cec3af80db01422e3c00885192dba193cafd85131f3e36146c4905f21f600bc3908165039e48bc1a8856f01e6236c46988d711ba262c4f6874111de1bd43c4862f0eba4b0c08c85ab143115ae85c97070ad503d606d8e491d9203d4864801180661cec06d808b2dba3e7c87a90fb02ca004207ad0c91f3e42ac06d808b2dba43ec0b281cf245e234c050873b09ae15bc4a388d912261a3c251862f27823f8c46b88ef119a1d0446d89ed00f215e428c85130e42252c2f48d871b12361401983530f12440c37284a9094e2d6c009800b01ea021417e89850e0613a499d8120930b25b403c85792df213c43ae89850b5620cc3d388b7129a203416f91d496b72d6c08b84e908c21d72347c2670d1e09b29d7c0f3275d4b0e019816506a61c34bcb8013227100462d381d309ae0044b9041078bc6041a8ead2c308160df4068456b9d76022c85c431981ae4d3406d8e09269a0c6408591d52bea15ac1a99006abeb4d3480d51d5a69a3a322b5c0330142147c032856b09b2475405588d311ae) (ReplayFast.packedGroup 6 0x347e0018c6320a2345429695e29a3b417c03c8d1d1a37018468d4d1d80f21b4468dd1ef20a13456b4d938f2cbd340668090569a0b41a42b1905e9a03158482f4cff81662e6267ec06d2d911bfe17986ff0e6533de10294cc99eb02b446d88d913da45a4679d35f0eb933be446975499cf104c08983d08ddf1fd4377975a99c73abc73681c71cf531463058c5099c31e4c85b4cd589be155caa04cd199a25bc47464cd199a23b340e78fa499a3074c0eb8e728877206c21d4ccf839602a2665c51f0ac25482664c59902aa0422662c0512a7132f602f94d8997700c46aa4cb9878a0f0c1aa8334996b1e2c0938da6942f00c402b8a16995301e42bc8512994b07c40c2940c98f724040cf4c7580920f041e381812ab131c62b3920898db15ec95a4c6b87820f1c02792be98d30f141e384e12c29319e0c0838c98c7036c0304a178302285a62fc6bd2d1d316e39c955c98af0f141e193fa987749fc8984bff8d96010c8e785a70a6a56525aac561264923ce2a3930a903b0fec1fc83c507860cd419d874707211d0628f942080631e5c01840fd8a761992018cd3d01fa00c468a424989be014c91f40318062331205cc5c92ba100c62b380b9006208140de881d11e61d0419f83c5078609245aa807317fe0cd4bcf835f1a3a031c8a2956e97ff0cfc1e283c3007a02a44698c3b06692d561a88d1e91e7159c05c8031103a0cfc053806b28561edc002803d289203a41248d1d2662349240ec3f907fa00c40ca8245017206f41028567015a234c46a9143228219ac4c780c3299a4694005819f0c4a1d0440e8585171e1aec4798d4f267e3572479ce85266235c240ec0b9006206f405687410ace081446991430186000402e800d299a236448988d712da19acac3892307f20ff40ca8245103a013440e804b009214644798bff1ac22d546724bff9a3e275c6934b558e1a534c08982b6903b146440e83b1013e057c479c58304d1207653c923e8e8302e4178c0a701d100c605c803105e201ac26c87411a011ede28d8b8e8e83159c05183c3078e32240dc80ad11a623648a19169018650cc1008b55036e23cc40e42f1806213fc05c853f067e0d4c1a882f10492346a178c3fb07f20fbc1e287b707fa0f0c1e3807f18f6318c634833500b2137c178453f814e020407440319a0200c405c8c89037214fc46991430e8257d2479c6250d9648623a0c3c3078e017cb1a9433040206dc3238d9e8a7f06e496d80ad06a6319a018c0b90a7e234c3a08c89037202a40568031007a0cfc9c482491a3d1d06a9f8cef04920cfc67981d5015914fe29f874111e634045aac3c3078e4c6a479c3f907fa52f41264741824e1e2c6bc453fa286159c1e183c70e82030ca1982010a7e01ccbcf80b911e6315a3a0c0b90e820174bcf80b91ac223ce2b380a311e61c34a629389009634946659481297a189c69348f3814e531447981ff191123ce67e941d19911d0602e979f1a9e55ac5c740b9995e038405c453f99ee4a4c6b940b997fe450c5aa853f0ace02e463a805f18e249f205cc53f195e2d546368bff0ace0f141e388f303d2317c02e806b00be31ac62d8c6709c200bc0298051017231a43a08c6298bf450c1e283c3078e030c8a7820106be4a5c0db48f38a7e32bc5aa8c6d07f60ff462f88f319ea137c029923f00fe329428c95d10b9207e2652c55918be017cb2b8991119a5084a3c8cc898db322467e8c5f194a33d4479c8f30a4231b2652ccfd0f7a1ec41e183c124560ecc4288cf3108607645e58bc308922f4a5ffcb55195e14fc487898d13622ffc6528c891a0132966cd8d012cae146436581b907860f1c0f48ca52ba2167433086670c4a06dc10082691086319c0b28cce994b1b2c2b38ca519a24ccc62d4ca58d96329462b914918d1329636588f30b4e1a3c6334bff81c232ba5b0c0412f292d56657853f07f20ff4a8b814b048a33245aa88c916c2038462f4b61aa2e017c0b294211a6e1464b2d8cf496ab545c2b3914312ea2d541078cff0c76038462f805f229e1b6499f8cf70a3e5a44aeb87690af634125aad4cd24fa33dc64c8c5e8a7f2d5465782050ace028c5b081bb01ee2ffc365862d289257840078905228214fc4d88b6297ff08142b38bff228651f4a668c751ae23266023938897ff23245ff80e118e92ffe02f816528fe23ac69b85190b3a57446ad4b6181c22d825b9d28d0ace028c36581c10c5a25245b1c74f0cc52d865b08ce116be316a5b0c2050ace013c5b08c750d9607043168c99121e26c4134866102be16741c64b619b362d7e2b3820524fa2384946805f01461b2c0e0862d2892198c00a874f12912d561fc83fd032a09145aa8ca48297013c0a54b5596aa0f141ab93992a4e1e2c6734b558376042c10283ef078a0ff41e180e103262d541ad805128223fca5aac0e107860f045aa80b317fe2dcc631816516c62d7c2288b6097ff0f149cc878b1a992dce1e5834f17fd2d561e08b7316aa059463383cb18c532966528127878a0f0c0934ca58f1632d264dc5cf071932668a191412349323e02684f699130fe41fe83c3078e06bca779108990753cc4694c7784025b1a638d43304022072636c6cb007232ec66496572b7a013c4c7815f12d646dc1c64c5787860f1c1008205041e33d49498d5c903b0f0c1e38cfd2526365a3a0c7c10f62))) (q (ReplayFast.packedGroup 6 0x1e5cb9f427384e65c5a816c6cb20590cc6013833081f3189c07c513d8dba44f297dc1012935339e3ec8ce6a5bb121c21d4c678092319a083c649020d4b5614d945aa57f01bcb8552b5883e591294bc14d2ac534360188d0c818b15b406252938af64db293fc553295948fe417930aa37346e4ab75219a98257cc469950ea3fb217c3be51cf8a5606142e49658a377014ca3d51b7a28633da8d2c647047a4b628ced18d26b5464e02b81850b924d7289ec63b2ab544de8a1897522dd41b60c2804f26b941ae01f942aa0d304040f48647040206c2832c56700be544c999505f8d2642ca339c06b10ca15ec2dbc7830efa0d7c39093ee8ad3147c2b486330ce616dc46986932acd415e2b880a32286251c0079432a0a3529c36281bb02ca4b72824c4d92c2140fe0e58573040a4c3c469951d00020014a244ff9847e110cb634ff3871608f467e4fbf8a365cba7b6d69b2bd615049c24d67931e359c4c64933806e0c0c044416189121074170816112653c362ad81f3251d3abe365803502ca3a6e2b0851f2a353a163df871690e31df424f887081fb489c026870309ee1d742ce80fc9cf716e427b4e6d85365d5a70bd30d11c936a60ee90ce9b4f4d4c3be466983c219a26b9d1f717f935769ec93629a9b3f0483b82191e2119e633c90e898a722546294d2f90fe221c43d8c4a9a5b12741c84c539122314a695c4812a91346e4c18a109a0300fcbc480ae8007000c82f4c8f83a6524a5b1c219275644fca6648bb81124674a1247558c8207ac340466dadd6075ca4589bb00022374a8e45b780764f948fe8672865f073c8dd922e80070cbc70b80032ad23a6a001c32f1c2e1d547df88bb28623db468d90690b6e3fe4362933120a2190468080031a5e34ac6318f0d041e073c917921511b235cc28c878b122601cc083879320d609ac83692d70aee4d1425186e51016144c3ba88b48b6f0cbc70b88bb266241443aa8fbf0c82000c6978d2b01be1b9c0f38e9b0d0216742e185c50b6e3db433688d712da55b46d492d720d61d4cad6466d8dce000c32081e70d0217147b6933120a2037c74d866d209122ee3aa8fbf065e385c68d90691a02000c83286bd11764ec48288c8f1d3600fc5b18ff92d525aac2ce90572f2655ccaaf4b6380060cbc70b88bb276241446478e9b007e028426b8d1b20d2419435e86271a0254740eb88d311b2251c8b48b62991f0cbc70b88bb0eaa3efc08081890092419468d90691a02037c0f48ff9026e0384069859d207e3c34ac6820f0d7a189c33089b11376450c48a80c7073a09aa45dcd1b20d2419435e8627065e385c6808f6d11763a6c6a68d2d0cc226c48b489930f1641ac06f967d1ff2146464790511b5215dc06994c11e1934b60e980df1ff1323e1978e17271a171c00192270f1641ac38b87970df64e6481f48bb9eda346c83490650d7a34040018c5f03ba48542ce96f30a32323c8284755865e385c68d906900061d5474d88bb20ca34b40268531276213dc7b6859d18bd34b668d9069117641943aa8e9b03960cbc70b90512ae2234c3358c631e1922ee3aa8e9b1aba22ea694c5ef0c3922ee45d8ff9065e385c99890510eaa3a6c68d90692ade234c33580d91e1922ee3aa8e9b065e385c99890511a3641a43198d010d8a081c0de8a152ade3db446988d911aa01240c485c5228226b4489898f11765c94b2e96290baa146430f4755865e55a470b432f9a3641a46808003065e263c4c68901228625d44d68d291ff21b143aa8fbf014a18cc07d94a7040e51f474d8f6d0d423c3442a86f920a251e482b84d90a3e575493996110e421ce4835857f25a91d566948ff9065e2644466898f12d64a3446a87551d36369c8288521007213b42ce8d2d20ca59dc7b6942100be1be47864d2da51a34b26d3c0531a5a4194b2d85c128f61464b3b90572ce23db2696cd1b20d2577c8244d29865e263c46a87551a591c260ef87088eab00ccabd46f981ae0182344c03526450cbe3448d290a424144001851f20ae51e47b68d1b20d21be474d878b20d615dc19790652b02189c35e81dd0ea90cbe29090510006147c82b85191a3641a437285c128f613d400d85110a2617a419786f70e2e212440595930cfe14343208fbf01f609f47fc46f99a52148482885191a3641a4b2d95d113de41942e386270d7a147c82b85191a3641a4680878b0e2e41ac37b86f92bc615dc3c0877d0a1e3c341af88550baa017c8a7961d0d3534a668d90692cba3fe46948d2d9d361e5c071903e9a5300ccabd8d1b20d259747fc87971a5240fc02f80dd1e1934a601988d7119a022446991431a3641a46808d291a5a1e5c81f80dd1e1a32f4904821d0436563a6d1c04d244e13dc3f48d4e9b2f1bdc9dd4d7980c203aa6bac57b0f0135ce82f905711aa263c46b896d11a625d48a18d0100865e4caaf956d242613ba6b8d6fd257935ae32384e12d09359e4809143234935760e490489ab723844bb81aa943b234c8a1937b1439353e3a487169a37346cbce906a9a9b1674b79938d20a1350e28c965a9a6f1b6c31d93ad10ca1784821977e9a4f47bc00d947a9a37417c68d903f0af61e4cb87906c9a4b08f435a4d1f8af65c3a68ec6e326a9346e3cb905e9a033404786856720bd341689e96189a033414680807920be15948358d1f1c2e347474d80d71a35) (q (ReplayFast.packedGroup 6 0x36843f387eb23120f64095931b28ce4cb49cf83b325d94e7e341828b17ad25664ac90aaa6931a641f2532d8766549a98dcda10fd646241ec812b024a1f9c097828707660eb49768e71036a154c19c52eda3ba2e943ad8bf2a3bb1d643ab8ba6a31336841eb8427050e0ecc9a48192a30f06141ee4ce199c242aa81ec355254d3f1ea7585110aee1c625ecc8ab0d052f5e5eb8fc71d012f5e5eb8fc903aa3ed25ebc1c9037a401a5eacbd517b2195c5eb4e719ce2401c7e481c1216139c67388fb5039a408a5f2c9b917ca42fc28f90c89b4304bc2138da107b539c60ec81bf1fcd39ae26f87149b430eb41d992a69b331fec24a81a2835f06bc1224d11825607fa0fbc1ff263607da685cd0b1a2239ac0e68e709a2307148ee4d0b83b63d3a661c3dd0f5e0422655cbc5179222045e641afaee206ba22ccbf3178e11645d245d1805a0cf2097c48f025e0f6421383db0f52068c14f8cab0ba206142644cab884e0f04270943905d9323632e865b163d17462478427025e0f6c3d481a30f560a7c1b8955507b206142e88c8d192f0ecc19b4c8d825615442a982ed00ee09348be4be5937238d22e8c48f025e0f640c29423084e0f6c3d5955502564bb432385d122f920be019939e8ba31b7c1ec96412c52109c1ed96c5026222b43568619030a062429985d101d10bd6766853f1c9d09de32b910a835b1e2c885412f884e123c14384c905360d54097919906e240f2097c427091e0a1c264829b06aa578417a812f035a09341ba934f0196154417641ad891e0a1ca1182770dbe06b213bc427091e0a1c264829b06aa57841eb82f5025e0f040d192af06e209dc9a78749230d06b6098848f050e109c26482f5025e06b45f2829b105e508a5f2d33d0572498c9a78375049920be3fc83552bc21fec1eb885111590ea62648355076a4cb217ac427244204ac3f594e9032504be0978427091e0a1c264829b06aa0dc4af0903d05ea5552097c427091e0a1c26494230536057c0d191990f5255541ee922124ea45f41aa812f0a9e15142a9864723120bb46628375075201749a58703105e2f9435d88a91956330c6498ca7192e323410788431709330e6858d110f0a330a685cd990f0a35146854d99997e35161a98843174d32ae41790b3195636645f3c353108633d25f2ccc5105e1fec3ff8b7d1b4120be4178c93194e076464b482f905e35140ea8d10905f075c0f08d0a85eb101c1eb83c122fa153c417864905ea0bb43e182cd05f2505a17ac54f0aa60bb417a918896fb2df45f38be50d322fba5f3c6950d262f9a5becb7f16fa1a445c356158f2e42aa83dd61520f61e2c83a56158f2e1e3486556118a2e14ca5f0c84303be169c5f055e1884e0f740c987eb2c7509de247829b04ee09340a984c900ee036c017805503250b0616096c485db04bcb3f42e985da0ba2696c2eb019e34b2256c5190959570601c857128c64f7c05488d7119a234c8a195c0ab77083c31385670d9623844df96b3018d56b60e9948aab2b1d3c11652a190724a82ac9c50f0a221bdc17c87c3278e192c3a29344ab1f18ec0f99346a673014c2ad933880cf159c26b948f10ae019a90ac51f242948662b89218ab1b017caf94a1b8146450c4a380c30c4a286aabdc20f2cf155ce8a29432a81300fca049432aad315b45fe86730baa154c9d655678b9e5dd2ab1c7612ba9557e5c78eb0a81700e4a0592688b6f01ac2b685b6aab7007c9cc4b738ace0814a2480c3002a2dcc47055598ace25a44b6914312ea2644a668bfd0d261612a9cd53921555526aab909eaa73427485287b71d6154ce1bb9308896f0b0c25b42e985d200baa96c7c9100921763b5887f09162014511885caa371724add4d018e1a3402a89d787023d0e461758390aa1f016414d934f06aa40f42a387492a074d6c0be87c30fda0b6a8dec6d90c7617944eb933f2b8a01ec8de42b98a8e54b2159c0370109001e15c80070565460e41796ce8ba3174427e4cf38f56460a326c7bf0f7219324f4d28d13d233caa55c045295553ce10782051fd512ee25d8804a9df206c42c4a298ece21643cd89f514515366156800286430ffc1f88320a98b07a494754b18ace359cb2b5131ad463b8446a913129615306a6695112ec552c64c79762a55715d495554ad8b8a5a9aa4dc7830efa0bdc39954818e8e3352a2dc96b2a6550462ea857103ae48629f7c1bd27dd4fee362803f2dc54fbe33588d329454f96035937aa5bb257c4a792dca27f500c89f87b4987b1b843238c3c9d37019474d53dda5a6335240cd5d70edf154ca004067840a159c07b81bb0d8a529c33593c1291e452c482890f1032122c3b788e504d25584a19816700ce289a680c3511a0144c646989752286484a621c6c10cf90e3e1c79130977708049d549f38fd2174c3df917a897727cc3cd44b7884a58fa236c2c32c510f8e25d83e3096d115e22b845108d2119c5e5445788ae2eec2368c4288af116422b8bc2a70b0a3426451eb87362ee261ac7cd23d652d2604c4b323a252d2600cc3518021a446044c358d261a5461a537bacba5444a19536d86ae549a8a8c037060645429afc04d0a5a01cc04f53558606000a9a9c70d0005414610390509c531154714534d84a24d32992c38b2d0149ce26c9272a6471e5cba0525d80aa497210fc5c5043d4c3e3cb9742a61b) (ReplayFast.packedGroup 6 0x506c09040e7884e368407383ff050e13220cbc8130d2a12344e34131890a065a095ca6d005d0496530802e81cf368407391d702561ea420183c1024a490c0c480f0825f1dacab041259b424af2073c131025e36643d48493104606cc095827f084e0c34a61828b01ce04945e38b8117ea2f745f88be90d2a0c2c1ca412581ce0a2c0d9812b04fe208c3d484931b3204bc0988203024a32ac190893b10f22faa092c131104606cc095827f01ce0494101c7c90faa2f7a092c131025e36846cc87a908f2124c41181b3025609fc186828b230e109ca6182bf01ce0cac092828706de04c41058203042a29c41ae829b05962d6c078421590060e545038bcb241658e2101cbf917c62f345fd8b8717361fc4401841f0cae0eec40b82e1140e28444a78943139e1b4c1018440841704c43418b8516fa180422c82e107b21a545fc8be3179a1fc4401841f0cae0eec5038943041608547d943d982622dec5c18b790cae200c2748a0f1412270c8ed81750b5a042c3d283d905461c3a22ccb9b0d2a2db2195c42717b62f145f687d506560dbe161832286572dfc5f58b930b5e2fba190cbfb170a2fb41ca8bf681cf0a2c213830d298606cc095827f10461ea42498403230e36646d0813107821f84b1483dd0656490c34181890c2e180c35b86b316fa434c72a910717aa147407391ff21d10afe5d68b7117522ee45db8bb317621f5434a887d2c720e545138bb5134a59443018bae8517109c18694c3036604ac13f88230f52124c23c91871b32368409781310516133c43b88ab06de0afc5d68b7117722ed45d987d506422e2cb268a07241658e434c85fd175d0c86161809906410afe213813108f2530c1b7845917ea2f745f891ed06160afa2d7c8170776344222cc42708f2530c3ab836f97962fec5db8bf317ee206c3b5836f10b10c360d9812b04fe208c8ee830c872b2204b2a436fabba289a195c185099d0c360d9812b04fe208c8c38da1025e0c3483884271ea62ecc5d2839516ea2e52186c1b3025609fc4119187025e109c7a9845886171f2c3e88bf6857f288c401427f84fe58f2095c2bf04fe488409587eb24920f6215fc28706de368409884cf057e229c5ec42bf86de461c41181b3024a156c6d084cf10ee0c34a9382bf02621ea423c8d99025e1b943418bc517de12dc40d8d7e857f0dbc2ad864f10461ea424991871b3236840978131084e1aec48886830d02342c08595272c7e18f414394c3096e30c415f82a310ee229c1769645011e0c2c5c68b9123d62e5a185c85b0b5e0cac1858bc88657107c19545af9412476c2d786f901dd216e5d68be317be2f7420f87c910b90dbe41187a9092611e48c38d991b4204bc098842711e61f9cb5e963f0546213c42888771152229c40895cb1afe216c1b78b7b175a2f8c5ef8b912a960b8420f839b2c4a289a6bfcbef17622f6c5f58b930f961dac6bf964c86df23cc3f396bd084e58fc42888110f76213c45388a907821ea4201924310ee0a8c8eb8823092611e48c38d991b4204bc42d95cb2c8a47ac185cb8317f22ed45cb954b0ed60b841cd8a2706de249c05e830b2cff020407751eb8f9647aab22c68b16fa17bc0c491ff01dd47ae4018a07141e482c494962f17722e6c8f582e12f49572e2138b7581320c9a42dcb75179a2f2434a885b144e282c8b8962d178e0b1c5c648f39b4223cc95ec287099d24ee445887d17f123ce47981891275344617087f3083e5934503894f2416250c22082152c7124ee1e087a90806490c213813103663444b3f84931b32368425192bd12761acc30188ac9277109c0988d112cfe24ea5c2cbed170a1a545fd493b82be24ea95ec4a302be1b7c49dc93b1987018407748f383660f043d484032486344443b81251046461c09783d911e60c36213819301020f743f087c507b2014415195cb01760afc0478cc314ae29c452982e11006107c1864d11825607e20d9c7a9092636840978131257a151c2a981b304fe5af4910812b099e1fac1ec945d1a224926ae59248a57b461c097964502564af2b40cee90b4e3cfab2ac803144658bab22d187025e1ea42499655257b49541ec493ba13a4034869893b219d208e3d48493230e04bc0dc88232caa06cc1ec855324a9208e6d088230516133c3728e70904706e43d48493230e04bc0988427050e4af4b2a88231cf21a0c15c9644acff13f4a61922a904706e409888230d0604bc3d48493257a59541438e7090474af4213963f2e76109cb1f87e7025e2144411930aa57b368414387a90926461c6cc812f084e0f743f083d90326012c3d781310136023cae58619257a28348ff80ed084e0f743f5924907b14af60dc891107b24af4b38812519c602ec15f802f0a92153c35a5679a156077c0e68f509833306432e8c20ace315042a286b4ac8b4954b1f47a99b42109c3d451879b42109c24887a98992068c3d491869987109c176802f07b2012c0c94125884e0494661487990f22fbab02ca5705c2294aaf0c371053e581419e54eb80fa15dcbbd53e59e522e3c734539fa6364e7c5c7900d2192434c9f290bea73f3a347648ed127ca3afa98dc0db1cca4a9e5c78f269ea74a9cb624f4f9d023ac40e68ecc9a17150c2a7868099c7342c6718f4f03ba3d4a671cd0b19c54bb60e481e11fcd46267c08eb103ba42c26d0c12f0262)))) (q (q (ReplayFast.packedGroup 6 0x41be3c5906ea4f31e5c1ab9098a40715449014aa988a22aa42348af688a3114422a8abca0673e9c3cb9099005a4e643c590329f4f440c93c8fa701c63b627d3d24f09c23e9c0729285a7022e3a7d3cfa7220548ee00982b09f4f4af49539099250a493c2a78543004200ac898923b0372167409b90b72d723e9a91dc51b007e13b4a718969072e48ea898c51b226255ba95ec0a7250a02f49a052a789c243ba942d103249e029c26f84e124f2039406e938127c949e63cb90989d87107c0824b9789c23b0c2a785492ab22e5c76a525396122b9c2248af6a49f137c86c52498fc61c52910c14708424764402490d80060d444864da38a8e368a4e9c5570b824dc2369c6d313a605b2901c02d067547aea2e8ed8a3bf218437086452c4228ac2f385ff2e9204fa653d4d7231d324e64994af1f49324e0ee91de9923329c64995a11921477617b91a30ef9475676490f51f3e507486451d1ab32163a8e5c409049946f63fc8618a35342dc1a39098995f4a9c78c47359b36339465793df1ac11bf639987350dfa21b42bd8782a34f0ffc4338730a30f01cc17c8732a2b355cc9175145971e36d2894c8210fb622644254c9b8226326a891c41b2a5a474468e4fb989220eb47d943e787420c241f384b89f670a1c9514f53904e21421f4c7dd0e290c463e394e7100a0fa48e64105aea60c42037c06f0209368621091d9100d3496323857d1a49201e3e588069b33051423f89429337161c4d2899b0b653636170894296e3229c5b84d8391220e842594d7f822a3e9250fca1f1c51231632e88c49a9319ec8c04d218dd646aa1d7c42b075e132268ec47d0965344615491be996b0b8c1874b7b8b821a0a4d4c531249d116622c88f52ac9145ea1c85168bbf1fdc1f689a90bbd205e40b8b7a9957515c0684c9b8826590a63dc115022228e263bca5314b20ab453644598fea0b9c22c49e193c21c9a50fca1f141652d25bdc88b0cb62dea63ad20f2e2d0bde3be82f70f051c66945871898df00f41a680aa989f521c9794c358dfe1ccc272802e8ec7189c2b380a30d9656ecada87650ec6031cb0e86a0984311f4170841728893076366968c9833555c0304bfb926e46f25fcc63f104a1a1a5fbc52f0e5257da5facfb12e11143e3ff87fd0a1d2fc6ae9914522b1070e0e181db1f912fbe3cb887897d757fc0614be9aaae3ee25f1c3f507e209325efc115079d10c621884330c412f76211842b05b12f6e247849106792f6620a8c3497ab45740034b6b8fce0f724d1c56712ea575402f9143229e028c01c89a32bb613bc3b68b6a979b158428f95089797209493c4bc985c20e6cbd2493b85ce1dc48fa45ada3b626bc49d85ac978f124c1264bc585c20e6418447a1a416462c42c87a10bb92ee637f8d488edf15ec4b4876f172d2ede2ce9668976b07ac320927525f609325d9c34520e12ec602f856700721484a974baf820207a4027945a975b22844374ba9902e04c221fc455087d2e6e53487b497331ed410c863301ee31ec4704b978a3625a44b695d713221aecbb14b91a25232a25c6c66b13612e2e6649118970f01f43968512970b0d449344b83a26649c24dec843276d21f605189bc832f195c12d887d032d2dfe087816f239652d2462c46b022a23125bec48f115213325bdc4210f8e58c2426c66f10992de612f94e696eb106c3e582592a8e469c8f9488d84be044444694e707d2553a5b8c42f23d1023e04780f096db12749d34b5b99ce469caa24a2b8c8a1aba511c283144302cc0ff448d8d3212349a49639135228aa50bc89d099527063f0962a82b7056c4e049c7828a096caa249a5828e05c24cec1470b0e044c2ee91a902e123163e883cf127e23144ce8a210b6224ee3d08844926b07ec09b4911898e3472242c51d2ba90f1628c8b8e85330ecc45b41278e7615cc4c54123993e32646b64091926a285c14c8091126a036c0918d7d009a028401e83c519f2072c3168127271236346b6835112210f1666081231afa01341e18c75271234346b6951d11a6450c24294cd18ee360a091c04d09be0f141e083c7225e173c64d813d0126048a49ac09101b6039499883c3078e00c46868cc119b635f401d951d11a6450c2428d83297a35b4a1594cd23aa33e2242d143090a50ca488d049279d23ce31386bd276d21e669e8cb51b0d21768a187b490af151427c465190ca4ac219ac6df24a509263058605116d02463288091193d052e42b948e8123035c048824907f60ff4070807e8123014c3de87b1078a0f0c1e08c9918d2038c1ab833518de330468683ad07564a14690885d19f2216c66d814b012121763de87b107860f04a8b809190a20244855485ba8fe12b447546518ca200c2193c3fb07de0c9cba648239a5e314c6274091869e024214cc2991a411ea689192688ca3038c657463d8ca20342301c6c12d6d16be01985af015518064958a132c9916be98f93b4890b0174bcf4479a092234a22cc489028a250a1ecc05f12690e5626f84e50e350dbe01f920309e10cae27184df0a861a142e9432190624aba186c4df0e390c2e24883ad09a10b2e3e58802857f125445084d085170ed4192427f81e2318c07641b3807606ca10ac51d171d082e10a820b0cb6195c5c84215983a308432c8b98841730645c94203acde3ada047c0ed011e03420d9c1dd2b02) (q (ReplayFast.packedGroup 6 0x125426642899122268c14491b7112216c456b86710c222bea338c8910bf62bfc3038afd1fba13a4581961f1f6e2a5c30a8411147a020c4ce45d184323ed22d8d1ab236d0e9626f84e3026619c499a416d9122268c1d2816d0513223c580416d85060e94448887b0c0e2bf43e885fb15fe09447ee854f0a86297c343865d0512297c57e8587004200ac2708a3d026e04447c885b1133e184447e8afb0a3a05b21d2c28d10f60a142a784e30a9213841d2840107f21254249848f06422cfc57c8a8f0d6a1f842f78ae9166a115482f43a5874a21ec21784ca897b137c27187df0ba50e9685089a3050a516c25e887b085e0084013802b074a2eb443985d12bc246622e8c54f0a9208bcb2943a58aa2432c1d285d12143268c142945b005a52941d990a0a8b7223c59f54578a9e150c010802b027619fc0fe487b90f622244d15445851a0a04535487b91222c1c4d1828d1d9d0a164d1828510f54dc6211848f099943c609b8ce2864315442a78403091e0c8275cc28d09a121ee43f887b169d0a1642a89a31d7243c43039371050a515c5738fdd09c217ec308861516662c6452684e908262d14b0f91ad154651145a542858c0e0f04142545790f6268aa22c0830a0226729b8c87b164d43c643d888516790a163fc85510a9e008401586150fc24abc418848f050a43c275cc891134621ec58448919346224442a8eb8a49f2c9c2748b4491234dc49278b531346139427184e1288a587c3ee91ad154646445a58891082e0e841718af70fea17ec30a83bb08f62ccc52681471286249418786111d2151169278fdd13462d144488611163213a43038b26a8372b9c5a2802d00422a8c9f2c2d929b14f3e58d8b4709d22ca29dac4df09c22f929d3cab709d22ac29c9cacb09d22b1a9c4ca8709d22a029b8ce6913454d262748b36a683137c27193358fda174a63dcadf022a2c7a087cc7b15b6043c520531fa4f2221458552f38fb63c067808f8ca59f153c2a186850c0e1a1a448c891112e2cf295ece9f13454a9e3ca8878a50b139426f96b087d3139426f83e8a4f3225c4438b3e972f225c5cb524f9122268a900c4df219d46de73b89a2a2bf5c6c16b4f4189ca137c7a04e6b89ca39aa878c137138143462a787df06553bde01680210fc63bda865c02d2141430e3c98789219541be3ab8ab6a06700840139011850e027a445ca7514e2222c5354ff18d5246827eec9a309be3f4e3c990c885572a8c5a294d915cd0aa6bcc82a905562b827dbcb091346138473b91ad111e2c1458085010bf62bfa748ce9116313e9e247833c9f3313942708b4122f22a7a7c6c7fb10424aba7b2cae11642291c59684130226266a7acc65714d53d2e26f84e1013a14ca7a0c7dd0e353cd626f8d64959f2b3c4448ad09e030fbc3d891e89ddb137c2708b4b1666140485f4ecf9d9e2cec4448b3c84df153c015826f2ef13b5626f84e1218a147c85d4ecf911e224c5a74e9f9d3e221c44a8b509d73221c4488b529d3f2c2c43f8b069d23020c5264e779cd22c244448b069cd322544488b4e972f225459d49a3972e13844d18eed250a493a71cc20f2851359e3a7966a93472e5c4d18fa701e12e5e95389a309be3c0475c8c632206137c4d18f011d723a4471c8551005a39a40358b971d9e3cd4ac54b9793463c045cb8e77220639a426f8eb90a363a44035937b1daa38e42a88543005a50c42e2975728e52e5e4d18f01220639a426f8eb90a36359c84c8b971c7200b402184ef0e0658ecb418e9e9e6b26348a193929e03493c881851b18c62e3c6b390989d2342dc4d18fa71d223c040e481db1f6e3d940f09431204d3c064d18fa71d22440c26f90112262318c780425ba2be50d412d93aa8357450c4ba81aa9e530bbc39b4e3989c243bc8818e391ace426426f90d913461edc76c4ef78fce0b6271ccfa72062440c7768fa7134642dc19f84e103aa02b446c88d51226263c71c9099099e12ac0788f290f223bdc0678a7d1e6a5d8c1c590f09e6b160c12d8afb013628f277bc4ab004e152477b4f2989be440c7768fa713460cfc85b81d5015a38e484c84cf095603c446c8913004e15243c890db07163bde0688ac304020e6c9678a970b06027457d4e39867e02b446989750aa2137c2a484e101b63bdc8618e39269a5a4486d872126693bde27092849ddb268c76c4d6793463e9c1c980ec9347268c8814d0991c2516c4714d078fda0f82676cad708aa2baa1c3c38715f933ae059833a93471e5c84c854309be138481980d71e96331407089a3218638e4794851f19d607b40fa8fd328fe3e32675ce390a3e3ca4868906f179a07a44c88f8d119a5dda4d1d0b70f2e42642a18f4b198a06e407080d7206613849c08f59221a2ffc7769657131e26344c8928d12d6233468381e91f3237a46758ced1345341e9c09657132223344c7896b251a26342b38d671fba37ec6838d091347577c4d14eed8d9606e479a8eed1e82562c0f4898f1dee4a34a8a4f598f2e42642a18f4b01c20d6c66280d7206607b40fa8f491cba159c2709381005a008401c8f590e060b5c17e814f040a3fc27acc03907b213bc0b289691eb246dc7cc506f9c723ca48688b5f1fa53d2e3cb909909be00b47a593990f16436a7a5c4e10f2e4264070938124f2035c2a8802d066e4e641af906f0f16459487892011e95) (ReplayFast.packedGroup 6 0x591458a8b1b16221a442a885490efa1d9c888427784ee591458a427796362c640b68b110aa2153c2a185490e42249c2fa8f910efa2c343b38276924f2c64456816c883f107c4938b1713ee2c6c43f89a30876106c210841515f628fc56c88a90c12039c58c8b0d02a20534587848d14fd10ee58b8b1b10fe268c21d8afb076a0a34454842b16321f1c4028a07241647b45628491099110ee58b8b1b10fe268c2a884a3115e20245038a1313b6253c4b2843b09662bb41e1882712762b64212963f14520eac9a7493b89662bb44138b1b0aa200b401080270a9200ac22f845d024a2abc33b832d25ee1e0c5628b131e5224ec58a4a2989ca138c3f384b70f862abc1cf8d3e896711242258ad9096e2aba21dc48110fe12cc1ce839f158a2abc196843b15d927de20f8927162e27dc43b889b11462c6457d87c708362014509896514520e4c1d883ab155e2b142318d1c9453107c4938b1713ee228c57d855109ca15242708a29013245e48bb8b1505d61e04562839d0ed2425a514c927162e107c4fb88a3113628a45868b1909ca137c3ab917b162528a651f8afb163221dc58b964b141224f4aa88ad92b9613424fbc9a3112a2bec1da828d085646d2493c41f0866204c58c88a52335204e1f484d0883f1aec2708a99083e2c5c4fb8b1902da21dc455889f15f62c6c20b83a110261204b22961d162a1d9c1718a292aa643b4bb18a27131e249c4b59683061127de20f8b170aa200b445289a325e62c6c4438afb051a10bc1858b7d0679107e54c802d0042107c58984d1163227dc4d1889510fe2bec58d828d092a45b49f28ad893ef21dc44d964f1636591450389f7162913463ab8b12883f107c4d1816d112a21fc58c8afb16361f8c14684951f1a0fbc23fc8790726134220fca99083e2bec45488a316322c6c95a8a07241647b45628491075a0a3401080271f66027c661441f90ee2a6420f84e509c60e8443c847f16321f8c44d8b1b09022024509896509664b743e188470fc62f7c56c83951ea62abc2258aeca5bb15442a487fd274636ac3b38b1497bf1f8c2248f5315d911fe251841f10021394016802109c6009c0158833256a57344578a09142624f44b2933515da20b48c895f70fd22b6458684612a562f7c23f81252a8629fa93cd27916493806700851b1c0549e658b84e91685339e51f84e9148d2be61e087e70f8528ee5a394ef15e5257e030968087c742ac4af83e292c311244ea90ab12bf257c3c596328cf73d4c19d43cd890211ec57c426f84a219ec20d826f15c22bcc5a384492a9a25841e6467b95ca2d4457a840f08924b74aa6426f88360944a968a071412284c905893d12ca49e456a95e9021619ec1378aef19ce28ea93cc47b097212d42248ae910361e3442c4b97972e2c044498b06a3e747cc93c8b00acab139427196550f8543c6010802b21e2298a978c02100564bc2b42c1350ba559a61fb8403099159562a7802b104e211c0da8e78aca7221443f8b3aaca304b433dc7e50cf559363f28f8c8cf7137c271867b0ba531ee63d8a6aac9321fc4498b3eac8b1394270961d0e5d2d363b58b4cac7b4c3cba0908a8c03107c1718601061d27de4ed876713ed58e63ab8b26872b0b341ca5637825629d222dc7570256116c5794d83960a2b8c2308d8290eb12ec3af96c310e93c6e0308f1a9a771f3469d4a97952e2a8a929cced24a558c6b1282ad0eae2b9ab15cb4515c2118458156258eae2a8ab10c757168158762a88021004e152401584e105ee30d43be55ff954e46fc55d412b805a0084013802b0eae04aaafbc4e509c60f0426e554b947a2b5c5838aff2a962bf2aeecaad08c22a9a676d34919d957363fc87fb115d33be151906f05861d5c67755cb858e0e563f583949e5313942708f28ab4358dc546558987ea5732aa5c113244134ee20a8d3b2969551e27184e102b217ba139c54f005606dc13981b4aa8b139426f87c50f8e1f3c38a8b42aa5f1084402551b8842106458355158fa61f1c57247718ee25582a73cb4f2a5a2d12a6ecf110a363c52677cb4516062d0c6778ae096a722440b68b08850b05b41428b52a9b3137c2708532a9af2594259506fa95e41bc55e54af8eb61d645a2545b82da21dc58b8aed15b211545ec4bc7829a2f1a9f9c69316692d363b48b4c959b1d9c566534988c2113c56a5335882e11ec2278d82a63f11ec22784b2952f2a542308a96a62b11ec8cf527f84a22ffa5d6c04117592d961fe8b648643125419051f38d764c7a8dbc0392b112f7e3ec8bde978b105c5e251ad882647ca446c46511193f1e0398fc6a27314c4a8d50cb88425922629c88718a5428601f84ee97ef15dc5fb48078842201a5d4c45b17510afe21782be944b1b64512505f809e5c8a696c3ab1a592dc63ed8b70970f15dc5c3416d906605b2062c033018928760198a1c939315dc4e44fb798824c52481c035120519ce2b686729f231b94bbf4bff817a14fa5d6c34d22712d961fa94dc917b135c45e4b1f8a8e49fa548c1d317fd267e01a969c80230944008499daf224402467c037119d23f60dd8b6490f7545cb8f42af83b24fca144c4e509c245e20b6c28902da133c157828910e715440168c96855f0a241d6828902da133a154c2a9153e2a541578a908fbf46b43c04671a6922c7a2d8c16d051210bc4d1828528b6))) (q (ReplayFast.packedGroup 6 0x112422f8a0714262bdc53a892d231625944169191065a550c3f48ad1151a2c9c1ce847d09720964526836d07ca17f4599436d8d16083c9e4875f06d91dae2288e7716a60f243b58b0708c2138419f870309be0084271802b2156146c2908e250dca428c3cf8b2506de18243f48ead0ba602cc09a479f804200ac270859d0b4e47847be476b8fa62d4c1e48703004e152422a846108d633b452f882d065a550c14180b301a22b0c07680e907260ec40408941152d115627090ab0dd6146c5ec90030dca1b7c85190b30b4e163c0e994b8861b132c047845116a61154259871b0dd60c3238dc75b157512ce1e484692bb90c36265808f08a2115473b83c909be00b4010830d08cf0b4c269430d89ca52d48df8bd914120a8c49e830d0fd21d6c08587d30aa200b455891ad146e573c1d5833688ab39dc5a78b09157a106c1cf845d1a2230248388aa308fa0eac5684451892a228c146816d169e105422a8af71862570c55e845109651156451816d09ca138c416919123423fc435287e90d162a3459989a1164d023e26580e71d9e268c45b808f169e2cf42c194b51422230c59e84950aa2139401684e32156115455e8aa908ce20b48c8955514ea1fa40d38337164e2a347dc89c7149911561e4802100560ecc7d98455026a1244311445587663ecc01080271089023e76789a3116e125426580e70042009c0478b3b082a52d4504893d0e360ecc7d98a4508aa11ac53594451025115619f87d307921c0c27090ab079e326c28d845506de02cc756471b8eb62ad222ac10b092231ea047cecf134622dc24a85490996039c01080270b061c6c855846b08aa11a45388af515760a04059882d065a0ecc1d780f12a86023c04f471b81ce160c76784cb296a2844461871a8923153c248471b9d9e268c45b84950996008401390ab08d61154234871b07663ecc3b5884514b51dae27284e323221fa4311471b8aa2139401684e31552295441691912a861fa419b8a7915623ee44e38a368997039c265816d10ee1c6c24a88a3250a545456f8ae50b06200c50889cf0ed605b443b8021004e0ecc7d98a390f3e2964422c281102702cc1d7809f01e11e7e32d82610dad1c6e38d928515ad1c6e9428ae5250a132c0b688b70e361dae3ad8aa68e3705b443b841b0f8e201427284df004200ac3b58a95058a0ec438d931d0fd2026456d8a390276223452c86e514451dae5098965140e24b427284e107424cd456a832d15820b8423e836b224e1d7c3978d8289974a1457344b3a3822a8a248c7e90655107e57784e915e50fae53184e914d90f8e04f82fb28e10e5e3f18f8c84c7033c19b412594fe551c58740e781ce2bec20f8b110aa2152444b89a3072e22cc58d8481024a0e841ce839f15322b14557828913ee0cb425b877d15da2b64696881b0966103c53f885904ba4832092c41f1622039c57d889713460e5c45988b50fb62c6c2408c4109ca00b401084e3004e00ac43c87c31022209c576896115b210a4b1f89c10546042c13183e30966113454c8125082e467cb0084b907d623e451f4263805a0084013802b04c609940929601147d0fee2688b18872f0e5c073841f16222bec44b89a3116e204c58c439787f621e41c9839687f7039c57d841f1622225c4d18899162e106c0168021004e00ac7c687e30fce2c4c56c94b51412284c49e89650fae2abc1fd8aed065a2b141ce9123225a117c53f95a502490feea5a8a1312ca1124b0a89d4872f107c58880e715f6225c4d18899162e0f041e183ef07f621e456c8aed0742112454c91bf05460c8a073c41f1622039c13b8397092a227442283ef09950e5e0738b1b083e2c4444289a3114e2c5c2a885491276124456287830ed60e6c1cb8a99155e3ca425b8b1515b20b9ca5a8a0713b6482c393879f025d12460738277083e2c4444289a3114e27dc4a789f701ce107c58888851346229c13b8021004e124249dc0e71636107c58888851346229c13b8021004e24ec4fb89af092301847dc8491013e131407749f789ca13843af8767223a2c524d7c8851346229c4a7c42b0923124458b8fb9099228fc13c8421101229fc50386952416579a49dcb1b0a9209dc2a88ac50f061dac493d30f211921ce1d68c96908b22747c689a30fb6224c58b40e781ce09de1d6887281cf039c13b8b1902da228458b84e10f8e125443b84e31f6628fca978a07129e211426483f50bde2194b1e48458a9e00b40108027005609e41408a7f024a06c45d4913315d9039e13b841f092a139427080e7162a44ac422828710e64a8a422cb1902da228431040e7963205b413b88a1083e12540738621087f0ed47d940e7963205b413b88a10e42107c5888b0f092a00b40138a99087e1a2c3498a7f0c4210b40a680e7252e0bec8cc443f963205b413b88a11532107c2a4854f124e1ac4430862101cf0b8c58c816d04ee228458b87c710ee200c50489af140e253c4ed814d01ce10fc3cf87270ed23ee4562443f95b2080458c816d04ee228458b87c710ee107c588802d0042009c015843f2a86049432d846b108910fe56c816d10ee2bb4a2d8e2911fe10fa493cb1902da228458b87c710ee2c444018a09135e150c3fd854f09ca367c87d86190c420a1c81486cb220e1a144d39627102220b456c884508aa2bb213bc41f0a9e152413b86af161e) (q (ReplayFast.packedGroup 6 0x146c2908de0908b039c1c38887279d204e52f888714ed11ae3eb808f0ff2039c2a184e509be008401584e1102655ac405971d0e2a206c09e924f07d6211456d846b083d2116274865d15c211ac7bf481b89be0084271802b0c1e5a12409c08f050a2d4c24a96128faf039c26f84e117ca1f5c631808f0fc210a401383db2d5a27023ebc0210a8602ec19f808f13820f240738027005613843eb809f026e0bf4161859d2f264d4c003915d29a51f5e047818913811f4e95d90aa8f932b945928b4f118a29c23b8caa115462a5454d8a53182a23123b5ca530742297a38dc02d0aa24ca2246c8af115a10ac9c2426f87f20c82047c7c90ee21dac43b826f011e139426f802d0042138c27087d3115e22b4942828d0e2a134c8bd82d30e3610ac26484010926123c36f8aa90bde2ba456e8adb14f6123457347d38d4a09ba3e4c08f04de1dac3e4877108cf4a1423347c989ca137c1da9249115d119e26f802d0042119a3b8c26f09ca137c92487708f3f2a6c57e8399158d1e6e2a7802b065a06d23b8c08f0ed622bc1d988ad051a09bc07393b50ee210ac1d782c527391dc645783b3115a0a342a8802d0042009c04f8fb91f4e4a8a38dc7eb054621dcaff871b237e1d6c573471b8e362d3a3b5c08f04de0a14352c7e31cd511fe1f783f908fd19be8749111212a3d0c768834b06ca132e01f941489730aa40014455aca659245a8430b972e22d44d142ab9422051c461817084df0c2c15587e501ce023c27284df09c6009c27089b92ad602046bb87c31022209c1378af3168e2d0c24384550ba6042c8c7818905fa291c7cc887f084220245038a112416230c42c877102e21d7c56581451a5a2a1a22ac66f108e2cdc44089a284df0c2c15587e509c2039cab584e509c635dc3e1808f08aa09bc33788472c92268a137c4e101ce0c2c1558d77083e11543f2956b09ca138c3e188271372023c2a7854309be0084013802b0ba6463c0c4826f026a06d425b8425280a02ec18d966f23e20d1c23ed2ed14a909be26f87e509c6174c2708d77005a0084099826f05b64d4a137c4e109ca1f94ab584e30f86209c1d880b309be1f9427185d30266042c427827f0e1a21dc1408d3b04de2b5a22ac4e101ce26e418582ab011e0084013845505fa027c8c7818d2ca256e41868a7103a2107a22ac4e509c22a848bc8b4916a21384b0e87671339107e855851b2149106e20d8b3f27e62a3a20dc41b150a1a44541441b8d2a1a6459542ab811e0aac142430da02a146c80d4273813e2f92096c42d1f6604b4247832104e6170c0fc42758a9e152435a82750c450c2e04793cf24f2039c2a8854910fe0c2c22a838708361204186875f27461e0c23e84e92a5a281c504920b127a2164408881b08a2107c56d832d0fae2ac223ec481083621fc59082cb140e482c42c8a3b10220cb42288ab715c20e7c22e8c08861b023cb2280e7279e1384186899d09d212e222ac08f279e039c270845509d211f4b22899d09731d9c591447d811e587222ad2790616023c9e7887f134622a42a48551061a1e0c7dc8622861b023c07384e12c8a26743b38b408617023c9e7927910fe268c155c5510a9222bc155877d20de0eccb1e42abac8a023e073808f061a0aac93c830b249e05b444488a3070e11f420d889109ca13848958455073a4e4a23ec4e10aa241bc26f854908fa1e5c23291f1074e1e0223ec55111221d5caa2906f1cd2106c25c8a1312ca283c4fa84a30ff61394271854908fa1d7c3c0885f09760e9c1d08a9f19de0bac19183ef084a272a23ed10120de1d5c3c6931f08fa107c1968aca8973539caa2880488fb1e6c3b49621169511963c5979088ab21e43fd84e509c613848bc87330e5e0b7c3af885f0f861f1425d8521238e10feb128a9e86db339c52042ab85560c2e1868ecf134622dc24a836d087e0c2c04780e709be13844dc8621010247c422a8b4f168a2cf4526932322e210844328a112a8e568222ac08f061a150c07384e120de26e476789a3116e12541b6843f0616153c01583af04f20a0406f81b106ba1a1409582c32992338a1b6c30d06163b3c4d188b7092a039c010802709c226e404f903325450c2e1868ecf134622dc04783b320dd0aae186808f06da268c0b68b53169e2d1424a828d0f920aac75c830b07260ed45678aa30c123a444a042ab96a605b401680210856108c5ee82aa86db0db4047830d0042009c30483e5013e0ec483743e5a76a039a1b6c8a310ee023c186836d0c1217c4375806101de0204188c3110eae2d3c5848a75166629348b8841b028e097c8e64311968a2c0c5a18a4714da106c232825f06210db6141808f061a09fc059906e861b20841b6889b109a0db444d89a3061a023c44a927886db0c342518821011e039c27184e1172e0f94207836d2c9a49e433894b50b06284450990ab139e2594224845d08be107c1f595432712097489686d5073a1a2c3498a0d15660cb456443e58ff62084228808f01ce138457084e915b655acb26430d87ca0c32228c4e509c62be2186c08f24f22c1c186964c87cb208404780e706da59341c38495113a268c44986710d4a0a34a11861e86db0db4073408f81ce023c1cb836d89c255aa186c87907260fe41f78a16811f039c265808f08a239dc5a9870309ca138c186876b169e2c2420a8455296a) (ReplayFast.packedGroup 6 0x298c52c8a310f2e044c66d440787d60a2420984072579107e5948b2511062bf2203c2892c3a107c01080270056116420392af0fc6113437595e1198511360b9809d0dd6113222cc6eb09ca138439b817308b217e426f8173004e1524b08445982e60274352844d8042098c01682d90dca000c7388c76883f098c0b980270a920f0c20984591346113422393b301a24c4c20192af0fc6212437580ef013a39c420f444d84c611644d183c307d60a242a8802d0dd611341d396ce889b1544016844d066d116614483c308260fac74f426387d60a242a7802b221206d40d88827093209ec2098263065a11340308459257a09ec42486db23964aba22cc02b02e6153c0d8827b05120fac88481b5104e098c196844d082609fc661809b013a150c94783e5067e146441991812c8a0b12226c4130aa2150c01083b1269e51d474f83e51346107c37280210056460409e8cd0883f29645388a5318ee295ca5a91c51791098e2a79109005606d441381b104f615442a1802d004202ec226841f04c64abc3f287e3109204f416d833719a20eac63b800284c7153c01581b104f6113420f8543004202ec0da84990d7605cc28c88330812098c074824d01361b6c09a8b8f1921098e2a8854f005606c40168262883f150c01080bb0a9e00ac0d88551005a107a226c54f221200ac0da882708260fac14492bc883f098c07644138ff21f6c95743eb8aa200b414688a918620cdc1d684ce87cb139426f96be87c72b5c54a839915810e5e01080b3179d0e1e63b810514a50db616f8a59089a2b5216fc45f0892296a144c02b0ff62084228817309be1384299809b004214647a58289057e593409d92af1dee0e5c419800305520cfc631935322ca0b145908a4715c225a4390811312ea3e54ad78ee8858b000c02293530f3a2c845a18a9f148e2d0439d86f1100e0b8c4f042bf90f21e5c6c342898fb62264780417389c2039c04787db02e655ac7c6417381ce13844dc82bf0aa20084013854901ca05cc04f82890efa58f20b9c18d057d057604783e316a60f940108027057e0fac13e809f05061fe407384e509c61384ab5880b0f8605740b982c52c5105ce1f581b9057e0f8c5a983e501be1384073966f2ade236c491808f0042009c13e809f08660a2417e828304e20394040887704a20db47a0979306460b7c1758387082605cc3fa8b4b15c62a2423091b282e7104c0b99353150d104e9a98a4682e710648d98145069a05ccb4a8d9911e90e1e51e8ad715862c145808a7d0772104c22c436d82ba0afc1f18b5307ca1384073808f0ff2202c27284e32ad61f0c010802707d609f404f8283058b5d2443188b282bb023c1f18b5301ce0f940108027057e0fac13e809f086609c4072808110ee00ac202815d064617d420f82c508d6039c9c4838723660db2162c463058a493c1c3962b08c213a456d441f81ce138404782bf07d609c413e8027005605742fa83e316a60f94010809f08660394202832301be59bc0408877058e0b0c9c4838706da46cc1a993a687d70f8c1f282bf01ce138404783eb1a4247943fc87e109ca138c1e087c30aa2153c23f883109320084013818d013e150c34280df2cde58a4ba482c3044a107c1a9847c88ff0f8c5a983e50042009c15f818d013e023c1f58d2123ca1fe43f084e509c60f043e180d901ca154401691910942217c1c8833c886b153c2a488610d5d0fae15f83e5031a0f8c5a983e5010221dc15f8251011e1fe407384e50042138c01385490056138409a92cf097a027c219956b10161bac30d87c3051e551c34591df1e820fac927836d0ce2043c64686d287c70afc07384df004200ac270828705020f8c21a813517ca0a04047828d21a2153c01582790362150c34280e701be0fa467183ea886b0afc260827905020a1c047842f0ff2039c0108027005613841e087e107b60f7409b85f502ba26e4ba4903287c7153c01582bf050209e40d8828d050e023c0b68285151a46ac59e8a750a9e150c342808f09ca0084271802b026a2b9c868847f164e46448e98af6857f023c1f1816d086a0afc55e83e9295d10d604787db086a0f8c0108027101e027c1f242bf850a2d4c1d982be88ff023c40d80e6886b0f8c047881308fe2d4c3ed843488ff023c307816d0ff2039c27284e308fe1f0c40dc3e90fb6493a409c7ab086b023c21a83e323d11f5e58483a115451f4e2a8802d104e09fc259c3a7067911ae1f4808e88c7118c58484b315ad118e2318ae708ba2af2231c4632bb90f8e04787f909c2039cab584e509c6202c3e189b908d6137c0168021004e1c543e987d710be218c837872f016609fc1d883a707c51f5e3e984e5011e039c270880b09be1c544dc846b0042009cb0e964520de26740598b4d04fe0ecc1d883a71166027c30493928fa7138407389b909ca023c40584df0e2a1fe4ab584e30f8611ac0138899104e211cb0e9645133a2d343e981ff04fe463c18d83ab26a62b2a3e9c551005a33aa235c08f0ff2039c2a784e509be138c01584e10fae11ac3ed8813113255ac3e18827108e06d440d961d0e2a26741f5878b0fa5204e4d192a7011e11ac5b8802b0a9e11ac04787f90fb6139427187c3104e06d47c689a30fae039c010802723e6204c30a8607026a043c4228f41109a587c04f484d8a8613846618cc512b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf3a137c54f005606c42a1867f164e29d457b8b3d151a474c573413181760a14137828d1156023c09882c589be138429980e105bd0aa6010802b259204ea137c0bb02ba137c270826f013614ca04bca711462298c04b8a5884df02ec142854f0a8619fc13788ac85130fd4975426f81760a14010802b29b2098c09d8197101602ec144842f04de1322144c0bb076609de1f4906e832f128c2a7802b01be0a0413c81b119c643c4a2292b3032e28c2131c0210056270409b8281085e00b4010802b071a04ec3f096291cd60c841d4419794ee065c53a41af850204da082c6a5005a008416c80030552153c0158393020a0e5c09e876b1ce206d4196879f07c619646bf4173822634ea082cb0107422a7205dc105051206bc185825f02e653643ed80bb04c639ac2ff809d004200b416b80b318c6154413b92d504fd09de2a785490d5e5874270827106da106c3374263820a0a240d7830b04be05cca6c809d01761544016962906760f942a8802d09660e5a12fc3c3104e104a0d7c1af01760a040b9809d076a330a0d7c0bb0502097c1c9966909ca137c13f80b3035e098c3f1871d2d961c6c2284263805a008416b800284bf02ec1408105051200b40108277099e229c13f80b3058a06bc264842305a6000a0d7c2a307ca590415440bb820a0a242a8802d04be0c2c43981050512097c18583eb10ee098c0b984e11986020404e80bb058a132496481af07e6103452c8a7114a61f341c38601234629ba162c30b0a9e138c2a484e10802124c35a85ef0836425205dc1050512097c1858551005a2f6c0b982631986027404d80810a86008413f80bb07d60414144825f0616018443b84c9259210340d78a6b14e229645188a53296a0e6c5088a5711861e6cab28c7514a106be082828904be0c2c13184c925e20fcc1fa8543004209fc05d833f2cd205cc661809d013601841e6851910661544272854909c206bc413832d255e4a3c3c187e50fc61cdc16241af8a9e138c2a4802b09c206d40d786b50bde106c85983ef1f6a07147af43ef83a206fc7aa43cd820a0a2412f830b04c60fe41e8425f87d6098c08281730a9e00ac45383cd07860ff41fc8879221234340188cf90726330c030809b013a33040d7825f0ed608141308a32879b0fac131854f0056104c4138847036a39c420383ef07d6104c4138811114e21dc1448a7714be296c1e6813107260d6c4b0962914b1101e1f7841304c61f4a1f7c71b08250fae1318105051205cc2a78543004200ac4d1845523e630c4305861701761a0409b8cd114ee2214535425f94d6291412f8b0087a30fbc43c839309910f3e06f853284c705cc131836d89be1384072853284c70a24098d61d2c79041613186eb00560db408281730fce18143098021026e0f842a1928f0a9e00ac1b6810502e6184409887e70c0a184c010813707ba0fdc2288827036a098c42384b707c20f0415188a92caa09fc8788a7114a61dac1d387cb2c0a536a1b6c173020a1844098828301660db41fb87d308a10db60b981050c2204c40598283096e1f9c01083db29864d2c13f42df8a32137c27085330dbe4e7a131c10502e6184409886050c260a24010802b1346098c5b58137050630c474f4263934604140b986110512108c74f413182e60a24082813104c600ac30980210c0a04dc8eb854301761f9c2a78e9f13460f741fb842508a2209c42381b521e2338c53b8a550ed629c452d844b1a55098e082802b026205cc30980210c0a04dc8eb854301760a24131844d1345098e01586130042181409b91d70fce0f044528b0704c617e457f4263947a051c52f88770aa200842a4802b026e2bf43e581112c96161caa79221140e0944040918b2caa03c407485dd27460c646744131820a1f9c33b8551005a19ea082c4df02e613842998173013a020409886770506184c14480210056184430285f902760414454920701c207fa082c10515ae2ba456d8ae5152a28e45b388830f9654bc507964512520e8465a8ae2820b00ac010813b0772098c5038a09142224f446182df06da1f640898a4f149628f451a8883082a1a9452383a1055a04121b6cb2914822bf454d8b1d0fe61204a8d814712860b8cb228b2285bf19dc1b6951b02e20b7c0a38b1c86db292c51a95e9055a1a9452342df8fb2546c8d689a515fe288c22e8ab284c700ac010813b0cee139426f836d0fb2098ca8d811305be23dc49e83d10546288cb5f82a884c7293c525826314790db6592841f29690b7e16f8b07147a2bfc20a89a485bf2d9c16f89a5149e098c52542df966a2cc4131c883296904c60b9861307d6101c09888270c0a298c52c8a5f14621f6416f840f235a044c49f88c329b202044d285f914c904c6203826302e6150c010802b026a1814087813106da268c4238ce301760d5c7a69071039a3dca1b6c17307d60a24226413182e600ac01081350c0a043c20388271022098c1f582890f2e0f3c4d18611083e04c41b68459096209ec7ae43cf908e59e47cd436d960e2b5c5758a3d0f96105422991ad127a585a098c36d160e2b5c5758a3d0f96114c098964723590db61b68b67079e220c5748b75149d0f3e5728af50fb20f3cb23813088b32a2c53e8883151d11363088e9e880f05cc010802b080e21e430981350c0a1134087879719b511360158021026a) (ReplayFast.packedGroup 6 0x260c33e816714223ad440480b314e10a3626f808f201a0084013809f09be138c2e987e90fca023c83783b1051a1e5c7b7428d8042009c04f84df09c6174c3f287e920de0ec404790cf0b3a023c26f828d0f2e41da146c08f09be074c62f93b90f2e26c4750914301a6459c7884173811e137c7ee86eb197605b42e592af02e607de42f961c82e7137c0478fdd0dbe05cc863810b0be2181c43b8027276a02048c78f2903ee2cc452184211012346c29441f7811e3f7443b85010bb22d241558a4882e7023c26f8fdd0dd632ec0b685cb255e1b9436f851f02e638c47198dff03ee38dc1468dcf269a1e4470c42ab88424764404428d89aa083c3b141f7811e3f742a4885f251615442a4808f1fba217ca7c878282e7023c26f8fdd0dd632ec0b685cb255e042c2f8860709ca009c270918f22f2147c0478fdd10ee15442a481731662290c5978421101228444618171028a2a0c8fe808f09be34b4564876921ad05ce28f808f1fba21dc2808b4914921084155880882db023c79a415d811e137c2708ae315ba2ba42808767218104c60988a4c81cf023c2a884df0a921ff43fd93a3162a2c6c3b38d688177023c26f809797de3552047c0bb011e025c04e815c812f53640fb408f812e02ec0478b5310ee137c270838701ce05b430986eb0bf21844299808118c60b14076906f01660c420b6c28d0176023c5a988b7101622cc2a78543070e039c124945d2b9a05cc0b6885f255e21e46cd8ce50b4e0db20b9c0bb012e10fa0b6c28d070e039c05d808f16a622dc30b854f0a860924a2e809702da05cc83780b3071a2704087438d812e02ecb1b4173812e02ec7d2906f01660b4a0b6c08f01762d4c45988b71016573426f854f0a860e1c073824928ba0a3439a92af10c213942719191101a185c04b89c102da0b7ca0d8f8102e60ea2146c4e5011e02ec5a988b309c622dc4059191070e039c30b854f0a860924a2e80972b9a21dc01680210056138409b838d03724abc408886110be1cbc1cb82a305ae02cc1d083a9051a3b447668ebf1dae210c39d8a2f16122a8c3eb8b4b15ee54c41719314851b0e1c01f8ee10152236c469895b09ca138439780bb011e2d4c2a78543070e039c124945d171e0a3405d9625070e2e3c3ea80a1011e13542cf88432d2e1f5c5a586ef212a1d34a1f43a989c202ec0478b530a9e150c1c380e70492517485990b1214a3ac485a8627014200fc23c80a8874302ec0478b53070e039c1248b2715fa2bbcb51844f1d610e5e05d808f16a600ac0108c27116d0e1e05d851902b90db61d08afc82db023c05d9252812f137c269816d03ee02ec0478b53012e153c2a1945d09ca137c27088b70dd6184c2fc8f4b0a660204233871500560084166813b054602ec0478b5310ee1f14aa58b67144202ec0478b5310ee1dc41d08ec30f910a2e03595f282db02ec0478b53101639aa095c271036d025e05d808f16a609240ae408f811e05b41b68097017607dc1c388ad092a04acb1383a9072e008401682db05be027414543a9812e139426f917a8257025c1b681f70c1a02ec047816d070e22b42a884e5005a0084271802b02561fa42489191026a4bc4a61833a8257025c1b681f70c1a02ec047816d070e22b42a7802b02620ea413c81b122661d5c0958b3716862bcc22d8816875302ec83783b3011e04ac04b836d03ee18342a1854f0d0a05b41c388ad092a21dc0168021004e00ac27092c92a2a04d466886f907520ebc2648e711cfe0b641f9840d0f3621949a98c3515962d0c54f8b4107361da498784ba8753153c05d85430d0a00ac0d88e70872f0a0401083b301660ebc5e743878c16025a047c0970176023c5a7860b03ef02ec0ae408f9002023c3f8836d012e02ec2a7854309ca138c01584e11d9e268c45687fb092a17cc3068b33149a10840a3880914260e1c34285c50b860a04b13919115ce2bdc1dc839715460b7c1d980b307a213240fb89a707e6218442f87371cfe2d2c06782e315a2120c4a643878176025c400808f0c1a29342f98b3306da2cf450888c3070e2b9cb13934114ea042c13090ca870f02ec400808f012e17cc599860d149a051c210836d1d9e268c45684950ff6146459e859d09be0f243e6838714ea5a8c140839715460b7c1d98a210166042c2e583d11a76488415692af05460c0c5a288611d4e3a2c43a439781760db459e88011d9e025c047860d149a17cc5998147070e29d414089a3115a12541da9004870f10841308b7e86db025c3038605011d0ab61568d3a8553298c0878a31022629620d7c021005606bc154433da3220cf20b9c10f298604c40889639164104c63ab8a46812f15440168873012e04c424a80bb0a9e150c90884cf2546132443b88a30552108c215867f05be28841b682a3070e33445318a71146205cc52c4387817604c404b9211092a1324211842b0a9e150c26788a30cfe4a8c15482df14420d641b6c54f09ca137c271802b09a6000c3f78c77232206d473842df89be5b2c26984b885a70b4c5938a750cb22cf2169cc8d1eb2298a146d0910f1a442a04bc2810a9e00ac13c81b100420a1c09b80bb0a860a3433f82510262128c169808f050a338c44592b314ea28c40a280970eae4a1453642d38502153c0158279036244cc0108287026e0a3445089c10b6209ba142c4df09c2)) (q (ReplayFast.packedGroup 6 0x432480690bf21a605fc0c881890ac23e24a478fcf026206dc0d893c9224213aa098c08f09be05d4092861f09c2039c5f281891f1205fc7ee81150dd6403404c815f0dbe1aec10084a1049a0cbc0698202813305d4092861f032e06240c880990262023c07384df005a00845b586a505b23e24b22961d213a000c1e5815c832f138426f8be501cd04c60ba808f1fba22bc073808f09be1384b22961d0262432409783ad0f2247c20bac0bb022a039c0478fdd0aa2153c26f8021004e00ac27087f91016203430a85fb113e22949578be52c8a5874418809f026204bc1758d2d092e23ea0b9c1d71c710456092808f1fba05b405d811502e6202c957817510c60c84459417589ca1384092816d0176023c7ee817310164abc0fb872f0262154401684e302ea0cf4097417589c204940b68543017604540478fdd02e6203426f80e717ca153ca2e817511663ee41d681af032e13220bac12502da150c05d8115011e3f740b9880b255e07dc40684e109be039c5f2854f28ba1544272802d0042138c013802b11424644430827528e2186c04f9547075606dc1c8832326160cec06c893503fa0b0c0ba826e84eb150c05d812502da023c7ee817310164abc43084e509c6464445084e1022a07dc39784df01ce2f942a7945d0042009c015840505d617bc04f918f1dda063494b81b7138205d604784df19da07e4169909a82e7138426f80e717ca023c7ee812502da02ec08a84e5005a138c01386190c4622dc4568a0d02a2064404c886910ca102c3978fb905f505b63ff91bc822b04940478fdd09be138c270816d0826114430c8623141a0454432979b02610456092854f0a920c2c13a86b5085a04520b6c821025b58740964131811e137c86b412f969a2b34569412d89be023c1b690c8822b124c26483b507660b7a073c125161a04b458b87cb022a039c0478fdd10ee200c05d8a07255e482c40881311f1a209c58d8aed025e121c56289f710b104c658c84d1022a39aa096c11509ca137c0b681310e2a04b20b6c0bb011e045426f8f8d16365874b228b1502671d9c86b413196220494586808f1fba153c2a18b1928ba195c0b9412d811e3f7445283fa822b023c7ee880b162e1f140478fdd10ee200c50491db141e270c3e280e7024a2c3404780210056045408585b30f4a161c587812d163205d458885fd026604ea096c10b162e1eac3e2808f1fba21dc010802b0fc61144589813d15b21c3c156875905462a6488f8aae822b039c0928b0d011e137c09681151f1104b650491db162e1f140928b0d011e3f7426f84e309c22c640968f831f0a16cc0ba85610b0e2c442c28b0f0dbe26342fe85ef12ea28fc0a0957d1b4104563d5808f1fba21243f1845116262b6408a811314c228fc8908759155d04b60928b0d011e3f742a7854316325174098816d15b20454089846914c204b451f416d963204ce3f584d08263023c7ee81250a9e150ca2e8b1914121f1458688770b5a195c32e8b1114c204c43f58a2320dd04c658c8125161a19745308ad9022628fc3ad812da2422aba092c12d024a1f943f483fa824b04b405d816d011e3f7426f84e3255e04c432785d30216049430386df0c122c5c51f82870266434a143c421011e3f7443b84e509c62084451919116322bec57687c708f6113c4028b791412298449e83a52c862b62099c12d024a182451f8607162e10842f88b0f011e3f74375816d01764abc40888770042009c58d843b0d32027c54c8a7f2c5a281c905812f158a27dc067885901de12041d68afa824b05b409680bb255e023c26f8b11026659344138b1b15da0a1c19590c70d221a54092432b811e3f7443b868b086a58bc2fa85f7144e2c5c51f8a0b06550a1e096816d01764abc099882715da593458d808f1fba2c4409888770d7a58bc5138a0b050e10d42fa85f7162e28fc195c42110110a1e04784df21a504ce0968b1102da02ec9578131011e137c14381330d7a434a099c16d025a02ec957828709be138c098864f0ba62c4458c865b14c204cc0478fdd218e1b04805828103c62bec4599133269242aa143c08f1fba10d4430977c8263023c7ee84df02621b948674131826205ce0479200826304b45888131011e3f7443b84e509be138c27085c5108e2c640fb81730c1e17d43978a3f161e10d458a87f7028e0a1c58d88a123222bec576841904ca0eec23d844f096a258c48c872521ad0a1e04784df0d221d9c86a4173825a2c640478fdd10ee13942718b17116e22b48e1919115b2287c5764131811e137c27090be825b023c27084df217e05b40478fdd0a9e137c01584e10262183c30485f717ca06340c48cbb051a22dc456885502e61eac21a81f7105a0cac4c4812d036e43248068f8921a63f3c2c1948e82e705b404784df026213845f2818d1976062414684e5255e269c3f4900d1f1205cc867412d850e2f1c06d812c8263137c2708be5026205b40108027013e0aac0478fdd09be13841c387e5101622dc1da9704870f137c0478d61255e023c26f81f706db1e2c86b4311906a4032155c08f09be43220fbc08f03ee3f72146c08f1fba137c27187e50ba6211c9574173a0de193c0e98a212c6d04c62ce808f1fba21dc26f84e30d76181c36f86eb0dca05cc2e987e50fd24ed4040828d1f0a431480590c70a52074c313813120de) (q (ReplayFast.packedGroup 6 0xbbc8d141b7a722489a0d7c77f0e3215dc37f4197843215c40e5942883231fb48e141758c964b5a0aec7e9260d04ce3168a14823707d4a938641023504be01c84f0825b1674af5412180c23c5a08dc0210202013c0d892fb049a4d449d240058242001408d412b80d615b4a2480052855049621282c72d89045601082f305f200ba087c51f22a104163ee85c72bd502ee72d94811ca902760de93d319ed02662b69603299a451c1069320811f01cc2bb852f0a2100b6998909080571d1ca00878107163c62013d3552129008609680210f8a009c04c8e6b011e3f744508899049200840158b450faa2c9a015c0210fa21f3c59040218132023c7ee84df005a008444c88a716165914b0e81331609008604c8027011e3f742a78543004200ac04e81051156182c33f8263027602ec1408a2104ed04160168b090132009c047854f0a86137c30586110cfe2bf48d78b00813b026430b8026805b00b420b84190132009c0ae8617146900b6016809d0132023c7ee88992c3a591426f90d7025e0e9c3c69078813b026412f9202805b00b41e080990ff21f8495788110946009c0478fdd0a9e150c27284df09c6138430586110bfe19fc459843503ee4644397809d0fee42fc6af90d7219e434c2eb85d9020a2ce457887250e460b72082c08f09be1af4864409d8a9e150c33f808f09be2ccc58e91af165500b604e84a30132009c01687dd0c16184430b8104805b009c7a58099004e00b42ff8b2c813b009c26f84e1013a0204299410589ca138c0478fdd116646440828e6b20dd041605d802b004204ec2a785430cfe02cc510812b28ad02ee01580210276153c2a1867f011e137c05d409d8baa041401380990f5639ac04784df0c16185c7b2802d013a38d2016c02d00420b64b188002820b02643fc808f1fba137c4058d61255d02ee08782d31f0d026604c808f1fba139426f84e102ba119c05d8d6505be41bc397964510be114205dc0bb0132049455c409989be138401380990a65026eb48967324d10266155833f013206e4059808f09be138485f8eb7004e1464047855109be152405687970f16234c86b907928024c6a04cc105055604540158021004e026c09a809d011e139426f802d02ea043c8bd860505b2000c6b08d651d6e31dc04c8da882eb023c26f8f88820b0aac013808f1fba06441d981750209064604784df028104161e0808f1fba041445b4115811e137c0708140821f043c15440bb804e3d2c05d86a5022a023c7ee8551005a064443988b683230454013808f1fba05d637582c4822b02ec3908467011e154426f8549072a41ec0cb87808177023c26f80bb022a1e5c864415d9e96009a08ad06f011e3f7426f907902ba0a62082c7e71f1a0c2a05dc08f09be02ec3c6878b0ece1da483c802d004204141d383b115962b4c0ba8a93104211449f28ac0820b045455f8aa50ff620841d5845105bd02ee390808f1fba154426f8549032202ec0ae90d72c3a217c3c088652c9a3e3444e8451109204141d583a705bd04160d7810505bd06be01384e309c20274175958922ee34a2082c08f09be41e40138021020a0a145e74197804e023c26f8f4b21920b7c3cb83a720f10646047855109be15249d18d6882eb023c26f8d5882bb009c0478fdd09be432437582c502831e5c83c4131869e2eca08ac115024b0cfc013808f09be00b4270909d06920d3c83c80032c7614ca08ac0271e960cfc23340e783aa0d4c05640998a9e150c342828d1a15009e0478fdd09be0454375900d011e3f7408a86df09be434c0478fdd022a1b9426f90cf01ce023c7ee81150dbe1bac37280990baa04942fe815d0282283c4c085492a8e009c09880d102ea064429284df05163c9a0c8c08f09be138476a851f217a4024ac68f2282eb023c26f90c52016431c294958d1e4904c607384e109be04c40408be4826304940738115013217f40ae8141141e260404781310a4905060478fdd10ee0b2c4048421148104c6073808f1fba045437580990bfa138c27086df0bde05d41d581912a8e1b9426f814114660a2451e82551462065c0d780b303d228dc1cf813101a635320d7c3ab0a9e5bf40d7832d146d06be04784df073e41e20cbca3304aa28c40cb839f144228da0cbc08f09be04c483b820f29ba034c0ff4141824a023c7ee81150dd6026427184e10dbe17bc0a0815d02ea0eac0c8954710ee10844048a11118605c40cb8a8104b20a2457e41978216023c7ee811501321b7c0ba95470dca0444089819714a229ec1ef8a23150e1d6453c4197822a023c7ee86eb0dca138c27086df013217bc0ba83ab03220a2412c8a5f15ae0f7c5118b030eb22ab20bac4e1022a039c04c85fd09be0084013827282bb138c270808f1fba045436f80e702ea02642f795470bfa1bac26f8021004e2a2c0ae827314960eac0c8825905122c1a0c8c08f0321057608a8175013217f4525808f1fba1b7caa38a8b09c613842f78401004e1524068815d032e096458388a911460ed42464197811e3f7408a86eb0323137c806415d822a039c0ba80990bfa292c0478fdd0dbe551c54586eb09be0084013809f1542020c6ff8e33041e373a098c08f09be138470c90750a3e41ca04cc08f1fba045404c87fb10aa05d4092861f01761b9437586df0d76039c2a8854f09be00b401584e117ca) (ReplayFast.packedGroup 6 0x51fc0b281d111963f44a2f808d04021262258c78b0f2e425c06b8f46895b069c0fb84ad08b7116c00144ad8f16146c25680450e1a1e5cb738f1b096212cc07086f91ba912ceb41897311a2146c03294210df23baa258d2890df23d12256c6f91e1d12660f6863b0db24ea49d781b0889701ac225412985ce04a48d887268897112ca10449783ea50ba21dc43b213212bc83844958f223882246ce552662434a23fce2108d34cc483c444d9cb64cc486b42a99ba64cc479341a783ee0aa422681a708d211fc2468eb108c63b42248c3cb178512361bb874718da121e3c98ed888ff069cb86446b869e210c0ec89e888d3069c210c78b1dad0aa60d381f7089a000c73282a91b82036cb8642a99cca2f34210898d1d5625d418c96911dae1c84154444d9d9a069e0fb81a708d211342ac847f08d61e5c070907108c642541f1930e88d707dc235879701c23f12241c3e3216511fe0d3879701c211f60698f18889b11a40d381f7000611340698f270f2e41e484e846321a61e4c3c590d91a3e435a23dc5e7257d11e678380db206911ae36594b1095a33dca44973488d3069c230c79701c2424222dc7970f1601ac2b0851b2d064dec4b4914312ea53348a396032b5e2ff410682e7224e54d4498428b8f2e4242129c01316c1069e0fb800308b611840358253089a2dcc71a8df70ab2014c715834f0f2e3884a3a930306ae01ac1f193992a66395437f81a7041e0a2c9bd8501180d118600184611ba6035cb89444da6a61132230c1f709b2147c0328bcd084200dc4c7898d132225d4466969101121e2c94686cb08d20d3c42181d908c227a429e862b0c521c2c10186ee88d33c7c06b907088cf41e406b8f2688b7000c2b081f71c9e147c03284671e7e11549bd878b0b0a1e4c883910b0d7644343398553275a116c96c44678f2e035c8484463a2ce5224aef4253979a26348a1914712ea5a4417387f50a3e1584abe8991119a263c946950d04120834035937b01461b2c26c803726ee5094101830504a65132185c38106151186421927688bf1fd43fb850288bb07a4a3a445b8baa0804abe91f7299911662bd949924c5115628f806b26f600dc051856109b226344c8914312ea080c46691472c065794b48957d26ee1fd41738305129a27944d585db0f4a1634824872688a70594abd44518a36019401c8e9b2d2202247fd84ee821f576c277810f226e2322227c01d29e1113628d958b008a5aea225c1ab119110fe0ec8c1c887712ac98c443587160cda217d43d055d109e2bd93a322b60efa211c1651d3510865e69507021d0ee60ec81c11bd90ebe82f92ff084e58fa155c0a529f50a16298886525b259c43228643289509d62bd83ce83ef405413a82ab03ed09de1428c6c83ef09d413b80db075e0ee47468efd0a62368c99891350006408c01e953f11a6450c8a3835f03ee33443c98415206231b481441f78a624ec42e48541244631fc37b918703ee463a20fc1c51f69106e2bd85610156485c46986bb103110560508414882f210c47944159ace23ca209c57b07c9033e100835f252501be3c180cf2ce10086010806e881f00845fc44078042313a1fec02117e90fee0108bca87f300849d243ef80422db21f5c0212ebd056e010815a85d3008417442ed80420bb2160c02105810b4601082d087d300843bb43e580424a1a1f1c021283d0f7e010882487a30084aa043cf8042521a1e6c02122ad0aee01082ba8593008416443bf80421552017c021005d0ee61dc83bf077240341e6834b1ffd0f360308fbf0f2e3be21dfc7b720190ef6a44911a877740b481343b9875e3a321daca6927b50ebe13a80e104ed0ea6b8e95b7108e269c34043a58a361dbcb4143a18e8e19ca1cfd1810c450e5e2d38660872b5444b3e43918312417a1c6d14327b50cee8c1833a85e74e849b242eb8c4e1af4331427784ee3822156c9b511de001213bd0150ac2147c13a82ad006e1e2c81782771d1a0d44a9f809b242e234c3908793228625d4818957d05d63bf414c94cd10ca0bca175d02f055315fc63f4277a02a0ab43c5902f04ea01942b0851f09b20aa477e8793206209dc80682eb064240a437285c127523ed412393db28a2238c8a1875112f22634abe858506ae17546008387a26654ca175c0a3205e346415185610a3e00c481182eb067a154c3a187450b0a59f435d9029277621949d684fd2ba21c5c2ff87e3115909de13b96828643019431d89670db60c849d6433d806e019426c898d04060b164c682c512ea1fd4b48432b80420954a0f9132864308042ea80c323ee55f2185c7fd29510be62ad956685e71a4c81442eb8ebe158428f8d171a26408c16285852cfa1b24814867320610b7e2bd863b0db2575a16ec04f03ea51d216cc1c517310b4e349957c8597147c0d5898c84b3096481742c5814600dc03285610a3e13644c7898d1322450c4ba88cd228e5334b48957d01120b9c2448149060a24644a6890b13ca1c9c37889492b6a18b411042ad800609d4155d55722690aa606b8274853301948a1897518ca4004b48428d90ca4772143c63b1a6e15ec93142858aa64b6213bc76f2ab240a213ac7971ffd09ce31d952882df230c0b7426fa5de03ba131c1e11289097e311815d0c41096618c901484ab15ec94542498042040402b802e84070ef41df88b883ef)))) (q (q (ReplayFast.packedGroup 6 0x7dc3cb856120e2181c0e283b5212916062fe84ff03ee07cc06f87970ab6160470c45b189fe16c40fb460783e6156c89e857b06420fec90e460180124d1a2fec0a709fe008407185fc8bff09d432845fd87420a2a2fdc57b07ca1d1c19d45f5886e54ca1d0c0a709fe008407183a08bb3245c4f28726884700d436584228baf1b2c0fb45ad8082077c1a083cb24760d041e5938a874316b405384ff00421e5c7e283a10b6f035478c43a196c642543c5909707424c3214ac3e10b8e1fac27e42939e7e036c727418f80d6029426c968312d2450c4ba88b9299a451cad782950526085c0c745b181c616b608785878f2e3dda110d4cd228e56bc5fe848905ce05241109535121512e608784b8831f449c0c78726874b3d9c7bc83a51ee91546470897724250ed603583b4821f043cb98810f0ab607d42a8810f03ea156c947810f01aa153a2c0c555251e383a2aac78b2d06388caac83a51c3d154694785428a9f156c10f454981be150e27f82b5814e011210fd4ad043e487c15a453d8ede556470f410f814e13fc087802101be146427f80b917c9043e0878503814e13fc280c0e30041043e08780a709fe0084278c0d5097513ae1bb953322661dfa087c10f014e13fc01080e30515043e05384ff0042037c05384ff0042038c05384ff0042043c27580030f2e07bca3b907889d707bc02787971a7a34fc83c855927861e2c2759097212a4c3433985c9030a463496987eb027113ae128806b014659f44c6833d228638d49ed85c9030a4d746fb410f821e029c27f84e581be0082087c0a709fe0084071810f051512f687e8580821f038c03084bb2e264c3c0f78251021e000c3cb84bc821f1d7c051833d2ec659f408783a52129043e01c8bb1021d0a362bd828c89c70cf4b3e44e19b96018470c4183844a060a260c349039a2e9a25ec74700d6013c954928f26160e242a08793280216dc84c88c912d2217ca63810126251156bb7928e853315f432a4021808a115401087972aae3aaa010d557053207dc260803104de01ac5b980510f2e34fc7e2835905364ab401090712392118cb949095097a137e2ac83e289a31e5c70c44c1aaae1e5c9778f1888c3056c95f42998532147c2308e4e853307dc26084d10ab201ac018937b051603846ce91071c9e1e4c886867310ca1d1414c88c90e823e948ce93c289ab33dc7f344d1aaae433c28d806b26f61e5c3c9908f07424262260d2ef1e7d12d632389dc88ab011422a842103ee12d4963806b035a2dcc3c585591fde1e5c84b8cc501c207a472d8eaf1f5912d6963806b035a2dcc3c584b4897b41e45aa8f76896b1b2c03590d7096a3fbc28d8b5529824dec7d6820124de444225dc7971e3112d686b8f470a362d54a588fad03d23fba22dc0392dcd11560fb84551dae0044b86445581ae4c3a201c40908060914933426184c236c2228c20110aa1a8a0d3c57f07c901160fb81a7008a116c228856108aa147c03287971d5612d4732937b0f263b441908ed8896b000c2288455006e147c75b85c10ac213642bf8381096a3b44362965d1d3626340af816512ea26b4739969100ae47ec3908e81040e18ccb7086a10e725d1a25ac57f0b82155c31d86d928e63354948874328de4b44619801b0c7912c62bf81218aae0482233d0511ce5114601884510d761b3c3628ed91da2000c1d287971cca3aac14383810a8e31b2228c51b0ebe5d8c4c7898d12d625d4b4184511cc201ac9bd94c117fa3a6410085d50c7615ec36c86b088a35d8c4c888cd131a25d44c7896b18c601846da839308a1116e022842088ab3adc9988dc0808b069c022845484c319041f240458ab607dc022845b00d6000c258826103da190423380530b8230cc948868708ff33cc25a426180d602f42b081f7048e53cca6688e3228623344c6847f2cb614649bd8585091a1e5c01b9777284a42547d4826104ca4cb40fa8b7688ff01ac233d0d326f61e5c5f280e123e1116e0fb80450ab6000c258845b08ce1234154857f08fe014c998965b0b8230cc6f285192cba263c48094a71bee07b43208687077e1d0ca37447f81a638d2233c45b0f2e119c029965b0b8230cc67987970102156c749847f03da19049d48687096b1b94856447f806e1e5c25a847f0d8a3a6c0b284b981ae3ba223fc0651fd611fc7d444b59eee3f14828909488ff1d0447688ce88b7156c2e281f52a4e59dc22d93312cb64b4438184b51ba6035c3cb847e896b146419f8797006e3a4c02794751f8a42540df965d28c2263a22dc5c508b607d4027855b0f2e51d471080d31e21116eb3b81f50ab600dc3cb804f28ea147c83b8f111f821b14b2e838b040e18cc74d898f02be24046bd41218c760f92022c45b0a3600c425a8003008a1c343cb96832dce25b44c897630d7612e409084bb01c2035c6e844bb8f2e146c022870d2dce0484b41897311a201943a080d71dcd12e62ad863b07a215ec93182870e721d0c3a289a728e63384419834f295512d628d85c52a4e4a24b3b86f9096a011438696e71e8512d67858eef0d8a59744ca891506ae3c0cb8c8f04896717bc30d44b18ab612b63a383d088ab069c0fb84ad09621e2c22a4499869e0f2c0e88b9c88ab000c226806b0ac2147c22a803726f627f435d84990b8244449d492891fde51fc7d64499a1aa4a247d6909f2842) (q (ReplayFast.packedGroup 6 0x43c998953f11a6450c8b394cd0f2612341008e5d0f16259c226410f807a50ac7e7927f1c6a01ac2b094311f12073c8ac94290402434c3c9878b21b2259c86b409b8ac213fc05d81f72a7e23544c7879311ae2334469897506a2009c08785c12662155c018803d0552147c03297a9013655f4043878b242e597439085d502be1aec04a861d05ca0ddc63f877f0a9644a433f42e59e8e44547d69111101618ec2be918d080d0aa627f82a91cba0c641ba844d0afe1d1c63f83e514021bfc9f69270821f13fc0fb85611e4e036c18c8be521ae00f41a892170d9e1b1408790d882df0d3484e40bb804e02ec2808351004e0b94032803d0156235c46680870ac2234c4ba85050a0e1c849f582ff060a23741c9825109ca485cb32854902de31fc2bf857b1e8505be3af81470e4202842b084d90d1a262c39c86f1266e1c9c77a89e30ad205ba2a4c0650ac200f405588d312ea14142ea80270726139490b85490f163d1c91a91108a9301942b089750a0a0284346847d0a8703747a342e586a200f42b080ab242e234c8a189750a8653345fe81ab0d264cc41728e5a8a874cc4281c0dd1ba5140601e83512a7e1e2c46990d7228625d420d80dd1e4d106e2b09217299a106c5fe869321a502ee01385190a3e14041a88503225e4cc4b328de51bee1e2c50280ba8a070374154450181ca38d2278c3cb03b60012272c06b007a028426c80ab105e4fac46981ab060a0bfc8a189750406451ca6695af091205143fa9320804f00843cb80271d5511f626c847c804f000c013851b1405134607b83b4846308c44e840278f2e009cba144bb8d1a251a23ec94712ea558a228d6650385009e0138140821f5cf4869402b93a211447444027819a043c001802726621e5c710851f1e3215fca9f835111a6026c390802a804f1e5c8488f19000600f427f953f06a2234c46a8975131e009c71080d903ee075c20a930d2e7a4252013c56109fe147c03295210f264fac90b957d2cfa07dc84c80270d7617541199504886b08cc3a38e89004a0d7421a410f821e0502145d3691ae9043e08793310006033401e85612a7e0d44469914312ea1e5c710828b0a3e4254190930c88ab234c2bd806b228625d48a794cd06be08043c0936b25f90a2ea66806b0ac213fc8b393db03ee59946f5851f2afa1a4c90b410f85160334087879720f2000c22a90950a6201ac2b0953f1b46234c8a18975229e53341af82011aea1c8428585d50c6e4c3222ac6bd0c4e54fc46c916904c641c21d2c1e12ea10e8635e862700760774ac093b71ace234a1b5c3cb08e90cf69c38c6c819f01ac8a18975229e033ca66412d8e0604b2172c41b1ca90a1e1cd93d8831f0784838410f804202f407540cdae1a008627f8021021e0a1c0c7805106b6583c0708be501990b3e2ad82b5aab651d2143c10f0042014c0c7835b2c1e350c066418f821e13fc07182b4821f043c25c810f0a32596c010410f819a13fc08781f7031e150a087c4f1004203340f6855b251e1524010855b019a07b4947810e831f5ce4010410f859e043c3cb97430ebe13fc053804504a20084066951703da19040ca855b0dce1a043c9859d21320a1c1729077031e25a4ab642e58b3a5564ab69078821f043c3cb8f670f160e92167c021019a07b432080bd268e03ba010c0a709fe140414580a709fe008406f8503014e13fc01082cf06d6147c28d84d0859f0dac16783a101aa12ec0f2856100d60cf422a914f11c2450c3c9879712d6263484c93d52cfa0b9483d433d80d607940878561067a11561af8454867b453c8a1878b0f261e5c4c690991ef259f419e436b814e13fc27280a709fe0084071847d06d50b3e05384ff0042038c16744eb81b23c9a25cc51b02810b3e05384ff0042037c167847d8a3e5c4a1b5c2cf019a029c27f802103ca51da19ed3591ee90b3e16780a709fe008406a80e309750b3e05384ff0042038c167422191c225dc11042cf8f2e5d0c3cb82cf21221d7c06682510146000c19e87932cfa42649ac9094859f03340f28797059e037c9158e1d067e40ec0878ddd019a15843af847d0b0a263c4c6914312ea451ca6695af09120b9c1b5893120e2277c42181df23ea27a223ec6c90d7a42649ac8e1e859f11f416780df1c310e967b783a52ab25a0a23ec0df1c1d0b969ac9076859f037c2aa418fa28625d411040cd819a063c3c58fee831f0b3caab818e859f13fc15a80e3031d067637f84ea831f1e5c7e280cd831e0334167854305460b940ce84b885cb063c06682cf0a86043ca3f878b2aae3eb2167c0cd031e1e5c087854305463ddc0cec065014a136407b8741006a1e2c46588c9003225d4b4882e50de61762066c0cd033a035c0708dd2819b063c2c082cf033a1e5c2fe85b108fa372c0668e1e8b63063c2a1c2510a8516060ce87970bfa043c6ee8edf00c24cc47b7419d831e09443cb85fd014e13fc035937b008a1e4c3c5819d01c244920cec25109fe029c102804519ee238448080310ab6043c84c9071037e160407b819d086e4c3c3a3930a8b033dd47bc8ccd1a6d063e27f81f701c61e5c0c784ff0b6e07da0c7c5b10bfa13fc0fb8797031e1604ac790948b0303dc1da81c520e1063e303907b0c0e16c42c0803501ee17f427f81f703e61e5c2ad878b031e4a3c82046078b0216c407b85fd09fe) (ReplayFast.packedGroup 6 0xd7c100878b0f260bfc20a42a982820264142802d019a006419f83531a960a6cb9482a91f9204ac28142a9872621e4b0480710491039e07388d5131e23648b483530d96542428c82a881330264072802c8133050400c802d06360e4c02580cd09fe07dc142955706aa53a495283290e2627041ee840d2a760d4c073878b187e234c6d291430132451c17382e11821140e99890b0882b4cc48859331220e09dc88642ff8d96542428c82fe850b00b406d92e50031050601684ff028205be07281f682830504066802d00320c6c025802109fe54e407388d32286451c1af934f06aa53a4ba292a4828300b40108414805b1e5c0b780190282060401681b9050a0b1c83c42858f2e140c06693791f7d00b62818797019a44c483c802d0f2e0334281913120e20d4c05690791a7e234c8a194cd0402451c1af88d922d2050469e816f003213fc42182eb0f16425484b85c927621b84142857b2446151c3ef91388a071e5c28181418f2e13fc0fb907102821e5c0b780cd01ce0d4c46c91690a6244bc84886cb055105063cb80cd028241c40ea913120f113ae83c83a180c23c62190c55707c50b1e29885c9248e101c91182c7089d05be066832102de4cc4649416f8f2e0c8427f816f03ee14147bb8561019a01ac01d9429040234fc69e80a100324cc484883a10f26425484c86e109d5141627f816f03ee1e5c281c0d91e3105be3cb8d3d0642033400c856102de01ac3c98d3f1eee426401d91592852425410086df09d70a14987416f8f2e0c8499890910f2e34f419080cd003213ac469816f22823c6469f8f77212a4c3c98691a50dbe3f145dd828489d70334271d5811eed0c8606684e309d60c82280c1db2139138e27180cd1f7e1e5c9bc44e38642033427184eb8f2e3dbc0ed907089c7033425cc51b09d50c8606680190ac213fc271814100d644c4190851923e235846b28f890f220d2c01d90d729ee50a446982012286451c1af9301097207dc0c685010c82079c857822508865d2422745019f9e44cc502917521a512e68ac879921a6259c86c4141897203340a084eb80c21e5c65744e389fe13acb828321819a44c4271907921ae3e241a5832089d713fc28081f70a06146c275450389fe14040fb80cd0a0613aa280c4b9019a1584280850392be5a8a280d0cf1f1200eca8044e58a8e39ea271c75f261d106e86781e12139105606d931b0a363c9a203c5c9031204e2190c0cd007653dc469914312ea106a182c84728b90bd60258101053600ba172c5cf1f624fc4aae42d384ea1f0a165c0db00da012c14d974b24f600bc0a99304858b040494042a7aaae00620a1d3bb10d628aa066c0cd0032555c0a1421f8d7a197a0d2c62d1ef5050e0108420821b045461a409b9b86036c73340458dfe18b40d2802e804f259c13982010baa35cca66401989fe009c04d804505ca000c00c810d00423b346568cb30a3e0e4c43c82510ac203743708e650f163b5c16285850d923b6426388650ce622d42a987450e86202cbc093ac821b026c010802709fe011400c80dd1cca0b9428f85610f163b5c190848680330b9427f814301360114013802104a2000c7688eb7003204320a1c09b00423b4400182e50a3e13fc02282510286087c766967d05960bd210fc09b00423b440a182e509fe01142ab96651d0202f4758821f05b239ca0a1c09b004213fc0228027021b03747324019814600dc032851f0ac21364aac84ef0032450c4ba820305a6451ca6695d52afa5d8c10e821b0fea0b9c34b898f13222524466876d011247d418293c48033147c01b955909de576c3ea80a300ca1364464898d2d260224bb1967d060a0a9c2a88019028604342c596da85eb028c28f84e285a7450c4ba82d329990b9601384ff0136011401080e51b81026e01387b70136000a0b7c1d70142234c46c966b22d25652087c975040657543fa80c481370d4404d802702de043c17282f5007a02ac469914322ce49fc2728561007a02ac46a898f0f16542428c86cb11a6450ca668201228e0d7c8b388d922d20bfe15490b319c209dc85a42f5807a02ac46991430136009c0b782e5228e0d7c0879167017a094401082f50a62441c3c98da3221a31b40d642e5807a043c01382ff1996101c1728e2a880f009c087803d05fe101c01e80ab11aa263c2b095090a32332c36588d922d21e2c3c982a91086396c72e8dd31caa5bec8d28df6880f00f405581d7080d0bfe05588d5131e234c4ba856105263cfc28f95d5269a485cb2e872122161b3c88383810efe2194886410f86a2043a172c0db1e3d043e01382e509fe07dc1c982ff021e0394715841509cb395401e80ab11a6450ca668201228e0d7c3c587931cb609dc72e441583c200f40558407882a234a17fc02705ca13fc0fb80e5007a02ac27f81f7004e0bfc3c58793080e03747a3848d9a3e3d22203c0dd1e850bfe46a898f004e59f428f850285cb0b941c984ff03ee0bfc08780e51c9d0bfe06e8f3e85cb0d34858416fa19e00f40b7951d11a6450c6658e3501b63c9c8a3835f22ce434c2b0806b03ae50a4100878b0f26435c13b90d882df05bc27f81f70726037479380e517ca139471a42a983ae210c347812d19e9043e28f84e48177147c050856109b2356c46a80a90ca625243b28761228e47dcaea409b89fe02ec0fb809b24fe))) (q (ReplayFast.packedGroup 6 0x5da22ccc5e10b3118feb7c86748a97152c438413d838204f222dc52108b517ee1f185fa8b3315f4339401d803a1662303c7fb0c0d0cd62ba8334858f062416343058c7e0c120aec7ff02b90cee2a9833a8d2315d45b2468d814222f2082c53102091a0602c950280cf1b14033425b8086096a1ccc399184119feb7c90928cfb0ffc37e41278146049a33dccb92a1d19de0f08d448ce708cc9b7459783ee404a0c7cea3031e41fa2c9c7fb10561f0c2cb85930c3d16662cc867182b617ba337cebf171e42fa20ac52f0829195e5c592508cab01cc297919481eb03d432a86572f0a406232fc2851de63bea1f8c57700e6182c2978b872d110af61f883f3009601cc92085770c1614bca3882bc8c27223c309465d8072010c01f8dae844715dc5c3850f0ca103d611180f5203d195e36386bf202d1956367902d0d864082329d0fb1fc63ce47cf8e49227e3b22307c60f22051946a1c94cb08150af62bb80730c16012c04f9251057a056cba445fd8bfa42aa31ed189192639cc0ef8ecc8c3317448554617999200ba30ad0cd19e23b2a309c893112e312a308c577093a5c52307d0d90a423972306c03f2ded0e3e11d838e8c171ffcb77424fad82093c35682f68c133d3c9768fc9039642c2184d0911d5641e41848f18854f0a9c855449d894212743c146078fca465a2fec5fd1d8a077c73745fd83c2076c7cd42a7a9fa0a9c76245f9a7ce06c22fac6eb1f6d176e43286e3116917462e88e2a8bb33b6472e86d121b10eee697882318a62224626422384460eea2e8c521213916de8288fca8b633b8c8288ef08b5b167429595d08b1f059402f8c8e8b1743a47ec90511f29161e7d2816520450bce179967c8b03017c9bd456983b2077c6ed4561846a21b43594555a45607940774551a12241c40ef8f768a931b2cbb245439e7219ac87d453d80f24fa4078451f907a0abc25782012f5a11ca283c20f03aa0b8a282cfc50f6a3c62281c4c72da50f762b383dc89c340a468f903089770bf404244b980be05ca24ac5192cf900ae2ea802a88fb02cc602447b8ace083c362869c88a3158c362965d2e4a14642ea9250882b1b947db440f8092043a1eed51d2a02234c28c9660872f163c98b8396869b169c8e843299e7243ec7f1821925710c267e2909503965724ab842ff869a0d0c83842f3931e4a3410f42e9845e11ea173c2e906450b960e689f885c71b1c97c42c1a03650cc87d413d8ada01ac09e42a9807a00ec7b442a7839a39f2143c54b2a450a1610785d084af00ec9e5422199be336c3e1416f8202078ca03416b846a27ea0a0cccf2a3a3ed209ec20505e5043e080802e819b023448f85ac81330264855408b8116392204cc43b02d63ff2049c5f50341022e9aa908a805b006479c4021807251b4277401989fe158400c80cd005a022c28f803301321e5c43c81410042043c96d80930b0a095c0fb80bb035a13fc00c802d019a022c3cb88790282158428f8021021e4b6c01980930b0a095c0fb80bb013204f2010c141005a0334045879710f200cc28f80190ac213fc11080bb03ee05bc010878b242e36ac7a386c5289e4442010c221005a13fc0a08021225e155c066879716ad08860b78099035905be15387972e86050401680cd01161e5c43c801909fe05bc2e68557225e173c96880bb0e2207dc69f8f19289e15fc84a82e501f617e43aa8fc482df1e5c04c909082830334045814102de043c93483530f160a9c85a416f8282033404580650a3e13fc0b793e303ee0a9c3c5854282df088400c95570283050427f816f03ee161c987802d019a11440168557019a022c3cb88790066158490a8d3f261a34dcb3290950ad23f120b7c0cd01161e5cbd48f7682831e5c04c80190f16442c09ed557212102ee0f8818500b2155c2e785bf0dce025499e840f02f90266066808b0066147c050856109b2548404c810f027a49a40498ccf0b0a59f405d86530ea205ba04cc561019a022c28f87970132078427f952103ee050406e8f1e84431e2c7d6416f929208820a3c20106be09da045c08b00424c0a045c2a700425c4a043c353069641c2016c08b019a00b43cb803300ca147c05080190546158426c88d311ae23544ba88cd131e55f4aea925b010e1e2c2c2841d05c6051c184892513b6462c39387a50e7a12ec2ed408b819a00b43cb808b003249a41a9878b2a9241c20a0c79720e1043e066803300ca147c05080190546158426c88d311ae23548a18975040623348a3845f24b60e6c0624093819a49a401980650a3e028400c82a30ac213644c68991228625d410188cd08be5642045c0cd005a00cc032851f01420064151856109b21e5c0458fbf0eb242844b4896b021d022e06687b7097100b60168021019a1edc04584950f2e388a045c0cd01161edc28d80211f7e1e5c3ac853d2141022e066851b0042022c049413d8a3e033496d8099050e518a04cc0cd0066019428f80a100320a8c2b092db11a6235c46a8975119a263cabe95d524b6021cb3e82e3083a051c184892513b6462c2ed87a50c5211f439340938f2e1382016ce350043006401680cd004213fc0a08285013205bc0dc804b04a2075c0ea8bd72162040496885cf225e061c09b813d01260b02142c02d09fe05bc0a08285019a158415480ad11a6236446a914322d2263c8a394cd22ce) (q (ReplayFast.packedGroup 6 0x1cc31384b900920604b54809f02061a542b741038aee2e1c928851306460fd42128433027604e408182830a1912e69a991d485eb0e7400e86cf21920184764807321ea0d2c67888d309723ce4bac82f51fc512e6313834b19e223648b488d309ae3ce443e8f9f03ba50742d3939a850f15c4143439d803a0ca66bc90c8863b48aca7684fc85f314acae889ef0fd216e4969855925ae48fc9ad4287806612e2140c01921cd087600c858a832f006475f41838c82155ca68417ba88e45cc8ff40cda5f6060a00ec7970039032e9348dd9015901d6295805909f213dc389826e80cb01cc2ca85911f8e00ba01bc6070c4500763678065003a00dc99191031b0e362c03a8559019607cc37493390e220ea2065c5591b16361c97780cb251e0a1c95686a505021dec45940cb8ab20d6414d83e50aaa0cea03ace491b16361c9918ec90696496446d88d311b223744ad9169032e438403a85570b9a02ec2e0966502f60ca47f187110afe49cc7d88c5a80eb4384764834b01424c8c02c90f52cd61ce439f873d0e9e42ac0f096630b3a01d40c2935d1fc603342a14075a1ea3b2485581e121c2450c6c28d8b1b12361c7cf80f90b5225744a880751e72150ca669147043a0e74220847280eb1bac2bf86fd0716280403b80cb00ea1e0465592430e66203495b88b6832f392499181970aae1afa0cbd3230aee3b2492c88d7119a234c8a180331b16361c02c90f5063a1d1c17c8f390ae2017c9048197197a0d7c1cd8fe304021e0404281e302021ca40af940f0bf10c7687a84ff1d92496446c916911a6450c46d89ed069636146c4932309ce3e7c29581dd2156210cb31859d0b52168435b87030eba14dc39f873d118e25ec29182f91e7248241cd946285f315dc03c86fc850f1564141928e84df5be4634826e819b49ec4e89133260900de00e80650d9e0c94045932322060be406a8f39006e07cc300403780060d1487a90ab10861d1c01b852b019900de85590f50006392487080370a3203364f79185063a304a01bc57100a6156401b9377029e232c464820104320334a008fe3050e3e7a18ed0ab21ea27bc05c91851f3e077c67f42f980060d14724932301163b2492c88d705f2155c35f8557119a392476490e10abe146489785c12cca4ae427b86530402006c74442f9a64643d417c86271c923b2492c88d922d2000c1a28d8701160c9429586eb21560d740f088431712199413e827101d61674b8a8623101a088a17cce491d92496446980a100060d14991808b21c259ac39c874d22760a442c98f3906ba4c4200ec0650d9e440c2f8801d01be3b2200ed3231b0e440c026801d0caa0c7437c401d803a440a0adc1e105f1007614d8d8b1b0e14c4998818d0dd643d4313801d0c3616742e48f9f03ba560446c90ab22d2566a00ec5310e8e013400e867102b600bc3df85b9230e13dc3118541101a47243c045f181be362c6c39323009a14c499880d9031a1bac6d190f51e72164c87080730caa15dc9288bf70df249342f185e9086610ac2868fb7116a20849dd45939d92000c01e95d311a6450c05083452cd6451c3a6846b86be0e6c5d042f9a2d6098a15ec7af1d090ace218961a80cb18d415e80530ab21b3c032852b28f651e44f795d10b8e440c6c38d8b2036392487a8f9f04de05940e98f3900be524a137c57900f2511c6548c510be217dc37b859304bd019631a82bd0d9e4c8c80d90e104de392487080651b16361c88180532cb64ce42e086e50a321c0c15985cd0e2242ac7d884ab05f21c72159d3a91fc6392404580030de20d1401b893303ea232c85581bf28c109be7248065203643d431386c104de3924045800308d616742e48f9f02ca074c15989b70cc111ae27e95d10e06146449988cb08d642aa38ed1031b1639247cf887b02ca23f47f146f19c923e7c0018fe3068a240a31ac2bd0d9e4c8c80d8d8b0a624cc49c680b9036e034c31a41b78ab2597c2dc852d01725a6c64c805317ee1bc40db46358b3a18d234fc20f2e0518d687090f51f3e1c7479c42bd81e23b2431a93310a5a01cc02686cf06964c8c881901b21ea15dc92886270b6a075c36096190baa167446988d92432597c27d89ad22d23ce42a386630c2220cc296807324a217542bb924d1b0e013415e83f104464d5c21588af10aa5d2c100869e8c6b18d4078471d80d656b231ac63526621b3c2e4859d21ea1c7476445b58c4e075c36085b48e3b189c80d8c431f3d18d6076806d0a62013427b85470a825d041c58c3b0f021bfc31a810c82a7054c017471b869242aa38cd14727fe142a38ac04d2cbe13ec2a09357249915be0508f091e7650642b7937e8e1f0d141a58e968d9f1b3c84a46fda4f627441c58e89260a217c9f484468df314c42bb874717ee088c92691a724791bce4f795d119521bdc9c746f1a6b601cc3f4925102ea1bbe03985f719920b249af46d39722274a367c79721f50af6039853124a217a42f185770a1e0af42e385f725a64d7c3089748857b14c42bb850f170e597c9118547057a184432846c384a65e5a2c9c3df0be222b44148593077d1afe2bb800907c91ab647481268d4b156495b874726160a6c1ac8f53104e1ebc340469d8ae651f234cc5c50cfd1a5e107967b287a0b8a283c50703aa46e234ad7591fc919d60509143128e1d9490446738dbe) (ReplayFast.packedGroup 6 0x32664180ac80eb07ac0bb40378032014ca3d90828043040c0108037003a426406480192106156429580750de5040e01b8103036e4cc407741b7836e007484841b78d9e0074081821f045203bc01b8021003a4c3c69f81b68453006478981f71a6234cc0639070843f040c00e86cf1a7234d47fe90871e2a031c8554037803a41e4367801d0206422c7ff86c504521b3c00e8021020600dc182908b1ffe21e48489099043e1b142b18f7704de3f144e2930f0baa023a137c55b03da0acc987421f8a5e1b940fa81892d4a549c3bc846d281900de367801d020600dc845821f20e108a6275820f20ca388210fc4eb0c4e3ffcaef89b122d24a348a189ad132656eca19847b2cba01742ea87f70a32031c9288d40818f15c436086272bbe031c4d8873b20ad00de01b821e818f083c31395df03b226c44dd9143135a415c48a94332c06031c350873f04d601a4ab0848b2655087e081801d0d9e3ff483a907d00c23c5410794cd11c24a34aef90aa8207008400e90990d9e040c029908b043e0b04a3d9090843f0c148458879043e34fc17c9742843f422c182822900a614acae8855913de171c137859d05ca087c83842f38c9a4b5a10fc843043e26c48a1850485cb14acae885c713de1564a3c81e50c9e41c41f0884320e2000c7bb91850aa21242114c0df1c41040e00e90990042040c182908b2122156c35f930e82071b3c00e80210452422c83c907100c20c2408188430d7a189cb3e82f3131e26442ce928d12d623340d2866305ca06e401c921b26a63c647e28f7700a2017c91943098a423882182c2c121150b966ee906d1bd508a606f8020823b004c08e422580c241e201bc01d0581008600e90990d9e008401b822508d203c2112c229006e422c83c88790582155c37485c10a56274c0b68305215203ac65486f726ae089413e825e85830064841422988d200da10cc7fd0a2900de10c908a804309fc01b801d21321b3c0648eab00c221e46bc907100423c640238fc48043006484181e7010e41c469f96ab1eee076c114804b004108a6273835d26a6134c5d240c9803a422a01bc01d0d9e00dc06482199d5641c410c9090819341c48438ea51ffa189c04386c102b500de030801d21321b3c064803709ce0c2210cc087031f189c35e815a81931b3c00e80c91d5641c40438cf111b223548b4898f031e59f4848418f8a42160c70e862704c500de06484e70aba21e40c780372e85063e00c9071031e3a8c83f803f082d00de3a38577268a4e8c324864b00e61bac0c6852f17ee49445c393e70bd2490c40592b1006e22da064c06109ae41c48438ea51e2a189c42181e1007e021c2b880af11a6236446e9143228245a409382630e12199484686bb1ee216741148fc305ca08640d0800b086e48c40644229830a41c40f08d351a7209440f196a92882386c31185192b81089637283a883035be46a8412fae920fc200ec7970039011eadf88d32599007600e8180805b0a14061401d8f2e0072010c2250ca900760168cc30d9e0074010802d2206011c0974177a2fa4bec0bb824c808f011c13f822900e614bcae381f503da195cb1e4229ab8e06e40fa81ed1f3e43842688fe2808f0184269935304fe156c38d8229008e326499182b380e61b945fb85770c160ea2114c1ed048e197c23e4047808e000c8b2896922860b048704047a156156c02393530dca1464ab597931aee0ea43df87ad0542505c33882b3092e0f8480d8f9f03a20f2c5e0402d805a008400e910303e208a47868ec884531ba419484d30ab607ccb1e8e491b16361c0019153075224bc87041f1814e35e2016d103005a01cc01086e9003a0e6c025963d1b16361c29786552232494411281f11991089618a86e903ce19041129749248608a48f241f1853607c4a188ca5053a171416182b92ead0e6e27f86e901be0204128864f0e1e134c9a98ec9117e0d7461b897f0dad00b60308f390d9e0084016804b0dd2037c3c6963d1d92362c8708d87069600fcae9806b0996234c1af839b0012450c4ba9257299a4f6c85582011fc642bc0f39275044a110c01191e51f3e5d2480881db0a325a8c770916f172500b6030839d005a3caa1cec0df26a61c3cb1e8ec921c2000c265874708d50c9e1cd84ca85eb006485f40218f2e007486490f505ea330c010812f80c23ce2081c709262e4f52010c6cf0206008402882f5003a0c9c72490ab1b16017c2b880a30c4e135c3c69101255a0e241c2835f2a32453c470928d12d625243848f9f03de12f42ce874d025d00860308f3905ea040c00e808b064a134c9a993231c92000c881805f00420d145f28c0f016e02cc2bb86eb07ca2e5460f90ab039a196432d8fe31836308c325918085eb007417a90c886df077c1a642f5a1ea1b3c03082f51e7242ac34f901a85eb037c081c7971d92040c87a42c180d60b02081c1810d9e0d2c678810309ae018405088d311ba0bd4870834b0e7a1cfc39d85370c4e0dbc0ad90aa86df0d2c678862711b245a446989752286236c4ad90ab03c2210cb4b86650b4a167c79c84cb00d653341b086930a161fd49b942f58c4e59ac974898a8303007486441038f2e3b24367801d073a0bd4864935300c21c3c67888bf11a61464081932321ea3ce480d85772cc1040e87a93530e1e33c43c6836f0b3a22fc28c88d309ae))))) (q (q (q (ReplayFast.packedGroup 6 0x115488891ef27064cfc00d807d278e215a22ac18f21690cf6aab845705e6006402f856708aa1174001953f06a2234c8a1920901860d7c100833d21d2063c852445d803257bc22ac8790aee14ac0a18b870a1e000c1a8845d098e1bac22a445d8f26444c0c790b6828715ec0a1852b0a1d115e17982ad003221e42438ebf098e1bac62085770a562e1c22acfb718fe4a2c394843390ce217c44c93bb1849109e0a382f3055a109c7a3415b86a6056a213c0191cca3cc401988790aee14ac28781431e8610cc7748057030a17249ae8ef50396109a219c1dd084f23cc3c988331e92131c2fa41438a562e1c2bb86e10bca4e0c2b087292a32050cb2c4417aaae3a521e1c18f200d0bce07482ad81c60ab2169c5770ab214ac4f795d10a1e0af43f4938f07520bca156c2ad10f20b4c20b8b5f03ee15641e1441796be07dc0e380f71736105c81584238a5647bc4f7841ba70601f49e3441781ee071c5cd8b5f03ee40a468c83a885a715641698eff00323ccc20b94791dd5105e00c8f330d9600d40b2852b2ba21674b9a946928690b4e16980191e621564a3c8ee8879f12347a142d385a607dc2118f3085a70b4c77e43a98a5657444f78559270609d46cb42d390f241442ac8cc71e8614ac9c1827513de365cae842ad90f20ab400c8fd905a61564a3c8f5685a73ed400c8fd905a6059401a86cb1dea017cade8c8f0a3227bc1e795d0855b014c2ac82ad00320ea40fb8417083651d40f48cd319ae109c7cb83e31f25109e0ec8697018d106e22e8f7c882f117477143a980a615641d4947503d23eb21d4c55907510ab62ac82ad03ee0f561d4902e83530d5ca9982b503520f921d4c3570e8e54cc15a81a926890ab601a855910f21b2c0e9842302ca0ea41ea88431e62017cade85192ba2167434789b3055a26c44da84a70796450c4668c65010a0b84ad58bc487ab059478e90a700be323c24143a982ca1b2c1d483d500060f2c2d682ad83a60ab434743d582ca156429589ef2ba21fa42dc83d500be323c85986470aea143ca4b43d59e4232fc96b835722c20ad21d4c16503a61b2c01a835b0752210ca5f805f2b7a1464ae8859d0d1e26cc4d889b50946450c4668c6523c602121d4c3a90a5642ccae886270b3a5a844d891432cf63c7a1e7cfef1fd64e3c394938285a700647ec81650ab23fbc77a8d0300be14ac64789ef2ba23fac38987110b720b4a1e1d4791ec10ea62ac852b0aea17944f795d10a1e1c4c2dc9592828f1e2c0a3439da17e5b348694147828e38d2196c62720ad06be89981ae828f051c07190d7201a051c06b8f27073a017c00c90bf21a656349bd85d50a320cb4928439d96be3f3c00c90bf0bca12d41cdc79321b10cb601293988653555c0014315aaae413a184c1c71731051e75b8e350f160c2418a800321ae00cc32790452a7e234c8a183290f26176484e841b1e4e063c02f8c7121a6051ca14431581ba403486b951f11b245a484e879306290ca62b38f26862b1b2caef81a521a63f3c8d290d886131e2caab90d6860b4c9c46942f99f9e5b3407d90d285df4d4c26982ef01662e02177c4d326a63012174c0b5173d0b96421870d29a60b944b8853b2e4d0b96acc94d2856708f4152832d19f90a9e24784932d8d0a963238d70851b44642218cc8833f080431b41038ac6040a08fc3cb03b6045a05fcfad1fde500c88840a581ee029408f819f054a02fc460426f803242ea127c0191e6108be00c90e88457159c2b18e6284534cc487340df84521e4c06f4229a1161e5406f41b1803243b206fc1b10042037c00c94bd210508862b39428836f52f40cb41b18f2e037a0b5c5112bf6185a06fc0df2c7a05ac0108747036205ac01094bd01b2426487c90e51d963cf41a593310ada115430a41b18e8e15eca5e80d910ca4d6463682f7071206dc4b38273040217840d887b10f7a1f046b688792676330464f82210696070c06441b7a6b221943708ec5210e35f486e8f37054e0acc1a5967104020322067c56d019d063633992d282d71d1c0db810b0c9e00842bd86e1297a03640b581fd26b256748728ecb1e7a46a42ea856d26c601ac469914312ea1c620b5c1b70216193c2fe82290a620134010857b297a03640b5821f06be06348728ecb1e7a46a46ae418d8af6087c1c4838521561d1c3708865031a1514b3893ad040206c41e083c30f621ef46b68cc1193e214422b80c8836308bc37084590af6093c921880d0bb506363a3828d09f105ae370818d0c8e08ac9ac81b102d6479494e844e845300840db94bd01b215ec327855d07ca190c1e78747079a042c0fe821f06be0e141c4826f05663b2c8d4822885671b8422c88650bfe1314a2c840a84df42ac085864f0f6235542e9885117c106de01086e1297a03640db8e6f1ee23e8c7c78ee5069621949ac856d1ea2072c3a380ad019e234a0dbc64f00420ba402486e108b215ec0c68747036e14c49d885c922721514633816b04de102c8e4813f05de1e02137c049085210cc65341b7804215740db829b0af60f943a3917f05d21b8422c94bd01b20cec19f821f06be0e1411488650bfe1df492187c10e6508a686690e51d96132c79e421f8e8e489492b41b784ea1d1c17486e108b215eca5e818d01b20d7440e85fb22c60a8421385cb2af20f5420591c90cfa127a081c5672e65) (q (ReplayFast.packedGroup 6 0x4114a06953f079258a446d909d094a256c0ea95f90c1d0b1606e900d106a0b1417cd5572089087617c8835058a08741a8856306290cbe2f290cf04e60e6a162c0332472485a10ec0330b0a485c4c7835111aa4b6c0de8be881f721e40a380bb08ce097c06e80fb03ee0a042ab84b1058a11a410e81f6858b00649628019058a1b1487442c5a25e14642ab803316ae485a07dc0dd01f61254b7c852b2bc62e1c03c838f070218fc162966d01ba408c19786c5220d0cbe811838123fe08047d28587065d0b1602b85c92886040416284fb02761fac38b40fb870247fc07d8557093d03eeb369023220e03ec7f3428f8aae069a12fc467003202ec0a3825f217e3c9c14790cf07764032147c019051e2f94337428f9e4e433c1cf86e700be159c019926911a6235c6af8d6322862334638927d0402289486987930f6a086c2ec8fcf098e079c93a84811f121404147425f88ce02ec0a3887904be03a21cfc3510651097e1cf825f049e097c00c84c50ace49a4469914324fa59942ab8019095a19e212fc6e70aee14ac4e9825f28f50e7e140852b0f2644342bb850f170e131c3758fb718fe4a2c95b9129234e217ca8c839e898b555c2484467828e02ec2338eb68973155c1c091ff093f51ec00f8381034e49c4ac293ec892b155c234c641034d0b162e482c488cf065c76685570aee11a4693934328f614ac4e985c100360164289872928de119c320879323d5122e7328ed10b023a32234c8790aee3b3413ed47b0a56274c373825f80360164287851319e61ca49ab946f04be09f45bd43ff8aae4aaa1ddc3bb2da258d21ddc201041e2894869436d8db2582a05dc0bb06d908be9a596b12549054e25195fc817708bc05d814708d20eecb3681532cda599c06e82010f1640bc1ff8519225e44447d686c506f10ffe01991110ac61b142459216877759b40a9966d01ba599c9a1852b13a61704654944719e61bdc9ab946f278e0564a9b83f307fe064c31186e5099a0eec3c58eda890714ac3694469a2160044234415380b201e41ba966701ba0a6c0a9903c88d3037481140bb817608be00c878b21d902ee0a380bb045e349c79f422f9a4e21e411780590aea14ac8f793830a1e01f403d83010c5e4d2c2cd934e845f017c2b3822f0f16419c5c288d32286030c1008469204a51f43c98fe92b62443a117cd271d9902ee0a384830502065c00c8f31045e017c00c80bb03ee45649bd85190f1644bc7cb40bb803221e4b32878b1fb61ed489f88e11f2e235405d953f20b112461a88353208d120e0a381ad09064b1c05fc78b017e444429590a9091649a446991432cf640ba05fc78b0a5642a49a19665091649a44699141017d122e1a883532095120e0d684830f16399a241ced108db120c02f93430f163acc7478e750d8a11b2241d3432cca1e2c7598e7505b23a0a10cc7ff0431120646b88cd11a6450c02f8beb2849119e7468e8108ce3b4223ec285197911ee2e7875488db05940e8878488d321e40a1417d80b205f49ad85f309f1051e0a382c108d2051c83c4469828e11a4b36816288d707640e68fb482d715e403c852b01e2014c05c816a88d3051c23480ee872b0e543da446990f2050c0b1445d8d16058e3c98020828f058c0a3817a88af1e4c06344278032390a0bdc0191c81051e0b1814702f6035c0a3816302f659b40bd80dd1b82193c21383df1295109e2a4815b1c550cae0088db282f71e2c0bd8dd301c6396c2ac87931c5631e463e8e09018e39541ab832b2a65106e2ac81a882f71e2c0bd440dab2a0cb20bdce2b1b821e4c72d83df1a3e39720a1c14302f50f7e1a9818f1ca90e9e2b48dfd03a6377a1bec8d300ba286a0b1c78b02c50de60b2832e860314ac20d91ee855b03dc5cd9028846b0a8419b42118a5639ea0bdc52b0aea47bc2f286e12706143c00d807d278e1cc427c87b90a8a4cfc357823510de4b2ca8c924a82c7051c156816302f6109c06e902f2a3e00cc295966d2222511c2ea88d922d2234c4d681d70f261b2c05085792df221e42b1862708aa23cc1ef95df0d361d6c1bc837d075a0e9c3a782112aa619444a38a2d081a535c555417b8362058e0a382ad01ba058c180817b01ae59b4768417b88ae158c365838101ae14ac0bd89bf251a261222bc0d71d190c0643c838123fe0804b7c857f0a5659b4a2395e30bc6115c365951f03ae236422a8793122609a48a4815f1f52444c02b94790b92151c27d86110f060c0442f84dd0275115eb369029034b0e0422a953f0651058e156816301ae065a0b1c147055a03740fb85d70702058c0fb85d70f26006422b951f11b245a47ec81a52149115e87791a521d1058ea8f803303ae236448988d5131e45a446989ad0f2602842bf85630c4e5bacb2e88f30b3a146441f874f128e136c0b1820101a2006c03b84f709f6151c9fc41638c4e158c00c914904d209ac1ef86a10b66058c24087a11331115635e856311a623544d6898f092a05ea213c0d71dad0f7e2b186bd2d6d0cf62ac83df1a920bce8c284fc855b051c15682f3084e0cf476b845500b200cc00c805f0ace43b422b852b0dc2473c8f793831f5a01f49e381dd09f250a42a2922c88af444435e862702b642d2147c251051e057c042871f0b062f4222ac05f0ace06c429580032a7e0d4446987932286445406186eb0402) (ReplayFast.packedGroup 6 0x804312927d2aea238205dc8770041016e0048d79006f03ec06b80fb001205ac05d803700321b440088ebd1d8208ec22d4037801200dc07d816b0176148443c86d10022053c089965d0d8a3b5c4ca8e73070224540b291ff0402016c134414f829e044c22d8c1926a5053e00886d10072148426b8ed308b65974386898f131a3a744b5939709da5d742ce867f1d05044e3688ed081771b4405d40fb82260d5c00480370226053c07d818d2a4e067c774816500a2148414d8f4308b65974381899105ae2334b6f419faa4e06340cf818d03e6116c273824a83e7148478589072165067e773827d1db906360718efc81f7053c0898037001203ec1ab805f0a424deca93818d00a2583c0cf947f1fd5067e02f852126f63ea20c6c05f0a424dec01c818d02ca5ddca3f95bd11961aec4b584ed0b3a4ea41388fbc831b017c290937b04e23daa07dc11306ae00dc089814f0ab6549c0718f6101f60144662960f03720ab47da40fb801200dc089952701c63d840a780e303ee549c2ad85210f160f5401c84d71f6a03dc0c688c912d250942769165022203ea0c6c05f0146450c45c847d05224e64815414f829e21e401b811301c618ec2ad818d0032067c1f281af1e65067e2bd85751e650636071875f035e093a0a7c11306ae002401b81130f1621e431d855b2a4e104c00c80e30ab614840d781f71f2e09c4a3f9059043a3f6a0a3c55b03e6487489e87e50dba18ec2bd83d124c606341fd4113801214845c78e65033e0024290848b0032002429084e70cde002401b819f04561e2c76b84e710f23b440a38039195a32c4128805f0146148426b887705a6080446f927d029e238420e895712d613b427791650faa1c143ab95970eb21d34a2889492abe3a042c4863128aa1e9c73989651256044c08883e708ed0b4e65985772aae31fc94593530e5a219c277951912d2140c8a181e727b63a020cfc009033e1b44732419f8f160024368819f058b555c76b419f801200e42b3878b0da200dc29084e71dae4d4c277879312d217648a194a112cd00de01b80d7033d09f6386845a84df01fc087419f833e09f4137875f0012139c16282d3297e092a169c0390a42486c7a142c58f2612320cfc00904fa09bc0cf80e3006d067eaab8567007214849a9800309de486c13889690f2607dc8149143206217940cf927c84fb09bc01b80091e7e038c8118271065109ee2b380390a42549410088df24fa057c470908520bd09c62b385210e1a45941ec896912da450c4c8968684df4b1c0d680370012148402f80e304de1e2c13d902b072a59f47da898f132225ac46693d504e23d8a13dc05f0a422a44a58965726f63fb44c78991175e3eaa138c04f2ce909be0048037035a038c290878b205e2a445af950d1f5a41a47f7403780121b4401b423b8e1a105a01bc037001205ac76680390a423b4490d955726a505ae01b800909ce347c0a3c7930bb102fe2f286b881770374746403780121b4421040098176388405d9079001202ec01b4009817602fc0a3816b0582155c03c87470716069c74480f1001227220b5c0bb0582051cb4c8147017e02ec16096f90af2155c43c89d3090614ac29e91ff195205ac13d82710dee51bcac140bf817602fc01bc037028d02fe05d8147017e006484183ff02c502fe05d8f190476051c05d8019017e117484040bf817e0064751846d1d5108ee05d81470032349c84141478176051c848421d83da33120d7c23b043902ee05d8e35017606bc0bd4261803238f20d7c0bb028e06bc029947b1c9d06be05d814710f2393c0d784b91c9e09bc1308dd32aae4d0c295947b13a6006c3818e091bca5bb40019159001a2eb471542619b5a159c6d985770aae4d0c6d7852b28f6349c00d8dbf24a21b142ea89c504c109be2bb827d1c9d097e3c58dd484af0d4c12b41af8176051c727878b089906066d6832b1b8502ee0a380bb030206bc12f82c505a609ba16ec55b07a209d436c8743134e4ea2169c55b0e8e0ad41e881ed03e607dc00c8f830b6e42f2162c2d304dd097e12f82dd058a038c0fb801900a6035c1ab87472c1e33542d88f2e85bb097c2ac82812cb6170428c933905ba19040f693a90d0e331423f42dd81c607dc02f937b00321d1c66a8f9510b63f5a162c01901ae3cb212fc559058a0a020d7c1470176060412f90cf0aee156c1ab8377273206a40d7953285a7156c162c1f50569097e43c91bb0ab215dc0d4955705a5060605d80d70176051c0c0825f00321e2c860425f8502038c0fb801904be1e2c799425f8032596c28c85c100be4dec3c590eb25121b647cb93a910b63f6a0c0c0bb028e21e40c090cf0ab6038c3c5900f1ad21e4c86d86e504be07b411d887b198a046c86a87ad213e414c7c586c507c207445df425fa01e156c7e8821d21aa414416e8f8a847707b432081070ab615d42f286d91ad60cc493194b3163d08762ad85750bca18ec2018a2506da0efc90784a10a2e0914202862e8303014ca3d8f3f0a56014ca3d80e3204606044f78301220e059402f86c50f0a0744858418180a651ec2ac94791f4903ee7ad8b991fed02ee05d8467003203ec43c814704be42fc197838123fe080406e807900320604867900d043a0b141ce86c504760de47c4423b870247fc11d8519288e32a45c38237020e1a640f594430006))) (q (ReplayFast.packedGroup 6 0x190c322817c8143006c93040678ab2016e2bd829b06b20f941f1833a806f235492c40098f2e0022015c03f0142135c0eb951d0c4e23cc92288d2803f171432081eb0202015497d936729c247ec429840a8013007c004855b00b6019c0f682b503e5002600c805b006e00240c080fb00ce051402d80370012139c015816a820721941b6402b81d20ddc03c82991c12370403c81d52ade234c4d68b8f0a323954a2385630d8a00aa07dc03702f600dc71580371b82002401b80fb00b60514704810d04be040c0ea956f11a623648a189132c061e2c6428c811cae1b1410794332e0255dc03484a9094e4c82086c0111cb503ee033801f028a016c01b800910f203ec086856b1ba6053c32e814b144a08046e08b8f0442146494d414f8aea07ac0808ff927ee0db436c81070bca17143fd886f0d06212444c87c30c3a062ca21872b0a2d052e0ea81d11b5d04362ba84d71b66382c6fe803f0aca15ac6e48b8f0e760d4c28c80ab0db217941be89d680cf016c01b810d00ce0064720857706ee1d1c1ab821d0671044e31d857b08061b6c139896710ca17b42f582452086044a033c009006e016c0a2801f021a0064033814f1c81019e03380fb8f1638b2033cdf701ae040c12384d706ae549c0ab80670dca1e2c6ea8de71cae081436293c10ea2300a033c1bf0206019c6ea8e5701f6397c102890f05c5019e0a5818d0f1e39646438c8b00cd06363c78de88297371c6e88dd70d8a052a0abc10309ae37247058e071bb60a140e280f7277a1d948a5414f90f2016c0a2801f021a035c0d7410d828a00dc004814f021a055c6fe8ded1b6e37349f790b282af37040cf956f11a6055c6fb8dd327de3952086c01900b600dc0048181001200dc02d8145003e04346e041579b923ed43358e06829f00640a2805b006e00240ab814f1c82139c0c6816b8ba205aa0c6c0791b82067cab788d311aa26b44c78e091caa11446fb414f8032053c0c0cdb913722e3a0a7c0792d9a053a0b5cb8f1b6d055e0a2805b006e00240ab801902d6109c0fb8def1b724fec71f416b817a135c0c0816b002237e472b94a3171e158c36288d30a3226b4bb6944682d702847058dfd1f6a381c2b2873b0c664ff49664157828a016c01b8157031a07da0abc05b006e02f40a28181003e0024086cb8f0a322fea00fc037003e393a014c3d32529007e0b5810d028a016c01b800903e6007c2a480d72aae05341d380291bbe252c708870d072d00a67048dd30f26395463e8c79018d007e004803700b60514086816b03e621e470486470af6139c68f83e5109e007c1d381c92aae210c273935309a602d45f9401f86ae0ddc984844327320a7c00f80290af61d1c0ab8d1f109e3824a9281e90472102ca708ce103d254949cc802506ae555c365857b003207644218ba717da0d3c35386050a22384a0a6c04f020207a4a3a85452a464bec5f1824d029a533c1fc41f3806e4c0a0e4cddf0ba22a420b5c03702d6393a0d2c8432daa33d20b5c10d028a016c01b800909ce05ac0d28dfd1b6e37342e8874a834b05ac27381a50e8e15741e68e0907be316462a8dbf08ae36b20d2c1c90f1607643658dc32b460d4c42188d911aa33d48b4898f2da905ae00c84e702d61b2c0f987470afe15741e683e5045636dc71281a5216508ae312815b1b8107ce0b58375017a0604ad1818d2cce115411e80111cad0636008842682d70dd46d98dfd03ee0784b33823d0319043601b814500b600240868e4f02d6035c00c835704761524b7a81f306ee1d1ca998437226638246e9822b1bda318462e84571be908aeaf891410f0626c42bb8663108638920f9c22b10ee072412f878b1cae38b46428c81018d07263c58e0a82d703a427380bd02d60a4c30c83df1b8105ae05e8b8f1b7a36fc0c08e8b0ac605aa0c6cdb303ee381c22a956e821b00dc0a2805b001207240f9810d031a08aa086c3570af64e641bb87472a6600a4012801f22661e1cb66810c84571e2cad4418d83e6035c68f818d0a3614643c58df91c86375470589d700ba2dca0f9c0d706ae08ac0f9857b2a660876899928a83e707cc3c9821c8457035c68f822a847708ec7138e05037e37ca11dc46b077237f2115ce4f0f1637546fc94b11c1507ce0f98e50843b38346eb94b11bf507260a2805b006e002473c814f039203a20f9c78f1ca5072601b8dc10012146c28c805b006e55bc3c588d9039245a468f893704c238049c088411bdd072628c89371c85053e5c7814e833f07246fb414f8f16053a0c6c78b1ca1051602d80e3028905ae2c2898f12d64594aab9144828b002401b814500b5053e6e18d1f0f2637120a2c7531b8103ee6ea866b1cad016e7108037806e5cfc01b88770042016c07d8273006e17941604113892622ca07dc0372e85016e07d805b006e002484881630a42044c7ff8a911eed044e2738fff022609ec275411389ce044c2b384ea822700e429084d72a12263c4b584ef1f8a4a34365862d038255fc15540fb81f600dc84840fb81f600dc0b140fb806e0024ba182c10dc2006434582510072148426b88790bca53ac2b083a10146159c02f80fb21321b2422c93332b7a41944c7898d132205144b591430406233427684ef18ca4ddc2ce870d05c2122420e8b5b0bbe546430e91ab188903ee2b380a30072148426b863713ba) (q (ReplayFast.packedGroup 6 0x365220bc0091b1d10560048d0e8827002436a44118012149a206c0090a51100e004908687ff002469c43fb801234d21f8c0091d890fb600490f487cf002487c43df801243ca1eec0091d8d0f6600490fe87ab002480c43cf8012391a1e1c0091c5d0eee0048d52877300246ab43a7801242e21d0c00921890e7e00490c6873b0024866439b801243221cbc00920150e560048f8486ff00246ac437d801233721bcc0091f390dd60048fa0867300247cd43378012378a198c0091cdd0cbe0048fa28657002466f432980123d7218bc00919b10c560048f7086230024725430f80124412186c00921110c060048fe285eb002480f42ed8012405a175c0091f990b960048f5085a700247dd42c5801233e2160c0091fc10ab60048fde853300246f8429380123f52140c0091f8509f6004908a84f700247244271801243ea136c00920350986004910284bf00246c2424f8012362a126c00921bd092e0048f8e8477002471d422f80124152115c00921c108a60048eba844b002486e4221801241f210ec0091add086600490e483ef002472241f3801239320edc0091c0507260048e1a836f002482641b1801241720d7c009207106b60049062834b002470a419f80123fd20c7c00920b5062e0048f688303002474b417b8012348a0b1c0091d4904360048ec881230024651406980123ce2018d2e3045d00ae00480df1ff900160ed800480330814a144005879600fc002811709d2004c5d640098f2e058c0cf8181031600c40048c6300d2029c0488081003201cc01594bd0a5e0864a1d815f03123ba491781cf11b2244c8b484eb1e861b14b9087930f1609b41498f491e8e128c0c7402b801200640398163033e06040c5803118c601a4048808102f6146410c84eb297a1e2c7a18f470ac6023c5c385e90f2600ac7a4810d052505ee0b1818100d22e3c501817a803300640c0800918c601a4798419f8012058c0c0818b18c601a477e418b80121d4c06f41818f2e0244004818101b608920c0c0911e4e01a63cb8163017a029c0048069028b037c076410d897e063a034c00900d20c6c025818106aa53a488c92a50a5e5a94a35844e80d306040a2818102c6062c5c785190ace1d4c01f800910f20064040935300061e2c1a8953f11b6234c46c88d51246450c4d69169131e067cb018793021a0694a04820f0d8a0034034957722760adc208830f124a462c3d186a30d4216342ee41a5801201cc5c785190432444c8888577011e2e1c94585e910ce12fc0be8583031e012488390b3192606920cfc3510f1600240398219205e023c5c394bd0bd240a43c99031097e063c1e19022831f023c2f18bf700c610520c5c18b02c6063c12880190ace02440048081000654fc46988d911aa450c489898f2c06357c6b190d3213a0c4410794332cba075413580690a4a129c254898307d9063e004809101ca40320c5c009297a0606160818b02c6555c0c08465171d062e0b180190122062c81b907323e2280a0c5c1630032159c0c7818b03022e3c3a98281061a00ac874418b8032159c0488009031607dc85f90e900064d4c9f7820f06a23f64ac394092862248c00690a516c23e520c7c78b00321e4c8768d1f21dd062e00c80910ea642fa0bac55b02e905ee048800908f2318c781402d9f6a071407b866b13f224744828b6111ca003401641758c82062a0b1c17502f6063c0b14197869e169c0ef82e482f71e5c755817b0f160b120bdc7971d56065c004819f18c605d43c98ed1195a39946588ecd02f63a340638eb0832f00240cf95970122134c6318175035a1e2c0b184871dae3994372817b032e3a342bb808f0d8a083c2f48c0b049a1d1c24e41ad82ea3b420cfc797033e02440c79078833f024475b4175801205d4a5e87970581063e070800882eb00240708174831b0dfc33e9060831707b4342418181220bd20bac1b7001105762e1976682af0c6c02594e906aa51ac95240fba7322ee4a9940918122058c00494bd02ad01962bb924d0e5201cc296821924a2013403240e7ace203ea032c55913de5744389806502ba05d4073416b8e8e3354873415780321e5c048908281cf02e4377409b90ce4f5a048c0910012026c0b580db2aae039c78f815703c2210c46c916905d61e4c1e740e782d6026c0c09557000600f404885770f2605ec0739007216e0f740c640e782f602440b580090136555c053890d0f26159c073818f09c102460c0800926621e4c886800901360ddc3a3852d00e608649288577012201343c1886702fb17a40be418182d6006404d9557092206040c590a4831b347c859418b82d6026c0c790e91a3e57ba0c0c019045200220bec31707e105ae00480e11d62002406d816b02f63b340cb94bd195a32c47468e6508ae3b420bdc0e500110416082880e82d74cc4004409b80124cc404d41579e3e19a4001409b8f1606c404d8009029f039406f409b821a058c04d81ac8297368c0ab83368137052c086878b205e36940bd80090a5a01cc070943b0136053c0b5817c8137002407080811da6026c7478cb708ae3aca0bdc17b205e27340bec1d72c32234c46c9169222210347a3417b8012038476b416b867e0c6c039804d05364a94176946a82af14b415095fb0a8234520a7c0730a5a3db20a5c00901b605160b1810da97a002207dc6b50d66) (ReplayFast.packedGroup 6 0x53348a391b726ee058450d8625042e084c170816901ee071c39e80a512360a5c9df42f788ce051c11242d78c7644f4aeb92c082c353348a3942502c24dda094c51d0ada00e40b2977728be232c464820912d6450c4ba84ef09da451cacf84850e0a04a2146c6670cca104c3158629132d00b6213828d005a109a0f2d28d025f577c236402d84e204bc016812305ee04341f6862703ca0c2418041e58b4e079423681df0692210c1b784db0e0601441ac829b05ae2e8a17bc12f04fa06b6071810c825f09c40168123035a020428c812f137100b6213802d051b029c0918081051a0e4c6bc41498072574c46b88cd11a625d48a1834b00be028c2b684cb299a567c1b18361029200e426b820312ea0d2c28e93e10b5e502ca71845f0d120c1c8f3428d851a09b43a9827c851b017c14642b58e52134ca0b402d803a109c091827d04e20434071857100720ad4229802c856b156c0408be504da15dcb3d88e11202529c0d48300805b156caab82b5033e11b40f6870d069e00b2091c12304f50ba6432857b0f060bdc1bd84bf101a5d3a13bd5f329264534a45412382460e6a0d1c3e305d5048e21381a302460e6413b80df04da08ac053855d007e01aca15915906020f8c13842778ea609dc17681dd0b4e340428a4277845648bc46c916911a6450c0e79147299a0d7c10083ed05d2169c13b850c8733068c091839901be09b4115922f11a600fc035942b22b20c0413886410af61b643a3828a8733068c091875304da08ac1cc86d90c7615ec91788d312ea450c2b6806b299a080435885d5076b142c3908c7e873308ac174c06b051b456413840078e1a0f2c23b8399000d0a2e035856d228625d4a66914704020d7c14541a3851a04341da842701be048c0d182e9033e127417642e983460ba4112849d045d0ba60d180df0ada01ac23681d10e8e0fb42d38197108606bc64a948b069212ac16981b10512191c25a857b10ca0f642ea88e312f2369a144c46d109e133c1f3926a8347037c13683bd0456037c1ac92ad06be0e241c2827d228e239c49c846d00b607441a484ab07460ba417e96690512068c94a41bb81ee06ec61743d9a99a080496c884f099e10ec93543bd877a0884112824d0d3e11b21ded2ad06be148c1868403041e0ef4b9043b5821a156c25682ef8a4609f213fc0f703760ed20d6c27107da52ec136412384f60e6c1778123014e09fa091c12305de109c1c988790ea6023c2f485e317ee14bc9a9857700e6182c0d6806307b2067c8fc82ec87b352f49a9922f11a650748a1818f07be50cc0068bad08d906b63a9826d297a4d4c91788db11b2256c48981ad08da0d440e78bad07960034afc915907b106b60e794bd036206b410782e308d9018e5c386e5097e018c7db42ef824609ec1cd828d0a5e52f413f842701be15dc177841f07be06c424ec19708d9107e06f812f84da15dc09783ec85df02f42ad8747093a11b41238131083e0bbc254d4f30951107e0e8841e82630d2409881ae84ff037c13f428d81c20432091d557024609eca5e8523011e037c05e8073014e14bca1d8b870aee182c69e828d28e1048e091827a825f59849be41238aee01cc30584ff0246012c04785e9025e0a363a38389051a4952293c85d12d10f462ad83d08a4b1d1c1ac8e6d174d148e3ca802087cf20ec42183e68a434d4c1cd451f9222131c2ed87db26b200cc236860910a2128c3a2864511a631b44ff91431755146e06f81c881630d44058451786a611b2058d5570361022601d80f701624e5445c40378072017c04480371195131631d857b24c65714358886d0eea13141224515aaae067a24ec641077d0a9e0278101054e07a497a43afa3020eba1f2c35905364a3c1f281e9067509ce5cf8c7516dd06360de82ac813b0bac04e83a682b3533414941138af609cc4b38159048a12740c6854702250ece61c83b3188d07e62ac81f90569144e50a853528511436a5b8260825b2f9c096868e8a0b07040eb84508a0350ac17544fd841e032227cd5732a7d13c618093ef04e113ae115809d060113a6b39951c89274d3c1aa849289c3080421b82a489bb01541aa829b254a043cb04945285570aac470950a87071c34a69834f070500763ca801c894f129c22b44db884e065c00140a580820292037c57f00dd0b76a8b82dc80cb3264032415d8dca057200ec393003913462a9854a853f0a7ca09447b8aae11ea266c6430b31131620086908973076428f43058a1e564a066c1e30199096e2d3825a85af0b5c9e882da8397072c1828cce89631e340e4444192a61102142c20124ea0a12254c28507a90e3602f8b8504e20c041c688d284a713c45db8252894f1d4c1e1425384a6047e01e811e894b1d4c1cd44a386a602ba24fd4832a4d12562ad83e10fce1fb4b9544938e920a6c8af403186aa00c203ac64100e9103e207960900e104761a786c281170d3c1e5811d056d0026004808a85530024154409980120262248c0092db1048e0048122891b0024b3c448b80125bfa243c0092dc9120e0049100890300246c4447f801231ca23ec00919f511e60048d8088db0024855446b80123272234c0091941119e0048d6c88cb002480e445d8012336a22dc0091b2111660048d9288af00246dd445580123a1a228c0091cf911360048eca884f00247cf44218012)))) (q (q (ReplayFast.packedGroup 6 0xe6c0138087006f00e45f2822b04f609f401b834b064d021e01380df016a009c01c80a70aba021c136827d0f2a13ac1f18020816b00b401c822b013b50c407f40278072129406280cd013a00e45f280b5072e0e9c1e186df004e00ccab484e90741027606680c50072029c1cb83a7013a15741d0812b0345027601c802d28620be404e40cd817a00b401c80c5019a11b41a981030455044e2f382e8820700fc24580af11b2244c46d895b01fe032413683ed0202191c10084b925b2098207fc03f04da50ac18040cd971e146436c85c517ca01240c494310ef2044c8d5957902764a7c22740c5818a00e4236848b019a0e5c1d3839f06a613f2066c48b00b600fc1a980af019a23642cb824d2f1e0892066c03f00d609c4136817307d9031601c802d018a2f9402d846d171e0e5c1cf83c303aa0a1453340c5814e50c423684a917ae03141d3835301910316254803f0946234c8a194cd0b2e09349f78292816b2f945c78fd3073901ce092844e80e3029c2548bd72851016e05e856d25d100e601c807300e2043402d846d005a4a240f780df22fe134c1cd832500124d4c1f680ff1729016e016818518d607bc02786e122fe15ec3a3805b06b24ab414d930b0a8a49941c483852d9e44cc35786b5097a1ee4b60917b07a60b6a039c03900e204341cd802d03de013c06f8185017a01cc06280cd01be00b40c283ed04e211b408180b501e60c040e68b9a8207148c0e440cd88da00b40f780df07da210c3a38359255a0a6c736835f070a0e24b6787b3097a1674066810305821304186410380be12444218571229e2384946866501ff073418040cd908607242608298818b061463581ef009e329437385c52a4e156c2a7846f0b7e0f5c99e809505720b341fe80ff0e021ca429984b2816b00b409b81350b3a0f2405a80030e1a534c1a2830317a902d60d782810a4e534a039c02d030a417c2dd804f03de0404a078c6b01be02f4039816f07ea0fdc1f993f70f860a8408782b500fd01ce016818503de31ac3a392ad251e0e142a0854527460332038c1ad00730e6c01c8073021a330ca5e80b500e200b4944810310ca09b4236935309a600b4027857b07da210c3a380bd29360c0415092b7040a031460640b5998601c401694bd251209b42bd8115016a0f9208ac46d09ae04541a48e710236210c292411b88da0d242558e71017a0ab4102835904e504561408221080615b4035813d2c0e0aaa081c26d08da39c408d83490442040c2014071805a01c42698cc30c8e04040f481b5009e4a240c4940f026a0a9c7a9962902464d4c08a41238dbe2194458411588da02641f38c4880e300b40f480bd1912330c2bd94c50a8e549411c823f020207a4027818727465d24205807107d604548b182fa823702641444111826211b2081c281213233dca448840818b56141fc8244816f483c1f740738072043403980c504da00b4a928239047e080408081e9009e4a241c988790af603ec11585e529d612d41f6846d07c6213c0ec88430a8e02dc5d393a32886102c3ac813517e60f4c26940fb80be147468494cc818b09541ab838681271d1c1bb835701f501ce08680e104f500e6136810d007201cc05e967e80e700b423682712cf62384946936d2bbe0fb201cc039017a043404980ef04da09c4039846d1ce2031434f95df171a0a02062c523080501ce039802b8a4600aa039c271005a0e442ce81e90312013c080813508da0314b5280730576109417340c587da02960ec869f291601ac1104093805a03840ed83cf03ee083c052829908da070431395df136245041ab8092814b02f40a6407586ae06749cc4039817a00b42e28039021a07d41678cc30042062443b80750a3214bc180826d004221dca93855b03ea08ac09c83c9067e33dc47088e312ae25e4ad7872109a21a1c419846d013206fc23b407583ea06242e281392a4e125c1618425096e5d84b0d84d08073046c03a8456805b0e6c2138123014a00b42bd810304a21d4c37080c5007208ac9ef85e529d615840a440398dc21d4c128803900be031413e83ed0456574c61e8a2511a6070c18082012286450490241038d1600e402f875f04da04a408193e302ca48bc11585a7283a14640d988d70e064d4c4eb83c9119a12ec6a341038d161d7c1f6826d025218ec36c8165039e48bc115933f11b2040c100891304c209a444b8266814b00b42bd8123022202942f294eb028e1b8461e856102924f544b791690b4e0c0431681c711fe199410088390c6e09820a4cc3d0dc2179432785190a1e275c15f83012a3250e431681c70c36188421889f3101a10a41308d4710724d4c1a641478bca169c136816503a623ac18084b504c220e436689b3095e11b2052c123005a04440408be5028e1b84115949f0af602920a3d49f04d90446088814907da043415f814682930fb405e810d0af61b6431d92630bca0f4416e84c4822302045f2811102920bdc114414987da1b842bd803905ae0432088c08117ca15ec02f8111228645041f6863b0db205249318597045250dc16e8292829302045f282de82232324bbb826c818b14740a480a514060ffc1fd8403018a18ec46a896b2bae55bcaec88c9022246da052c51d27aa25a44ba959f0baa15b422f897311a225bc478803900be028c26b82032282450c2d3868b2bae) (q (ReplayFast.packedGroup 6 0x234c46c88dd12b6450c8b480c3013712240ca82710456120412f8427000659ac0ee80f90e7a1cfc23688430796598c23a85a90881024eaab802700ca0004b3291930552029c1f6846d0c7a128c46c916904c24a841384065804e0194048c2ef010f06b40004039804e0004b3283ec800300040538090800309b405e8039000203ba032c4df0219000600094bd0456021c013853100ca024401380b900d615b404d809308ba3254162409b88fa32541954093804e57442e385b90b3a00042ac827513de15ec9dd92d30dee0efc6ba862506be01ac2b6914f11c24a34327846d1ce2566a048c039017a03b2043c10d0002137c0134065810e0fb201cc26d0072029c0138001017a01942368bd70122193c0fd809305e252f41498353040a04ccaf6824b01e60624923409380720004032846d014e2f5c0498091804e0d4c05688d32286450404d80b10122081407f8a67018214d41af81a1086e05ac94c91ee81ff07dc693823a8163450c67b8300813752f499884d50449024e095830081230ab4693829280cb00e4032808f814e023a032c027000211b401c806503ae193c053839310f252f4048821d06a6026cb0c854711b62364058895b12260864bb984e1055d02460138531000211b401c806500e7075c32780a706a6210cb0c80c911b62364100895b22d20a9421b847304ba04b2032c00107da0c840134039804e00041c988790af600e420a8455075202440494039804e00042bd80650c9e00e4039855903f251e404940e9a3020bca039c03900ca193c00080bd08a207ec0748027009a14c407f83310b920624203922300e604da07fc205275645044d88d1f1082113201cc0010072009c048c5590af606a201cc039011f02f4074403980ca193c013839310f20004040804d297a14c4047810b0b9204049d881890172488c09d8547248e11b4234846b012208a41e48125016206e4421856d00d6113442784af0072080410682092d8e10dc9b8847116d2305c4aa841d228605c48a78d8d11e9023e07080650002009c1c988790122026c2a380b1089a20e419881d3297a08a4298808e8163044c25a409b8a6201341e684f704ea5242047c64f03fe11b44278039095e08045e982a524da123cae19423089d0196013839310f200042bd8065010e0fc423c83a90125021e000857b0242009a032c027000215ec032841b07e1019601380bd012e0432000c26d04e2019404780a7004e083c000802d17ae11b402bc571008e299c14c402d8b92015c05e8037005a122c236402d841e15c40168a6703ed00060478065014e009c998809b000214140c64001804e4cc4040820f0216139c04386c10cda03fc08188d3121e26c40a0826904d608b40008419107e02c2081d1432eb20562043c20f055a18cc335808711a60894ad3953f2d4a100c18d818e8137009c04793b10a8a172491185310312019402b80a7017a04040bb813b037204948c7802500ba03b4a1988e111aa5abc056408f84da0194047809b0952040c1bc83cf058200ec0e7805f0a25040e2b8810305ca0cdc0de8a668207073c9178a6711a64504243409b84e20194016820f0ae20194047809b066e0336bb58a668137083c2b88027039e4564533806b03ee060c11d408f819a0ca4032802726620bb40ee8d0d082a0f54298804d2b02236c46988d913da45a495082f50206165c2bb808f08da0d4c42180fd0a8e008404d817c82070f544ba91430c4e15c401380a300d65334b3591470e720d7c23683531086098c07e86930a82509a066c065019a09c4016c6c10c4e00b207fc027009a14c4336859d09ee1504a08808e819b009c03ad33107d90196013807500ca17240868559271a51e413683ed04e211b4aef89b1228659ec231823a8163266caf9406580ea0194136846d07da09c4052c1d90b1e1a5c1be8317018d019603a8027014a15dc295806508ae076cafa83cf03ee0cdc02985592ba227bc0e98571041e08442ce85c7277226c48a089ad090e180c2ea830480cb009c5fb80b10ab2019468a40b1811e175403a83dd08aa0fc42b8820f0c0607944df40a580ea02940ed83cf03ee08ec231846c814b01d405880e1004e4e34136859d08da0fb405282708163009c2988075066208a403580b108aa0fc40e983dd04ee02ee05d86ec81630cc4114806b07ba01d41f88455004e14c402695f32b5a323c2ea859d02be13dc30d861f0a821bb444f928a80eb009c05e933100ea127c0864075804e01d4295965b021901d60139331017a02c404b807501dd031619482d907a902d611d81db05320f3c13f8336816317042ab93310662115422b83dd006a0594b3d845311c21464046891f215213d40c08703023a11b204bc5c12662014c99c960f27525cb43f186e501de212c1ad8cf2810f53344708901285606f4b114039885e5332013c027073500b60ad846c804f00e40168027010207c2013c039094a009a016c0270072029c01680df1af100b607284a6804f00e405e82f10736009c01c80bd014e03b2013c0270a5e00b4b5294bd00720e4c18f831b076221e411184d326a6021c2219532810f02f412384a9180a0d4405895b327de0b4a024c1d52ee500de8fd81791769009e0138d610092009c43c8393006d012601c802707820f1c0168049031243dc09a859d0372025cab596a2804f) (ReplayFast.packedGroup 6 0xd5414d8071065210547da8073ae52103a038c05529d21c0c23683531a0a0022018c005084e0154a74835500960c6c95287eb053606541c98879017a5ca4038918d00624b8404480e5053e02dc1b98461081500c602a8355032a0a6c18d833b00961eccb67854d0a8e4ec40184071807e065405380550c1211b41aa80bd01ca07ec12384a906a62dba01fc57300aa0e4c43c80a7017a015c0c4943101ca01cc18d8bd7010a00fcab788d322862e3c28c943b089e017492e80c300e2453c10086d9231a0d7c8718089a5c24d3a042c46d00aa0c6cb5280e528624cc41d382eb072e33dc47088d5259901ce998839b00ae50c40428073297a13c2042c05501ca09b2039c05500ae03949988073072e02142cb407380ae01cc115808580aa039404e4073a662015ca188073007a14041d3407380aa56cc0db822f20d60b4a033c03f001901963c6827c80ab02f40538144808f0d5414d92d5088a1a02016c03300be001446588e11175007e138801f005a1ed447088d5259a11b2016c301005a09c201bc70d001100b600f80270ae602f4016804700ca17141428037197a015447088d508da299c63781d5033d01960168047003e009c2b980050652083c0664047804e1d7c0028047084d015e0028426808f1b9c0f3864128ce49d4a2a8ca5053a4bec13c9629279a48a2016c3ed003e0a1c236826d000a007c14381e1006602a446c9169074a00b4197845b08b2464c1ce860f2b8100b605e80a7000a007c14380270ae6078453380330152234c8a188d922d20e9407593f50436189c01681e3084d00b626380330152235c46688d30ae6299c100805f000a140c0af8185010a0df418b871f14ba19d200fd5f5000a0cdc23f83cf004e15cc05e804703b6083c2368057005a07541e1803f0a0e0034a1481f303ee01ac37285c524ea2ed40f5823b0d062f8c0bc8139003e21241ed402d800a0cdc02381db079e00b402bc04703b611b40ea83cf041e015a023c005066e0f3c03283c323260a64023846c80cb01943a981c880cb0e4c2588026801b547400688d280b718a4315898680b35254288401993da0462006c9ad228615cc02d40098e760d4c8aa40078f1a009a002c0270f1a00042418005001209b2002c0590736001c00480a709ae48bc46d88d711ba27b44b68005001a01ac093806504fa2e3c001827b0a32017408580bd0031019639d83512a7a1c348b284110b4e16ac5d6875d12fa1e2440a91168033055ca1d40058ae648bc4699143229e0d9c01d81cf285208348ac868d0032580c46b896d11de236c4ad892313da237426b800700b2049c0328481000901961af827b04fa000c025831b0925001639d83512a7a1c348b285a70b4616ac3ae8769000a1e2440a86f51431001e05e80090a7d00161a981cf1a02065c00280070b46059c41b863880b71b04313820f065a5ad4a7a4019839e00ec00c40598002120c02c8009011e14c439d800908da1e2412f848104da40fc063830104e252f4039822a80b3002423683ed04da4cc42ab825711ae23bc46688db12460d4c02c827b00060594bbb851904a5016699890a90a325ddc13d40178b7250b2004c00109060224033835f00120d9412f824f090209f40328017143a000c28c8059269e139433d40178012022403288d922d2235c47788db12b6248c4f688dd0e76019c240825f06d2094401d810b014e0d4404881952cca11b431e83ed0f12210c1e584770eba11d4385870700b61684220881f024e005c00a82b125ce047a048c3510ae60024044806511a6450c93e88db12b6019c1b288790146070c1c68301028608ac824862d03360fb42ab85c128e611b4419836a8113002402f803b010f0004252848317e209f2033c009004e15cc90488e111aa019612b846c80b7598c1464009804e1d7c0498008807326f423640278002120a004c0df09620c42000c0390002009c05e8009014e019402d86e1029e11b403385c9030a473c18083ed108609ec075846d06a649a446d895b11a600cc02f80a70c120ddc11587470146136406480cf226649c4148957911720f240cc847480cf002423683530072029c03286090002016c0a786e1014602f40fe80cb11b6234c46b895b228223bc04382a907da0c04421862d00ce017c075851f06ee213c5398089084d021e0048001029e029c05e955701d5019e0d28337079603dc9d58477022e08040a94065804e520402dc009007211b4180804704e100260008027010e037c04886e1021a1564ac7805b0b9206140f79361063a48ac98e800907da0bcc105405b804e0004048810d2b1e021c2ac82750af6037c01c83ed00b60024192846d02221234421806501d233fa032d22b067a304a02dc091021a019c0134039800202ac370857b0c8e4d6461e806500b6009c8c980ad0072026c4698747051608aa056c0df0a361e540f940ab80b60bba04dd25909c5016e02d857b00021b84ace85d5187a019404d805f0af6145c93488d312ea08ac2b683b481370004049c0e504f5016e01380930a56016c2988065000259948c980a304f60fb4aab851724d21ea446d88d311b223744ad914322d2026c93e4093804e000404986eb098e31041c988792cca02ac2bb8b871f6e4a2c95b843281570194aab8517004e00040729193007209ec02f805b0552028c05587a911b6))) (q (ReplayFast.packedGroup 6 0x3c005863b0012156c0ae928907c2001c213400f8012002c38193390a41001e23683cb069e002400580bd01c60d5c61584d319e6353c38b86fb012e5b3a002c1c501ee059434e800511c20234480899f089206ea002c2051c2e1a72000c017000a0434005827d26da001c1f680090d16007c00080e10055000600f80090d16000400780e1003a249a007c4270012007c00c84d7002a15c439d93c1001e1e34070855b05025cdc0d7400f8e760384014846d069e0a8c01b84950dca0264267800e803f006426b80090ab600542138571000200b4018831103b61cec9e0829903da331400f81a48063109c00a8001006a11940b2967b11c223940468901123e244ca538030806b00d400a826c806f4ea40ba859d10660e0a01ac73b084e006426b857102ca59ec9e088e111ca023448f8913006311b410784270032010c27380090ab6074413486bb060207b49d48cc50b3a14840458002805b005405e80ee80531e341404019802a02f400c967f00320054004868b000200a483d4019802a00243458019005203841e14029817a014c998947b012e02d200cc427006a00242ad80150d160064229967b0a322384b2d8901294e0bac0f68cc5036e007e1ab846d092a126200cc0bd072e11b404b80c51f6900563458015003e007400c401f81c6002200cd09900021e2449340178d16007200ac68b001221dc0718020801f07441e58bbd016630a2006c40907ee064c04a400b87da001e002810d0032038c136802700160c0400784270032038413d8015004e00040038423003209b4115800d0a32112a00ac26d001e109c00c80e10029001e007846d000e09b200ac27b0b1e09c2003c019000e038400a8271004e15cc05180a5002e0cda00ac395002a0f0a003c4270032038413d839b004e527c28c80071371005e31384d70e7600a200ac58f073d003e236800f03b209b2007c26d004e002c180800f002a009c02780190ae602f4080814d28ea49b4100927d11ca244c157801724ca1b7c21040178032042c00f8026802b009c39d802d1086006432780bd002a03841e7847f02020e4c43c835727ee005c1d7803103490056013800b0601003e0f48019004e038401b82990017002c0078014806f07a4013805f060200562b98015001718b439d85730556049c005890925bd00b6aef832d136100a6a468708802b0054a24401785360d64b0480512a4a01cc087801704720dc418984dd00fd001e0068029003e00241ab846d0f1a21e439d85730c8e00044eb938300fa009402e807b2c12102c0038201005a030a003c6472b622764003402d91ca244c47389f127061c842f28201055e00b442a86a924be1dcc310843106be10b41db402d8bca15d4a5e83350d5e07cc35d914880531ff49c1821c803f0024236878d10f2076442185730c8e193c213804f2a4a519408081e925f6005c11c844506be0dc41d683eb005a510ca7088e10b3a46049468bd316ba0994347400d801a109c00484ff001a00dc3c688790c8e013ca92810103d24bec00b801f04720eac01483ea806f0cac02780b92a4a04040f480e106fe080407d847e803f00241ab846d03b2210c327801f0f660cac0bd83af03d200c61a78ba6803f00243c688790c8e02f4213804f2a4a5194070801704720ccc1b8826e802f0d5c323918d009e519408081e925f61114a3a80370a8e503c14f9442801b11b43c6887910861cec004864f017a00c400f89ef2ba21c0c2ce80170aaa0d640064017aba2171c00b89ef0ab211b41ab824f25c200fc3dc804719e500fe085918126b60a5400183cb069e30b201bd2e1046a1f0a00fc01f04f500c6070827c801b06bc020800c805b5214a92401fa93a0e6a00cc065004d003623681111086077c1e5875d13d623bc49095128013001408640078aea02fa002c00504f6009c0038005003e002439d805700660e6c36c85c50c76155c968929128e61c0c0dc8833015211b400c88da800f001400f8009000e21e402b802d006226e400640318db217140b6863b0bca275c99f836d0c3601f42509442805b1464006cb8f04f90026013800d00be00cc5f8800904f900360048027000a12c2004c3ed0012001413d400980ae0e4c5ff88790ea6001400f80270066028c8bf800902860034469802d0c5a4124115402d806e0a4a006c0a70c1202a2004c005003e45fc12880270e7600cc2b9875f01460bac1dd83b90c5a333c0e588d311aa10dc8a19049005a48241d3851906be15d42f2928300b100160138057000a000402a80090a5e5a941d883ab029600fc1f6805b007a01540728031001a09b202dc031000a00fc02a818f036e019cad94009800a000c01f83ed045601ac01e805b0062003404380090e1a0e5a02dc03100ae001401f85c9029e488c381805b04560026018803f00d6002427c82ec801300c405186272092279c004846c80b7063c117819f0c4e136403586ad286500c60188005000500c6018803f07d900c602b80050002015401884d709b208ac29794bd2d4a0e7c1d883ab029500c601894bd04e100c61158081090200c42364037a09218b418040318cd201ac051803d11a6080c46d89ed11ba002409380370e161c1c02d8981081a06aa002c05501ca00c401f8055000a01c419c82ad08f201ce1c9887906aa0a6c0394071806201541c98879000a) (q (ReplayFast.packedGroup 6 0xe6a000c01d0001000e00180208017000c005400d800658f2004c00100060182003c0f10007000406e826d0006002418040038062005c00c8003000200540de80db04f600cc05488d322820044b6b84390026081ca5388d9001a0e6c0079343000e0fb2007c0010afe003a00cc001002a06f406d827b006602a4469914100620044a538426802300441384017aaae00c2006c001002a2e3c06d827b006602a446c891311b6248c1c983510e1a340415b913b0fb2020c00682670d8e10f2008c7470022000499b8015004a1bfc8f78937078a0e6a008c001070215f49ba80091705003e0008381001231fc94586ff1705002600b810d000211b4004819501b609ec019803704da075405488d912260044000820104c20b8c007401180020064008839b01b60e048ff803a8033004400480350ea6430c1304015802e0432008c00101ba000400a85570c82005c0d394df00210056000846d002e0054004839310f2036c13d884f00321aec07a94ff1a4a15f411e8647267e0a9493185d5294a126c21b9557264a3a2419f8c310046006c02e807718fe49b439091a303fe1724a2184fb0276309c28c83c90c2600ac0138218803300241308009002e213c086800108da036c13d8009002e09b425783e7002a00cc1a984a311b623644ad8913009209ac21b8201054a1bb41d940158916007c22a40118002002417a8011061d00368dc82688013000400b80dd000200e437280db00120e6c2e0847b001a0004004839b007200544248847072621e400c852b020e274ca6a8ca880330004017800100721904004828f07350026136810d003200042738039072621e406d8009171e15fc1c0851917ca00f4af1810700c5005608680390c8201041cd86e5007e09b400a800100f20e4c43c8011171e120c28c838f044500fe01c864100820e6c01f826c808317042ab945c807f000401c86e50082036c13d810d007e5e9c115403f807e092a020c5c5044d00fe00080db042a09ea01ec00107ea100411b8caa80772f945c740398002005c06d827b006e00d48d2826d07da043413881d70d8200cc3138038806f0374000403584da00c600b800980120002017c00904b10066000801906320c2c20b402d834e0002014c00100520374b1e402b91aa255c934847510860fc2014c0d5005e08cc2be960d18ae00a401686e3005500b6018802d07162d6401293110c7a036413d833f04661d1c01180dd0afa00d4323923705061ac42ea8d750e4200dc01980af11a625d413e807900ba14e4285822a806f058c3ca844c806b00a462b82331f5e5834017857d22661b840734031871645fc06e857d043d00be06e8061073500b606e80610736315c11986e121c6133431d91750aae00b41f480a0805b15f431d85c127ba16f43f18c3280572194073402981ba10d2013c9770a1100764e886470d5608c200bc0d70001005640684c2800b11b413d8001000a005c00a4019adf2087200bcc630b820e6a00ac0050002009c00080db01a600541a4835302c5005600080d3021a000406d827d0002034c00f802b11b245a400a80050b3a000406d83ed087e008200ac00101a6007c01588db127212ac12881ff003200a400a804b000a1674000806d01b62e7c0c8801d002e0b5428c84f30c1a0e6a015c0af2c3200ec19c40158956000400c8029000a094400a857d01a6012c168806d0a6216e414d82b3005e04241fa8401081209040bf8cab265e04fa014c0050b3a000406d8251031606bc0c781d30956034c0ff8181068e4d8c2da88db036224e4014804d0a62005c1ae8b9e802f15f403680db003a027c7dc8017254500762be82fd08560e8c00e84c8805352f400080db035e06041a3818f07365e4cb45401984f6000400c9331002900661f6827b0032000400280278b92005200ec35f002d00660ec827b000a167400080db05460944069801903fe043433485b511b623644f69169087e341c00e839b258614c42dc835d173a0f2c18a8379065e1b7c421878d0cee03f41ba92b70c0e151c037401d821a19a446c916911ae23bc469914104a207fc00080db0032076400e842704b60c041598270803b0a8c0028d07003a2e7200fc1d503b20fc200ec3cb084d006617f834102c5005e12180d0802b318c1cd40058002318c1cd800101a6000400c8017002a4cc402680db01be01b4165829b07165d2c7f99257005e111c3dd80050211005e9c680170033000406d963c802f0434298800101b6037c1368003007a013427d82bd0e060004ba5820100ea075ca8e88d91226006434586c104d2057c00b4019800201b401e951d11a64504ba582010e8e0e2c02680db003a0c3400c91ef008a35d200ec0012e9608040078343000201b4af68133002644ec17e918f084d006600080db061a08f414040178a62005499880170c36188c38a85ee802f000406d80df0175005600a840507ea000406d806d02fe0c8c4d4401580024b0c03680db0a6205fc4d480150c36187c08288770dbe008200ac15102aa102420083f5009a13ec164813e801f09c411e830080171e5413e4001800201a2004c0110905001e8b4812e800b0a6c069806d058e09240fd4001804e1e34002800104e1001613e800529ca009a002c00b00124a24013846d000e01441ad80e101c6583c213827b04da001418040078006) (ReplayFast.packedGroup 1 0x1802900160014006800300121564000802c800b001c0028454800f0204003400b801609b40028081014e001a005c0290007002c00140098012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41390 : (runProg 6 (evenMask 217) (s41390,get4 s41390 0) p41390).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [44, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [61] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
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
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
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
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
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
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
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
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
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
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6291 := (m.poolC false [12, 63] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h52 h54 h56 h72 h85 h94 h104 h108 h116 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s41390 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3052,Z7433,(R u1 Z3 1)⟩,⟨Z724,Z3840,Z724,Z724⟩,⟨(R u91 Z1388 91),Z5214,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2258 108),Z6784,(R u108 Z2258 108),(R u108 Z2258 108)⟩⟩,⟨⟨Z141,Z3270,Z7655,Z141⟩,⟨(R u72 Z817 72),Z4220,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R u27 Z1560 27),Z6021,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2377,(R (R Z6928 u52 52) u116 116),Z2377,Z2377⟩⟩,⟨⟨(R u65 Z437 65),Z3443,(R (R (R Z7813 u52 52) u104 104) u116 116),(R u65 Z437 65)⟩,⟨Z995,Z4528,Z995,Z995⟩,⟨Z1773,(R (R Z6278 u52 52) u116 116),Z1773,Z1773⟩,⟨Z2537,Z7081,Z2537,Z2537⟩⟩,⟨⟨Z602,Z3656,Z602,Z602⟩,⟨Z1184,Z5067,Z1184,Z1184⟩,⟨(R u56 Z2019 56),(R Z6608 u104 104),(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨(R Z2855 u120 120),(R (R (R Z7244 u52 52) u94 94) u116 116),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 Z3132 121),Z7474,(R u65 Z23 65)⟩,⟨Z747,Z3879,Z747,Z747⟩,⟨(R u27 Z1404 27),Z5401,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2274 108),(R (R Z6825 u52 52) u116 116),(R u108 Z2274 108),(R u108 Z2274 108)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3297,(R (R Z7697 u94 94) u104 104),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4304,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1598 91),(R Z6071 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2406,Z6972,Z2406,Z2406⟩⟩,⟨⟨Z485,Z3491,Z485,Z485⟩,⟨Z1036,Z4600,Z1036,Z1036⟩,⟨Z1831,(R Z6370 u104 104),Z1831,Z1831⟩,⟨Z2594,(R Z7126 u94 94),Z2594,Z2594⟩⟩,⟨⟨Z642,Z3716,Z642,Z642⟩,⟨(R u56 Z1219 56),Z5092,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2124,(R (R Z6676 u52 52) u116 116),Z2124,Z2124⟩,⟨(R u57 Z2924 57),(R Z7270 u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u54 Z3176 54),Z7510,(R u1 Z43 1)⟩,⟨Z768,Z4088,Z768,Z768⟩,⟨(R Z1473 u21 21),Z5592,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u101 Z2311 101),(R (R Z6852 u52 52) u116 116),(R u101 Z2311 101),(R u101 Z2311 101)⟩⟩,⟨⟨(R Z321 u8 8),Z3327,Z7739,(R Z321 u8 8)⟩,⟨Z918,Z4372,Z918,Z918⟩,⟨Z1642,(R Z6138 u104 104),Z1642,Z1642⟩,⟨Z2439,Z7007,Z2439,Z2439⟩⟩,⟨⟨Z512,Z3570,Z512,Z512⟩,⟨Z1106,Z4676,Z1106,Z1106⟩,⟨(R u101 Z1889 101),Z6485,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u37 Z2714 37),Z7162,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z675,Z3754,Z675,Z675⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5121,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2154 108),(R (R Z6727 u52 52) u116 116),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2943 121),Z7333,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3240,(R Z7544 u104 104),(R u1 Z90 1)⟩,⟨Z790,Z4152,Z790,Z790⟩,⟨Z1513,Z5967,Z1513,Z1513⟩,⟨(R Z2351 u38 38),Z6887,(R Z2351 u38 38),(R Z2351 u38 38)⟩⟩,⟨⟨(R u72 Z391 72),Z3384,(R (R (R Z7772 u52 52) u104 104) u116 116),(R u72 Z391 72)⟩,⟨(R u27 Z941 27),Z4448,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6210,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u108 Z2468 108),Z7043,(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨Z567,Z3615,Z567,Z567⟩,⟨Z1154,Z4924,Z1154,Z1154⟩,⟨(R u37 Z1959 37),(R (R Z6554 u52 52) u116 116),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2807 56),(R (R Z7198 u52 52) u116 116),(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨Z691,Z3789,Z691,Z691⟩,⟨(R Z1358 u94 94),Z5163,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u108 Z2197 108),Z6755,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2976 121),(R Z7372 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3077 u44 44) u52 52),Z7444,(R u1 Z7 1)⟩,⟨Z729,Z3859,Z729,Z729⟩,⟨(R u91 Z1392 91),Z5221,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2262 108),(R (R Z6789 u52 52) u116 116),(R u108 Z2262 108),(R u108 Z2262 108)⟩⟩,⟨⟨(R Z164 u8 8),(R u56 Z3275 56),(R Z7662 u104 104),(R Z164 u8 8)⟩,⟨(R u72 Z821 72),Z4236,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u27 Z1570 27),Z6026,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2381,Z6940,Z2381,Z2381⟩⟩,⟨⟨Z455,Z3449,Z7836,Z455⟩,⟨(R Z1011 u52 52),Z4548,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1789,Z6291,Z1789,Z1789⟩,⟨(R u54 Z2558 54),(R Z7087 u104 104),(R u54 Z2558 54),(R u54 Z2558 54)⟩⟩,⟨⟨(R u108 Z606 108),Z3666,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u85 Z1189 85),Z5073,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u57 Z2070 57),(R (R (R Z6615 u52 52) u104 104) u116 116),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u56 (R u54 Z2861 54) 56),(R (R Z7253 u52 52) u116 116),(R u56 (R u54 Z2861 54) 56),(R u56 (R u54 Z2861 54) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z3142 121),(R (R Z7479 u52 52) u116 116),(R u65 Z31 65)⟩,⟨Z753,Z3884,Z753,Z753⟩,⟨(R u91 Z1424 91),Z5432,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2281 37),(R Z6834 u94 94),(R u37 Z2281 37),(R u37 Z2281 37)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3306,(R (R Z7707 u94 94) u104 104),(R (R Z269 u8 8) u38 38)⟩,⟨Z894,Z4324,Z894,Z894⟩,⟨Z1618,Z6082,Z1618,Z1618⟩,⟨Z2418,Z6977,Z2418,Z2418⟩⟩,⟨⟨Z496,Z3512,Z496,Z496⟩,⟨(R Z1041 u116 116),Z4620,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z6385 u52 52) u116 116),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2632,Z7136,Z2632,Z2632⟩⟩,⟨⟨Z654,Z3722,Z654,Z654⟩,⟨Z1232,Z5103,Z1232,Z1232⟩,⟨Z2136,(R (R Z6695 u52 52) u116 116),Z2136,Z2136⟩,⟨(R u121 Z2930 121),(R (R Z7283 u52 52) u116 116),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3196,(R (R (R Z7518 u52 52) u94 94) u116 116),(R u65 Z63 65)⟩,⟨Z773,Z4104,Z773,Z773⟩,⟨Z1501,Z5741,Z1501,Z1501⟩,⟨(R u101 Z2320 101),(R (R (R Z6859 u52 52) u104 104) u116 116),(R u101 Z2320 101),(R u101 Z2320 101)⟩⟩,⟨⟨Z326,Z3351,(R (R (R Z7744 u52 52) u104 104) u116 116),Z326⟩,⟨Z925,Z4392,Z925,Z925⟩,⟨(R Z1653 u94 94),Z6170,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2449,(R (R (R Z7012 u52 52) u104 104) u116 116),Z2449,Z2449⟩⟩,⟨⟨(R u27 Z531 27),Z3577,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u54 Z1110 54),Z4700,(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨(R u101 Z1894 101),(R (R (R Z6518 u52 52) u94 94) u116 116),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7169 u52 52) u116 116),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z679,Z3759,Z679,Z679⟩,⟨Z1307,Z5135,Z1307,Z1307⟩,⟨(R u108 Z2158 108),Z6733,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z2948 57),(R (R (R Z7349 u52 52) u94 94) u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3247,(R (R Z7557 u52 52) u116 116),(R u1 Z100 1)⟩,⟨(R Z799 u8 8),Z4163,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1518,Z5990,Z1518,Z1518⟩,⟨Z2361,Z6900,Z2361,Z2361⟩⟩,⟨⟨(R (R u72 Z401 72) u104 104),Z3390,(R (R Z7787 u52 52) u116 116),(R (R u72 Z401 72) u104 104)⟩,⟨(R u91 Z964 91),Z4468,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1726,Z6228,Z1726,Z1726⟩,⟨Z2477,(R (R Z7049 u52 52) u116 116),Z2477,Z2477⟩⟩,⟨⟨Z579,Z3632,Z579,Z579⟩,⟨Z1168,Z5010,Z1168,Z1168⟩,⟨(R u37 Z1969 37),Z6564,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 Z2813 56),(R Z7207 u104 104),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z702,Z3811,Z702,Z702⟩,⟨(R u27 Z1372 27),Z5172,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2205 108),Z6763,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2980 121),Z7386,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3105,Z7452,(R u1 Z12 1)⟩,⟨Z734,Z3863,Z734,Z734⟩,⟨(R u27 Z1396 27),Z5322,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2266 108),(R Z6795 u94 94),(R u108 Z2266 108),(R u108 Z2266 108)⟩⟩,⟨⟨(R u72 Z174 72),(R u56 Z3279 56),(R (R Z7674 u52 52) u116 116),(R u72 Z174 72)⟩,⟨Z830,Z4256,Z830,Z830⟩,⟨(R u91 Z1584 91),Z6036,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2388,Z6945,Z2388,Z2388⟩⟩,⟨⟨Z472,Z3470,(R (R Z7844 u52 52) u116 116),Z472⟩,⟨(R Z1015 u52 52),Z4564,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1813,Z6328,Z1813,Z1813⟩,⟨Z2577,Z7108,Z2577,Z2577⟩⟩,⟨⟨(R u108 Z611 108),Z3691,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1199,Z5079,Z1199,Z1199⟩,⟨(R u121 Z2093 121),(R Z6625 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 Z2869 56),Z7259,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩⟩,⟨⟨⟨Z35,Z3155,(R (R Z7485 u52 52) u116 116),Z35⟩,⟨Z758,Z4052,Z758,Z758⟩,⟨(R u91 Z1428 91),Z5452,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2290 37),Z6842,(R u37 Z2290 37),(R u37 Z2290 37)⟩⟩,⟨⟨(R u72 Z285 72),Z3313,(R (R (R Z7719 u52 52) u94 94) u116 116),(R u72 Z285 72)⟩,⟨Z904,Z4336,Z904,Z904⟩,⟨Z1626,(R (R Z6087 u52 52) u116 116),Z1626,Z1626⟩,⟨Z2430,(R (R (R Z6988 u52 52) u94 94) u116 116),Z2430,Z2430⟩⟩,⟨⟨Z501,Z3539,Z501,Z501⟩,⟨(R u85 Z1077 85),Z4640,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u108 Z1859 108),Z6457,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2642 u116 116),(R (R Z7141 u52 52) u116 116),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R Z666 u69 69),Z3742,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u72 Z1239 72),Z5108,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R Z2140 u44 44),Z6715,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2934 121),(R Z7299 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3209 u94 94) u118 118),(R (R Z7527 u52 52) u116 116),(R u65 Z67 65)⟩,⟨Z777,Z4124,Z777,Z777⟩,⟨Z1505,Z5777,Z1505,Z1505⟩,⟨Z2330,Z6872,Z2330,Z2330⟩⟩,⟨⟨(R Z352 u69 69),Z3359,Z7758,(R Z352 u69 69)⟩,⟨Z929,Z4416,Z929,Z929⟩,⟨Z1657,Z6194,Z1657,Z1657⟩,⟨(R Z2456 u44 44),(R (R Z7027 u52 52) u116 116),(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨(R u91 Z548 91),Z3593,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u54 Z1114 54),Z4728,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u101 Z1899 101),Z6536,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u56 (R u54 Z2757 54) 56),(R Z7180 u104 104),(R u56 (R u54 Z2757 54) 56),(R u56 (R u54 Z2757 54) 56)⟩⟩,⟨⟨Z683,Z3763,Z683,Z683⟩,⟨Z1331,Z5141,Z1331,Z1331⟩,⟨Z2163,Z6743,Z2163,Z2163⟩,⟨(R u57 Z2952 57),Z7360,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3260,(R (R (R Z7639 u52 52) u94 94) u116 116),(R u65 Z117 65)⟩,⟨(R u72 Z805 72),Z4180,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1523,(R Z5999 u104 104),Z1523,Z1523⟩,⟨Z2368,Z6911,Z2368,Z2368⟩⟩,⟨⟨(R (R u72 Z405 72) u104 104),Z3417,Z7796,(R (R u72 Z405 72) u104 104)⟩,⟨(R u91 Z973 91),Z4488,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1737 u38 38),Z6246,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u57 Z2499 57),Z7059,(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R Z589 u44 44),Z3639,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u85 Z1175 85),Z5059,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1973 37),Z6578,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2824,(R Z7230 u104 104),Z2824,Z2824⟩⟩,⟨⟨Z710,Z3824,Z710,Z710⟩,⟨(R u91 Z1379 91),Z5180,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2250 108),(R Z6771 u104 104),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7394 u52 52) u116 116),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u57 Z3116 57),(R Z7463 u104 104),(R u1 Z18 1)⟩,⟨Z739,Z3873,Z739,Z739⟩,⟨(R u27 Z1400 27),Z5383,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2270 108),Z6819,(R u108 Z2270 108),(R u108 Z2270 108)⟩⟩,⟨⟨(R u72 Z184 72),Z3291,(R (R Z7684 u52 52) u116 116),(R u72 Z184 72)⟩,⟨(R u65 Z859 65),Z4276,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1591 91),Z6062,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2401,Z6954,Z2401,Z2401⟩⟩,⟨⟨Z481,Z3483,Z481,Z481⟩,⟨Z1026,Z4584,Z1026,Z1026⟩,⟨Z1818,(R (R Z6336 u52 52) u116 116),Z1818,Z1818⟩,⟨(R (R Z2590 u116 116) u118 118),(R (R Z7114 u52 52) u116 116),(R (R Z2590 u116 116) u118 118),(R (R Z2590 u116 116) u118 118)⟩⟩,⟨⟨Z630,Z3707,Z630,Z630⟩,⟨Z1206,Z5086,Z1206,Z1206⟩,⟨(R u121 Z2106 121),Z6656,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u56 Z2879 56),Z7264,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u54 Z3172 54),(R Z7504 u104 104),(R u1 Z39 1)⟩,⟨Z763,Z4072,Z763,Z763⟩,⟨Z1457,Z5492,Z1457,Z1457⟩,⟨Z2299,Z6847,Z2299,Z2299⟩⟩,⟨⟨Z290,Z3317,(R Z7733 u104 104),Z290⟩,⟨Z909,Z4352,Z909,Z909⟩,⟨Z1631,Z6098,Z1631,Z1631⟩,⟨Z2434,Z7000,Z2434,Z2434⟩⟩,⟨⟨Z508,Z3550,Z508,Z508⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4656,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1881 37),(R Z6463 u104 104),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2700,(R (R (R Z7148 u52 52) u104 104) u116 116),Z2700,Z2700⟩⟩,⟨⟨Z671,Z3747,Z671,Z671⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5114,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2145 108),Z6722,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2939 121),Z7310,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3233,Z7537,(R u65 Z71 65)⟩,⟨Z783,Z4140,Z783,Z783⟩,⟨Z1509,Z5955,Z1509,Z1509⟩,⟨Z2342,Z6877,Z2342,Z2342⟩⟩,⟨⟨(R u72 Z384 72),Z3376,(R (R Z7765 u52 52) u116 116),(R u72 Z384 72)⟩,⟨Z933,Z4432,Z933,Z933⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6201 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u108 Z2462 108),(R (R Z7033 u52 52) u116 116),(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨(R u91 Z557 91),Z3602,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u85 Z1127 85),Z4910,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1938 101),(R Z6540 u104 104),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u56 (R u54 Z2766 54) 56),Z7187,(R u56 (R u54 Z2766 54) 56),(R u56 (R u54 Z2766 54) 56)⟩⟩,⟨⟨Z687,Z3780,Z687,Z687⟩,⟨(R Z1354 u94 94),Z5155,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2188,Z6748,Z2188,Z2188⟩,⟨(R u57 Z2956 57),(R (R Z7366 u52 52) u116 116),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3265,(R (R Z7648 u52 52) u116 116),(R u65 Z127 65)⟩,⟨(R u72 Z811 72),Z4196,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1553,(R (R Z6013 u52 52) u116 116),Z1553,Z1553⟩,⟨Z2372,Z6917,Z2372,Z2372⟩⟩,⟨⟨(R u1 Z415 1),Z3434,(R Z7807 u104 104),(R u1 Z415 1)⟩,⟨(R u91 Z982 91),Z4512,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1761,(R Z6262 u104 104),Z1761,Z1761⟩,⟨(R u121 Z2519 121),Z7070,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R u108 Z595 108),Z3645,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1180,Z5063,Z1180,Z1180⟩,⟨(R u101 Z1997 101),Z6594,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2850,Z7236,Z2850,Z2850⟩⟩,⟨⟨(R Z720 u94 94),Z3833,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u91 Z1383 91),Z5191,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2254 108),Z6777,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7407 u52 52) u116 116),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3073 u44 44) u52 52),(R Z7435 u94 94),(R u1 Z4 1)⟩,⟨Z725,Z3841,Z725,Z725⟩,⟨(R u91 Z1389 91),Z5215,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2259 108),(R Z6785 u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩⟩,⟨⟨Z161,Z3271,(R (R Z7656 u52 52) u116 116),Z161⟩,⟨(R u72 Z818 72),Z4224,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨(R u27 Z1564 27),Z6022,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2378,Z6930,Z2378,Z2378⟩⟩,⟨⟨(R u65 Z441 65),Z3445,(R (R (R Z7814 u52 52) u104 104) u116 116),(R u65 Z441 65)⟩,⟨Z1001,Z4532,Z1001,Z1001⟩,⟨Z1786,(R (R Z6280 u52 52) u116 116),Z1786,Z1786⟩,⟨Z2541,Z7083,Z2541,Z2541⟩⟩,⟨⟨Z603,Z3658,Z603,Z603⟩,⟨(R u85 Z1186 85),Z5070,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u56 Z2028 56),(R Z6610 u104 104),(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨(R Z2856 u120 120),Z7248,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z3136 121),(R (R Z7475 u52 52) u116 116),(R u65 Z25 65)⟩,⟨Z749,Z3880,Z749,Z749⟩,⟨(R u91 Z1421 91),Z5406,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2275 108),Z6827,(R u108 Z2275 108),(R u108 Z2275 108)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3300,(R Z7699 u94 94),(R u37 (R u1 Z207 1) 37)⟩,⟨Z883,Z4308,Z883,Z883⟩,⟨Z1606,(R Z6072 u104 104),Z1606,Z1606⟩,⟨Z2407,Z6973,Z2407,Z2407⟩⟩,⟨⟨Z486,Z3495,Z486,Z486⟩,⟨(R Z1037 u116 116),Z4604,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z6372 u104 104),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2606,Z7128,Z2606,Z2606⟩⟩,⟨⟨Z643,Z3718,Z643,Z643⟩,⟨(R Z1222 u8 8),Z5093,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2126,Z6682,Z2126,Z2126⟩,⟨(R u57 Z2925 57),(R Z7271 u104 104),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u54 Z3178 54),Z7511,(R u1 Z44 1)⟩,⟨Z770,Z4092,Z770,Z770⟩,⟨(R u85 Z1487 85),Z5596,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u101 Z2313 101),Z6854,(R u101 Z2313 101),(R u101 Z2313 101)⟩⟩,⟨⟨(R Z322 u8 8),Z3337,Z7740,(R Z322 u8 8)⟩,⟨Z920,Z4380,Z920,Z920⟩,⟨Z1650,Z6148,Z1650,Z1650⟩,⟨Z2443,Z7008,Z2443,Z2443⟩⟩,⟨⟨(R u27 Z515 27),Z3572,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1107,Z4684,Z1107,Z1107⟩,⟨(R u101 Z1890 101),(R Z6498 u94 94),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 Z2738 101),(R (R Z7163 u52 52) u116 116),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z676,Z3756,Z676,Z676⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5125,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2155 108),Z6729,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2945 121),(R Z7335 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3241,(R Z7545 u104 104),(R u1 Z91 1)⟩,⟨Z793,Z4156,Z793,Z793⟩,⟨Z1515,Z5974,Z1515,Z1515⟩,⟨(R Z2353 u38 38),Z6896,(R Z2353 u38 38),(R Z2353 u38 38)⟩⟩,⟨⟨(R u72 Z393 72),Z3385,(R Z7774 u104 104),(R u72 Z393 72)⟩,⟨(R u27 Z945 27),Z4452,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6214,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2471,Z7044,Z2471,Z2471⟩⟩,⟨⟨Z570,Z3616,Z570,Z570⟩,⟨Z1156,Z4925,Z1156,Z1156⟩,⟨(R u37 Z1960 37),(R (R Z6555 u52 52) u116 116),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 Z2808 56),Z7200,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨Z698,Z3791,Z698,Z698⟩,⟨(R u27 Z1363 27),Z5164,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2198 108),(R Z6756 u104 104),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2977 121),(R (R (R Z7373 u52 52) u104 104) u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u108 Z3090 108),(R Z7445 u104 104),(R u1 Z9 1)⟩,⟨Z731,Z3860,Z731,Z731⟩,⟨(R u91 Z1393 91),Z5292,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2263 108),Z6791,(R u108 Z2263 108),(R u108 Z2263 108)⟩⟩,⟨⟨(R Z166 u8 8),Z3276,(R (R (R Z7663 u52 52) u104 104) u116 116),(R Z166 u8 8)⟩,⟨Z822,Z4244,Z822,Z822⟩,⟨(R u27 Z1571 27),Z6027,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2382,Z6941,Z2382,Z2382⟩⟩,⟨⟨Z459,Z3463,(R (R Z7838 u52 52) u116 116),Z459⟩,⟨(R Z1012 u52 52),Z4552,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1791,(R Z6308 u94 94),Z1791,Z1791⟩,⟨(R u54 Z2559 54),Z7090,(R u54 Z2559 54),(R u54 Z2559 54)⟩⟩,⟨⟨(R u108 Z607 108),Z3670,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u85 Z1190 85),Z5074,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u57 Z2074 57),(R (R (R Z6616 u52 52) u104 104) u116 116),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u56 (R u54 Z2862 54) 56),Z7255,(R u56 (R u54 Z2862 54) 56),(R u56 (R u54 Z2862 54) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z3143 121),Z7481,(R u65 Z32 65)⟩,⟨Z754,Z3885,Z754,Z754⟩,⟨(R u91 Z1425 91),Z5437,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2284 37),(R (R (R Z6835 u52 52) u94 94) u116 116),(R u37 Z2284 37),(R u37 Z2284 37)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3309,(R (R (R (R Z7708 u52 52) u94 94) u104 104) u116 116),(R (R Z270 u8 8) u38 38)⟩,⟨Z896,Z4327,Z896,Z896⟩,⟨Z1620,Z6084,Z1620,Z1620⟩,⟨Z2424,(R (R Z6978 u52 52) u116 116),Z2424,Z2424⟩⟩,⟨⟨Z497,Z3515,Z497,Z497⟩,⟨(R u85 Z1069 85),Z4624,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u108 Z1846 108),(R (R Z6386 u52 52) u116 116),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2636,(R Z7137 u104 104),Z2636,Z2636⟩⟩,⟨⟨Z656,Z3724,Z656,Z656⟩,⟨(R u72 Z1233 72),Z5105,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2137,(R (R Z6696 u52 52) u116 116),Z2137,Z2137⟩,⟨(R u121 Z2931 121),Z7285,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3206 u94 94) u118 118),(R Z7520 u94 94),(R u65 Z64 65)⟩,⟨Z774,Z4112,Z774,Z774⟩,⟨Z1502,Z5750,Z1502,Z1502⟩,⟨(R u101 Z2322 101),(R Z6861 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩⟩,⟨⟨(R u72 Z331 72),Z3352,(R Z7746 u104 104),(R u72 Z331 72)⟩,⟨Z926,Z4400,Z926,Z926⟩,⟨(R Z1654 u94 94),Z6178,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2450,(R Z7015 u104 104),Z2450,Z2450⟩⟩,⟨⟨(R u91 Z541 91),Z3578,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u54 Z1111 54),Z4704,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R u101 Z1895 101),(R (R (R Z6520 u52 52) u94 94) u116 116),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7172,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z680,Z3760,Z680,Z680⟩,⟨Z1324,Z5136,Z1324,Z1324⟩,⟨(R u108 Z2159 108),Z6736,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z2949 57),Z7353,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3251,(R (R Z7562 u52 52) u116 116),(R u1 Z101 1)⟩,⟨(R Z801 u8 8),Z4164,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1519,Z5994,Z1519,Z1519⟩,⟨Z2362,Z6901,Z2362,Z2362⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z3412,Z7789,(R (R u72 Z402 72) u104 104)⟩,⟨(R u91 Z967 91),Z4472,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1733 u38 38),Z6229,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u108 Z2480 108),Z7051,(R u108 Z2480 108),(R u108 Z2480 108)⟩⟩,⟨⟨Z582,Z3633,Z582,Z582⟩,⟨(R Z1170 u21 21),Z5014,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1970 37),Z6566,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 Z2815 56),Z7210,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z704,Z3813,Z704,Z704⟩,⟨(R u27 Z1374 27),Z5175,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2207,Z6767,Z2207,Z2207⟩,⟨(R u121 Z2981 121),(R (R Z7388 u52 52) u116 116),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z3106 57),(R Z7453 u104 104),(R u1 Z15 1)⟩,⟨Z735,Z3864,Z735,Z735⟩,⟨(R u27 Z1397 27),Z5325,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2267 108),Z6797,(R u108 Z2267 108),(R u108 Z2267 108)⟩⟩,⟨⟨Z176,(R u56 Z3281 56),Z7677,Z176⟩,⟨(R u1 Z833 1),Z4260,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u91 Z1585 91),Z6044,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2389,(R Z6948 u94 94),Z2389,Z2389⟩⟩,⟨⟨Z475,Z3472,(R (R Z7845 u52 52) u116 116),Z475⟩,⟨Z1016,Z4568,Z1016,Z1016⟩,⟨Z1814,(R (R Z6333 u52 52) u116 116),Z1814,Z1814⟩,⟨Z2587,Z7109,Z2587,Z2587⟩⟩,⟨⟨Z612,Z3692,Z612,Z612⟩,⟨Z1201,Z5081,Z1201,Z1201⟩,⟨(R u121 Z2096 121),(R Z6627 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u56 (R u54 Z2873 54) 56),Z7260,(R u56 (R u54 Z2873 54) 56),(R u56 (R u54 Z2873 54) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3158,Z7488,(R u1 Z36 1)⟩,⟨Z759,Z4056,Z759,Z759⟩,⟨(R u91 Z1429 91),Z5462,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2291 37),Z6843,(R u37 Z2291 37),(R u37 Z2291 37)⟩⟩,⟨⟨(R u72 Z287 72),(R Z3314 u120 120),(R (R (R Z7723 u52 52) u94 94) u116 116),(R u72 Z287 72)⟩,⟨Z905,Z4340,Z905,Z905⟩,⟨Z1628,(R (R Z6088 u52 52) u116 116),Z1628,Z1628⟩,⟨Z2431,(R Z6990 u94 94),Z2431,Z2431⟩⟩,⟨⟨Z504,Z3540,Z504,Z504⟩,⟨(R u85 Z1079 85),Z4644,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6459,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R Z2644 u116 116),Z7143,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R Z668 u69 69),Z3743,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u72 Z1241 72),Z5109,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R Z2141 u44 44),Z6716,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2935 121),Z7301,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3210 u94 94) u118 118),Z7529,(R u65 Z68 65)⟩,⟨Z778,Z4128,Z778,Z778⟩,⟨Z1506,Z5872,Z1506,Z1506⟩,⟨Z2333,Z6873,Z2333,Z2333⟩⟩,⟨⟨(R u72 Z380 72),Z3372,(R (R Z7759 u52 52) u116 116),(R u72 Z380 72)⟩,⟨Z930,Z4420,Z930,Z930⟩,⟨(R Z1658 u94 94),Z6197,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2458 u44 44),Z7029,(R Z2458 u44 44),(R Z2458 u44 44)⟩⟩,⟨⟨(R u91 Z550 91),Z3596,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u54 Z1115 54),Z4732,(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R u101 Z1901 101),(R Z6537 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u54 Z2758 54),Z7182,(R u54 Z2758 54),(R u54 Z2758 54)⟩⟩,⟨⟨Z684,Z3764,Z684,Z684⟩,⟨Z1347,Z5146,Z1347,Z1347⟩,⟨Z2168,(R (R Z6744 u52 52) u116 116),Z2168,Z2168⟩,⟨(R u57 Z2953 57),Z7361,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3262,Z7643,(R u65 Z118 65)⟩,⟨Z806,Z4183,Z806,Z806⟩,⟨Z1524,(R Z6000 u104 104),Z1524,Z1524⟩,⟨Z2369,(R (R Z6913 u52 52) u116 116),Z2369,Z2369⟩⟩,⟨⟨Z406,Z3420,(R Z7803 u104 104),Z406⟩,⟨(R u91 Z977 91),Z4492,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1752,(R Z6250 u94 94),Z1752,Z1752⟩,⟨(R u57 Z2503 57),(R Z7060 u104 104),(R u57 Z2503 57),(R u57 Z2503 57)⟩⟩,⟨⟨(R Z590 u44 44),Z3641,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u85 Z1176 85),Z5060,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1974 37),Z6582,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2832,Z7232,Z2832,Z2832⟩⟩,⟨⟨Z712,Z3828,Z712,Z712⟩,⟨(R u91 Z1380 91),Z5181,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2251 108),Z6773,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7399,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u57 Z3118 57),(R (R (R Z7464 u52 52) u104 104) u116 116),(R u65 Z19 65)⟩,⟨Z742,Z3874,Z742,Z742⟩,⟨(R u27 Z1401 27),Z5384,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2271 108),(R Z6821 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩⟩,⟨⟨(R u72 Z185 72),Z3293,(R Z7691 u94 94),(R u72 Z185 72)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4280,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1592 91),Z6066,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2403,(R (R Z6955 u52 52) u116 116),Z2403,Z2403⟩⟩,⟨⟨Z482,Z3486,Z482,Z482⟩,⟨Z1027,Z4588,Z1027,Z1027⟩,⟨Z1819,(R Z6358 u94 94),Z1819,Z1819⟩,⟨(R Z2591 u116 116),Z7116,(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨Z634,Z3708,Z634,Z634⟩,⟨(R u56 Z1208 56),Z5087,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2112,(R (R Z6658 u52 52) u116 116),Z2112,Z2112⟩,⟨(R u56 (R Z2884 u52 52) 56),(R Z7266 u104 104),(R u56 (R Z2884 u52 52) 56),(R u56 (R Z2884 u52 52) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u54 Z3173 54),Z7506,(R u1 Z40 1)⟩,⟨Z764,Z4076,Z764,Z764⟩,⟨(R Z1469 u21 21),Z5493,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u101 Z2304 101),(R Z6848 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩⟩,⟨⟨(R Z298 u69 69),Z3319,Z7735,(R Z298 u69 69)⟩,⟨Z911,Z4360,Z911,Z911⟩,⟨Z1632,Z6106,Z1632,Z1632⟩,⟨Z2435,(R Z7001 u104 104),Z2435,Z2435⟩⟩,⟨⟨Z509,Z3563,Z509,Z509⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4664,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1885 37),Z6474,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u54 (R u37 Z2703 37) 54),(R Z7150 u104 104),(R u54 (R u37 Z2703 37) 54),(R u54 (R u37 Z2703 37) 54)⟩⟩,⟨⟨Z672,Z3749,Z672,Z672⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5115,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2147 108),(R Z6723 u104 104),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2940 121),(R Z7312 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨Z87,Z3234,(R Z7540 u104 104),Z87⟩,⟨Z784,Z4144,Z784,Z784⟩,⟨Z1510,Z5962,Z1510,Z1510⟩,⟨Z2345,(R (R Z6879 u52 52) u116 116),Z2345,Z2345⟩⟩,⟨⟨(R u72 Z385 72),Z3378,Z7768,(R u72 Z385 72)⟩,⟨Z934,Z4436,Z934,Z934⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6202 u104 104),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2464,Z7036,Z2464,Z2464⟩⟩,⟨⟨(R u91 Z558 91),Z3603,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1133,Z4911,Z1133,Z1133⟩,⟨(R u101 Z1940 101),Z6546,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u56 (R u54 Z2768 54) 56),Z7188,(R u56 (R u54 Z2768 54) 56),(R u56 (R u54 Z2768 54) 56)⟩⟩,⟨⟨Z688,Z3784,Z688,Z688⟩,⟨(R Z1355 u94 94),Z5158,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R Z2193 u44 44),Z6749,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2973 121),Z7368,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u56 Z3266 56),Z7650,(R u65 Z129 65)⟩,⟨(R u72 Z812 72),Z4204,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u27 Z1554 27),(R (R Z6014 u52 52) u116 116),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2374,(R Z6921 u94 94),Z2374,Z2374⟩⟩,⟨⟨(R u1 Z417 1),Z3437,(R (R (R Z7808 u52 52) u104 104) u116 116),(R u1 Z417 1)⟩,⟨Z985,Z4516,Z985,Z985⟩,⟨Z1762,(R Z6264 u104 104),Z1762,Z1762⟩,⟨(R u121 Z2523 121),(R Z7074 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z596,Z3652,Z596,Z596⟩,⟨Z1181,Z5064,Z1181,Z1181⟩,⟨(R u101 Z1998 101),(R Z6605 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2852,Z7237,Z2852,Z2852⟩⟩,⟨⟨(R Z721 u94 94),Z3835,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u91 Z1384 91),Z5192,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2255 108),Z6778,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7425,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3074 u52 52),(R Z7438 u94 94),(R u1 Z5 1)⟩,⟨Z726,Z3854,Z726,Z726⟩,⟨(R u91 Z1390 91),Z5216,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2260 108),Z6787,(R u108 Z2260 108),(R u108 Z2260 108)⟩⟩,⟨⟨(R Z162 u8 8),(R u56 Z3272 56),Z7659,(R Z162 u8 8)⟩,⟨Z819,Z4228,Z819,Z819⟩,⟨(R u27 Z1565 27),Z6023,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2379,(R Z6935 u94 94),Z2379,Z2379⟩⟩,⟨⟨(R u65 Z443 65),Z3446,(R Z7817 u104 104),(R u65 Z443 65)⟩,⟨Z1003,Z4536,Z1003,Z1003⟩,⟨Z1787,Z6286,Z1787,Z1787⟩,⟨(R u54 Z2547 54),(R Z7084 u94 94),(R u54 Z2547 54),(R u54 Z2547 54)⟩⟩,⟨⟨(R u108 Z604 108),Z3661,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u85 Z1187 85),Z5071,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R (R Z6613 u52 52) u104 104) u116 116),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R Z2857 u120 120),(R Z7249 u104 104),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z3137 121),Z7477,(R u65 Z26 65)⟩,⟨Z751,Z3881,Z751,Z751⟩,⟨(R u91 Z1422 91),Z5424,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2276,(R Z6830 u94 94),Z2276,Z2276⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3302,(R (R (R Z7701 u52 52) u94 94) u116 116),(R u37 (R u1 Z212 1) 37)⟩,⟨Z885,Z4316,Z885,Z885⟩,⟨Z1608,Z6078,Z1608,Z1608⟩,⟨Z2414,(R Z6974 u104 104),Z2414,Z2414⟩⟩,⟨⟨Z488,Z3508,Z488,Z488⟩,⟨(R Z1038 u116 116),Z4612,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6378,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2613,(R Z7129 u104 104),Z2613,Z2613⟩⟩,⟨⟨Z644,Z3719,Z644,Z644⟩,⟨Z1229,Z5096,Z1229,Z1229⟩,⟨Z2134,(R (R Z6693 u52 52) u116 116),Z2134,Z2134⟩,⟨(R u57 Z2926 57),(R (R Z7279 u52 52) u116 116),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3181,(R Z7512 u94 94),(R u1 Z45 1)⟩,⟨Z771,Z4096,Z771,Z771⟩,⟨(R u85 Z1493 85),Z5625,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u101 Z2316 101),(R Z6857 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩⟩,⟨⟨(R Z323 u8 8),Z3339,(R Z7742 u104 104),(R Z323 u8 8)⟩,⟨Z922,Z4384,Z922,Z922⟩,⟨Z1651,(R (R Z6154 u52 52) u116 116),Z1651,Z1651⟩,⟨Z2444,(R Z7010 u104 104),Z2444,Z2444⟩⟩,⟨⟨(R u27 Z518 27),Z3574,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u54 Z1108 54),Z4688,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨(R u101 Z1891 101),(R Z6512 u94 94),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2740 101),Z7165,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z677,Z3757,Z677,Z677⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5131,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2156 108),Z6730,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨Z2946,(R (R Z7339 u52 52) u116 116),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3245,(R (R Z7553 u52 52) u116 116),(R u1 Z92 1)⟩,⟨Z796,Z4160,Z796,Z796⟩,⟨Z1516,Z5982,Z1516,Z1516⟩,⟨(R Z2354 u38 38),(R (R Z6897 u52 52) u116 116),(R Z2354 u38 38),(R Z2354 u38 38)⟩⟩,⟨⟨(R u72 Z396 72),Z3386,(R Z7775 u104 104),(R u72 Z396 72)⟩,⟨(R u27 Z951 27),Z4460,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6218 u52 52) u116 116),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u108 Z2473 108),(R Z7045 u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨Z576,Z3619,Z576,Z576⟩,⟨Z1158,Z4927,Z1158,Z1158⟩,⟨(R u37 Z1961 37),(R (R Z6556 u52 52) u116 116),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 Z2810 56),Z7201,(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨Z699,Z3792,Z699,Z699⟩,⟨(R u27 Z1365 27),Z5165,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2201 108),(R (R Z6760 u52 52) u116 116),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2978 121),(R Z7375 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u108 Z3097 108),(R (R Z7449 u52 52) u116 116),(R u1 Z10 1)⟩,⟨Z732,Z3861,Z732,Z732⟩,⟨Z1394,Z5301,Z1394,Z1394⟩,⟨(R u108 Z2264 108),Z6792,(R u108 Z2264 108),(R u108 Z2264 108)⟩⟩,⟨⟨(R Z167 u8 8),Z3277,(R Z7665 u104 104),(R Z167 u8 8)⟩,⟨(R u72 Z823 72),Z4248,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u27 Z1572 27),Z6032,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2383,(R (R Z6942 u52 52) u116 116),Z2383,Z2383⟩⟩,⟨⟨Z463,Z3464,(R (R Z7839 u52 52) u116 116),Z463⟩,⟨(R Z1013 u52 52),Z4556,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1799,(R Z6318 u104 104),Z1799,Z1799⟩,⟨(R u54 Z2560 54),(R (R Z7091 u52 52) u116 116),(R u54 Z2560 54),(R u54 Z2560 54)⟩⟩,⟨⟨(R u108 Z609 108),Z3689,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1193,Z5076,Z1193,Z1193⟩,⟨(R u57 Z2076 57),(R Z6622 u104 104),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u56 (R u54 Z2863 54) 56),Z7256,(R u56 (R u54 Z2863 54) 56),(R u56 (R u54 Z2863 54) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z3144 121),Z7482,(R u65 Z33 65)⟩,⟨Z755,Z3886,Z755,Z755⟩,⟨(R u91 Z1426 91),Z5441,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2285 37),(R Z6837 u94 94),(R u37 Z2285 37),(R u37 Z2285 37)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z3311 u120 120),(R (R Z7710 u94 94) u104 104),(R (R Z271 u8 8) u38 38)⟩,⟨Z898,Z4328,Z898,Z898⟩,⟨Z1621,(R (R Z6085 u52 52) u116 116),Z1621,Z1621⟩,⟨Z2427,(R Z6983 u94 94),Z2427,Z2427⟩⟩,⟨⟨Z498,Z3536,Z498,Z498⟩,⟨(R u85 Z1070 85),Z4628,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1848,(R (R Z6387 u52 52) u116 116),Z1848,Z1848⟩,⟨Z2639,Z7139,Z2639,Z2639⟩⟩,⟨⟨Z660,Z3738,Z660,Z660⟩,⟨(R u72 Z1235 72),Z5106,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R Z2138 u44 44),Z6713,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2932 121),(R (R Z7288 u52 52) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3207 u94 94),(R Z7523 u104 104),(R u65 Z65 65)⟩,⟨Z775,Z4116,Z775,Z775⟩,⟨Z1503,Z5751,Z1503,Z1503⟩,⟨Z2325,(R Z6862 u104 104),Z2325,Z2325⟩⟩,⟨⟨(R u72 Z332 72),Z3353,(R Z7747 u104 104),(R u72 Z332 72)⟩,⟨Z927,Z4404,Z927,Z927⟩,⟨(R Z1655 u94 94),Z6188,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2451,(R (R Z7023 u52 52) u116 116),Z2451,Z2451⟩⟩,⟨⟨(R u91 Z544 91),Z3579,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1112,Z4708,Z1112,Z1112⟩,⟨(R u101 Z1896 101),(R Z6526 u94 94),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u56 (R u54 Z2754 54) 56),Z7176,(R u56 (R u54 Z2754 54) 56),(R u56 (R u54 Z2754 54) 56)⟩⟩,⟨⟨Z681,Z3761,Z681,Z681⟩,⟨Z1329,Z5137,Z1329,Z1329⟩,⟨Z2160,(R Z6737 u94 94),Z2160,Z2160⟩,⟨(R u57 Z2950 57),(R Z7354 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3257,(R (R Z7563 u52 52) u116 116),(R u65 Z115 65)⟩,⟨(R Z803 u8 8),Z4168,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1520,(R Z5997 u104 104),Z1520,Z1520⟩,⟨Z2365,(R Z6906 u94 94),Z2365,Z2365⟩⟩,⟨⟨(R (R u72 Z403 72) u104 104),Z3413,(R (R Z7792 u52 52) u116 116),(R (R u72 Z403 72) u104 104)⟩,⟨(R u91 Z970 91),Z4476,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1734 u38 38),Z6231,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2485 u104 104),Z7052,(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨(R Z587 u44 44),Z3635,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1172 u21 21),Z5057,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u37 Z1971 37),(R Z6570 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2819,(R (R Z7211 u52 52) u116 116),Z2819,Z2819⟩⟩,⟨⟨Z706,Z3816,Z706,Z706⟩,⟨(R u27 Z1377 27),Z5176,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2214,(R Z6768 u94 94),Z2214,Z2214⟩,⟨(R u121 Z2982 121),Z7390,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z3111 57),(R (R Z7457 u52 52) u116 116),(R u1 Z16 1)⟩,⟨Z737,Z3866,Z737,Z737⟩,⟨(R u27 Z1398 27),Z5341,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2268 108),(R Z6798 u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩⟩,⟨⟨Z177,(R u56 Z3282 56),(R (R Z7678 u52 52) u116 116),Z177⟩,⟨(R u1 Z840 1),Z4264,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u91 Z1586 91),(R Z6058 u94 94),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2392,Z6950,Z2392,Z2392⟩⟩,⟨⟨Z478,Z3475,(R (R Z7851 u52 52) u116 116),Z478⟩,⟨Z1018,Z4572,Z1018,Z1018⟩,⟨Z1815,(R (R Z6334 u52 52) u116 116),Z1815,Z1815⟩,⟨(R (R Z2588 u116 116) u118 118),(R Z7110 u104 104),(R (R Z2588 u116 116) u118 118),(R (R Z2588 u116 116) u118 118)⟩⟩,⟨⟨Z618,Z3696,Z618,Z618⟩,⟨Z1202,Z5082,Z1202,Z1202⟩,⟨(R u121 Z2100 121),(R Z6628 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u56 (R u54 Z2874 54) 56),(R (R Z7261 u52 52) u116 116),(R u56 (R u54 Z2874 54) 56),(R u56 (R u54 Z2874 54) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u54 Z3166 54),Z7502,(R u1 Z37 1)⟩,⟨Z760,Z4060,Z760,Z760⟩,⟨(R u91 Z1430 91),Z5487,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u37 Z2294 37),(R (R Z6844 u52 52) u116 116),(R u37 Z2294 37),(R u37 Z2294 37)⟩⟩,⟨⟨(R u72 Z288 72),(R Z3315 u120 120),(R (R (R Z7728 u52 52) u94 94) u116 116),(R u72 Z288 72)⟩,⟨Z906,Z4344,Z906,Z906⟩,⟨Z1629,Z6094,Z1629,Z1629⟩,⟨Z2432,(R Z6993 u104 104),Z2432,Z2432⟩⟩,⟨⟨Z506,Z3543,Z506,Z506⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4648,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1879 37),(R Z6461 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2645 u116 116),Z7144,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R Z669 u69 69),Z3745,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u72 Z1244 72),Z5112,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R Z2143 u44 44),Z6717,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z2936 121),(R (R Z7303 u52 52) u116 116),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3211,(R Z7531 u104 104),(R u65 Z69 65)⟩,⟨Z780,Z4132,Z780,Z780⟩,⟨Z1507,Z5953,Z1507,Z1507⟩,⟨Z2335,(R (R Z6874 u52 52) u116 116),Z2335,Z2335⟩⟩,⟨⟨(R u72 Z381 72),Z3373,Z7761,(R u72 Z381 72)⟩,⟨Z931,Z4424,Z931,Z931⟩,⟨Z1659,Z6198,Z1659,Z1659⟩,⟨(R Z2460 u44 44),Z7030,(R Z2460 u44 44),(R Z2460 u44 44)⟩⟩,⟨⟨(R u91 Z554 91),Z3598,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u85 Z1122 85),Z4904,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z6538 u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u54 Z2762 54),Z7183,(R u54 Z2762 54),(R u54 Z2762 54)⟩⟩,⟨⟨Z685,Z3769,Z685,Z685⟩,⟨Z1349,Z5148,Z1349,Z1349⟩,⟨Z2170,Z6746,Z2170,Z2170⟩,⟨(R u57 Z2954 57),(R Z7362 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3263,(R Z7644 u104 104),(R u65 Z125 65)⟩,⟨(R u72 Z808 72),Z4184,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1525,Z6006,Z1525,Z1525⟩,⟨Z2370,Z6915,Z2370,Z2370⟩⟩,⟨⟨(R u1 Z408 1),Z3432,(R (R (R Z7804 u52 52) u104 104) u116 116),(R u1 Z408 1)⟩,⟨(R u91 Z979 91),Z4504,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1759,Z6254,Z1759,Z1759⟩,⟨Z2511,(R (R Z7064 u52 52) u116 116),Z2511,Z2511⟩⟩,⟨⟨(R Z591 u44 44),Z3642,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u85 Z1177 85),Z5061,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1995 101),(R (R Z6586 u52 52) u116 116),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2843,Z7233,Z2843,Z2843⟩⟩,⟨⟨Z715,Z3829,Z715,Z715⟩,⟨(R u91 Z1381 91),Z5182,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2252 108),Z6774,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7403 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z3123 57),(R Z7466 u104 104),(R u65 Z21 65)⟩,⟨Z744,Z3875,Z744,Z744⟩,⟨(R u27 Z1402 27),Z5388,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2272 108),Z6823,(R u108 Z2272 108),(R u108 Z2272 108)⟩⟩,⟨⟨(R u72 Z186 72),Z3294,(R (R (R Z7693 u52 52) u94 94) u116 116),(R u72 Z186 72)⟩,⟨(R u65 Z866 65),Z4288,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1596 91),(R Z6069 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2404,Z6957,Z2404,Z2404⟩⟩,⟨⟨Z483,Z3488,Z483,Z483⟩,⟨Z1029,Z4592,Z1029,Z1029⟩,⟨Z1822,Z6362,Z1822,Z1822⟩,⟨(R Z2592 u118 118),(R Z7119 u94 94),(R Z2592 u118 118),(R Z2592 u118 118)⟩⟩,⟨⟨Z639,Z3713,Z639,Z639⟩,⟨(R u56 Z1210 56),Z5089,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2117,(R (R Z6660 u52 52) u116 116),Z2117,Z2117⟩,⟨(R u57 Z2917 57),(R Z7267 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3174,Z7507,(R u1 Z41 1)⟩,⟨Z765,Z4080,Z765,Z765⟩,⟨Z1470,Z5497,Z1470,Z1470⟩,⟨(R u101 Z2307 101),Z6850,(R u101 Z2307 101),(R u101 Z2307 101)⟩⟩,⟨⟨Z300,Z3321,Z7736,Z300⟩,⟨Z913,Z4364,Z913,Z913⟩,⟨Z1640,Z6122,Z1640,Z1640⟩,⟨Z2437,Z7004,Z2437,Z2437⟩⟩,⟨⟨Z510,Z3564,Z510,Z510⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4668,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1886 37),(R (R Z6478 u52 52) u116 116),(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨(R u54 (R u37 Z2706 37) 54),(R Z7151 u104 104),(R u54 (R u37 Z2706 37) 54),(R u54 (R u37 Z2706 37) 54)⟩⟩,⟨⟨Z673,Z3750,Z673,Z673⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5116,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2148,Z6725,Z2148,Z2148⟩,⟨(R u121 Z2941 121),Z7315,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨Z88,Z3236,(R Z7541 u104 104),Z88⟩,⟨Z787,Z4147,Z787,Z787⟩,⟨Z1511,Z5965,Z1511,Z1511⟩,⟨Z2348,(R (R Z6880 u52 52) u116 116),Z2348,Z2348⟩⟩,⟨⟨(R u72 Z387 72),Z3380,(R Z7770 u104 104),(R u72 Z387 72)⟩,⟨Z935,Z4440,Z935,Z935⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6203 u104 104),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2465,Z7039,Z2465,Z2465⟩⟩,⟨⟨Z560,Z3613,Z560,Z560⟩,⟨(R (R Z1147 u94 94) u118 118),Z4919,(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,⟨(R (R Z1957 u104 104) u118 118),Z6550,(R (R Z1957 u104 104) u118 118),(R (R Z1957 u104 104) u118 118)⟩,⟨(R u54 (R Z2778 u38 38) 54),(R Z7194 u104 104),(R u54 (R Z2778 u38 38) 54),(R u54 (R Z2778 u38 38) 54)⟩⟩,⟨⟨Z689,Z3786,Z689,Z689⟩,⟨(R Z1356 u94 94),Z5159,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R Z2194 u44 44),Z6752,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2974 121),Z7369,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3267,(R Z7652 u104 104),(R u65 Z130 65)⟩,⟨(R u72 Z814 72),Z4212,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u27 Z1558 27),(R (R Z6015 u52 52) u116 116),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2375,(R Z6924 u104 104),Z2375,Z2375⟩⟩,⟨⟨(R u1 Z424 1),Z3439,(R Z7810 u104 104),(R u1 Z424 1)⟩,⟨Z989,Z4520,Z989,Z989⟩,⟨Z1763,Z6270,Z1763,Z1763⟩,⟨(R u121 Z2525 121),(R (R Z7078 u52 52) u116 116),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u108 Z598 108),Z3653,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1182,Z5065,Z1182,Z1182⟩,⟨(R u101 Z1999 101),(R Z6606 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2853 u120 120),(R Z7239 u94 94),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R Z722 u94 94),Z3837,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u91 Z1385 91),Z5202,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2256 108),(R Z6782 u94 94),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7426 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3076 u44 44) u52 52),(R (R (R Z7440 u52 52) u94 94) u116 116),(R u1 Z6 1)⟩,⟨Z728,Z3858,Z728,Z728⟩,⟨(R u91 Z1391 91),Z5217,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2261 108),Z6788,(R u108 Z2261 108),(R u108 Z2261 108)⟩⟩,⟨⟨(R Z163 u8 8),(R u56 Z3273 56),(R Z7661 u104 104),(R Z163 u8 8)⟩,⟨(R u72 Z820 72),Z4232,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u27 Z1566 27),Z6025,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2380,(R Z6938 u104 104),Z2380,Z2380⟩⟩,⟨⟨(R u65 Z450 65),Z3447,(R (R Z7833 u52 52) u116 116),(R u65 Z450 65)⟩,⟨Z1006,Z4544,Z1006,Z1006⟩,⟨Z1788,Z6289,Z1788,Z1788⟩,⟨(R u54 Z2548 54),Z7085,(R u54 Z2548 54),(R u54 Z2548 54)⟩⟩,⟨⟨Z605,Z3663,Z605,Z605⟩,⟨(R u85 Z1188 85),Z5072,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u57 Z2067 57),(R (R (R Z6614 u52 52) u104 104) u116 116),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2858,Z7251,Z2858,Z2858⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 Z3138 121),Z7478,(R u65 Z27 65)⟩,⟨Z752,Z3883,Z752,Z752⟩,⟨(R u91 Z1423 91),Z5431,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2278 37),(R Z6833 u94 94),(R u37 Z2278 37),(R u37 Z2278 37)⟩⟩,⟨⟨Z247,Z3303,(R Z7703 u94 94),Z247⟩,⟨Z887,Z4320,Z887,Z887⟩,⟨Z1609,Z6080,Z1609,Z1609⟩,⟨Z2415,Z6976,Z2415,Z2415⟩⟩,⟨⟨Z491,Z3510,Z491,Z491⟩,⟨(R Z1040 u116 116),Z4616,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R Z1843 u44 44) u52 52),Z6382,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R Z2616 u52 52),(R (R Z7133 u52 52) u116 116),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z647,Z3721,Z647,Z647⟩,⟨(R u72 Z1230 72),Z5100,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2135,(R (R Z6694 u52 52) u116 116),Z2135,Z2135⟩,⟨(R u57 Z2929 57),Z7282,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3187,(R Z7513 u94 94),(R u65 Z62 65)⟩,⟨Z772,Z4100,Z772,Z772⟩,⟨(R Z1496 u94 94),Z5736,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u101 Z2317 101),(R Z6858 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩⟩,⟨⟨(R Z324 u8 8),Z3341,(R Z7743 u104 104),(R Z324 u8 8)⟩,⟨Z924,Z4388,Z924,Z924⟩,⟨Z1652,(R (R Z6156 u52 52) u116 116),Z1652,Z1652⟩,⟨Z2445,(R Z7011 u104 104),Z2445,Z2445⟩⟩,⟨⟨(R u27 Z522 27),Z3575,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1109,Z4692,Z1109,Z1109⟩,⟨(R u101 Z1892 101),(R Z6514 u94 94),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7168 u52 52) u116 116),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z678,Z3758,Z678,Z678⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5132,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2157 108),Z6731,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2947 57),(R Z7347 u94 94),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3246,Z7555,(R u1 Z99 1)⟩,⟨(R Z798 u8 8),Z4161,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1517,(R Z5986 u94 94),Z1517,Z1517⟩,⟨(R Z2355 u38 38),Z6899,(R Z2355 u38 38),(R Z2355 u38 38)⟩⟩,⟨⟨(R u72 Z400 72),Z3388,(R (R Z7783 u52 52) u116 116),(R u72 Z400 72)⟩,⟨(R u27 Z954 27),Z4464,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1712,Z6226,Z1712,Z1712⟩,⟨(R u108 Z2474 108),Z7048,(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨Z577,Z3620,Z577,Z577⟩,⟨Z1167,Z4988,Z1167,Z1167⟩,⟨(R u37 Z1962 37),Z6562,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u56 Z2811 56),Z7203,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z701,Z3810,Z701,Z701⟩,⟨(R u27 Z1371 27),Z5171,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2203 108),Z6762,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2979 121),(R (R Z7384 u52 52) u116 116),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3100 u116 116),Z7451,(R u1 Z11 1)⟩,⟨Z733,Z3862,Z733,Z733⟩,⟨(R u27 Z1395 27),Z5321,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2265 108),Z6794,(R u108 Z2265 108),(R u108 Z2265 108)⟩⟩,⟨⟨(R u72 Z172 72),(R u56 Z3278 56),Z7673,(R u72 Z172 72)⟩,⟨Z826,Z4252,Z826,Z826⟩,⟨(R u91 Z1580 91),Z6034,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2386,Z6944,Z2386,Z2386⟩⟩,⟨⟨Z471,Z3469,Z7842,Z471⟩,⟨(R Z1014 u52 52),Z4560,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1812,(R Z6320 u104 104),Z1812,Z1812⟩,⟨(R Z2565 u52 52),Z7093,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨(R u108 Z610 108),Z3690,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1194,Z5078,Z1194,Z1194⟩,⟨Z2086,(R Z6624 u104 104),Z2086,Z2086⟩,⟨(R u56 Z2867 56),(R Z7257 u104 104),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z3150 121),(R (R Z7484 u52 52) u116 116),(R (R u65 Z34 65) u69 69)⟩,⟨Z757,Z3966,Z757,Z757⟩,⟨(R u91 Z1427 91),Z5443,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 Z2287 37),(R Z6840 u104 104),(R u37 Z2287 37),(R u37 Z2287 37)⟩⟩,⟨⟨(R Z272 u38 38),(R Z3312 u120 120),(R (R Z7711 u94 94) u104 104),(R Z272 u38 38)⟩,⟨Z901,Z4332,Z901,Z901⟩,⟨Z1622,(R (R Z6086 u52 52) u116 116),Z1622,Z1622⟩,⟨Z2429,(R Z6986 u94 94),Z2429,Z2429⟩⟩,⟨⟨Z499,Z3538,Z499,Z499⟩,⟨(R u85 Z1073 85),Z4632,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u108 Z1853 108),(R (R Z6388 u52 52) u116 116),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2641 u116 116),Z7140,(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R Z665 u69 69),Z3741,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1238,Z5107,Z1238,Z1238⟩,⟨(R Z2139 u44 44),Z6714,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u121 Z2933 121),(R Z7296 u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3208 u94 94) u118 118),Z7526,(R u65 Z66 65)⟩,⟨Z776,Z4120,Z776,Z776⟩,⟨Z1504,Z5752,Z1504,Z1504⟩,⟨Z2329,(R (R Z6870 u52 52) u116 116),Z2329,Z2329⟩⟩,⟨⟨(R u72 Z334 72),Z3355,(R (R Z7755 u52 52) u116 116),(R u72 Z334 72)⟩,⟨Z928,Z4412,Z928,Z928⟩,⟨(R Z1656 u94 94),(R Z6190 u94 94),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2455,Z7026,Z2455,Z2455⟩⟩,⟨⟨(R u91 Z546 91),Z3589,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u54 Z1113 54),Z4724,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R u101 Z1898 101),Z6534,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 (R u54 Z2755 54) 56),(R Z7177 u94 94),(R u56 (R u54 Z2755 54) 56),(R u56 (R u54 Z2755 54) 56)⟩⟩,⟨⟨Z682,Z3762,Z682,Z682⟩,⟨Z1330,Z5138,Z1330,Z1330⟩,⟨Z2161,Z6738,Z2161,Z2161⟩,⟨(R u57 Z2951 57),(R (R Z7358 u52 52) u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3259,Z7566,(R u65 Z116 65)⟩,⟨Z804,Z4172,Z804,Z804⟩,⟨Z1521,(R Z5998 u104 104),Z1521,Z1521⟩,⟨Z2367,(R Z6909 u104 104),Z2367,Z2367⟩⟩,⟨⟨(R (R u72 Z404 72) u104 104),Z3415,(R (R Z7793 u52 52) u116 116),(R (R u72 Z404 72) u104 104)⟩,⟨(R u91 Z971 91),Z4480,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1735 u38 38),Z6238,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u57 Z2490 57),Z7054,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R Z588 u44 44),Z3637,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1173,Z5058,Z1173,Z1173⟩,⟨(R u37 Z1972 37),(R Z6572 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2821,Z7228,Z2821,Z2821⟩⟩,⟨⟨Z708,Z3823,Z708,Z708⟩,⟨(R u91 Z1378 91),Z5177,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2222,Z6770,Z2222,Z2222⟩,⟨Z2998,(R (R Z7393 u52 52) u116 116),Z2998,Z2998⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z3112 57),(R Z7462 u104 104),(R u1 Z17 1)⟩,⟨Z738,Z3868,Z738,Z738⟩,⟨(R u27 Z1399 27),Z5371,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2269 108),(R (R Z6802 u52 52) u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩⟩,⟨⟨(R u72 Z180 72),(R u56 Z3284 56),(R (R Z7683 u52 52) u116 116),(R u72 Z180 72)⟩,⟨(R Z852 u21 21),Z4272,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u91 Z1590 91),(R Z6060 u94 94),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2395,(R Z6951 u104 104),Z2395,Z2395⟩⟩,⟨⟨Z480,Z3479,Z480,Z480⟩,⟨Z1021,Z4580,Z1021,Z1021⟩,⟨Z1817,(R (R Z6335 u52 52) u116 116),Z1817,Z1817⟩,⟨(R (R Z2589 u116 116) u118 118),Z7113,(R (R Z2589 u116 116) u118 118),(R (R Z2589 u116 116) u118 118)⟩⟩,⟨⟨Z621,Z3706,Z621,Z621⟩,⟨(R u56 Z1205 56),Z5085,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u121 Z2102 121),Z6654,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u56 (R u54 Z2875 54) 56),Z7263,(R u56 (R u54 Z2875 54) 56),(R u56 (R u54 Z2875 54) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u54 Z3167 54),Z7503,(R u1 Z38 1)⟩,⟨Z761,Z4064,Z761,Z761⟩,⟨Z1447,Z5488,Z1447,Z1447⟩,⟨(R u37 Z2296 37),Z6846,(R u37 Z2296 37),(R u37 Z2296 37)⟩⟩,⟨⟨(R u72 Z289 72),(R Z3316 u120 120),(R (R (R Z7729 u52 52) u94 94) u116 116),(R u72 Z289 72)⟩,⟨Z908,Z4348,Z908,Z908⟩,⟨Z1630,Z6095,Z1630,Z1630⟩,⟨Z2433,(R (R Z6997 u52 52) u116 116),Z2433,Z2433⟩⟩,⟨⟨Z507,Z3546,Z507,Z507⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4652,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 Z1880 37),(R Z6462 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2646,(R Z7146 u104 104),Z2646,Z2646⟩⟩,⟨⟨(R Z670 u69 69),Z3746,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R Z1249 u120 120),Z5113,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 Z2144 108),(R Z6720 u94 94),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2938 121),Z7306,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3219,(R (R Z7535 u52 52) u116 116),(R u65 Z70 65)⟩,⟨Z781,Z4136,Z781,Z781⟩,⟨Z1508,Z5954,Z1508,Z1508⟩,⟨Z2341,Z6876,Z2341,Z2341⟩⟩,⟨⟨(R u72 Z382 72),Z3375,(R (R Z7764 u52 52) u116 116),(R u72 Z382 72)⟩,⟨Z932,Z4428,Z932,Z932⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6199,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2461 u44 44),(R (R Z7032 u52 52) u116 116),(R Z2461 u44 44),(R Z2461 u44 44)⟩⟩,⟨⟨(R u91 Z555 91),Z3599,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u85 Z1124 85),Z4906,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1936 101),(R Z6539 u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u56 (R u54 Z2764 54) 56),(R (R Z7184 u52 52) u116 116),(R u56 (R u54 Z2764 54) 56),(R u56 (R u54 Z2764 54) 56)⟩⟩,⟨⟨Z686,Z3774,Z686,Z686⟩,⟨Z1353,Z5150,Z1353,Z1353⟩,⟨Z2181,Z6747,Z2181,Z2181⟩,⟨(R u57 Z2955 57),Z7365,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3264,Z7647,(R u65 Z126 65)⟩,⟨Z809,Z4188,Z809,Z809⟩,⟨Z1526,Z6010,Z1526,Z1526⟩,⟨Z2371,Z6916,Z2371,Z2371⟩⟩,⟨⟨(R u1 Z411 1),Z3433,(R Z7806 u104 104),(R u1 Z411 1)⟩,⟨(R u91 Z980 91),Z4508,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1760,Z6258,Z1760,Z1760⟩,⟨(R u121 Z2516 121),Z7067,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z593,Z3644,Z593,Z593⟩,⟨(R u85 Z1178 85),Z5062,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1996 101),(R (R Z6588 u52 52) u116 116),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2847,(R (R Z7234 u52 52) u116 116),Z2847,Z2847⟩⟩,⟨⟨(R Z718 u94 94),Z3830,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u91 Z1382 91),Z5190,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2253 108),(R (R Z6775 u52 52) u116 116),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7406,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z3124 57),(R Z7467 u104 104),(R u65 Z22 65)⟩,⟨Z745,Z3876,Z745,Z745⟩,⟨(R u27 Z1403 27),Z5397,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2273 108),Z6824,(R u108 Z2273 108),(R u108 Z2273 108)⟩⟩,⟨⟨Z191,Z3296,(R Z7695 u94 94),Z191⟩,⟨(R u85 (R u65 Z868 65) 85),Z4292,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1597 91),(R Z6070 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2405,Z6958,Z2405,Z2405⟩⟩,⟨⟨Z484,Z3489,Z484,Z484⟩,⟨Z1032,Z4596,Z1032,Z1032⟩,⟨Z1825,Z6366,Z1825,Z1825⟩,⟨(R (R Z2593 u116 116) u118 118),(R (R (R Z7124 u52 52) u94 94) u116 116),(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩⟩,⟨⟨Z640,Z3715,Z640,Z640⟩,⟨(R u56 Z1216 56),Z5091,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2122,(R (R Z6674 u52 52) u116 116),Z2122,Z2122⟩,⟨(R u57 Z2923 57),(R (R (R Z7268 u52 52) u104 104) u116 116),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u54 Z3175 54),(R (R Z7508 u52 52) u116 116),(R u1 Z42 1)⟩,⟨Z766,Z4084,Z766,Z766⟩,⟨(R Z1472 u21 21),Z5500,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨(R u101 Z2310 101),Z6851,(R u101 Z2310 101),(R u101 Z2310 101)⟩⟩,⟨⟨Z317,Z3322,(R (R Z7737 u52 52) u116 116),Z317⟩,⟨Z914,Z4368,Z914,Z914⟩,⟨Z1641,(R Z6128 u94 94),Z1641,Z1641⟩,⟨Z2438,(R (R Z7005 u52 52) u116 116),Z2438,Z2438⟩⟩,⟨⟨Z511,Z3569,Z511,Z511⟩,⟨Z1095,Z4672,Z1095,Z1095⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6480 u52 52) u116 116),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u54 (R u37 Z2708 37) 54),(R (R Z7159 u52 52) u116 116),(R u54 (R u37 Z2708 37) 54),(R u54 (R u37 Z2708 37) 54)⟩⟩,⟨⟨Z674,Z3752,Z674,Z674⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5120,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2150,Z6726,Z2150,Z2150⟩,⟨(R u121 Z2942 121),(R (R Z7316 u52 52) u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3239,(R (R (R Z7542 u52 52) u104 104) u116 116),(R u1 Z89 1)⟩,⟨Z789,Z4148,Z789,Z789⟩,⟨Z1512,Z5966,Z1512,Z1512⟩,⟨(R Z2350 u38 38),Z6883,(R Z2350 u38 38),(R Z2350 u38 38)⟩⟩,⟨⟨(R u72 Z390 72),Z3382,(R Z7771 u104 104),(R u72 Z390 72)⟩,⟨Z936,Z4444,Z936,Z936⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6204 u104 104),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u108 Z2467 108),Z7041,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z565,Z3614,Z565,Z565⟩,⟨Z1148,Z4922,Z1148,Z1148⟩,⟨Z1958,(R (R Z6553 u52 52) u116 116),Z1958,Z1958⟩,⟨Z2806,Z7197,Z2806,Z2806⟩⟩,⟨⟨Z690,Z3787,Z690,Z690⟩,⟨Z1357,Z5162,Z1357,Z1357⟩,⟨(R Z2195 u44 44),(R Z6753 u94 94),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2975 121),(R Z7371 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨Z139,(R u56 Z3269 56),Z7654,Z139⟩,⟨Z815,Z4216,Z815,Z815⟩,⟨(R u27 Z1559 27),(R (R Z6016 u52 52) u116 116),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2376,Z6926,Z2376,Z2376⟩⟩,⟨⟨(R u65 Z434 65),Z3441,(R Z7811 u104 104),(R u65 Z434 65)⟩,⟨Z992,Z4524,Z992,Z992⟩,⟨Z1765,Z6274,Z1765,Z1765⟩,⟨(R u121 Z2529 121),Z7080,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u108 Z600 108),Z3654,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1183,Z5066,Z1183,Z1183⟩,⟨(R u101 Z2000 101),(R Z6607 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2854 u120 120),(R Z7242 u94 94),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R Z723 u94 94),Z3839,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u91 Z1387 91),Z5209,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2257 108),Z6783,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7430 u52 52) u116 116),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41390 ok41390)
