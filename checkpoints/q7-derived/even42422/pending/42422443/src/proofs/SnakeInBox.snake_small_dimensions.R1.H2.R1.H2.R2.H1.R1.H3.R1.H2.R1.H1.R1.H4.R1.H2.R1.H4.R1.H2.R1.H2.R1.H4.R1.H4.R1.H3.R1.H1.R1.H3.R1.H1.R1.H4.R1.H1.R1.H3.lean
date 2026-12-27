import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s38040 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304358772929) (lf 8707854071681992327180) (lf 57349)) (node (lf 125905424130181) (lf 1008913531397734458) (lf 127555966140476) (lf 125905424130181)) (node (lf 4228341791) (lf 8486403086197690269736) (lf 4228341791) (lf 4228341791)) (node (lf 13134604257418583777316) (lf 135799081615372) (lf 13134604257418583777316) (lf 13134604257418583777316))) (node (node (lf 221195) (lf 3408175) (lf 8560009910810986151962) (lf 221195)) (node (lf 1417261) (lf 6346436649659320827928) (lf 1071984262045827160) (lf 1417261)) (node (lf 57729259986953) (lf 8412670155297269645356) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429788191944845393964) (lf 103366105989162) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 48930482233365) (lf 3391845) (lf 96767761055776) (lf 48930482233365)) (node (lf 12953460911) (lf 1116985074618007580) (lf 12953460911) (lf 12953460911)) (node (lf 103367511432038939215151126) (lf 8486511182484352008250) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056419) (lf 6493884492663606050824) (lf 2056419) (lf 2056419))) (node (node (lf 88521357615255) (lf 116561319460892) (lf 122056797306916) (lf 88521357615255)) (node (lf 16711622837) (lf 1117019159478976540) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701915) (lf 9150548947436481200212) (lf 69825498701915) (lf 69825498701915)) (node (lf 9372081034554964132026) (lf 9445426597056309575692) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1597575) (lf 3514795) (lf 693635712381304852) (lf 1597575)) (node (lf 11745435815) (lf 1008916280780783688) (lf 14898937944) (lf 11745435815)) (node (lf 35738221944865) (lf 9298167911833444024360) (lf 35738221944865) (lf 35738221944865)) (node (lf 9076870068535266394278) (lf 1112518859728715788) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3288440841) (lf 3522875) (lf 8191147086930162090010) (lf 3288440841)) (node (lf 59926672416781) (lf 9371720692151699734552) (lf 59926672416781) (lf 59926672416781)) (node (lf 1794243) (lf 9150620983040286703660) (lf 1794243) (lf 1794243)) (node (lf 13503584176538450182222) (lf 1112516663121346608) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 6789122479188201341064) (lf 3260783) (lf 130852622024736) (lf 6789122479188201341064)) (node (lf 93091568025198314593337364) (lf 1116988373152940060) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287332425) (lf 9298059838636526469184) (lf 53332287332425) (lf 53332287332425)) (node (lf 7852564533) (lf 9445426594857286320136) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214846493) (lf 1116999920575774750) (lf 990888681219162154) (lf 2214846493)) (node (lf 9224227824150620029082) (lf 9297933719155262193694) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202699612319) (lf 9371954913417183887446) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304224719069) (lf 738667310608580620) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 11074117765) (lf 3424537) (lf 792714904183635988) (lf 11074117765)) (node (lf 89464347826477860678582308) (lf 1035945575126450262) (lf 140753058660456) (lf 89464347826477860678582308)) (node (lf 106115557171377) (lf 7084360466799689891884) (lf 106115557171377) (lf 106115557171377)) (node (lf 13282128667113555558440) (lf 98416626171930) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 83417800140907063963435012) (lf 3342663) (lf 130852219371546) (lf 83417800140907063963435012)) (node (lf 846773498580074636) (lf 8265096191712208519192) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449731143) (lf 9150593962542034059310) (lf 7449731143) (lf 7449731143)) (node (lf 1958121) (lf 15570722920) (lf 1958121) (lf 1958121))) (node (node (lf 119859250970779) (lf 3375485) (lf 8560280130087163756576) (lf 119859250970779)) (node (lf 466967) (lf 954868679756480540) (lf 466967) (lf 466967)) (node (lf 14967087323) (lf 9150620994035402981440) (lf 14967087323) (lf 14967087323)) (node (lf 2040055) (lf 8117414143935113560072) (lf 2040055) (lf 2040055))) (node (node (lf 106113677910169) (lf 1144021519011135528) (lf 1044943972181000234) (lf 106113677910169)) (node (lf 68723839311925) (lf 7379472340983537303592) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010313249) (lf 9298276031209849946212) (lf 70925010313249) (lf 70925010313249)) (node (lf 69827243663455) (lf 8117360102938608271372) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 4899151881) (lf 3178789) (lf 8191246162823429537812) (lf 4899151881)) (node (lf 101716705222793) (lf 1117019164512288870) (lf 8707863110767084290118) (lf 101716705222793)) (node (lf 581699) (lf 8265006130714777223212) (lf 581699) (lf 581699)) (node (lf 136904835670185) (lf 1112518861070893088) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 954862087250813060) (lf 3244381) (lf 9445732849527552720922) (lf 954862087250813060)) (node (lf 26941189365801) (lf 954849988058529820) (lf 26941189365801) (lf 26941189365801)) (node (lf 51133264076821) (lf 9150611980239078457396) (lf 51133264076821) (lf 51133264076821)) (node (lf 1007733) (lf 135805256138840) (lf 1007733) (lf 1007733))) (node (node (lf 33537319477261) (lf 878307490654584856) (lf 90165859401764) (lf 33537319477261)) (node (lf 2023591) (lf 1026937269984591900) (lf 2023591) (lf 2023591)) (node (lf 105180088500219139439820828) (lf 9371909869724328706120) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 1153058410315284664) (lf 6936642381429482881036) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 29140078370853) (lf 1035935128356700206) (lf 891809489148756016) (lf 29140078370853)) (node (lf 106115557138605) (lf 7379535391378320605224) (lf 106115557138605) (lf 106115557138605)) (node (lf 17248821409) (lf 98415418212360) (lf 17248821409) (lf 17248821409)) (node (lf 70927023611969) (lf 140746884644876) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 155655) (lf 17249050849) (lf 8707863078881247084556) (lf 155655)) (node (lf 125906229436549) (lf 1144021520219095098) (lf 990895278289256508) (lf 125906229436549)) (node (lf 8523341855) (lf 7896161319033439420456) (lf 8523341855) (lf 8523341855)) (node (lf 1099008067021611234) (lf 1112492471449255948) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 5167620109) (lf 3326257) (lf 6936714446720102334490) (lf 5167620109)) (node (lf 59926672416811) (lf 7895963151853741735960) (lf 1153052355081388120) (lf 59926672416811)) (node (lf 13490512009) (lf 8265105209906579554348) (lf 13490512009) (lf 13490512009)) (node (lf 15906726061) (lf 127555362160682) (lf 15906726061) (lf 15906726061))) (node (node (lf 84628054144109948558278664) (lf 3408231) (lf 8560081971703559094304) (lf 84628054144109948558278664)) (node (lf 12953460905) (lf 837764092583575580) (lf 12953460905) (lf 12953460905)) (node (lf 1108007568553853078) (lf 8486529196882861523002) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1859763) (lf 8559919828922833928200) (lf 1859763) (lf 1859763))) (node (node (lf 10805829783) (lf 125357412614172) (lf 140748495257636) (lf 10805829783)) (node (lf 12416524441) (lf 1144050653250650140) (lf 12416524441) (lf 12416524441)) (node (lf 69825498701855) (lf 8486511196778003169364) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889492541) (lf 87970325725196) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 873787397950718084) (lf 3326217) (lf 6936696429023057936404) (lf 873787397950718084)) (node (lf 15503515811) (lf 1135017070347386952) (lf 17180917848) (lf 15503515811)) (node (lf 96716463925156082222497824) (lf 9298185926231953539112) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1908841) (lf 846775146168942612) (lf 1908841) (lf 1908841))) (node (node (lf 1812111379) (lf 3350935) (lf 103364428267546) (lf 1812111379)) (node (lf 59927477723149) (lf 8265006119719660945432) (lf 59927477723149) (lf 59927477723149)) (node (lf 1679437) (lf 9372062976718496792620) (lf 1679437) (lf 1679437)) (node (lf 110621361574202983892762670) (lf 990895284127760444) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 828750302635278472) (lf 3482023) (lf 8191246169420499304480) (lf 828750302635278472)) (node (lf 101716973625493) (lf 900818886352863260) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426865689) (lf 9298113881832055013440) (lf 66526426865689) (lf 66526426865689)) (node (lf 16712114389) (lf 8117288043145546956808) (lf 16712114389) (lf 16712114389))) (node (node (lf 4362346527) (lf 878300894658461736) (lf 990895278289027114) (lf 4362346527)) (node (lf 35738222026805) (lf 9150422816960100646942) (lf 35738222026805) (lf 35738222026805)) (node (lf 1144037465621479582) (lf 9150612004428334268512) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 141304224522429) (lf 792710503452721164) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 4764803079) (lf 3195163) (lf 846758099712180244) (lf 4764803079)) (node (lf 89464347826477860678565896) (lf 1026943873429831776) (lf 990900775847395398) (lf 89464347826477860678565896)) (node (lf 141300197728417) (lf 9371756731943835041836) (lf 141300197728417) (lf 141300197728417)) (node (lf 16712016103) (lf 1044933530176258074) (lf 16712016103) (lf 16712016103))) (node (node (lf 99516071190675) (lf 3244363) (lf 8781541976481743814682) (lf 99516071190675)) (node (lf 1062952877763625100) (lf 8486466127796380549144) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1843405) (lf 9371981913024715604014) (lf 1843405) (lf 1843405)) (node (lf 1958065) (lf 15973376110) (lf 1958065) (lf 1958065))) (node (node (lf 18143888236557) (lf 3506557) (lf 8560289137286418513952) (lf 18143888236557)) (node (lf 1515699) (lf 1135012667535654940) (lf 1515699) (lf 1515699)) (node (lf 14967070931) (lf 9372062987713613070400) (lf 14967070931) (lf 14967070931)) (node (lf 2039929) (lf 120955406614536) (lf 2039929) (lf 2039929))) (node (node (lf 105563922088088) (lf 900827139401121836) (lf 130849266401322) (lf 105563922088088)) (node (lf 33538661785629) (lf 9150359772062875484200) (lf 33538661785629) (lf 33538661785629)) (node (lf 12987084341976450695200) (lf 9372081032898448162936) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 140203773386943) (lf 103363488743436) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 110511187370119) (lf 3375401) (lf 999880487445659668) (lf 110511187370119)) (node (lf 8560118009301034123428) (lf 1144050657881211000) (lf 9445777909713082318918) (lf 8560118009301034123428)) (node (lf 1630279) (lf 9298023798844391161900) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 1112485875990003748) (lf 7315742763) (lf 7315742763))) (node (node (lf 5838725143) (lf 3162463) (lf 6493992592248802672672) (lf 5838725143)) (node (lf 3288719401) (lf 1134993975837704220) (lf 3288719401) (lf 3288719401)) (node (lf 12544308438262509879316) (lf 8486403096093294919738) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1007699) (lf 1112518865097424988) (lf 1007699) (lf 1007699))) (node (node (lf 51129237020685) (lf 1008913529116033048) (lf 96768029491236) (lf 51129237020685)) (node (lf 4362543157) (lf 1144030862041055260) (lf 4362543157) (lf 4362543157)) (node (lf 139103322218715) (lf 9371954905720602493000) (lf 139103322218715) (lf 139103322218715)) (node (lf 8523849851) (lf 8559955859918876213260) (lf 8523849851) (lf 8523849851))) (node (node (lf 88255274378863047984037892) (lf 878307492533633076) (lf 990888681219489840) (lf 88255274378863047984037892)) (node (lf 864795044787683500) (lf 8486340035802906968104) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 15772459235) (lf 1044933528968298504) (lf 15772459235) (lf 15772459235)) (node (lf 70926620958785) (lf 8560181039900245147660) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 548899) (lf 141303956119745) (lf 9445777877827245113356) (lf 548899)) (node (lf 8412526037914533249156) (lf 1008913531800387648) (lf 13288276038) (lf 8412526037914533249156)) (node (lf 17114341567) (lf 9298113868637915480104) (lf 17114341567) (lf 17114341567)) (node (lf 1099008066820260004) (lf 98415686647820) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 13691617421) (lf 3473717) (lf 9445471640749164757018) (lf 13691617421)) (node (lf 33538124898317) (lf 9297915701458217795608) (lf 9445777921807710224476) (lf 33538124898317)) (node (lf 745549) (lf 8486511174787770613804) (lf 745549) (lf 745549)) (node (lf 15906676909) (lf 846775148047990832) (lf 15906676909) (lf 15906676909))) (node (node (lf 84628054252200188107194376) (lf 3178861) (lf 8117414157129253093408) (lf 84628054252200188107194376)) (node (lf 1482931) (lf 963864884028997660) (lf 1482931) (lf 1482931)) (node (lf 66526426882133) (lf 9150620990736868098106) (lf 66526426882133) (lf 66526426882133)) (node (lf 8389599349) (lf 81372987424776) (lf 8389599349) (lf 8389599349))) (node (node (lf 10671579287) (lf 138551552344092) (lf 1062939679261392932) (lf 10671579287)) (node (lf 1531963) (lf 8264898036627138740254) (lf 1531963) (lf 1531963)) (node (lf 105784551419033653416149022) (lf 8486529211176512684116) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 114852675792889672658288700) (lf 8560009903114404757516) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 2483101701) (lf 3293453) (lf 8560009907512451268628) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 1026937276360065108) (lf 130856648556636) (lf 8486285992611741450374)) (node (lf 96718788228421268019740704) (lf 9371981909726180720680) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 66527500755017) (lf 98416223518740) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10403111059) (lf 3473729) (lf 8560136011600552755226) (lf 10403111059)) (node (lf 97318390243469) (lf 7822320290746845429784) (lf 97318390243469) (lf 97318390243469)) (node (lf 1495254456089550860) (lf 7379562416274619760686) (lf 1495254456089550860) (lf 1495254456089550860)) (node (lf 17114718439) (lf 13289021510) (lf 17114718439) (lf 17114718439))) (node (node (lf 85231410240267290920763402) (lf 3408249) (lf 9445624766435030515744) (lf 85231410240267290920763402)) (node (lf 134702322458773) (lf 900822184887795740) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526426767385) (lf 9150548936441364922432) (lf 66526426767385) (lf 66526426767385)) (node (lf 16980549813) (lf 90169080578056) (lf 16980549813) (lf 16980549813))) (node (node (lf 4362346525) (lf 954870334661230632) (lf 720938) (lf 4362346525)) (node (lf 33539064504365) (lf 8265096195010743402526) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690051161) (lf 9298194964217533874272) (lf 53332690051161) (lf 53332690051161)) (node (lf 139104127525053) (lf 990868890009813004) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 13355786375) (lf 3326235) (lf 9932832788) (lf 13355786375)) (node (lf 97318121824393) (lf 1135030264486920288) (lf 1071965570348023878) (lf 97318121824393)) (node (lf 141300197630113) (lf 7896044227642150830124) (lf 141300197630113) (lf 141300197630113)) (node (lf 16712016101) (lf 1112492472791433248) (lf 16712016101) (lf 16712016101))) (node (node (lf 117108257235077) (lf 3391821) (lf 1044919782925336602) (lf 117108257235077)) (node (lf 91277957943850287122169894) (lf 9150593950447406153752) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430150867) (lf 8265006135112823734324) (lf 14430150867) (lf 14430150867)) (node (lf 2105581) (lf 135802974306374) (lf 2105581) (lf 2105581))) (node (node (lf 33537051025429) (lf 3506559) (lf 8781695102167609573408) (lf 33537051025429)) (node (lf 2023609) (lf 1008916274136809500) (lf 2023609) (lf 2023609)) (node (lf 16846119067) (lf 8412670170690432434248) (lf 16846119067) (lf 16846119067)) (node (lf 113643749955258445950943320) (lf 130851011411976) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 123158188531864) (lf 1026927928967725100) (lf 108863462883376) (lf 123158188531864)) (node (lf 95507501207548606221221916) (lf 8412499016312405999656) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 141302345490653) (lf 806232303356608520) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445881518900173848766) (lf 8560136003903971360780) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 110512261243017) (lf 3522857) (lf 8781650059574266019860) (lf 110512261243017)) (node (lf 8560118009301034107016) (lf 864774695634042904) (lf 1044956066809086040) (lf 8560118009301034107016)) (node (lf 98531217785703672605851654) (lf 8265042159511796252716) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846266603) (lf 98417297260580) (lf 16846266603) (lf 16846266603))) (node (node (lf 14429659287) (lf 3293535) (lf 8191093047033168429088) (lf 14429659287)) (node (lf 4362477613) (lf 810740295393411100) (lf 4362477613) (lf 4362477613)) (node (lf 120960574963860) (lf 8412670162993851039802) (lf 120960574963860) (lf 120960574963860)) (node (lf 2056437) (lf 1062971569863491678) (lf 2056437) (lf 2056437))) (node (node (lf 85837127663781805736280084) (lf 1135014318682636312) (lf 8781442902787499622436) (lf 85837127663781805736280084)) (node (lf 4362543145) (lf 1035951066443415580) (lf 4362543145) (lf 4362543145)) (node (lf 9298167940976811344076) (lf 9150620998433449492552) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16980599019) (lf 6936669403027247153164) (lf 16980599019) (lf 16980599019))) (node (node (lf 125905424130211) (lf 1008913530995081268) (lf 8560280138883256778800) (lf 125905424130211)) (node (lf 1135011022429913260) (lf 7379562412976084877352) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15772442787) (lf 1153019920025387016) (lf 15772442787) (lf 15772442787)) (node (lf 141304359002361) (lf 990868890010189836) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 1335429) (lf 3260675) (lf 5903651739295679725588) (lf 1335429)) (node (lf 3154452519) (lf 1135014321366990912) (lf 129755660517446) (lf 3154452519)) (node (lf 12819226783) (lf 9298122875837170237480) (lf 12819226783) (lf 12819226783)) (node (lf 108203214782563847118798886) (lf 1112511163147206668) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1425542) (lf 3359035) (lf 96767358402586) (lf 1425542)) (node (lf 26941055082509) (lf 8264916047727113371672) (lf 9445777922907221852254) (lf 26941055082509)) (node (lf 99740291233317385855844362) (lf 8486529189186280128556) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 139104127590573) (lf 135801497911344) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 88520954912905) (lf 3342701) (lf 120957017227296) (lf 88520954912905)) (node (lf 1482805) (lf 1116987273641295900) (lf 1482805) (lf 1482805)) (node (lf 53332287348761) (lf 7896107289032050409536) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389566565) (lf 84671522357256) (lf 8389566565) (lf 8389566565))) (node (node (lf 14966841503) (lf 878300893987373086) (lf 9445795905419894161444) (lf 14966841503)) (node (lf 105016045559963) (lf 7822194193255813709854) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202833862871) (lf 9372081013107238862932) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224768189) (lf 738667307521572876) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 9463472261) (lf 3227925) (lf 90169885884436) (lf 9463472261)) (node (lf 57727649128485) (lf 1144030866671910996) (lf 130856782774366) (lf 57727649128485)) (node (lf 141300197744829) (lf 8264925065921484406828) (lf 141300197744829) (lf 141300197744829)) (node (lf 66527500738601) (lf 1112485875318915098) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 29139004497941) (lf 3211591) (lf 120956614574106) (lf 29139004497941)) (node (lf 103915460010125) (lf 9150485864056349065240) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906611405) (lf 9150485876150976970798) (lf 15906611405) (lf 15906611405)) (node (lf 140203773485231) (lf 14765416540) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 102815008776339) (lf 3506553) (lf 1062937480238137376) (lf 102815008776339)) (node (lf 9002839869819446395028) (lf 1035930175722176540) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1794139) (lf 9150593972437638709312) (lf 1794139) (lf 1794139)) (node (lf 991351) (lf 96766150443016) (lf 991351) (lf 991351))) (node (node (lf 6509830169) (lf 1026927928699289640) (lf 15838576682) (lf 6509830169)) (node (lf 68723570860077) (lf 9298167906335885885470) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690018337) (lf 9372081019704308629600) (lf 53332690018337) (lf 53332690018337)) (node (lf 9445872513899808129212) (lf 6936768482219049484300) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13355901063) (lf 3359007) (lf 129752305074196) (lf 13355901063)) (node (lf 128104984289445) (lf 1035953271707844708) (lf 8707854103567829532742) (lf 128104984289445)) (node (lf 9445602264933595480224) (lf 9297996777246626889772) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 136904835899561) (lf 1112510064977739808) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 954846693886673028) (lf 3227993) (lf 8191345245313766752282) (lf 954846693886673028)) (node (lf 16040452263) (lf 9298275989428408090648) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 7896161325630509187124) (lf 14430134419) (lf 14430134419)) (node (lf 17248886961) (lf 1153057307581481030) (lf 17248886961) (lf 17248886961))) (node (node (lf 51131384569883) (lf 3309953) (lf 9445804910420125663264) (lf 51131384569883)) (node (lf 1564839) (lf 1135017065582231580) (lf 1564839) (lf 1564839)) (node (lf 53332555767837) (lf 8265105225299742343240) (lf 53332555767837) (lf 53332555767837)) (node (lf 113643749955258445145505848) (lf 8707854069482969071624) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 15235063971) (lf 1144021519279570988) (lf 127555160834096) (lf 15235063971)) (node (lf 139101174472891) (lf 7084360464600666636328) (lf 139101174472891) (lf 139101174472891)) (node (lf 141302345490593) (lf 1112492471180820488) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023841377) (lf 122055186694156) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 7379454317793297612932) (lf 3260715) (lf 6493974574551758274586) (lf 7379454317793297612932)) (node (lf 90068884478223274941366282) (lf 1008889885857382424) (lf 1044957166320730200) (lf 90068884478223274941366282)) (node (lf 1035945575395639430) (lf 9298059827641410191404) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68726792429613) (lf 1071955128611618852) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14429708439) (lf 3440993) (lf 87966836146208) (lf 14429708439)) (node (lf 106114751783085) (lf 963862685005709340) (lf 106114751783085) (lf 106114751783085)) (node (lf 134155184283796) (lf 9371900854828492554298) (lf 134155184283796) (lf 134155184283796)) (node (lf 2056439) (lf 1153049059969204328) (lf 2056439) (lf 2056439))) (node (node (lf 52229017165851) (lf 107214463729692) (lf 8707709969688055742500) (lf 52229017165851)) (node (lf 8120639513) (lf 1035953265466703900) (lf 8120639513) (lf 8120639513)) (node (lf 1135028616763703500) (lf 9372062992111659581512) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 17114816731) (lf 8117261023746805940236) (lf 17114816731) (lf 17114816731))) (node (node (lf 95119098552453) (lf 1135014320561684532) (lf 108864268189756) (lf 95119098552453)) (node (lf 4362592303) (lf 9298023796645367906344) (lf 4362592303) (lf 4362592303)) (node (lf 13134604257418583777378) (lf 1112477078286237708) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 17249067257) (lf 1071933684510818316) (lf 17249067257) (lf 17249067257)))))) (node (node (node (node (node (lf 155653) (lf 17249050873) (lf 8781641047976964751372) (lf 155653)) (node (lf 99517413499013) (lf 1035935129162006586) (lf 129754989428796) (lf 99517413499013)) (node (lf 8523341883) (lf 9150485872852442087464) (lf 8523341883) (lf 8523341883)) (node (lf 130307497681061) (lf 806241099718197260) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 352267) (lf 3178801) (lf 9445453626350655242266) (lf 352267)) (node (lf 26941055131685) (lf 7084306412609045069848) (lf 1153049056546455640) (lf 26941055131685)) (node (lf 57730333745161) (lf 8486457131592242069548) (lf 57730333745161) (lf 57730333745161)) (node (lf 13429788191944442740780) (lf 1466410) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 48929945329673) (lf 3457381) (lf 792721501253402656) (lf 48929945329673)) (node (lf 106114751766697) (lf 1134999473395925020) (lf 106114751766697) (lf 106114751766697)) (node (lf 1108007568553951430) (lf 9150593969139103825978) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056403) (lf 6936606350433440595976) (lf 2056403) (lf 2056403))) (node (node (lf 10805829787) (lf 117660831105052) (lf 127554355527716) (lf 10805829787)) (node (lf 12953526441) (lf 1135033558256893980) (lf 12953526441) (lf 12953526441)) (node (lf 69825498701911) (lf 9298122900026426048596) (lf 69825498701911) (lf 69825498701911)) (node (lf 2072701) (lf 720652909012058124) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1335443) (lf 3547567) (lf 8117261028144852451348) (lf 1335443)) (node (lf 11342766215) (lf 1026930679290298440) (lf 15570108504) (lf 11342766215)) (node (lf 70922862567473) (lf 9371954888128416448552) (lf 70922862567473) (lf 70922862567473)) (node (lf 9076843046387410583718) (lf 1071955127001006092) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 3288604685) (lf 3178813) (lf 8560081968405024210970) (lf 3288604685)) (node (lf 33538124849165) (lf 7379508360984463310872) (lf 33538124849165) (lf 33538124849165)) (node (lf 1925315) (lf 9298194935630231552044) (lf 1925315) (lf 1925315)) (node (lf 13503516619794991923246) (lf 1062947930162167856) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 720660063086346376) (lf 3285391) (lf 140748226822176) (lf 720660063086346376)) (node (lf 93091568007182266614972436) (lf 1135002771930857500) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 66526963769429) (lf 9371846814931498893376) (lf 66526963769429) (lf 66526963769429)) (node (lf 7852433461) (lf 6493974564656153624584) (lf 7852433461) (lf 7852433461))) (node (node (lf 35736342749213) (lf 1135014319085289502) (lf 1062946276330831914) (lf 35736342749213)) (node (lf 1126003273486450842) (lf 9371720695450234617886) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140202699579551) (lf 9150621006130030886998) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224719037) (lf 8117306059743079727116) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 11074183301) (lf 3490073) (lf 8117360107336654782484) (lf 11074183301)) (node (lf 89464347790445215167578120) (lf 1117010368419266646) (lf 130857722298476) (lf 89464347790445215167578120)) (node (lf 106115557171361) (lf 8264952087519248678956) (lf 106115557171361) (lf 106115557171361)) (node (lf 13282196222757367775272) (lf 135800021516314) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 83418980732527781374738436) (lf 3457353) (lf 140747824168986) (lf 83418980732527781374738436)) (node (lf 1062952877965025444) (lf 8412670144302153367576) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 7449862223) (lf 9150611976940543574062) (lf 7449862223) (lf 7449862223)) (node (lf 16040927409) (lf 16577790056) (lf 16040927409) (lf 16040927409))) (node (node (lf 119859250946194) (lf 3391869) (lf 8707854082677108604960) (lf 119859250946194)) (node (lf 516135) (lf 963875879145439260) (lf 516135) (lf 516135)) (node (lf 14832853203) (lf 9298194946625347829824) (lf 14832853203) (lf 14832853203)) (node (lf 2089207) (lf 8560136001704948105224) (lf 2089207) (lf 2089207))) (node (node (lf 123705863954585) (lf 878297596391964716) (lf 120952453791786) (lf 123705863954585)) (node (lf 35738221912093) (lf 8264916056523206393896) (lf 35738221912093) (lf 35738221912093)) (node (lf 70925010280481) (lf 9372063007504822370404) (lf 70925010280481) (lf 70925010280481)) (node (lf 115457138711704186634747966) (lf 8191147079233580695564) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 4899282953) (lf 3195173) (lf 8781541973183208931348) (lf 4899282953)) (node (lf 128104984289417) (lf 1135033563021803622) (lf 9445732873716808532038) (lf 128104984289417)) (node (lf 1630403) (lf 8412580083304722071596) (lf 1630403) (lf 1630403)) (node (lf 9150634525732254580904) (lf 1153057305031344160) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1237015) (lf 3277149) (lf 8781695098869074690074) (lf 1237015)) (node (lf 35737416622125) (lf 963857187447488540) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544308438262711230546) (lf 9371972909123995729972) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 958563) (lf 135805524607064) (lf 958563) (lf 958563))) (node (node (lf 51129505521677) (lf 900827138058944536) (lf 1044925280483098660) (lf 51129505521677)) (node (lf 2023575) (lf 1035944469373550620) (lf 2023575) (lf 2023575)) (node (lf 105181121531399715726917660) (lf 8486511190180933402696) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 1121531563521933496) (lf 81373255860236) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 55528357437477) (lf 1116999921649516590) (lf 8117459201921619902512) (lf 55528357437477)) (node (lf 139101174472885) (lf 7822257249148155150376) (lf 139101174472885) (lf 139101174472885)) (node (lf 1153045214564941984) (lf 990890333439754248) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70926889590881) (lf 891789697939456012) (lf 70926889590881) (lf 70926889590881))))) (node (node (node (node (lf 286727) (lf 17249050817) (lf 8781650055176219508748) (lf 286727)) (node (lf 6641602578041397330052) (lf 900827140743299136) (lf 8560280145480326545468) (lf 6641602578041397330052)) (node (lf 12953575611) (lf 8265096200508301541416) (lf 12953575611) (lf 12953575611)) (node (lf 9003074085041039229092) (lf 12013633548) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 81000834017453136196747268) (lf 3375413) (lf 90170288537626) (lf 81000834017453136196747268)) (node (lf 33538124898341) (lf 8264898033328603856920) (lf 8560289170271767347292) (lf 33538124898341)) (node (lf 128106595147913) (lf 8412679162496524402732) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127639725) (lf 135805256138794) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 84628054252200188107210772) (lf 3178857) (lf 103364830920736) (lf 84628054252200188107210772)) (node (lf 864788446912544936) (lf 864785690750451740) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 9076798001593970114710) (lf 9150611983537613340730) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1728691) (lf 6051198663690790535176) (lf 1728691) (lf 1728691))) (node (node (lf 12819112095) (lf 126456924258332) (lf 891802892078989348) (lf 12819112095)) (node (lf 16711622825) (lf 1144052852273938460) (lf 16711622825) (lf 16711622825)) (node (lf 69825364451415) (lf 9150593983432754987092) (lf 69825364451415) (lf 69825364451415)) (node (lf 70926889361469) (lf 7305631306099873546252) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1089541) (lf 3178765) (lf 87970862596116) (lf 1089541)) (node (lf 11745419399) (lf 1144024269602144328) (lf 122060555403356) (lf 11745419399)) (node (lf 96718788228421268288241712) (lf 9371972902526925963304) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 66527500755045) (lf 1112492471986126868) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10134659219) (lf 3375425) (lf 7305757414586021543962) (lf 10134659219)) (node (lf 90671650296583557193433100) (lf 9150449835259330035736) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7315628109) (lf 9372080991117006307372) (lf 7315628109) (lf 7315628109)) (node (lf 16040943847) (lf 1112510066856788028) (lf 16040943847) (lf 16040943847))) (node (node (lf 828750302635262088) (lf 3391859) (lf 8560181050895361425440) (lf 828750302635262088)) (node (lf 103915996881045) (lf 1008905279020367900) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526963769417) (lf 9371900858127027437632) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712114357) (lf 9445453616455050592264) (lf 16712114357) (lf 16712114357))) (node (node (lf 6509830175) (lf 878304193193394216) (lf 1044938474622779434) (lf 6509830175)) (node (lf 35738222026797) (lf 7822320294045380313118) (lf 35738222026797) (lf 35738222026797)) (node (lf 1144037465621446814) (lf 9298185957018279116896) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 139104664527069) (lf 846753699786473484) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1122439) (lf 3244315) (lf 8117414150532183326740) (lf 1122439)) (node (lf 97318121824421) (lf 1035951066443415563) (lf 999907975236354118) (lf 97318121824421)) (node (lf 106115288670369) (lf 7084387488397454164012) (lf 106115288670369) (lf 106115288670369)) (node (lf 15638257865) (lf 1112516661644951578) (lf 15638257865) (lf 15638257865))) (node (node (lf 117108257235091) (lf 3260747) (lf 9445624763136495632410) (lf 117108257235091)) (node (lf 8707709976289488437388) (lf 9150548914451132366872) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1843401) (lf 9372062977818008420398) (lf 1843401) (lf 1843401)) (node (lf 17248919785) (lf 16577839214) (lf 17248919785) (lf 17248919785))) (node (node (lf 33537319477275) (lf 3539325) (lf 8707863089876363362336) (lf 33537319477275)) (node (lf 1564857) (lf 1144019866924613660) (lf 1564857) (lf 1564857)) (node (lf 16846151899) (lf 9372081002112122585152) (lf 16846151899) (lf 16846151899)) (node (lf 66528306077785) (lf 122054918258696) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 123156108132504) (lf 963864884029186092) (lf 1062970465587003434) (lf 123156108132504)) (node (lf 68723570810925) (lf 9297933724652820332584) (lf 68723570810925) (lf 68723570810925)) (node (lf 12987084341976450662432) (lf 806221308240166920) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 9445881521099734106334) (lf 7305757406889440149516) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 92919001325701) (lf 3408169) (lf 1153002877057957908) (lf 92919001325701)) (node (lf 8560081976655523119240) (lf 1144052856904466556) (lf 8781713137456840015942) (lf 8560081976655523119240)) (node (lf 56630687899719) (lf 9371810775139363586092) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449960491) (lf 846775147242684452) (lf 7449960491) (lf 7449960491))) (node (node (lf 10268893331) (lf 3211615) (lf 6936714450018637217824) (lf 10268893331)) (node (lf 4362477615) (lf 1144001175226662940) (lf 4362477615) (lf 4362477615)) (node (lf 121510330785941) (lf 9150485882748046737466) (lf 121510330785941) (lf 121510330785941)) (node (lf 811091) (lf 1153057309057876060) (lf 811091) (lf 811091))) (node (node (lf 51131384569877) (lf 1026927927625547800) (lf 792723700276658212) (lf 51131384569877)) (node (lf 3825639465) (lf 1008923970718318620) (lf 3825639465) (lf 3825639465)) (node (lf 139103053766869) (lf 8486529204579442917448) (lf 139103053766869) (lf 139103053766869)) (node (lf 8389615675) (lf 9445399575458545303564) (lf 8389615675) (lf 8389615675))) (node (node (lf 88255274414894044026257412) (lf 900827139937992756) (lf 999895880608448560) (lf 88255274414894044026257412)) (node (lf 9298023808194401697964) (lf 9150422822457658785832) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15369789603) (lf 1112516660436992008) (lf 15369789603) (lf 15369789603)) (node (lf 14167680482238421467232) (lf 8707754992490189996044) (lf 14167680482238421467232) (lf 14167680482238421467232))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17248821441) (lf 8781713105571002810380) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 1026927930309902400) (lf 120959567364166) (lf 8412526040113556504708)) (node (lf 12819325103) (lf 9371900844932887904296) (lf 12819325103) (lf 12819325103)) (node (lf 1099008067021611172) (lf 135799081992204) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 11745353863) (lf 3506485) (lf 846761396367867930) (lf 11745353863)) (node (lf 59927477723179) (lf 9371702677753190219800) (lf 9445795936206219739228) (lf 59927477723179)) (node (lf 876621) (lf 9150593961442522431532) (lf 876621) (lf 876621)) (node (lf 16980484301) (lf 12013928496) (lf 16980484301) (lf 16980484301))) (node (node (lf 88520954929301) (lf 3195245) (lf 8560136014899087638560) (lf 88520954929301)) (node (lf 1532083) (lf 1008900880973791260) (lf 1532083) (lf 1532083)) (node (lf 48934106603545) (lf 9298194943326812946490) (lf 48934106603545) (lf 48934106603545)) (node (lf 8121131109) (lf 6051225685288554807304) (lf 8121131109) (lf 8121131109))) (node (node (lf 12819095707) (lf 139651063988252) (lf 1071946878650351652) (lf 12819095707)) (node (lf 33539064422427) (lf 9150341752166807830558) (lf 33539064422427) (lf 33539064422427)) (node (lf 105785658228184424664121374) (lf 9298185950421209350228) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 114852675792889672121417788) (lf 8707583855704349605900) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1409392645) (lf 3326221) (lf 9445453623052120358932) (lf 1409392645)) (node (lf 1384489) (lf 1035944475614822484) (lf 140752253354076) (lf 1384489)) (node (lf 96718788228420168508112928) (lf 9298275998224501112872) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 66527500754985) (lf 1062947928283119636) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14161240211) (lf 3522881) (lf 8781496940485470027802) (lf 14161240211)) (node (lf 130304007577765) (lf 7896107267041817853976) (lf 130304007577765) (lf 130304007577765)) (node (lf 1810637) (lf 8486367060699206123566) (lf 1810637) (lf 1810637)) (node (lf 16040911023) (lf 16577511494) (lf 16040911023) (lf 16040911023))) (node (node (lf 85232590831888008332066826) (lf 3424633) (lf 990879885126467616) (lf 85232590831888008332066826)) (node (lf 6936804533563976614036) (lf 954865381221548060) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103971162662587912732344344) (lf 9298122889031309770816) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16443547861) (lf 8117306057544056471560) (lf 16443547861) (lf 16443547861))) (node (node (lf 6509830173) (lf 963877533915988008) (lf 14764703786) (lf 6509830173)) (node (lf 33539064504349) (lf 9150539910550412492830) (lf 33539064504349) (lf 33539064504349)) (node (lf 70925010329693) (lf 9371981940512506298464) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445872513900345131228) (lf 1044912086343565324) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1237127) (lf 3391773) (lf 120956211920916) (lf 1237127)) (node (lf 128104447402121) (lf 1144037459110920203) (lf 1153030364848652358) (lf 128104447402121)) (node (lf 7121298999747529801888) (lf 8264979109117012951084) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15638241481) (lf 16577200160) (lf 15638241481) (lf 15638241481))) (node (node (lf 117110136316053) (lf 3391829) (lf 1062934181703254042) (lf 117110136316053)) (node (lf 11879702695) (lf 9298167903037351002136) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 9298023803242437673012) (lf 14698586323) (lf 14698586323)) (node (lf 17248919729) (lf 1112511167039520838) (lf 17248919729) (lf 17248919729))) (node (node (lf 51129237069845) (lf 3539327) (lf 9445777888822361391136) (lf 51129237069845)) (node (lf 1564851) (lf 1026930672914726940) (lf 1564851) (lf 1564851)) (node (lf 9224371956933029675162) (lf 9150539933640156676168) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 113643749955258445950943288) (lf 140746616209416) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1335331) (lf 1035935128222482476) (lf 11811881008) (lf 1335331)) (node (lf 95509714830349899919622172) (lf 8486285992607378423848) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 123710025212065) (lf 806234502379896840) (lf 123710025212065) (lf 123710025212065)) (node (lf 9408965512754617893054) (lf 108861046964236) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 756688309476966532) (lf 3162411) (lf 9445777882225291624468) (lf 756688309476966532)) (node (lf 32438747504683) (lf 900803493189877784) (lf 1062970465587003480) (lf 32438747504683)) (node (lf 1035945575462789314) (lf 8412616112101741101100) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1126030764565946594) (lf 1112510065246175268) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 10671546515) (lf 3318163) (lf 9445471644047699640352) (lf 10671546515)) (node (lf 4362477609) (lf 837761893560287260) (lf 4362477609) (lf 4362477609)) (node (lf 1098999269653364884) (lf 8486457139288823463994) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007267) (lf 1112518865231642718) (lf 2007267) (lf 2007267))) (node (node (lf 85837127663781805736280076) (lf 1144021517937393688) (lf 103365099356196) (lf 85837127663781805736280076)) (node (lf 4362543129) (lf 1117015860944044060) (lf 4362543129) (lf 4362543129)) (node (lf 1008927827197329612) (lf 9298194951023394340936) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 16980599003) (lf 84671790792716) (lf 16980599003) (lf 16980599003))) (node (node (lf 99517413499043) (lf 1026927929504596020) (lf 8707854091473201627184) (lf 99517413499043)) (node (lf 1135012671898681516) (lf 8265006128515753967656) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 8634112179769926238370) (lf 806229005090111500) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 17249067261) (lf 999876089399148556) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 6493947549655459119124) (lf 1597573)) (node (lf 6912548903) (lf 1144021520621748288) (lf 130855172161606) (lf 6912548903)) (node (lf 17114325167) (lf 8412724196293774934056) (lf 17114325167) (lf 17114325167)) (node (lf 108203214755541699262988326) (lf 1044933529236733964) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1425566) (lf 3391803) (lf 7305703371390492999706) (lf 1425566)) (node (lf 59926672416805) (lf 8412490000317058220056) (lf 8781713150650979549278) (lf 59926672416805)) (node (lf 1679555) (lf 9150611975841031946284) (lf 1679555) (lf 1679555)) (node (lf 9298226494919463764140) (lf 1112510066051481648) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 101715631349909) (lf 3162479) (lf 122056528871456) (lf 101715631349909)) (node (lf 33538661720085) (lf 1135001672419213340) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526426882121) (lf 8265042170506912530496) (lf 66526426882121) (lf 66526426882121)) (node (lf 8389566549) (lf 8117261021547782684680) (lf 8389566549) (lf 8389566549))) (node (node (lf 8191210140627843104918) (lf 878307491057238046) (lf 846773490995822634) (lf 8191210140627843104918)) (node (lf 138001394393243) (lf 7895981169550786134046) (lf 138001394393243) (lf 138001394393243)) (node (lf 123710025162911) (lf 8486511197877514797142) (lf 123710025162911) (lf 123710025162911)) (node (lf 139105067180253) (lf 6493992581253686394892) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 10000343173) (lf 3277077) (lf 9932455956) (lf 10000343173)) (node (lf 57727112224777) (lf 1008923970718318603) (lf 140752387571806) (lf 57727112224777)) (node (lf 106115691323553) (lf 8412499018511429255212) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731139051561) (lf 1112492472388780058) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 46731190542357) (lf 3227975) (lf 122056126218266) (lf 46731190542357)) (node (lf 130304812884133) (lf 9298059816646293913624) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832738445) (lf 9371846805035894243374) (lf 14832738445) (lf 14832738445)) (node (lf 1144045712696983726) (lf 16577691740) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 120409073901723) (lf 3539321) (lf 1071944679627096096) (lf 120409073901723)) (node (lf 9002857884217955877012) (lf 1116994970222805020) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6376104027) (lf 9298167925027583557696) (lf 6376104027) (lf 6376104027)) (node (lf 1040503) (lf 8117360100739585015816) (lf 1040503) (lf 1040503))) (node (node (lf 53330676293657) (lf 1035935127954047016) (lf 15972810794) (lf 53330676293657)) (node (lf 68723570860061) (lf 9298275992726942973982) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010329633) (lf 9150621013826612281444) (lf 70925010329633) (lf 70925010329633)) (node (lf 9445872510601273245884) (lf 96766418878476) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 13356032135) (lf 3408159) (lf 130851816718356) (lf 13356032135)) (node (lf 101716168319113) (lf 1117018065000661092) (lf 8781641079862801956934) (lf 101716168319113)) (node (lf 9445602264933327044768) (lf 7379562415175108132908) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16712016073) (lf 1044933530578911264) (lf 16712016073) (lf 16712016073))) (node (node (lf 954862087250813074) (lf 3277145) (lf 8560280126788628873242) (lf 954862087250813074)) (node (lf 16040583343) (lf 9372062965723380514840) (lf 16040583343) (lf 16040583343)) (node (lf 14698569875) (lf 8265096207105371308084) (lf 14698569875) (lf 14698569875)) (node (lf 1908913) (lf 135804450734168) (lf 1908913) (lf 1908913))) (node (node (lf 18143888187405) (lf 107212584484888) (lf 792723697592254500) (lf 18143888187405)) (node (lf 1564823) (lf 1144024264971190300) (lf 1564823) (lf 1564823)) (node (lf 68725987057693) (lf 8412679177889687191624) (lf 68725987057693) (lf 68725987057693)) (node (lf 136905641238713) (lf 5682263784414951669772) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15235080355) (lf 878300895061114926) (lf 129754184122416) (lf 15235080355)) (node (lf 103916399665325) (lf 8412526037910170271784) (lf 103916399665325) (lf 103916399665325)) (node (lf 17248821469) (lf 12013600776) (lf 17248821469) (lf 17248821469)) (node (lf 70927023841345) (lf 127552744914956) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 900812294652502150) (lf 3309867) (lf 6936696432321592819738) (lf 900812294652502150)) (node (lf 90068884532267570048622602) (lf 1026904284635299864) (lf 1062971565098647640) (lf 90068884532267570048622602)) (node (lf 1646665) (lf 9371846803936382615596) (lf 1646665) (lf 1646665)) (node (lf 13429788191944845590604) (lf 1153019921904435236) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 14429642887) (lf 3490145) (lf 999887084515049504) (lf 14429642887)) (node (lf 11879702701) (lf 1008898681950502940) (lf 11879702701) (lf 11879702701)) (node (lf 1761367) (lf 8265105217603160948794) (lf 1761367) (lf 1761367)) (node (lf 2023651) (lf 1153057309863182440) (lf 2023651) (lf 2023651))) (node (node (lf 10551816850933027127318) (lf 107214866432028) (lf 108862657576996) (lf 10551816850933027127318)) (node (lf 12953526453) (lf 1117018059967332380) (lf 12953526453) (lf 12953526453)) (node (lf 1135030266232471756) (lf 9372081006510169096264) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 17114816699) (lf 8191048000041778364428) (lf 17114816699) (lf 17114816699))) (node (node (lf 125905692598437) (lf 1144021519816441908) (lf 12617187388) (lf 125905692598437)) (node (lf 4362592287) (lf 9371810772940340330536) (lf 4362592287) (lf 4362592287)) (node (lf 107598678076773038304280612) (lf 806234502648332300) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304358969537) (lf 1152998479011446796) (lf 141304358969537) (lf 141304358969537)))))) (node (node (node (node (node (lf 286725) (lf 141304224751841) (lf 9445723834631716569100) (lf 286725)) (node (lf 125906229502117) (lf 1116999922454822970) (lf 130854501072956) (lf 125906229502117)) (node (lf 4228243487) (lf 9298059825442386935848) (lf 4228243487) (lf 4228243487)) (node (lf 130307766132901) (lf 1112485874379390988) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1155085) (lf 3211569) (lf 738675004102967322) (lf 1155085)) (node (lf 33538393350187) (lf 7379454317788934766616) (lf 1071986461069115480) (lf 33538393350187)) (node (lf 1477237858288345096) (lf 9150539918246993887276) (lf 1477237858288345096) (lf 1477237858288345096)) (node (lf 15906726117) (lf 2023466) (lf 15906726117) (lf 15906726117))) (node (node (lf 48930482233353) (lf 3539301) (lf 8117360113933724549152) (lf 48930482233353)) (node (lf 11879686313) (lf 783720896249823260) (lf 11879686313) (lf 11879686313)) (node (lf 1108007568553951382) (lf 9298167921729048674362) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056371) (lf 76974940848136) (lf 2056371) (lf 2056371))) (node (node (lf 105014166282395) (lf 123151745310748) (lf 129753378816036) (lf 105014166282395)) (node (lf 12953526425) (lf 1144040757645852700) (lf 12953526425) (lf 12953526425)) (node (lf 53332690001951) (lf 9371909876321398472788) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889607277) (lf 6493974566855176880140) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 1597587) (lf 3383707) (lf 9445426601454356086804) (lf 1597587)) (node (lf 15503532199) (lf 1035937878545055816) (lf 15838576728) (lf 15503532199)) (node (lf 70922862567457) (lf 8486529186987256873000) (lf 70922862567457) (lf 70922862567457)) (node (lf 9076870068535266164902) (lf 1153019920293822476) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3288604681) (lf 3277117) (lf 8707655920994969059354) (lf 3288604681)) (node (lf 59927477723173) (lf 7379562404179991855128) (lf 59927477723173) (lf 59927477723173)) (node (lf 1925339) (lf 9371981911925203976236) (lf 1925339) (lf 1925339)) (node (lf 13503584176538449985582) (lf 1112518862144634928) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 828750302635278484) (lf 3309935) (lf 891800693055733792) (lf 828750302635278484)) (node (lf 103916265447589) (lf 837768490630152220) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287332377) (lf 8265096213702441074752) (lf 53332287332377) (lf 53332287332377)) (node (lf 16980582645) (lf 6936696422425988169736) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214846489) (lf 1144021518340046878) (lf 12616957994) (lf 2214846489)) (node (lf 1126004372998078618) (lf 7822257243650597011486) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1144037465621479638) (lf 9298194958719975735382) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141304224653533) (lf 8707601870102859120652) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 738671712145571973) (lf 3522841) (lf 8191147083631627206676) (lf 738671712145571973)) (node (lf 89464347826474012186542088) (lf 1135024766928781398) (lf 140753327095916) (lf 89464347826474012186542088)) (node (lf 106115557105825) (lf 9150395803058917769260) (lf 106115557105825) (lf 106115557105825)) (node (lf 15638257893) (lf 1112510064575086618) (lf 15638257893) (lf 15638257893))) (node (node (lf 83418980840616371656237074) (lf 3162443) (lf 891797394520850458) (lf 83418980840616371656237074)) (node (lf 1062946280693858444) (lf 9150539907251877609496) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101173961) (lf 9371972905825460846638) (lf 15101173961) (lf 15101173961)) (node (lf 2105583) (lf 15839158380) (lf 2105583) (lf 2105583))) (node (node (lf 981886983952621714) (lf 3416479) (lf 8781641058972081029152) (lf 981886983952621714)) (node (lf 516119) (lf 1008911876090232860) (lf 516119) (lf 516119)) (node (lf 16846135515) (lf 9371981922920320254016) (lf 16846135515) (lf 16846135515)) (node (lf 2023655) (lf 108860778528776) (lf 2023655) (lf 2023655))) (node (node (lf 123708011454623) (lf 878300894926897196) (lf 122052099637290) (lf 123708011454623)) (node (lf 68723839311917) (lf 8412490009113151242280) (lf 68723839311917) (lf 68723839311917)) (node (lf 12987084341976450695256) (lf 9298276032309361573990) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 115457138711704186634616894) (lf 8560081960708442816524) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 79791760605869319544422404) (lf 3227941) (lf 9445624759837960749076) (lf 79791760605869319544422404)) (node (lf 128105521160329) (lf 1144040762276560998) (lf 8707908146763358076998) (lf 128105521160329)) (node (lf 1728707) (lf 8486367059599694495788) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 98417296883748) (lf 1925227) (lf 1925227))) (node (node (lf 2080579607) (lf 3293533) (lf 9445777885523826507802) (lf 2080579607)) (node (lf 3288719405) (lf 1008893184392282140) (lf 3288719405) (lf 3288719405)) (node (lf 102762974726248130400632852) (lf 8265006138411358617658) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958515) (lf 135805658841176) (lf 958515) (lf 958515))) (node (node (lf 51131384602653) (lf 954870333587488792) (lf 1062939679261016100) (lf 51131384602653)) (node (lf 9076653869361316282518) (lf 1117009263874179100) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105181121531399715324264476) (lf 9150593976835685220424) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 1153058410315186360) (lf 666609716570521612) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 55528894308389) (lf 1135014320159031342) (lf 8707755012281399296048) (lf 55528894308389)) (node (lf 139101174472877) (lf 8264979106917989695528) (lf 139101174472877) (lf 139101174472877)) (node (lf 6913040483) (lf 1112510063367127048) (lf 6913040483) (lf 6913040483)) (node (lf 70926889590849) (lf 8117459182130410602508) (lf 70926889590849) (lf 70926889590849))))) (node (node (node (node (lf 286739) (lf 17249018081) (lf 8707908114877520871436) (lf 286739)) (node (lf 8412526040113757855906) (lf 954870336271843392) (lf 8781641074365243818044) (lf 8412526040113757855906)) (node (lf 12953575599) (lf 8412670153098246389800) (lf 12953575599) (lf 12953575599)) (node (lf 1062977070778040484) (lf 16577036300) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 13691363460) (lf 3391797) (lf 8191093043734633545754) (lf 13691363460)) (node (lf 24741897609229) (lf 8412471985918548705304) (lf 8781650099156684619868) (lf 24741897609229)) (node (lf 15638012041) (lf 9371909854331165917228) (lf 15638012041) (lf 15638012041)) (node (lf 16980484325) (lf 129754385449002) (lf 16980484325) (lf 16980484325))) (node (node (lf 84628054252196339615170568) (lf 3228009) (lf 7305757417884556427296) (lf 84628054252196339615170568)) (node (lf 434227) (lf 900814488306286620) (lf 434227) (lf 434227)) (node (lf 53332287348821) (lf 9298185936127558189114) (lf 53332287348821) (lf 53332287348821)) (node (lf 9224480056518695862450) (lf 6493920521460625080328) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14966595743) (lf 136347495456796) (lf 8191246171619522560036) (lf 14966595743)) (node (lf 16711622809) (lf 6862945487022662680606) (lf 16711622809) (lf 16711622809)) (node (lf 69825364418591) (lf 9298167936022699835476) (lf 69825364418591) (lf 69825364418591)) (node (lf 68726792364093) (lf 720652912099065868) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 872488965) (lf 3195149) (lf 720657310145576980) (lf 872488965)) (node (lf 15503581351) (lf 963886881576763476) (lf 127558113624156) (lf 15503581351)) (node (lf 96718788228421268288241696) (lf 9150620980841263448104) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 57731273498697) (lf 12013699092) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10403094675) (lf 3408193) (lf 846761398247063578) (lf 10403094675)) (node (lf 90673421238059478307602444) (lf 9298023787849274884120) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6241755149) (lf 8264979110216524578862) (lf 6241755149) (lf 6241755149)) (node (lf 17114718443) (lf 1044938479656304700) (lf 17114718443) (lf 17114718443))) (node (node (lf 1269787) (lf 3252619) (lf 8707755003485306273824) (lf 1269787)) (node (lf 134702859460773) (lf 1135006070465789980) (lf 134702859460773) (lf 134702859460773)) (node (lf 53332287234073) (lf 8265105220901695832128) (lf 53332287234073) (lf 53332287234073)) (node (lf 16980549861) (lf 6493992579054663139336) (lf 16980549861) (lf 16980549861))) (node (node (lf 2214830105) (lf 878307491728326696) (lf 1062952873400696874) (lf 2214830105)) (node (lf 35738222026781) (lf 9371846796239801221150) (lf 35738222026781) (lf 35738222026781)) (node (lf 1144036915530088606) (lf 9371972933313251541088) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 139104664527037) (lf 9395585036) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 10134560903) (lf 3277083) (lf 8560136008302017871892) (lf 10134560903)) (node (lf 92919941079177) (lf 1035951072684589152) (lf 1044943972181147718) (lf 92919941079177)) (node (lf 141300197695665) (lf 7379535393577343860780) (lf 141300197695665) (lf 141300197695665)) (node (lf 15638257833) (lf 1062947928685772826) (lf 15638257833) (lf 15638257833))) (node (node (lf 117110136283283) (lf 3293515) (lf 990876586591584282) (lf 117110136283283)) (node (lf 1433647) (lf 8412724187497681911832) (lf 1433647) (lf 1433647)) (node (lf 15034056904) (lf 7084387492795500675124) (lf 15034056904) (lf 15034056904)) (node (lf 1941737) (lf 17181335680) (lf 1941737) (lf 1941737))) (node (node (lf 51129505521691) (lf 3359103) (lf 8781650066171335786528) (lf 51129505521691)) (node (lf 1515687) (lf 954873077803057180) (lf 1515687) (lf 1515687)) (node (lf 14967070875) (lf 7896161336625625464904) (lf 14967070875) (lf 14967070875)) (node (lf 70926621024345) (lf 127552476479496) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 123158188531870) (lf 963877534184423468) (lf 103365904662576) (lf 123158188531870)) (node (lf 68723570810909) (lf 9371720700947792756776) (lf 68723570810909) (lf 68723570810909)) (node (lf 12987084341976316444704) (lf 806229004821676040) (lf 12987084341976316444704) (lf 12987084341976316444704)) (node (lf 9445881521099734106302) (lf 846753701665669132) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 110511187370117) (lf 3424553) (lf 8560280123490093989908) (lf 110511187370117)) (node (lf 8560118005452542083208) (lf 756688302966538264) (lf 9445804931310846591046) (lf 8560118005452542083208)) (node (lf 98531217821735768226848834) (lf 7822320301741961707564) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040960235) (lf 12013830180) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671562903) (lf 3244383) (lf 90170691190816) (lf 10671562903)) (node (lf 35737416605737) (lf 774711497837576220) (lf 35737416605737) (lf 35737416605737)) (node (lf 134705007206549) (lf 9371846811632964010042) (lf 134705007206549) (lf 134705007206549)) (node (lf 111830139851395718072385586) (lf 1044957171353976926) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 51131384569869) (lf 1035935126880305176) (lf 8117360116132747804708) (lf 51131384569869)) (node (lf 3825639449) (lf 1144031961552699420) (lf 3825639449) (lf 3825639449)) (node (lf 139103322218709) (lf 9150611991234194735176) (lf 139103322218709) (lf 139103322218709)) (node (lf 8523833403) (lf 5903651734897633214476) (lf 8523833403) (lf 8523833403))) (node (node (lf 95119098552483) (lf 954870335466537012) (lf 1044931877553242160) (lf 95119098552483)) (node (lf 1135012671898730676) (lf 9297996775047603634216) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 15772475619) (lf 1062947927477813256) (lf 15772475619) (lf 15772475619)) (node (lf 14167680482238421270592) (lf 8781541968785162420236) (lf 14167680482238421270592) (lf 14167680482238421270592))))) (node (node (node (node (lf 1106053) (lf 9482770506747171569856) (lf 9445795892225754628108) (lf 1106053)) (node (lf 8412526040113757855876) (lf 1035935129564659776) (lf 122059079008326) (lf 8412526040113757855876)) (node (lf 12819325087) (lf 8265105207707556298792) (lf 12819325087) (lf 12819325087)) (node (lf 1892455) (lf 990890333708189708) (lf 1892455) (lf 1892455))) (node (node (lf 11678236806) (lf 3522869) (lf 10335109146) (lf 11678236806)) (node (lf 59926403964941) (lf 7084324427007554584600) (lf 9445804943405474496604) (lf 59926403964941)) (node (lf 745539) (lf 9298167914032467279916) (lf 745539) (lf 745539)) (node (lf 16980484269) (lf 16577331248) (lf 16980484269) (lf 16980484269))) (node (node (lf 84122774184073) (lf 3260781) (lf 108862389141536) (lf 84122774184073)) (node (lf 1466531) (lf 1026915279751708700) (lf 1466531) (lf 1466531)) (node (lf 53332287348809) (lf 9298276008120105762874) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121131093) (lf 6493947543058389352456) (lf 8121131093) (lf 8121131093))) (node (node (lf 14966579355) (lf 878294296917508126) (lf 8707854084876131860516) (lf 14966579355)) (node (lf 94905178124558541550665770) (lf 9297915704756752678942) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 105785658228184424395685918) (lf 9298194957620464107604) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 114852675792886373586534460) (lf 8781370831999322030092) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 2483134469) (lf 3408145) (lf 6493992585651732906004) (lf 2483134469)) (node (lf 26940786663433) (lf 1117009268907638868) (lf 127558247841886) (lf 26940786663433)) (node (lf 106115691421873) (lf 9372062974519473537064) (lf 106115691421873) (lf 106115691421873)) (node (lf 57731273269289) (lf 1112518860265586708) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 7748434236364146507923) (lf 3547567) (lf 108861986488346) (lf 7748434236364146507923)) (node (lf 103915728511117) (lf 8265042148516679974936) (lf 103915728511117) (lf 103915728511117)) (node (lf 1941709) (lf 9150449847353957941294) (lf 1941709) (lf 1941709)) (node (lf 17114718383) (lf 1466456) (lf 17114718383) (lf 17114718383))) (node (node (lf 85232590957989897477251082) (lf 3449251) (lf 999887084515426336) (lf 85232590957989897477251082)) (node (lf 9002857885867424759972) (lf 1008908577555300380) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103972048137830297584074776) (lf 8412724209487914467392) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16443547829) (lf 792708304429465608) (lf 16443547829) (lf 16443547829))) (node (node (lf 53330676293661) (lf 1008898681950724136) (lf 14898937898) (lf 53330676293661)) (node (lf 68723570860085) (lf 9298113863140357341214) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690051105) (lf 9298276029010826690656) (lf 53332690051105) (lf 53332690051105)) (node (lf 9445872513900345131196) (lf 1071933684510441484) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1368199) (lf 3490077) (lf 122055723565076) (lf 1368199)) (node (lf 101716705222821) (lf 1144037459110920259) (lf 8191345269503022563398) (lf 101716705222821)) (node (lf 9445602264933595545776) (lf 8412553061706957799468) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15638241449) (lf 98417028825120) (lf 15638241449) (lf 15638241449))) (node (node (lf 117110136283269) (lf 3490133) (lf 1071941381092212762) (lf 117110136283269)) (node (lf 12819243183) (lf 9371954879332323426328) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 7822320306140008218676) (lf 14295916691) (lf 14295916691)) (node (lf 1941681) (lf 1044943977214443590) (lf 1941681) (lf 1941681))) (node (node (lf 33537051025421) (lf 3178881) (lf 8781713116566119088160) (lf 33537051025421)) (node (lf 1466535) (lf 1035937872303685660) (lf 1466535) (lf 1466535)) (node (lf 1810525) (lf 9298113886230101524552) (lf 1810525) (lf 1810525)) (node (lf 113643749955258445950812216) (lf 1044909887320686600) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 2885984291) (lf 1116999921515298860) (lf 120958090969136) (lf 2885984291)) (node (lf 106115557187765) (lf 9150368779262130241576) (lf 106115557187765) (lf 106115557187765)) (node (lf 17248821471) (lf 98415417835528) (lf 17248821471) (lf 17248821471)) (node (lf 2105473) (lf 9395961868) (lf 2105473) (lf 2105473)))) (node (node (node (lf 900803497552822404) (lf 3195179) (lf 9445795896623801139220) (lf 900803497552822404)) (node (lf 32438613270563) (lf 954846689523630104) (lf 1071977664975962200) (lf 32438613270563)) (node (lf 963880284776317062) (lf 8486403088396713525292) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1941613) (lf 1112516662316040228) (lf 1941613) (lf 1941613))) (node (node (lf 14429642899) (lf 3342687) (lf 10737762336) (lf 14429642899)) (node (lf 11215908654132681343016) (lf 900812289282998300) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 134154714497172) (lf 9150539925943575281722) (lf 134154714497172) (lf 134154714497172)) (node (lf 2007251) (lf 1112519964743286878) (lf 2007251) (lf 2007251))) (node (node (lf 85837127663781805736230924) (lf 107213658325020) (lf 8117414159328276348964) (lf 85837127663781805736230924)) (node (lf 8120705081) (lf 1135030259721961500) (lf 8120705081) (lf 8120705081)) (node (lf 1135030266232520916) (lf 9371981927318366765128) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16980598971) (lf 7305604284502109274124) (lf 16980598971) (lf 16980598971))) (node (node (lf 125906229436579) (lf 1035935128759353396) (lf 8781641067768174051376) (lf 125906229436579)) (node (lf 1564735) (lf 8412580081105698816040) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 1112473779751305228) (lf 1876069) (lf 1876069)) (node (lf 141304359002337) (lf 1044912086343942156) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1204359) (lf 3326211) (lf 6936669407425293664276) (lf 1204359)) (node (lf 6912598055) (lf 954873085252239432) (lf 140750776959046) (lf 6912598055)) (node (lf 17114325151) (lf 8486511172588747358248) (lf 17114325151) (lf 17114325151)) (node (lf 131407277777095) (lf 1112516660705427468) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11678236806) (lf 3440955) (lf 792718202718519322) (lf 11678236806)) (node (lf 33538393350157) (lf 9150359763266782461976) (lf 9445804944504986124382) (lf 33538393350157)) (node (lf 1794253) (lf 9298185928430976794668) (lf 1794253) (lf 1794253)) (node (lf 1957999) (lf 1112511165563125808) (lf 1957999) (lf 1957999))) (node (node (lf 101715094446217) (lf 3211631) (lf 127554087092256) (lf 101715094446217)) (node (lf 93089501971846011145191444) (lf 1144008871808172060) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48934106505241) (lf 8486403099391829803072) (lf 48934106505241) (lf 48934106505241)) (node (lf 8389566517) (lf 8559982879317617229832) (lf 8389566517) (lf 8389566517))) (node (node (lf 1318945) (lf 954870333990141982) (lf 11811553322) (lf 1318945)) (node (lf 855787295844221082) (lf 8264916051025648255006) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202833862815) (lf 9150593984532266614870) (lf 140202833862815) (lf 140202833862815)) (node (lf 139105067180221) (lf 6936714439023520940044) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 11074084997) (lf 3326229) (lf 96766955749396) (lf 11074084997)) (node (lf 57727649128457) (lf 1008923977362178134) (lf 129757942218856) (lf 57727649128457)) (node (lf 141300197744817) (lf 9150368781461153497132) (lf 141300197744817) (lf 141300197744817)) (node (lf 66527500509225) (lf 12013748250) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 46732801155093) (lf 3260743) (lf 127553684439066) (lf 46732801155093)) (node (lf 130303739076749) (lf 9371846792941266337816) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906480269) (lf 9150539919346505515054) (lf 15906480269) (lf 15906480269)) (node (lf 1958125) (lf 14899634270) (lf 1958125) (lf 1958125))) (node (node (lf 102265185853586) (lf 3187075) (lf 1153009474127724576) (lf 102265185853586)) (node (lf 516153) (lf 1135009369000722460) (lf 516153) (lf 516153)) (node (lf 6241869851) (lf 9371954901322555981888) (lf 6241869851) (lf 6241869851)) (node (lf 974951) (lf 8707655911099364409352) (lf 974951) (lf 974951))) (node (node (lf 6510092321) (lf 1116999921246863400) (lf 17180917802) (lf 6510092321)) (node (lf 35738221977645) (lf 9372062969021915398174) (lf 35738221977645) (lf 35738221977645)) (node (lf 70925010313305) (lf 9298194966416557129828) (lf 70925010313305) (lf 70925010313305)) (node (lf 2089087) (lf 7305703363693911605260) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1122313) (lf 3440927) (lf 140747421515796) (lf 1122313)) (node (lf 128105521160357) (lf 1135032463510175844) (lf 9445723866517553774662) (lf 128105521160357)) (node (lf 9445602263833815416992) (lf 7822284272944942678060) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16712016041) (lf 1112516662047604768) (lf 16712016041) (lf 16712016041))) (node (node (lf 7822230218758660702340) (lf 3178845) (lf 8560289133987883630618) (lf 7822230218758660702340)) (node (lf 1071961176731410598) (lf 9372080980121890029592) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8043744303020015894674) (lf 8412724202890844700724) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2105521) (lf 135804584968280) (lf 2105521) (lf 2105521))) (node (node (lf 33537319477269) (lf 878294296514854936) (lf 846766893926006820) (lf 33537319477269)) (node (lf 2023615) (lf 963886874261880860) (lf 2023615) (lf 2023615)) (node (lf 68725718556701) (lf 8486466154184659615816) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153058410315284712) (lf 5903624713299868942348) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1017911383462019235) (lf 878307492130979886) (lf 130853695766576) (lf 1017911383462019235)) (node (lf 139100906021045) (lf 9297969753449839362088) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101304993) (lf 16577003528) (lf 15101304993) (lf 15101304993)) (node (lf 70927023808609) (lf 129751768203276) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 900812294652502148) (lf 3326251) (lf 87971265249306) (lf 900812294652502148)) (node (lf 90068884532266470469812234) (lf 1116976278524887064) (lf 1071978764487606360) (lf 90068884532266470469812234)) (node (lf 57730333745223) (lf 7896161321232462676012) (lf 57730333745223) (lf 57730333745223)) (node (lf 13429788191944845590572) (lf 98418102239274) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1253401) (lf 3514795) (lf 1071944679626719264) (lf 1253401)) (node (lf 106114751783081) (lf 1026913080728420380) (lf 106114751783081) (lf 106114751783081)) (node (lf 52232775721031) (lf 9150548933142830039098) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023635) (lf 1153051258992459884) (lf 2023635) (lf 2023635))) (node (node (lf 86441664369572614550798358) (lf 107215269134364) (lf 11006574628) (lf 86441664369572614550798358)) (node (lf 12416622761) (lf 1135032458745249820) (lf 12416622761) (lf 12416622761)) (node (lf 1826911) (lf 8265105231896812109908) (lf 1826911) (lf 1826911)) (node (lf 16846250171) (lf 8559982881516640485388) (lf 16846250171) (lf 16846250171))) (node (node (lf 99517145063557) (lf 878307492936286266) (lf 120958896275516) (lf 99517145063557)) (node (lf 8523358271) (lf 7822320299542938452008) (lf 8523358271) (lf 8523358271)) (node (lf 13134568226422340206628) (lf 1112479277309526028) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 17249067233) (lf 8191345237617185357836) (lf 17249067233) (lf 17249067233)))))) (node (node (node (node (node (lf 548869) (lf 141304224751809) (lf 8560289126291302236172) (lf 548869)) (node (lf 125905692565637) (lf 1135014320964337722) (lf 140750105870396) (lf 125905692565637)) (node (lf 8523341871) (lf 9371846801737359360040) (lf 8523341871) (lf 8523341871)) (node (lf 134706081079461) (lf 846775145632071692) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 3020136461) (lf 3309873) (lf 6493992588950267789338) (lf 3020136461)) (node (lf 26941055131661) (lf 7822176175558769311768) (lf 1153051255569743960) (lf 26941055131661)) (node (lf 15638012103) (lf 9298113870836938735660) (lf 15638012103) (lf 15638012103)) (node (lf 16980484331) (lf 135804584968234) (lf 16980484331) (lf 16980484331))) (node (node (lf 84626873552489231146975240) (lf 3359079) (lf 8191147090228696973344) (lf 84626873552489231146975240)) (node (lf 12953460909) (lf 810742494416699420) (lf 12953460909) (lf 12953460909)) (node (lf 1108003719927611542) (lf 9371954898024021098554) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1859795) (lf 8117197971152999383048) (lf 1859795) (lf 1859795))) (node (node (lf 122606352326811) (lf 123158389325852) (lf 130852890460196) (lf 122606352326811)) (node (lf 16711688377) (lf 1135043453861691420) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701903) (lf 8412724220483030745172) (lf 69825498701903) (lf 69825498701903)) (node (lf 70926889492573) (lf 6936696424625011425292) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1597603) (lf 3178761) (lf 6493974571253223391252) (lf 1597603)) (node (lf 11745419427) (lf 1117002671837872200) (lf 15972810840) (lf 11745419427)) (node (lf 70922862469153) (lf 9150611973642008690728) (lf 70922862469153) (lf 70922862469153)) (node (lf 9076870067985174806694) (lf 1112485874916261908) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 149536802701320) (lf 3309885) (lf 8781442897289941483546) (lf 149536802701320)) (node (lf 59926403915789) (lf 7822284261949826400280) (lf 59926403915789) (lf 59926403915789)) (node (lf 128657491853506) (lf 9298276000423524368428) (lf 128657491853506) (lf 128657491853506)) (node (lf 13503584176538181550126) (lf 16577429564) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 828746454143238280) (lf 3342703) (lf 8117459193125526880288) (lf 828746454143238280)) (node (lf 103916265447573) (lf 864790088797028380) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526426865737) (lf 9150539929242110165056) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712114405) (lf 87970057289736) (lf 16712114405) (lf 16712114405))) (node (node (lf 35736342749209) (lf 878296496611885096) (lf 103359999082538) (lf 35736342749209)) (node (lf 1548349) (lf 8264979101420431556638) (lf 1548349) (lf 1548349)) (node (lf 1008928926708973726) (lf 9371981935014948159574) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 141304224653501) (lf 9445471633052583362572) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1105927) (lf 3162395) (lf 103364025614356) (lf 1105927)) (node (lf 89464347826477860678582280) (lf 1144031961552699403) (lf 140753461313646) (lf 89464347826477860678582280)) (node (lf 141300197728433) (lf 9297969755648862617644) (lf 141300197728433) (lf 141300197728433)) (node (lf 136904835916005) (lf 1112511164086730778) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 83418980840616371656237060) (lf 3195211) (lf 8191246166121964421146) (lf 83418980840616371656237060)) (node (lf 1062952877965025420) (lf 8265105198911463276568) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1679561) (lf 9150620984139798331438) (lf 1679561) (lf 1679561)) (node (lf 17248936113) (lf 16577822828) (lf 17248936113) (lf 17248936113))) (node (node (lf 18143888236565) (lf 3441021) (lf 9445723845626832846880) (lf 18143888236565)) (node (lf 93696104730989123072213014) (lf 1116998268757737500) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832853147) (lf 9298276011418640646208) (lf 14832853147) (lf 14832853147)) (node (lf 2023639) (lf 9127526408) (lf 2023639) (lf 2023639))) (node (node (lf 123708011454617) (lf 878307491996762156) (lf 129749620555818) (lf 123708011454617)) (node (lf 68723839311901) (lf 8486276985408123666472) (lf 68723839311901) (lf 68723839311901)) (node (lf 106390194929471084095537184) (lf 9372063008604333998182) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 141304358756543) (lf 8707655913298387664908) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 92919001325703) (lf 3326245) (lf 990873288056700948) (lf 92919001325703)) (node (lf 6789194545579406164104) (lf 1135043458626453624) (lf 8781695123058330501190) (lf 6789194545579406164104)) (node (lf 1859779) (lf 9150449846254446313516) (lf 1859779) (lf 1859779)) (node (lf 7449976939) (lf 806241101328810020) (lf 7449976939) (lf 7449976939))) (node (node (lf 5838675991) (lf 3342685) (lf 9445804907121590779930) (lf 5838675991)) (node (lf 35737416622121) (lf 1116979577059786780) (lf 35737416622121) (lf 35737416622121)) (node (lf 12544308436063486623764) (lf 9298023806540972556346) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1007715) (lf 1112511168515915868) (lf 1007715) (lf 1007715))) (node (node (lf 33537050976269) (lf 963877532842246168) (lf 6936768495413189017636) (lf 33537050976269)) (node (lf 1515577) (lf 1135023662652096540) (lf 1515577) (lf 1515577)) (node (lf 123709890978005) (lf 9298167929425630068808) (lf 123709890978005) (lf 123709890978005)) (node (lf 2056315) (lf 8117234002149041668108) (lf 2056315) (lf 2056315))) (node (node (lf 55528894341157) (lf 878304193998700596) (lf 8781541988576371720240) (lf 55528894341157)) (node (lf 139100905971885) (lf 8412553059507934543912) (lf 139100905971885) (lf 139100905971885)) (node (lf 15504023779) (lf 1112511162878771208) (lf 15504023779) (lf 15504023779)) (node (lf 70926889394241) (lf 8191246158425383026700) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 548883) (lf 17249018049) (lf 8781695091172493295628) (lf 548883)) (node (lf 8412490009117514285188) (lf 963877535526600768) (lf 8781695117560772362300) (lf 8412490009117514285188)) (node (lf 12953575583) (lf 9150539916047970631720) (lf 12953575583) (lf 12953575583)) (node (lf 1099005867797004452) (lf 891811141905858572) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 112161729912964) (lf 3424565) (lf 8781388854094412939290) (lf 112161729912964)) (node (lf 59926403964965) (lf 9150341748868272947224) (lf 9445732885811436437596) (lf 59926403964965)) (node (lf 127556839325832) (lf 8412724198492798189612) (lf 127556839325832) (lf 127556839325832)) (node (lf 15906676941) (lf 140754065293354) (lf 15906676941) (lf 15906676941))) (node (node (lf 84628054252200188107210760) (lf 3309929) (lf 846764696781946912) (lf 84628054252200188107210760)) (node (lf 483379) (lf 954857684640038940) (lf 483379) (lf 483379)) (node (lf 48934106603593) (lf 9371972912422530613306) (lf 48934106603593) (lf 48934106603593)) (node (lf 2007157) (lf 6936642379230459625480) (lf 2007157) (lf 2007157))) (node (node (lf 122608365609119) (lf 136352529055772) (lf 999889283538681892) (lf 122608365609119)) (node (lf 9150449853405299277976) (lf 7822176178857304195102) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105785658228184424664186958) (lf 9371954912317672259668) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 114852675792889672658419772) (lf 8117288045344570212364) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1409359877) (lf 3260685) (lf 8117288049742616723476) (lf 1409359877)) (node (lf 15503515783) (lf 1008922877850550356) (lf 129757136912476) (lf 15503515783)) (node (lf 96718788228421268288176160) (lf 9298194933431208296488) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 57731273498665) (lf 16577101844) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14161191059) (lf 3440961) (lf 8117414153830718210074) (lf 14161191059)) (node (lf 103915728511141) (lf 9371810764144247308312) (lf 103915728511141) (lf 103915728511141)) (node (lf 7315496973) (lf 9150422825756193669166) (lf 7315496973) (lf 7315496973)) (node (lf 16040943791) (lf 1112516663926652988) (lf 16040943791) (lf 16040943791))) (node (node (lf 32437673631771) (lf 3375481) (lf 8781541979780278698016) (lf 32437673631771)) (node (lf 134702859460757) (lf 864793387331960860) (lf 134702859460757) (lf 134702859460757)) (node (lf 66526963769369) (lf 8486466149786613104704) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980549845) (lf 6936714436824497684488) (lf 16980549845) (lf 16980549845))) (node (node (lf 35736342732825) (lf 900827139132686376) (lf 13288128554) (lf 35736342732825)) (node (lf 68723839311931) (lf 7896161313535881281566) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843297) (lf 9150621011627589025888) (lf 1843297) (lf 1843297)) (node (lf 139104664395965) (lf 76971719868428) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 11208302727) (lf 3293467) (lf 108861583835156) (lf 11208302727)) (node (lf 128104447402149) (lf 1117015865977405536) (lf 1062958370959065158) (lf 128104447402149)) (node (lf 141300197695649) (lf 7822257251347178405932) (lf 141300197695649) (lf 141300197695649)) (node (lf 136904835915945) (lf 1112479278651703328) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 99516071190661) (lf 3342667) (lf 999883785980543002) (lf 99516071190661)) (node (lf 61026184060971) (lf 8486511163792654336024) (lf 61026184060971) (lf 61026184060971)) (node (lf 5839167571) (lf 9297996781644673400884) (lf 5839167571) (lf 5839167571)) (node (lf 15906709681) (lf 17181892736) (lf 15906709681) (lf 15906709681))) (node (node (lf 15944730714125) (lf 3383707) (lf 8707908125872637149216) (lf 15944730714125)) (node (lf 1515671) (lf 963880277192015900) (lf 1515671) (lf 1515671)) (node (lf 14698569883) (lf 8265096218100487585864) (lf 14698569883) (lf 14698569883)) (node (lf 66527500640313) (lf 129751499767816) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1008911880453079192) (lf 1008913530458210348) (lf 8707709976285125509168) (lf 1008911880453079192)) (node (lf 68723570745373) (lf 8264925063722461151272) (lf 68723570745373) (lf 68723570745373)) (node (lf 15101321437) (lf 1112473779482869768) (lf 15101321437) (lf 15101321437)) (node (lf 9445881521099733975230) (lf 8117414146134136815628) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 110512261111941) (lf 3457321) (lf 9445723839029763080212) (lf 110512261111941)) (node (lf 8560118009301034123400) (lf 774702701744455704) (lf 999920069864292440) (lf 8560118009301034123400)) (node (lf 98530627489893313900199942) (lf 7896107278036934131756) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726115) (lf 16577232932) (lf 15906726115) (lf 15906726115))) (node (node (lf 10268893319) (lf 3277151) (lf 8117306070738196004896) (lf 10268893319)) (node (lf 3288703017) (lf 783718697226534940) (lf 3288703017) (lf 3288703017)) (node (lf 134155184283858) (lf 8265096210403906191418) (lf 134155184283858) (lf 134155184283858)) (node (lf 2023669) (lf 1112516666208354398) (lf 2023669) (lf 2023669))) (node (node (lf 85835946946058649289785356) (lf 1116999920173121560) (lf 8707655926492527198244) (lf 85835946946058649289785356)) (node (lf 8120639541) (lf 1026943867054456860) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218701) (lf 9371972920119112007752) (lf 139103322218701) (lf 139103322218701)) (node (lf 17114833147) (lf 6051225687487578062860) (lf 17114833147) (lf 17114833147))) (node (node (lf 99517145063587) (lf 963877534721294388) (lf 1062946276331159600) (lf 99517145063587)) (node (lf 1135012671898730668) (lf 9371783751342576058408) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 15504007331) (lf 1071955126732570632) (lf 15504007331) (lf 15504007331)) (node (lf 14167680481138641207360) (lf 9445624755439914237964) (lf 14167680481138641207360) (lf 14167680481138641207360))))) (node (node (node (node (lf 1204357) (lf 3195139) (lf 9445804899425009385484) (lf 1204357)) (node (lf 1368103) (lf 1116999922857476160) (lf 127556637229126) (lf 1368103)) (node (lf 17114325179) (lf 9150548923247225389096) (lf 17114325179) (lf 17114325179)) (node (lf 61029942616135) (lf 1112510063635562508) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1294470) (lf 3359031) (lf 6936768489915630878746) (lf 1294470)) (node (lf 33538393350181) (lf 7822194189957278826520) (lf 8707908159957497610334) (lf 33538393350181)) (node (lf 876635) (lf 9371954890327439704108) (lf 876635) (lf 876635)) (node (lf 15906480301) (lf 1112497971423395888) (lf 15906480301) (lf 15906480301))) (node (node (lf 88520954929289) (lf 3309933) (lf 10738139168) (lf 88520954929289)) (node (lf 1466515) (lf 1035922479140667420) (lf 1466515) (lf 1466515)) (node (lf 66526963769431) (lf 9372062984415078187066) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121131061) (lf 6936669400828223897608) (lf 8121131061) (lf 8121131061))) (node (node (lf 14966579351) (lf 878296495940796446) (lf 9445732855025110859812) (lf 14966579351)) (node (lf 94905178124558541550665754) (lf 7379472335485979164702) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025195679) (lf 9298276022413756923988) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304224768221) (lf 9445453618654073847820) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 2483200005) (lf 3178773) (lf 6936714443421567451156) (lf 2483200005)) (node (lf 26940786647049) (lf 1135023667417153620) (lf 129757271130206) (lf 26940786647049)) (node (lf 106115691421857) (lf 9372080988917983051816) (lf 106115691421857) (lf 106115691421857)) (node (lf 66527500738633) (lf 135800021139482) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1220629) (lf 3162439) (lf 10335485978) (lf 1220629)) (node (lf 130304007577741) (lf 8486403077401597247512) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679501) (lf 9371810776238875213870) (lf 1679501) (lf 1679501)) (node (lf 131407411994799) (lf 2023512) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 85232590957988797898440714) (lf 3473785) (lf 1044923081460219936) (lf 85232590957988797898440714)) (node (lf 9002857885867424759956) (lf 1026922976333217820) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103972048137830297449857048) (lf 8486511185782886891584) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16443416757) (lf 9127149576) (lf 16443416757) (lf 16443416757))) (node (node (lf 4362346521) (lf 1008913530189774888) (lf 15570108458) (lf 4362346521)) (node (lf 33539064438813) (lf 8412724190796216795166) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010329689) (lf 9372063005305799114848) (lf 70925010329689) (lf 70925010329689)) (node (lf 9445872513900345000124) (lf 1152998479011069964) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1630343) (lf 3522845) (lf 127553281785876) (lf 1630343)) (node (lf 97318121808009) (lf 1144037463741677664) (lf 8560280150977884684358) (lf 97318121808009)) (node (lf 9445602264933595545760) (lf 9150422824656682041388) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 136904835899593) (lf 135800424169504) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 810731505810817156) (lf 3359063) (lf 1153006175592841242) (lf 810731505810817156)) (node (lf 16040468655) (lf 9150611964845915668504) (lf 16040468655) (lf 16040468655)) (node (lf 14698602707) (lf 9371846808334429126708) (lf 14698602707) (lf 14698602707)) (node (lf 2105577) (lf 1062958375723958342) (lf 2105577) (lf 2105577))) (node (node (lf 51129237069837) (lf 3211649) (lf 9445795903220870905888) (lf 51129237069837)) (node (lf 1466519) (lf 1117002666804314140) (lf 1466519) (lf 1466519)) (node (lf 68725987057749) (lf 9371900862525073948744) (lf 68725987057749) (lf 68725987057749)) (node (lf 113643491687329514818043960) (lf 8560280116893024223240) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 11208532131) (lf 1135014320024813612) (lf 122057602613296) (lf 11208532131)) (node (lf 106115557187757) (lf 6862999535715749363752) (lf 106115557187757) (lf 106115557187757)) (node (lf 15101321377) (lf 846775145363636232) (lf 15101321377) (lf 15101321377)) (node (lf 70927023841401) (lf 120955675049996) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 900812293645844612) (lf 3244331) (lf 9445804903823055896596) (lf 900812293645844612)) (node (lf 90067113590792198824411146) (lf 963853888912588824) (lf 1153042459476590680) (lf 90067113590792198824411146)) (node (lf 1035937878814244998) (lf 9150485875051465343020) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 68726792478765) (lf 1062947929356861476) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10671546503) (lf 3375457) (lf 891800691847544864) (lf 10671546503)) (node (lf 97318524526761) (lf 954855485616750620) (lf 97318524526761) (lf 97318524526761)) (node (lf 1098999269653364884) (lf 9298113878533520130106) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007219) (lf 1062977067421630568) (lf 2007219) (lf 2007219))) (node (node (lf 1302559) (lf 107213926793244) (lf 8560136017098110894116) (lf 1302559)) (node (lf 8120639529) (lf 1144037459110920220) (lf 8120639529) (lf 8120639529)) (node (lf 1135030266232520908) (lf 9298276015816687157320) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 17114816747) (lf 693631314334793740) (lf 17114816747) (lf 17114816747))) (node (node (lf 99517413531813) (lf 1116999922052169780) (lf 8781713125362212110384) (lf 99517413531813)) (node (lf 4362592315) (lf 9150449844055423057960) (lf 4362592315) (lf 4362592315)) (node (lf 59930430971941) (lf 806232303625043980) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304359002305) (lf 1062926485121859596) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 84672327663636) (lf 1335431)) (node (lf 11342766243) (lf 963880284506996808) (lf 14764703832) (lf 11342766243)) (node (lf 1581121) (lf 9150593959243499175976) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266394310) (lf 1062947927746248716) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 2214699017) (lf 3506491) (lf 8117360110635189665818) (lf 2214699017)) (node (lf 59927477755949) (lf 9297933715856727310360) (lf 59927477755949) (lf 59927477755949)) (node (lf 1925325) (lf 9371972904725949218860) (lf 1925325) (lf 1925325)) (node (lf 69826438291503) (lf 1044933531652653104) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 101715631349897) (lf 3244399) (lf 129753110380576) (lf 101715631349897)) (node (lf 93091568025198314593337380) (lf 1026916379263352860) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526426882073) (lf 9150485886046581620800) (lf 66526426882073) (lf 66526426882073)) (node (lf 7852564565) (lf 8707556831907562078216) (lf 7852564565) (lf 7852564565))) (node (node (lf 18144022470681) (lf 1035935127282958366) (lf 96762929217578) (lf 18144022470681)) (node (lf 1126004373065261234) (lf 9150359766565317345310) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 122610245099679) (lf 9298167937122211463254) (lf 122610245099679) (lf 122610245099679)) (node (lf 139105067049149) (lf 90169349013516) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 10000375941) (lf 3408153) (lf 7305703368091958116372) (lf 10000375941)) (node (lf 89462576903014139050622984) (lf 1026938375871692886) (lf 130857453863016) (lf 89462576903014139050622984)) (node (lf 141300197744801) (lf 6862999537914772619308) (lf 141300197744801) (lf 141300197744801)) (node (lf 13282196222757368004680) (lf 16577151002) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 46732801187861) (lf 3293511) (lf 129752707727386) (lf 46732801187861)) (node (lf 130304812884109) (lf 7896161310237346398232) (lf 130304812884109) (lf 130304812884109)) (node (lf 6375989319) (lf 8412724199592309817390) (lf 6375989319) (lf 6375989319)) (node (lf 16040960177) (lf 16577708126) (lf 16040960177) (lf 16040960177))) (node (node (lf 119857371898002) (lf 3219847) (lf 8191345248612301635616) (lf 119857371898002)) (node (lf 466983) (lf 1144016568389681180) (lf 466983) (lf 466983)) (node (lf 6376087579) (lf 9298185939426093072448) (lf 6376087579) (lf 6376087579)) (node (lf 974935) (lf 103363220307976) (lf 974935) (lf 974935))) (node (node (lf 87046201075363972919820312) (lf 1135014319756378152) (lf 108857557303338) (lf 87046201075363972919820312)) (node (lf 35738221977629) (lf 7084324435803647606824) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332555800609) (lf 9371981942711529554020) (lf 53332555800609) (lf 53332555800609)) (node (lf 70927023726687) (lf 792710506137124876) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 2751668233) (lf 3178785) (lf 891794095985967124) (lf 2751668233)) (node (lf 128104447385737) (lf 1144039662764933220) (lf 8560289158177139441734) (lf 128104447385737)) (node (lf 1597507) (lf 7896071249239915102252) (lf 1597507) (lf 1597507)) (node (lf 15638012073) (lf 1062947929088426016) (lf 15638012073) (lf 15638012073))) (node (node (lf 954862087049461892) (lf 3195229) (lf 8781650062872800903194) (lf 954862087049461892)) (node (lf 1450033) (lf 837756396002066460) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 9298167918430513791028) (lf 1744981) (lf 1744981)) (node (lf 1153052362330144944) (lf 127555362160728) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 51129505521685) (lf 878300893584719896) (lf 11006197796) (lf 51129505521685)) (node (lf 1368215) (lf 1008922871206674460) (lf 1368215) (lf 1368215)) (node (lf 105181121531399715726983244) (lf 9150548940839411433544) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 9445854497302812360888) (lf 6493920523659648335884) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1351717) (lf 1008913530592428078) (lf 140749300564016) (lf 1351717)) (node (lf 139100906021037) (lf 7084387486198430908456) (lf 139100906021037) (lf 139100906021037)) (node (lf 141302345474209) (lf 891811141637423112) (lf 141302345474209) (lf 141302345474209)) (node (lf 70927023808577) (lf 130851279847436) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 106507) (lf 3457325) (lf 8117288053041151606810) (lf 106507)) (node (lf 90068884532267569981440010) (lf 7822131139562495524888) (lf 1062977062656868440) (lf 90068884532267569981440010)) (node (lf 48933166964745) (lf 8265096202707324796972) (lf 48933166964745) (lf 48933166964745)) (node (lf 13429720636300764741676) (lf 135801497583658) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 18143619751945) (lf 3375461) (lf 1153009474127347744) (lf 18143619751945)) (node (lf 11879702697) (lf 1035920280117379100) (lf 11879702697) (lf 11879702697)) (node (lf 52232641470535) (lf 8412724206189379584058) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023603) (lf 1153057310265835630) (lf 2023603) (lf 2023603))) (node (node (lf 10551960982613844549658) (lf 109964249595932) (lf 120957285662756) (lf 10551960982613844549658)) (node (lf 12416622745) (lf 1144039658134208540) (lf 12416622745) (lf 12416622745)) (node (lf 53332690034775) (lf 8412679184486756958292) (lf 53332690034775) (lf 53332690034775)) (node (lf 16846119099) (lf 8781343810401557757964) (lf 16846119099) (lf 16846119099))) (node (node (lf 125906229469349) (lf 954870335869190202) (lf 122058407919676) (lf 125906229469349)) (node (lf 4228341807) (lf 8412616109902717845544) (lf 4228341807) (lf 4228341807)) (node (lf 13134604255219359170596) (lf 98415686270988) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 17249067201) (lf 8560280119092047478796) (lf 17249067201) (lf 17249067201)))))))
set_option maxRecDepth 524288 in
private def p38040 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e463a39390a7ff16943a380f90a0d20e64968838a7fb00cc7e948f9926623e29f0c34d05b94f369e685a7012e13449f053fb927a217a9d1c04b01314cf62a093a2926b1d1c49a48d3a67a234a9fcc4b30bba13329fbc025094d4fd601e811f04b601f29f9c6af094d4fc63ba839ea7df119c38653ed87260f4a5eecbed07522f729f5c38508a521ce1e98873127a228a9f4c5b30ac54f9e08c8074a7cb010416153e3922a0f4c452c923114920ce4548832910721cc49e8882910b221446fc93f11bd4f860298506a7bf4f3c9eec015012d4f6e2a085a8a7b31cbc3da53d782ca158a9eac0ad26314f4e0258096a7a302b42a6813ea79f12ec04653cd8e8e1d0c2d653cb893a4f263a387430b494f1e1aa87090c412136491884c8f331e643d1870ca78b17dc8be53c3807a01ca9e0c681277f4eb447253bd89364eee18b831500514ee695d8680922f23cc48b8680a76f4ec404e488791e6221a9dad2af08ed4ece03b8075071204929d8c18903160d929d7c21b0c314b1e2578033258e022a9d6c8f3122d4eae25285a6a7531ab425353a781ea1412412c743082e20923e7c7430f9d0e76189839ca74b3e140ab9104a747174c2bb48cf919e12629d0c5dd0aed0e7620a839c8ec31d043b044f98e8213e29b6c7410cb64c023b2c7410ec925369b6894c922724fc48952d58e824b529cfc38d25a90e5e187812f072d4e761878396a737253c4a653998e820e2c3af539786b6116a9cac13327274af441544f98cc213e29c8c0f9126b134428348b3916622d44a5488f926a223a9c7c0bd064122664a78898a71b055c80f538b8caa4d429c4c64d270f08943115385915a10a2446d02b1ec6052480f481f903e22341905383a6aa0c82998c74107164cc299fc0b9267e0c829c0c7410cb21d7a9bfc74126614df6396868d0f654d5e39c836f26ad4dee3a0838b0e4a19743af53798cba4d023dbc7030f6d4d6e396935aa6ef0e0c208830908a94dd60698572a6e70fe4214489582d63de2411c82311290c861868320a6e3251446953618432018c9b0536f86220f8c1bd8731066d4db64a7892ea6c30ddc39c936090df24a4437536b86261dec1d253698d2a1ee29b3c8af126724d44995359877a4d629b2c72d0f6d4d8e410893886770c4419d5361848e1d5c9afc86f125224da787c05f1e1d40760a4901ca6bb1a543da535b8d1a1ed29acc3770e720c3438b81e126af1d5c18f9355912e24c29a9c1531ed94d46396868d0c124d3e38087b2a69b40740ab904aa6971cc43db5349904622ca9a3d0db1ffe05248a053458bce1822420c93510814d0e02f810ea6831d0439583810ebd4cfe99d810aa67b251441f533b912e20fa99cc5e70c454cde4568897928a2232412c77b0f9d0d1e4128897068d21b649a886c920f253c4835335845a1acc3125333908224d445753318e4a1d7a80cc16320314cbe3828364a65b1cd419c484382ae052481748219042210a995c7750f654ca618987430ef61c3219ac31106690ce61888338a64f476c3c391d4a64b4c948d182a71f514c96146828f1f8d466e154919a872b0c3c1ca515ba2de3e6c14a915aa64712bc14a86690d01235e4a788d6a6431dbc3e64a97953a148c54b531f81e2049a98ec1d7046120ee491883aa637134427a53198a8e04fa3ddc313073e1be41b2433386220cca3dcc7bb0de21ee298bc7410e4e4bb2978c31307394b263a093168c270fe42188347259222aa306c74125e117be3a282290bde188222ec6f10e0613ca095c60d0de6184a091c12b069e048a22cc45d069611625fbcbfb17e61f745fb531787161ca43b153159916145c64753138e661822988cc610fbe325a987c38904dd4c3602092b8921f4c0c093444d870a0704094443d889a10f41b2481b9036243a985c2bd097a01040475309870609bc983c35908a94c1625d9303807e0232980c3870ec94bfe60f874115164bcc60f447788c611da97ec74109f30e2c3b244f189e21bd427c52fb8de21c0c27752f98562023a97bc389062e03ac9574271844a1892135c26b069a09c2976c38b0ec52b5e56b8ad90cf22a72562d2ed158a2b2c2868ad0a5eb034c27a52f3871a1d92978c38d0ec5303e9778c17183e143460752efa5de30542888c0aa5df145c2918c08a5db2afc563851115812afe28b8523157d4bae11685e70c414ba6393875ca5cf20b449f8884a5cb025c04c807700ea03e420c8389255d09e60418278a5c724f443952e18ac64b7e41788e39246238a43dc81b10f54b7633684a6a5b7046406b4875927e21d296cc54d094d4b5e33582cf04f14b563928760a5a7098c03b52d1871209a2967c38508b522de49e88b6a59b19a433f52cb868e222c964c94f112d4b1e418881b122e19fa962c25700ed4b0e439893d10554b0612f8076a56310743b792b0a57f045c1b252bd927a211a95dc91711e620c295cc4b7011d21964968864a56f0d041a2842c91f723f447d52b587ee0c3c13983ab07294ace2678500a5631d0c2ce87f50f9d4abe3a2822506c9080620b877b074107c60f8820100514ab61c480f10a0e049c028807108ed4aae1168626a553089431052a58a4614bc28b92a4a54f0da418681e7077a0c7a952cac31afe4a8e0788504a5430fdc1fc8caea53f016423c46198bca18620fcc1ed03f200a23a8c7390ea1) (ReplayFast.packedGroup 6 0x533e0bc94cd8a7e04caa65c66b04f14ebe26093aea86b064ca1a54c9882e1dec1cf54c7823a5102a62c01f0421530e02d8364a98302a406154bf8cce19fa96cc66d25b152f61bf8128a97712f415b8090a97300f403b54b79072212aa4ac72b292952d627e94a69abb185c6ae54b3870609a2a58c1ef005152be06b873701b152b60c693d2a95750e49d893d2a953185423c54a78982185c23654a58ce219bc38654a381ae036439b8334a943061c09f549f91762382a4ec4fd08dd526e31b8b00a933231c47554978e0e1412a4ac3810ec1510e011820e81c3510c19b40db81c2005c06d454f8a9e1c32a49c7ab28531e6ca1994290e1952460c192d6a91f104c454548d829e51b2a45c8eb0b21522620b877b0fa5521e2f38620a90b025c0298364a907134428254818d9e183a13ac275026d51fe29f947d919e214409952bf823e4afaa31c53b28c551ee2c8947991de22f2413c8b7104d51de02082b1257151d60548153026551ce3bf83a0a8e30d94a37c0f301ee00a2a36c0a9026551ae25d8090a8d300fc95c5467803a01d2a32c1d504f1518e2d88560a8c319a40ea881d119d234646888e0a8bb517413c545fa88201caa2ec87d119d516e44d88aca8b31dfc04d82d5073d515e0eb802892a722844a9545582d200cc04554538d02125c2b1544f8bce182aa12c043289d505649286a2a7e34af429e8133001e20629e3c0a9026d4ebe30b8470a72b11c49abc6a325eb249445f52e5807a095c03952d7815a04fa963c2d701314ace29f8928a55b044c08d8364957f0b5c04d48b391661e424acc0570139187630e8476929f09441308364928b015c04b494380964b9249fc1bd282924f603f92c6925b1344956492980664e52491c29f2849246e38b9356921b1cf49d74843829e210a47ec73725e922d62978abe84ef020c13b427d810609f230cc73d0c31186e39e861a84ff020c13f427b810609ea39fc08325ad140639f85008f8b1cfc95947558e721d523acc7390eb11d4e39c87528eaf1ce43ab473b8e761f123e1c73b0f8504c60408130826f020409b4135810204d2236c46108d911c6230847082670204099431d861a0c7218fc30d063d0c8e186832288df1184237408b80fe022a454c31327e1228645a88a090e322d44384857916a215a422c8b510892076454881c90fb22a443e48679152219a428c8a910a120f6454883c918f24fc4634817927e205a431c93f10c5235647e88d490ab23f442a49039252240a43fc92910fd230e49488c28ddb251437644b1928a12c2480c945128523ce4a289009137251444d4853928a214a42cc94f10b123a64798958914f23cc45348db9246236a46cc92d1219234649688d8917724b445d4819927a2062466c93d1235232e49e88e889632344258449991961262464c8c90931231e4638498918b233424c4819918a1262009c8190025205e40b8012903b207400953a7811a127409f539f8e824e7a9b6c80f26d94e1e3a29386a7131d149c4538189b24e9a990c74326414dee1c59380a66b1d1499a53398e8a4ce29bbc7ff26ed4ba63a092e8a6031d0498052ed8e824bb2975c74525d509c63a2827088f3118c23c447388c611ca94fc463253d1f2e3a187ca874b0c4c1d243a386260e8a3e9c7430fa51f363a187cc89bb119426e47638e821d8a3afc7410ebd1d763a0875c8fa31d0c3e840b5862e02d219bc311066d188e3a28622a5571d1495546278e8a189a30fc7450c3d4a9e39092a6a5531d1495446218e8a1882312c7450c4911d623184748be7119c2f941dd862a0772951c7472545140e3a385028a171d1c28545058e8e1412284c7470a111bfe37f93c6a62f200c9bd46598cb24c5aa28c6a50b26248649088ef924623ba9cac07f029e02a49ca808aa89f0d9408d832901ad50ce2a29432a88b0464a0c826104a24ec4a2281c8a89b13f424c846f118e24fc45c544b85a60d92492c8f31249512603f8669052a4b1aa23c7bf0d4951169d8843b05fa0d940298094a887010c1075441809a013c1b2543f8c2e18faa1ec4bb206f00e40464829915220a203ec033006a40da03dc07b002a01f2a1dc78d0ac5085612e8364841b085400c820ca873015416c8098a86f0df406b44d389a6154aa1ac19106c950ce2a1870ca86309941b2542f90f6213a424c93f10913ff62a681951ff941ee83d8f871ee205347e7507ba0f605240b190aea0f744440ab907aa84b0a84a12482d927e20b2754cea91d560d92a16c1fb04d550ae3c38d3aa85311942535427a3fa1e1c903542585123eaa100c3130401508e5088a1b0fba285a86cc5410ae53ff69fd813e9ef743647fe81591ef543660aa816d21b150863bc87cea83f1e34340541d986630843ee8c36a837123c2665419809600ec03954179fe61d3480343a1862610541d04f6d9eda05840a581651ef13db6a0b816d02b23db2a0bcf8f02aa41fa979c74125e533961c98ce4a82b06e455787dd1555504e2e08562a7e7025c04d802127e50e7e189839e8a0f1d1c2328506a823108c1e9540f8a9250363a38506911322a4444540b839a072c1c28454a80b0054a025409870a01ca495c25b023a01ca376c92b0dd9501e00f820ea80b007c10553fb803a025a5a1c51f1685211e42393fb037d4ece07693b2a8070084253444d81da1132a00c22105b9)) (q (ReplayFast.packedGroup 6 0xccab08c32b0415583e02b861cabc319acaf0560d8c0e180c3865451812e02640bb82cd28a1582e1b78322ac131e3433393b8ac0f0dfc0698126ac0b086c30d542580860cac1088023062a075ca12461b8bca186ab01c3e50f714fde2a8839b27ed580625a87b10bba1a6c2bb86070c0650caaffc20f041a0764196870cabfb12f415f8090abf7012c9d993d2a8f711fc02484fd28f611baafcc53d029a04caafbc1650b6a14ec255943aabeb05dca9655f3897212943438578abe3012423855ef8b9e1332af6c40d05b957ae26895e981f21412af3c64525d557960c18944aa1f12742664d6daa1e022a1a0c18d128904461b68d6c821304441a08108abc70dbc3aa54c3896e40da02cc059298557863df86a09a4f349c29385211a71577e2918d1a9a4f34942958d26a6bf09049af8756abbb170c2db914a89cb133c27255dbaa720c8aaecc05708e9115e1c28456abaf03c4a0655d586b60d2c09453f7a7ee050aae9c0152989574620a839eab9f010c06e95cd80460842ae5c5dd0ae5572632f826aab8f1ec43d78608ab8b14a438a8754ab8715b439787b2ab831674adfc41d0fa156f623b940cab7703440658028aa53141445a4f0387860f241db8ccc987f30fcadc8b0707522c2a03ec07d2a523c0aadccc3f075a0ecc6205393855256e28d1c0a9006604dc9c9808a98970c448d195bb188e0eec5834c3f961230fc1df8c4aab77468c1da83b31635468e189831118b230fc1e68b08a2df0a4414e919b23453ee6189831122dd3ea68cd8fb905263ea28aec2a7052a4572adcc29105464592adbd5b718d2311c1d48c58ab6f56dc62583b5188156de1d783c1187d466e14a919aab6b40f40a890989597034c56555b382ee0732ad8c47f242d56be22481cc8d0703bc07580288cfb19f42498682ab5b1acc23b55ab8f5215d28b7c4490f520fb28b3c5f71fb5357e418808a9ab703d40144d5989fa17dc6ad4acb8e6e0ce255cc2a9054e459a55acab5239e0a8c8b74ab5853a0a648bc4ab381e600a2296c52d15662b2c55a851715712b2e28f85191ac92ace2968d59156614bc6af452dab5614b4563852b159514b6298852d1b3956ae28a851b0a3a2b423e2c5830f8956a69cd88f6840f081c095461385ce086430955078e2e541aad3c8991281569602180d6ab4702ac06b4ac58bee39b245acac5116a568c28c85131b15568e6c085251b3922d629488b50a3e35f2ad0c4af1d89567e0ca93d2ab3b055c29e8132aa1f4b7c2b0457b8106543a2bac575093a15eaacdc4b7011903de07b80ed00e9566627e85b11af953fe01c94feab2f050ca9b813eab2b1efc2c95593856a0242ac8c84f10f609eaac7c66b095e0a54352808b106720cc493558d871209b29dcc4af2772022aa3ac53d28e9562e2709462ab1320ac0455587897e13f4a7455858236112c0e855838f7e2ddaac0c183012d55fe1a68126aafb060c9e9557baaf602529d0c4b90f624e82abdc2d3257d55e625b9302aaef0c9c06b55758cd209f2a7fc4bd29fd4b1e02592c6aae7086c3178244aae3082c107865126814bb633092ecaadf1c4c3a8556d8d6655ae1168620aad315340a0556780524eec1138364aacb1dc43b984a68d1f1a3c3298608880f101c3e15563802a007c109556185b6557e0c5809aaabb0b3c13d555b897615ca3fac76f0fea1ecaaacc7170ead555e3b6939caaab1c6c2ae8790aaa7015c04c55518e360dcc1e0938eaa9f1fcc20d86b526414d8e38a852902164d8c3aa554d8fb60ff4216554b87f610b29d4d3a90f99552637786fd09e9551e29187549adb02f40854d6b8d2615bc3dc4bff9ad6300c600862b17fd35ae6b686390c6635aa6b6cd710c5e35b2aa2c7e506ea1d549b3842caa871dbc3e753e98a764fa2aa0c541094d549623095248c83190440d88beaa7f10743e9553d9032244434052f980824be2a9dd3ab0b4a10743e6553990de2242a80d50125ad54de20a88a8aa6b00fc047553382ae14f42b0455f8932238c2af4187830e4b5aa50c54d294154c60c68096aa5f1c1c339552d859a026aa95c1870399205e0ea8816aa5300b40178f60aa4f040c0614919815214f4a30486790ce2462a92d3af0cce2322a91c5410b4954860ea81e8aa3f14f4463547f815251faa88c18d0b5117462e88576a7a306549e854158e6a5442462d41511895476a4c8590aa370b3ca8cc0810cd2233c428887d2a11545ea259515832e025aa84d5090265544e3348818919322ec4645511840a0cd2a87c669118d54360cc93d2aa1719a413c494380a2250aa84c00d04f115963c385c10ac9541e1b78752aa0b02a4a6755038ef6105c3e65501882a050aa7fc2b7011d11ce02d862108e520f641e88cea9fb238c24c54fb9092522a9d9d3b300e953e645d884aa9e7012ca25894f29e553de0c88193129e53d61b294f3823a5062a78c0f90a1150c61299430a9df53942b054ed8e5a182aa75c4c31031537602594dd29c1250e23a894308ed53a60a4853f02f2164447588ed109222ec099800908dd512e04b944b0131539e1bf8336a9cb20f447342d985b20b6c1b254e389d65292a70c04b25c9537e0cb819906c9537604b8099023a0454a25c4192895536e01e804b2589136626c940ca9b302b40a154d7894e050c3be839ea9ab15042b854d383ea00a2a68c34b0335) (q (ReplayFast.packedGroup 6 0x3f740518287223e55f4a5694ab257e062485f923716224fd491285090e9a16dc27e8c891b3a0b1427c93c2a7eb243c7a794ad246e55f485f853f0096133403a84a92c312c4691b91b908da476c7ee82872432243c7a784cb0bba4fd491792250a120b140ab84fd1621593648794c31e9d592e27c92f300e51fb6211878b0fd9592603a865f00e5589e0ea873e921f11b48ed890f2c4d591e22483eeac8b1ebc38653e18a824f82b21c057005159062bb8573094e1ebc3cf84eb27dd58f6192825d04154f862e785a8983b0104b1e490fa7c2447c60e890f2c7f0104acd4c1d8bba307235dc4a30d7558f615c808e983b12dc60e963b80820232b0bc4232c2d5576335955ca7c311b405291da983b307448784bb0999243e23691db121e4f82b17c057128a11d40bb84fb0b21243e9178c1d08da476c8c2823700ba12dc266930320b213c4912810309c2243c23f8483243248f402b894508ee070c3268a86921f2ac45fe8389121e0d7c13353b78bae133260ecc1d08da0174ae4918523b64edcb13c0a11fb94ede23691db276e4f86052911ea76f131c98190592c4e11b48ed823700ba4edc263930320b216bc912962f248a1b5c2478945030642fc0e88a6d0892054490153b7a44a131c236805d276e58bc92286d7091e554c4a2841903124f84487562f8b6e16f491b922f2c3f06349ef53b7a44a1b143609245091e16dc1a09236983b11b402e95c91ac6476c8c28237014a028488f8fdd096e132c9818c1b276e2a2cacd80150132025c0c48c1d083255fc16e4c1d8d661b1460e86c1247a18ac97f561d86fe0cca9dbc4b72606589c82c52e589124b92975c70703ba00a2972d553128a106402b846d23b63b14763847508ee250c07c86b3045a00e41b28fdd25d601ec13292a90e0e14140c692e4a5d711b48ed8ec51d8e4afc972c0a3223d35ce33581d5051a1a8cb1b82789acb014403b453389c214ca6b1c653025534d616b95529a3b0a041854c01a3723f741489202950b52bc27780d888db587c36d86dd0d9248f42368f4f25ca34d460082fb05aa58bc68e85d7223e2a1404f8fdc950b48947a7911f020a51dc95c9185007e08ec0918a849a3b48f492292250e9a490c91b87d10f7e301c6bc805f25e62af2600cd3525ca11b47a786c90dba1b6c91e961f2c5e3004183809b038a4baa600d63f2486491491e84690c2e026404d80552b8218946008d1d1aea017c3ed87df156e35cc6b8838d26fd34d6972846d1e9e1b2492186dd248a1b6c91e961f1aca4edc90c84810982185caf888bf124a206c6b1830b1a6a58ec32186a104761ef43df9185246e0ac47ee84cd093a027c2d4818d223d358e16693350d4e34743f08d62a76f4b942368f4f0d92490c36e9245099a12dc2598fdd245e015c8dc866b013e447c1a0923709861efc9db853b28a13596972846d1e9e1b7492286db247a1334259922f244a4c04241874d0b7a3592a03c015280d52e600f85ef08ed4b9636e92450db648f4a5c92e4a5d7587488f4d35a48648f490c86172be222fc49284c12c761a843ee87df17e634dc31c861f0bce34d2972c4cb08da3d3c36492430dba491436d923d2c3e4b9430b9219244a590417d963d1fba027c88f834105aa48dc3e892eb0f7e16dc56a805f184558f691e94772c7a08ec8c256418db648f4364924325ca185cb1fd55324314b96265847b08da3d3c36492430db648f436e961f25ca3f74a3b91850476190c48588b72be24864b1e82fb2aa558f695c963d007e4162af8c4c12be158f6922922502064bfc2de946b245d4b96265847b08da3d3c36492430dba491436d923d2c3e4b9404c9553002a007c0238055243218949d784c1117e249440d86430c7e08ec2fa91850422083c9a083071a8246e433586a0a5cb132c23d846d1e9e1b2492186db247a1b74b0f82cd05f60b548dc866b26ae486491292e526824ba43ae820d0de64614ab6823b051a2f1a972d24325ca49129abc4c126ae57c2975cf4f24864914912848f25e64b9604f911f068248dc3e887bf0b6e36da236c6c924861b7492286db247a587c7628ec72c6a4e8c16682fb2c363f748dc866b25d611ec244922524321d34260804b27a61a8c48e891f10ea22ec46c847108da18fc00584fd0bea09e491b828d032e4614a2592e506fe0832975c6db247a1b7492292eb29731d3491252ebac3e46e49d182fb0db61b2436e922500f6586c7ee923d248658d497992eb1ae231dc99a828d00a252e48c252ebac363f7491e847d2432014403b8477007a4bac8c2828d193618ec5e44d419a821f846d7563b8cd646e2b1cc6a32c6f21f449356358c2a185c90c9633891258c60288476ac47179c30f561fac461b6c91e961f1e9e58be2419224ac5b0a348dc561f9d8e3b14b0f911f04a30bfc128562b9fba58a625b8090ac4f040c9125623ac4648bc36492430dba491436d923d2c3e447c17f80992aa6026c0c68047243205dc91b93af09824edc29d87bf117a23bc2c956238db6587c88f830905fe588cb134827904e0192b13d3f92c4b554c2475623ac4201c49fc56218bba0742b0fc30505fe58769d18f4f013e3f7404c80152571586e01c92b8a76f16cc36e924484a3012c1308251276d586601d892920b1585e3c583d2ac2b11140e84181909e21ec13e40b18162060409f561386fa) (ReplayFast.packedGroup 6 0x5cd627e9722ae67002ca4e573181da0d92b8ec0f32e395cbe334828f28c95cb608a819aae57104c16e5729807a012c0cb9728925700f4025892b28695c7e335971eae5324ac1b25727853e507ab92c19527f60512afbd38100514b3614492cca8db051ca3645618a7a1582a9ec6672a794f8e14f878927c61a022b0c14d0ac1093ea7e95f6842b093c10a572382f214fc2c85721abee1e349e0551d8a7616d4a8e570381025c0ab5bc9452d6e554ab8fc2cf0d455c7620a813903355c6e2a394d8a0ff012c01e93baa033012c02b848e9087210c80c815b02d241fa80cc8432032408aa69c20929a5510e00b9442ae330c4418a8212ae2f4aac2438620a03b05840ad901cae2b4b7c045551580a65452b89c53d02ae158ab88c16122815c3e195970d888a0fcab85c05528955c2616a809aae0f015c4a2818928955c163a287472be7015c23c5419897257cc34d5141a28205b40b49028a28344440b3902ea0630b540c58094956701bc03d494382325062131d14102d240c2130c06f2aa60b54169894508c6012c01d811528324eec08e94f32dae1d1423c406faaa60b544a292c70096098c130894300de11dc23a86ff01f24aba4a1c26104c6554c16a82d3128a118c963804b2776250cb6b84790e8a17bc55954cb83aa532ab81c53f10315c0610695632dff0bfc04c54eb8a7619aca7556e184aa5b82a8bc04b2a2d5bf618b831302855bee07980ed2b495be60ca8096adef185c3df84fd1b4d5bd60c193fb26315bce12d8072ade302b4021832b01bd5bbe2a8854eaddb012c9f356eb893a5ba6252869a8a6f1d3429b56e7831a026ab72c61726ad5b8e00d802704155b86192820cadbf102c45456dd8e6a0cd2b6dc6f10e02183ab6cd6d708f152169d89484adaf1d1c07c8364adab4ab40e456d389721ec499e54478986511a559c04b129e01bc5594d5f90f6357a0f5c86503d5045608a9418ada303b4092560986560832af0c2a92c11184e1b88612a9d312fca7453f181024fc29e6c94527991e3e38c878ea8f712fca3d55b989865782781cf032b71468e0a791a2a6c70de49b1492d8e8e24b2969c48d25a55a4e1b79692ad0b1c64b4252e58bb24b92ad8c4832b611f1628687c4a2df0e9c8b74ab985422ae28cdc2a123354576154915caa8f1c54aa3491b861a246ab5ec4bd2d795a562079694acfb0dbcb3e566b87fa59aab2ec4032cb958163179604ac171c5cb0555ab8bbe56aaac9c4bb2b2535ae4048d6aaab30dbcaac55578806555aa2ac4ad28a92436317890cacf70f8cb3d4805900a4e7a565c37f15955b3e0788934a7031d1c9c0537b8e4e4deab66c91d0d490386070820cad97118c25356c980a2122496256c78a8e15dab62c53b0b215b0e33386a2ab2b16ccaca56c18e6a1822b37c03d2cdd584624493f89077010cb0840139076004ab5fc5470af106161cc818502795af615f808ead7716e427e84bf0b214f9e01d93e6a58b00f496256b9a7a64e8cb5bc41905b94b0601e92c0ad6b181410756b3871a1d82b58c18b28615abe4328876ad5b130c46256ab819200a22b4c569094d5aa629d8562ad4f129c9f7c46527dd5a962a384b72b36005c00d93190326535aa82c1472a092a8e05f8aa2a983051ca6056a38e521d72b50c4610a7612fc40c569f890254920c3c54d030d51ce09d9472ad3b1344281569b838601d2b4cc53b29d55a5e24093aead2b070422b548f87be523a3e1c4030eda0e544a987c2ad2759f49aa9506a7bb4f74acd5457815a04f202dc46300b6515aa4ec4bf29395a460788124ad1f1ae4253568d8ed61e42b41c721064141ee39083b12d053db67b6907aad171cdc06994e68f1f0f1433c878ead131c4c31c968786ee1d4ab42c3cb2d07079c18f55c586f25712b2cc4032cb15a06073810aa5db1ca4976567f8e3a0c8240fc717103d4bf632e92fcacfb1c5c18f567b86f659e63988334acef201c1c392d4aceb0a9c1478facace714f449456718a5e578e38b95e2acdf095c1074fb78e4a1d727d3cfb7202a0a3c7d3566d88361f42b35c7db2cd31da439d566787da599620983a4a66f10a499b831e88bb1174ae14919806e2462b31c28f1f4109de97192bd04f609dc24b800d026d46461468295232155163889544acc3106caa1565f8f5215dab2ec76d0e75596e1be873503fe0ce2b2cc76d0b121cea30ec4870c3959563959654acaf0e0419b565587021d8ab29c3810e560cd2b28c7010c11593e2658076ac9b0a54b1ac4af01153dde0a98f76ac33118c23295d6a74f060c9fd93a6a767106403a807701ee4ecc08e822106c94fd6394860ca5cb1f1c0c785a8a17f1a9c490858e88db4bcc97e807a85b7243c7a7846d23b63b1476382db248659347ee80a3223e4b940258097274655f4a56921902ee062485f9237098214fcb0c905900760464039964900ea09c4110923d27ea4ec4b1a92250a1222f41c584fd11de2b242c8852f1b4558664878f4f08da476cb268fdd0146447cabe90bf295a48dc29f804b012e05dc0a7948d10964af445d88dd27ea4fe491784ad2b1648929fac46d23b659347ee80a3223e243c7a794ad246e4b9490c82db248611ec2469225296a48f29e1c22504d12c461af82dc85b71b1492286c1247a243c7a7846d23b63b1476392e5009650e404b93a3243205dc16d91b92c9a)))) (q (q (ReplayFast.packedGroup 6 0xe341bf8385258e4e8c1698625305619d4095804b2b3e5e8c23d87af23063e7c8769039230245ec257815b09fa022cbe394a68f5f01b4c1996d1071a05dc33a812b05f6132c26387af203a17dc98a47afada20e141bf83f30a8e15cc3d7879f07d213d49f7971d25d540763338fdb242e447491a922d00fe12bc80e57a38cce0bec1f987832f465fec9dc815b223a60f488a57fb9fb660f47e957a3a0ae60f4827501d88c21304c0b48a9a7a65b441bf8385258e4e8c169862505aa19d402582c90dba22a403b84cb098e610cbd197fb2402411c7e4910b0bee4074bfe57a3b0864f4cacf98332f45610ec158f9f207245ccbd39188af4719d416496d1071a0dfc1c2812b2f4613c46079841308630fc90090471f92442c8fe85f702be5ff2c21d71d28e6535ac20c9c503ca2742bd1c6750a8e5e8c2b9583f8e061ed2b88c5f72ff922a616493d32da20e341bf83850256005c00d806d307e5fec4549183307a45ea454c2c927a65b441bf83852b3e61042f18c3f306e51cc45481b32e223e22c20c4b30a8e535ac1fd20123f260f623e8bfeb07717dc0ad97fcb0734afc16993a2b06b00dc0ae9834b06f310c5e181e5191d60d618d80c0b06703c4284557b888a012c81881832af64d32c18c2a7305f0a548af41818a7e05441c981d50cd60a2c0c093c6b05b60b4151829122bd60b68b9828d234960aec158f63006e3e7ac15c035006640e2c14c2b5257154861479520b04f0bfc08a582585f6586ac11c5b909fa38d62658d9a9c6738d47198364b043586c17d93a29f6b19a47da581f8f7e16dca284df39bea37cc1b24e019c0237fc1b2581d807a5f3ac0dc84911d6164ac0cc6fb03b9605e27e951cb02b50bca3258139fa2052c7c8581199322f143198c9aafe3053c85755878b72561aa7ac6dd26a145de1c98c54a2c75fc48b1829122ed4d360c181c88f6f1bd43db5023a69a05540b69022822b0454a7a580f9d1a0a3473b4e5f9cbe39841b2580d924a1a82c05c1e50c72246ac04c0ed033539d6745828d1ce9601e20a83a4b00b1ec4b63580389fa3532c00c59b0a095ff615397fcafff1ea4b6357fd8cce24f2b22c79f2c895ee63a087450dde1becbdc532f8df24cba454c8a92ff74bc461f57f98de619ca454cb0702862c2c45483c1163545e68ae9178afef0e1409257f58a7624a2bf9c32b07d14e4e27580af01b14c5698a8c9aa2f34e4c8d6828d22f12aee02f8aba8a6f16f429b4b6395ee2d8c3198b64849709541258364afe30a3415191aaafdf01442448474afdb0d7c1a68124afd7559c1158364afd3014424493e6afcf5b2c247427d8a5214946494137a73e59dc0e8400d826e003413e57e582da5c54bf1c78b27d15f8627e8da18b6e1efc6d057df894a15e286cc5cf21b1472e8e5828d23295f768c891c6afb71ec425c869aafb31ec4a0c54c7807601dca63807aafaf0e3409257d5a92a1d843938210afa7056c04557d186c60d4409257cf86220c541054d6589123592be6c23b2a415f2e23385ed094d54de96a87610e5215e29ead3d52e3654dcb5f578186225e02be4c0430656582441d802303b24c4c06f57c7916e20aabe2c553094d5f0e57a805f14e55626a75816d2b115f0636d9182af7f1e24ba457bd8a7e5172b70c2af2dc14d7e1bb935ea70b225c9c257bb8f0e5d22bdcc6110cc55ede9cf8c92af6b1cd4a734deb8e061eca6f4cdeb1bd20d92bd9c5290ead5ec633387870cf55ebe2ee84b30aed04c60bb8130af5b0c9c1b257ab8046006406f57a986220c4c1f457a78cce1e240b393b8af4b21d413c57a38aee1cbc3da870309e95e863ed87d71a3d58261579608af3f074407681ccae1f0abcb87579d89fa5b12245c48b1ac95e6e08c81d0abc305b4af057998726055413b9588af2f1854354579582c6504e3c39412af2700ec9d95791ae0a015c231803b27764ece02593a327664f4aa6ac4b30b9e5352bbec14f2efa5622b9ac5b92e695aa62da96a8af1f0e4c13b578d80965bcca55578b82d25e263c393b8af0f12fcb81533b86424cec08452c180964b02bc2c46703b200a2bc1c22d0c4956a639d95a90b8d40fe81f814f21355e061bd8364ab1f1efcac7516585320a1c8b256ad810214fcb56577180825dc2bbfc05708ee5dceaa9822d2d6d4e9ebb993a6aefb130cb81577b8206054c0615779815e13baaaec3932ab95dde33388c48cfb4efc33e577582ee2512bb9c0152b0147d604b801d01ae0dec0e451e3a3e2478c30b91f4aee30ae495c576f8e8e1d0c2d5576d859e19ac0ea945caed7231c48e5769859a5b9aa89c0832a255d9e3c681590ac54c660c19318aecb13f45165763ad160cdc398857489ab135427a5761a70211e2b79c03d023e5bcabafc22104d15d762068454aeb70124a4e56998cce5a62bacc66709822062babc6670982231abaac4110fa15d4e3be83a2aea305e429f8592ae9f05449e3574d83b217caba5c66905121a02a75c08329d54f8e21193e28ba315042e857498cce1a02a29c29f0f1a0594a2957478a765aeaba2c19512892c461ad8b10a8ff0204a3f57438e0e1822ba0c3c12d255646ac88130ae7f074ca85573d86220c541085355a6aa582ab8fc6172e3d5cee18883150dee1c243048210ae730d640cd573784b609341b2572d8cd25c0ab94c4ed0e1924aeb94892b2e59) (q (ReplayFast.packedGroup 6 0x9fe13f806f29c2045c02596f3289509fe0378257007a1b6c159425184a201bc13f94771f1109fe128827f00de51dcbfd427f84a201bc31f827f2d9251dc7e9463f80de4e8ca3b8e0b096109fe260866704a201bca6d847b0db609fc9d193d328ee124416681771fb63d8c7ea901d0c2e3f64351959f123a3dcc424946c84ff1304230866700de536c23d8257007a53849d193d328ee0b34b688fdb1f5a3f541c2837f0c2e020c35188c5123a247c43a88bb296a4ebc7ec800b2b3e542c13f8f7305020a4c1c8853d041608347e483eb1fae0764ae3425184a202140378257007a53849d193d32d920b3416982d501da3ac488a91af12560d9482786d506fe4ff40ad92192c9a0a54a2488310bea21ecb9f821084a3094425797a284a30944260806f04ae00f432186290c2e4e8c9e982cd02ee0acca6e863f0daa40ac88d90f5223e00ccacf8295106641f2159d7cf05665cea31fc06f29c24f4c07693a3059a012c30b84c129b611ec12b94dd28961b541bf82db0cce18fc35191b120a2247414a882d014d18fe30b84c10cce1a8c48e891f105a21d445d88d9275e002c40d8281052a083436e85f5237a1d3431f481b814e09e481d464380de095c9d193d30db60b3416982d51d8248d488e91b71256537cacf866b20ae1b5485e803302b648f414a979924025b842fa893c84a315f4234806f29b611ec12b94e13066190c9d193d3059a0b4c16a82511d6a445c8d8892b20a21b54019815b244a593414a8a9a84a311a4963862927460b4c312806f27a605dc30b94db296a22f44778d730dba132c12891228c8715f4234808500de095c36d8ec127464f4c16682d305aa24ac82b86d5006648f436e958e814f00ccbe9406fa58e01bc0538eca84c3206c32141eb8f7e2e12053c06f2e0a3acc9d18e850db60b347378ec3302e6094706406fa58e029c76480a703d60984963921b1fbe01bc01c8d6484c307ac05392c7230e486c01a955304c212248dd82cd05a6416c36a8ab3051a490c257972f25c60b5495f882b2fa64482249c8f52a090bde29f94fb2919093e0b4945525be562a0f5c461014e4b1c0f5905b007620d4a229239224212fc17b8fdf260a53fcc149231248646ec90284ab0a7619a4041824e85ef4b1c8908835247200ec69b93b3218211ecac3922683d74b1c053918705ee3f7c96391bb03aa53fc921828f007200dc02593a32c364b4c16682b5247e5cbc90285f710ee0c6c0f542f7a58e029c8c393a327a60b340bb91bb051a0bdc89094ad2afa48e4860853f25665234249981485ef4b1c17b84af0daa490a17bc15b258e4e8c8dd828d27a605dc1668037011620c4415887b1196519424b89292182489cacf96bb2471029e96380a705ee3ac4b1986db0dfd0bde025870906aa4b1c234862710f200ec9dd93bd27463a0c17b808d1c150bde01d8e6d0e121bdc188828d25a63b04307861713a627d452c82f703ca26ea43cce2d1cda4e8c43c98251c1521e69d18e8327a605dc16684690e0a0d4c3858357258e0a34a65887910f623bc41894551d721b7476687cd1d6a50346b98ebd0b9e548a6b9c4c10f7e16dc27e85949a6f4e8c9e982d329ed253e69b81b7159d20d6a8a9517069653ca3d7d2f31b5d09462dc8250814f029c9d184b185a60b54c13425189fa366a053c04b0f5e40c4053803904a260e403940a780961ebc81894ad27464f4cabe82cd05a605dc0c492bf129e01ec24480a7242a45ec8278fd3216a46bc0ea828d0a7e5234335942f04f1029e3d793a327a652b436d8177059a55f402e82df2af635cc7ed8f631f3e3eb47ea8fd91ee652d445c80a7109221d441a94752e5e12c26b9c4c1095e5c7430b97c71ae65ff481d557b898211843d7957d295a1b6cabd8fdb1f5a3f547ec977d1ee555ee260846127460b343d7957d295a01fcabd903b2072415480f866b03aa0a34bde557b80fe130423087af27464f4c0bb82cd2afa52b4abd97fd0cd6605c8be91812b12422ac0bc617098235cabfed1b1236a4254a5a853f29f25232abdc7af30561b6cabd9182a78f50bc9e3577d810619acac4c53f119252d2abdd4ad246a46dc335828d2efa42f4abd96f52402562491647afb0421ebabfdc6d51fb95f1e36a91848f5f1ebcbd1c6d505b55c7636a923caceb36dc9798ad491eb5c8c42888f4ace74fc446e48339252053c24b8832953719ac418882b10f622dc54d563980e60d34b6854b588fa52d298ac66b2c72532a80ec4fd2d7651e4a534a9b84f2002c9d747af8f5e22a6b3a982f1f3d1ebe3d782ff27451ebe33a86db258e4e8c9e982d305aa1ebc24496332bb22acc31080f12dae1c1c3798701070a0dfc282959f0b360e9426686dd05f612cc3d983e9187e42a4a138fc92216052458d47af8db64e8c1669315258e0b4c3128675025622a43d7807b0dba0bec265901d0bee4bac54d8c8f2d461494640501da0ae447480e81011531563e7ed9057242e44748db9241246a13040ad958e91533f549119117307641423d7d3d32da20e341bf80ed0db64e8c1669315258e0b4c312817705aa19d409587af1152066a98ad82b0cce460c7cf90ed207245ec257815b0982185c419c08b10661a8a454c6dd05f64bac454901d0b9e60da975c5f73021407688e85c3248122a67ed9057245a42f425796728f5f1b6c45493d32da2) (ReplayFast.packedGroup 6 0x459c7cf4ab5a42645fc9168ab524552ae682b9055209e40e455ac47d1ab124ae8b08c99023212cc25b892b302a4f4c25a86db302e1b5c64c8ab52862326408b811f0d82131cc0e84b52f7210645d581c10db6605c49586d705b6458428484b3023213c425b8c0f0cc6349c9968bfd157260ac17991df207a4774bd391cc97574aac116870906c92ad608f9495273e1d8437881c1083205dc08c84b5096e12a4abe82c515720e9461f97fc92571b5c360966d098e607425a86db22c2326408b94310a1212cc08c84f1096e31f43248651292a4e7c5d78bab03822ad47ef8fbb1256304a55acab9156933561b5973a957312d425b82c507e52ad61658ab5157231fa63ed81b18fa35342958d8098fb145428b8d5297fb1cb49a78610957331f428a8c6c956b2ae455a4baf975e36246c38d8f1816336c6be8d4f08d607942c6918c975f336428a858517fa354466a8d57175e355266ccd7f1812361466c8d830b122ebe0f287d9232d2eae5d58bb10a2a2ebab88c5b1049e361c33c8d8ca2c3326408c84c7096a12cc25b84a930425c442368fd50db655f49e9817722c15c4625984b5096e1b5c36297109b23354460686351b215c4616d8fd520a2487c8be9223244e05a4b885821b03a326408c9431304255f49e98177096a12cc25b84a922c23f52c10c4b5096e1b6c17d933502563f5416d917d24460a9c975581d9932047c033822105fe5aec36097f4a32b0a641509194b03735f46a7851b1b155fd67b482dc9933131ca18807b0442601464c82650cba52b49e981890a1214b475b8eb506c9326626396ed098e50c4c028c992fea0d3ca568508b02f5fec16d58159fae13847b157f58e8e01ecb5d803d00ea0134a20870b28193266263807b302a1b1497e852d093a1ad42d29431266a0bfc25a84b3096e12a4abe93d3009605dc03a803d058a32648b0d7f52322467c14c9160b02b6014263807b301b0bfca0057f59faa414490f92212fea42dac02c40d0832073aaefc7d70fba34ea693cd272bbe347a609cd2b05e6304a17ec2fd07065d72a18d633045a1d14244805108ea52b49e98f6903121414383870b257e01eca18956caffb3f248549047256647fabfdc2a7054245a264cc12b1fb65d7c64c97d385b63eec14d8f9eaebf0b6c2fb8f9e99333264639863119355aee17f975ea06f12f481b5497abb2015c23b8945013203e4a4b956ca93b110c0e846b78d6e08b49de544b8aa2512aa3cd49d28f25aeabe3d6f9032a53ccb95c0552e56026ab93c66709565c9abdfc7290ec55ef60ca85a8ae272514266859b2bb1141e2e785412a2a4e8c35a86af0b4a141caa043d1895a5c4a13bc39304ee228c1e8576d85065db2bddc0b92c155df61148028aec720443b057418fca5d02b9fc1a72a955cee18f953904895c96324875d0eca1bcc1a68620a5d31944974571dae3a0a7414c9172ae3b473415191689c77055c71d4f0389c247f261fcc3f1e065c7459283ab164d5c761de83b1165d5bf62d985b71fe155fe021832b042503be07680ef012d30e67e78f6102a63dc25e7cc3917860b945e74c3985d20bbc61c54c586be55fa836cfd10e9a3f327b4c0990832025a131cf6904c63e427b4cf691ffe056c8364f6982be058c7b44079807a531403c56f38eda0e5243ec7290ec10036428887d00195b26025835506a65a7e16e8098ad2f015c23b52db80764b6ab21c313062e060c09e52db86220c5c96d55f789de037aaf8c7b10ae956e618a831100820af4105558f9d3e0a1c7445589862a0c5c2319642ab0f19b425c9540aaf70abc1f4552f85063802a91d5231cce0a3473e552385320a1c732551785123802a7fce1f050e3a32a7dc2391d1153de18a831700d701ac03380288d331a6430842b1852e0a0c74042598e121bdc18a83110562010412c860904250966158804104b25f3a12bc257303953ce2a69724a9d72d241da8b2ea9c3151cb7e54dd81b20dfc06f54b980ae118ca5c481b90363e7aa5cd5d9297257daa6dc0070115512e056839b0285512625782a92f7d5116282942f8e0654ba33dc5f50cf54ff6a418578a77b17b431052d382be3f5a963c517123509c613896230bde083a8c3c149217139be02182af04b20cac7374eb9b01a22fa737c0df004620ea47ac1d5015223d26cec37f2ec53596499885c9a6f12e4c024ab380925a5a54dc1792a0a14fcc0d493d924a56e2495cfe10f7e3f6248cc4c109fa5d6c3df88bd11de163a47ac0133069236602484c12d3d21e6230853b11925d6a41ac4ab2f75190630b8481047617dc32095f090670ad4b1448278902012411d8827275d206e1528fc88c8712ac04189188c7f0ddc12044b18db6123a13fd4eb11ba5aa2128c53b28f5074e23495b108fa3d32037d2c704a23b2c13f806f2f45029e3a684fd1b3901be128806f29c2095c01e92c71d9244848dd93a327a651dc16684b12da23f7c82d837f095e0a54053883110f6542c0e982fb0415094612897051d6618fc32182508c7f199c230863f295a09440378ebf274651dc36d957d059a38347618e3f095e185cb56463f84a218fc321c6d51d8d18fe33a82511d0a19acb828eb30982394c37d86ef06a201bca6d847b04ae53849d193d328ee1b6c16696d11c1a3b0c3049609052a185c7538a9b0d46058448e964d10ea0014a85425184a2))) (q (ReplayFast.packedGroup 6 0x3e724acc9590c5a18ec31b8c2c92b325643188635184d2566612863d1b7504e6184961d0192103c09e840d06fe0cd437980cf2cf6594cb6e8629027225643114139887618a418392b9302204e458b86d5240617dcc0d8f9d0292422258bcb190c562c5a5b6c0552c3a033c1bf96dd2ca60324b4580e12cf60cd43798b6d044608a418392b906b23434c239843027361243158639027161266538b190776315ac21c30130866122c25cbc30c72324ac24c3070c52115c40986d30aea480c2fb981b22ea3e740b18880b08f0c04b11960130861b4c22b584383820252c1ecb810c5e2c02b11d62307720f3c57986391675588eb1183b7160618e45c356239a2618bc5f64d0d860e6044b1183ff87fe0f3c1db8d0cac47604436a960087ff2df459b83b9162908a611483fe96db0c24013802116da0c041184b6d88c618a4364861e81c30dfc20580e1307a0cd25b5c37f0622118c02c839487ff08bc1ca40e188160dfc1888b6b073e1be4c2180e082732bfc5e383cf185d0386c23837f08160e7c9978b6d08a62dac97881390de20cdc067805b06221be4125845707fe08c418386d90d8e588c070584786fe102c5b6830108a5610ea20844cad4f0aa43c68b1a9ca339446fc8e1702ca3822728ce511d56058472c4e5182c605b472852d78f7e36e25b6c1c116d7610c2058b6b25ae4bc25b5c4a1093a5a9a575c40b073d2b8e5718aeb16d616345bb4aeb8b1216145b64ae395ca2b8c2c18aeab08b015404b42d380aa0b4c04a584386fe102c19b983d8de20e7abbdc05501295aae25584af1fad516e9708f44a86f02847a0488196262c6c2ab8b0e8f770dfc19b81210e6a59ba1ffc1d70f750e5606796aa8447088ca2d42e387f20b8a168c3ff05ca09cc1688395113622029d5c02f09c25dea6c8d56b08f1354e03d8d53286e36422b2c4ab0ac91ae625285ad27561ae420d85d50f9960ee2de878707a160e63c393e8ab5b015cad69552b05f1b44901582b8b9e15040c696e727c24f34aa794d4a7cb4f3c9f2946ab05301049e7582783ee3592b40c51f2d01609603883890cbe0bfc137545b843e00a2171c2e3256a516c21558218eee1f2ac0fc945012e014c284516f870e54da7abcf5722da45bc7994f57b03e47c411b8f56b03f08e411d8f3ab03b17dc916581ba22617dc875581788c6123abfec4ab0a7a020446c57cda4025f168db839321794f169e29222af735cfc88e57b18b3653c2bd3c7070e02154abc8c0312f995e1e2e085c30b7649ba43cc669097e21e2b8bc6f12e2d5d6e01381dd0e0e1c042f897c4aeb31c1c37984eea807500c04c573fa23e17dc87657178e021842b88d2232b623d32b83c1e523055bce36e86db0ec95a9e978839f015a1544a6b52cd86b20d2c13348e7aa42219c966400d801a239a3cdc79b0d0e1eacb53569b890e4fe2594c6cd091d2a8e59480bb15452ca653980bd1651589e25b93b6ab4f0d049c1c18d2a2a5b9c2eb95a7281a4e0aa9ac4bd057e54d2ad3c7030a922ad42d453838b4e16ac2a58ab4a1ff569c9ce50838c720794ba04d6586fa59e23c9c7930dc21e52219d0ff0726420a0bec0e90a2e05f46b28754885f1924ab6433d88660cf421753258ff22ad2939d27324061e1c90452738f121e2c9394ccf999e0ec41e583c91679333e9928b25079e333a992c3b9076e2cb2666c3cb077233328adc7172706541a5d1d32522b52e6e5cd8c89173a163464b4b9bac4e2e6c2c18ba2ac4f16142c48c8c87570eac1e283bd199d580690191791f3a0a3c7d5426184c222fa797cf2f2bff08dc8b7c23d23053cbe7a182391e5d412e0b1815b2095360e8b78d82abbf1f7caef55ef86e65cfaaf3c4ab2f61093e256824eaa4b1184bc3550189125e42a7bc22d2e2d53b6b829706a9470a0cb135467815a540212cd30b04b1518620196f2a58312ccaf74d59891a4b0226cc0f91ab103d607a84d8a8a3130ca28545d810651829dac059276950c6041945ca17f130c85f534f8576580297ad73d2bfd4b862609524a39f19ac4648ab2927b2acc30b893d117d46b63bb84a6a33757048cbd66d0135463623f975aa2cf118c35786b3094e11e42a18504a2cb130cc0f5161896612c4af748278062209a6aec47d1ab914ce2d885329b2301ec6a994a303ee035a6c4d4392ac25212351c66709861a8a43cc47f10f1361623097589b07466c8d68287239d07a614d81e89b03109c9034d7f8d66579a6bec68d29d935662cd94829aa7005ca334d518de21f3a6a6c2a122c931be6368c770a2231ba693c31106fa4ec266dd3d300965a6a66cc3e907e632663ba83a498fb13240fc4c1382d24b84a2a4bfd85420a548ce4bafa5ea2eae30b866709821a8a0fcc49b1932047c5d5822129ee07e49e98eb7276107e65d58c9900ce3da40fc492ba07a13848ea41f997560bfc11081f90d8a0b720fccc9902322eac17f849b29ee088495f84c7096613c43a0874718fa3a5437e86ef022e047c9978067125612d43d98ecf17fa2ebcabe93d3016a0e940e081f907dd2ff61d384232eba349a5d7cf031c552eae495803d098e2ae60258076925752b44954ab58d6a106c3e6492bb03a12cc64c811909e2045c2639431096a12dc254850922c20b6c495933502562ae455a84e118fa4bcc4018bab246a46042fb8d90975713842d897111b0e) (q (ReplayFast.packedGroup 6 0xcd4a3b8309009e5a2c0e3843b0382114408c9457292a1b6c3b68d0b15ea016c58f90111fd23ffc7848f7d1fea11fc0ac85bd16a12c7e16f8b1f16b20a448db4b59961e2c3458c871516b12c7e0aa816d21b52bd666197810e8e5dbc7458eef1c3a0a445cd476d9b7e0cd222bc04f0eda10ec0e086db1d5e0b4cbc041398e1e1cac39a8457163e033c18392b92d160cc41848301009e038409c86db1fa2482c57a86dd2d292bd68c182df28ae42c40ab8af522c62d6209cc6ef0e1e1cc4395873508ae2c7c067830725725a2c19883090602013c070837f062204e465e8b55ae165e0209cc2df02722d6440d86cf22c63f6a58fc309060e0dfcb0e9407258a049a245c169208d115e39a8309060e0dfc22b961d1b3a501c0e392c50241115e39a968b0e561cc4379870f06120c04183804f05be03841bf80cf06625c6c98294190aea071c409845706b22d5458f86c30cc6189c245812896ab2d5440d8b58893f127cbef481b85b6457440d4b59961e2c645828aed0a4e4d8257acaf516a6078c5864b55827258045864b319b3a071c0924b1f963e604c7be4b1f963e42c40b09080963f05540a49112962f42f490081551fb51a3e347942724051a3e3c58789245d17be14882a92371101e5a68b590aae2d42138d201236e3f6cbe282911611013e3149655009d04e65ac8b3107722c32027c6d52d16101c39a85ef04e22c5c347804f163e5a5409c947706fe0cdc0708301060e0c241888b6b19861ee45b8874d166e481c65e8b552f0218cc3a392ee8d1f15d49ad87010a8a1a3c2b94b71a8ae1ee45b89207250e49dc7fd90d702b25a9a5b8d4570c522dc4939941d0c662e0c65183b71a252dfe2d58ae323fd2dc6901927320da469c8569209052a055c58d4b6b8c520d841ac931d288201642474b5596aa148c64183cf1b292d566d883bb1a012cde5b1852316e218cc57d4b1f8e6a0dfc19b86290e8a2c7c21d81192f02605c1144b1f8bce115c1ac8b80962f11443b6c37f09b909c609c947701c20c04183804f061209c436e876c8d7f2cdc318863d15fd09c620381390c52179c58b92c504e210ecaea4271827218a420385e70e8a0dfc39a8337041207d41838b6b0d7e09c258bc745045e5e04311843b00a257523b6c76d0c6218f45e98bc715fe2ffc5f4476d962e2c7c3b68b3795ea18cc5aa4b1f99d218cc5f04b17978218cc63a476d8c520edc903808720d917be1bf81c709bb01bc094443d89ba1e04386440781c204e41808307009e0c2458b968b0622501c66080cf041e51dc0eb8cc316fe101c0e3881308ae132c96295d4880f0c1c65f87dd080e2cdc6788c55087a148c0438ffa880f1f74314876d198a2bf458f8b6106ee18cc38a85230eaa2de449785ef27361a742034cc5887a5a5404a443d88a210f440585751ca132fe6478cff16de2ffc65f4b7f998a343c64f8bff16fd330e3a184112f012ffe1398bfe8f770dfc19b86ef06225a540e0843d03ae1eea660c37f024e0dfc19b86ef060e04e4b3781d72f0210ec0924cb983825b42027c301009d2c862068745045a5e02027c309162e04e431480e12d160dfca3b830719861cd419b80c9009e281462b8b3b17d6534c0438b2119d618d465c8d1096432cec67a80691b82342c68185591f623f3c1e782931a2a1a34800404f86fe038409c8b17060e330c39a833701920c24a3b86292d162c845e48b19190a2754a69804f1b82342c649855900aa1cd419b8b19197a5e049978ea91ca26124228935a997b103c21d94571ed932e62f382291703521c35fc6bf0c11013e314804f00d2014463b93390c6a3282590c37f01c204e458b830719861cd419b80c928ee18a4b458b8104e6278c59094d3076e021c65e806900a23f3465c847d1f9532f665e8b211b82342c66085591f9d2e061bf80e102722c5c1838cc30e6a0cdc064947706123dc46e1806917013dc65ff898f29a52e06a3b8629258a013c028933917fe2c065ab8b010c6a2e026e1c0e102722c5c1838cc30e6a0c24a3b8dc30c522ffc5ab8b010c6a1b549a28b809b8718a4b124d0b9a1615d26e0c1c70251342e405935b0d1a5942661cd0b1986326c139947716f62ffe1db80871f552c5e1848307162d2db61bf8124962f2db409c8b170032010c3dd4b1797fe132c09c85f5041e075c5b68b172d2a115c20685f51b7f501c04a4dbd85b634367e482931f592c5e5b6813901c25a2c188843d0e8a202ca3b85751ca22c5cb118ea697ff2db42fa813906fe0c1ca0392c5025122565ff88951eb605647b3489582a222525ffc16720452db609c843b0bea0dfc1838bff16d934263eb8c2295e72bcc58183b915d930a657a863916ad2ffea038629019e046410781d72f021d1c3a2847912b2123c5ff4b9392b22ffa5b6c3370dde5e040eb966f024d0ffe19b86f501690b460b3905282730dfc19a86f30dde587406480cf2cf6594cb6e862901c20c445b69781087a103c208840d027a04e4140830905a2188435f92b92c0245e4baf83fe85a30a0495c8b9305a234245bc8dbb1b7a36fc1db87d7240d0b46686863317ce2bf45e88c2918561dac1db821d0d3e0b42686cd0b1b86309c5bd8cc31b821dac1db869f04360b425c9d623240e3434317862b16022fac5c98087025e3dc2686cd0d0c7230bc3eb8c309a1b2e04616808703c6) (ReplayFast.packedGroup 6 0x8a60ce80b7023250dc0ba417f861e0edc1dc837f009e1e941ac84550faa114c0e081c7033a085c2e48db5184229445dc87390e2a0ddc200812f129a033c06482291b6218ccb43892f120e21641a380e91b3e254419a805b306615f40bf49518dea1cd4a068dab08d2186a4a6c37706fe587419b81df0e6a36ac31c9689126e21bc12288f980ba049a2e4c3b9076e15641bf804f0f4a0d6422a87d508a607040ce85c917762e54450c52315e633022e4c3b9076e15641bf804f0f4a0d6422981c72d1615d40e080e1025e2284619852311f2172244ec89d2c3923e6a2b90cc91430384027837f0f4a0d6422981c1038e5a2c2ba8559093a1154450945702323c6c11e86d721b52286070804f06fe1e941ac84530382071c2e4d61d0b922276b1f8b828b934fec09e449da13e515c09e814115ea005c24e808c876f0ee41bf804f0f4a0d6422a87d508a607040e380e12d1617246c68d9719ee2ed4608812f113a0edc64394151b265a24497939b2cb21ffc6cc489d8faa1ffc6cc965912a6555a2e4c37f009e1e941ac8453038e5a2c2ba83b908aa1f540e080e10b92302c6c58bb119de1c44200812f07761dac9ce91cd113a22841778933129631fcb4485cb282a328a2e4c3b906fe013c3d2835908aa1f5422981c101c25a2c2ad85c9176633d4200812f07761dac9ce90af1142515c4a583370e1e172a2e4c3b90ab60dfc02787a506b211543ea84530382071c1b080e12d160c4438885c906ee23e431c8633129a0eec2e591cd128e08e411e893322ea3d043aa9441007a046419b86f50e6a4a943ff8bfe929b5a2c1bf89ff19e233cc39a8229066d23e6388855b0faa0704b43892f12624e6c48085cb174a1ffc67c87bb8b121024b3445cb87765a322e4cb8f17c6100409783bb0ed643fcb4643b986fe013c3d2835908aa1f5422981c1038e0384b4583b90b962ba42e48b3315c22d7c5b28af70e225a1c497939b2cb21ffc5b445c986fe013c3d2835908a6071c57485cb077211540e080e10ffe172239dc8f90b8d17263c18ce90faa5a2c2e48adf167e2cd43dd8b3b081225322e4c78319d206743b585c915ca2dcc5bb8afb08025a1c497939b0e76251457145c98aae2bfc5738b890b1259644a888fb0b912bfe2ab878319d2148c3a88af3927223ec2e64ae98b960ee41bf804f0f4a0d6422981c1038e1154070968b10162cf45b38ce90ffe2ba22e5c37f009e1e941ac880f08a90ee6314965507720dfc02787a506b2114c0e08afd16425dea1dcc62906fe013c3d2835908aa1f5422981c1038e06741b080e12d161cd4b6e81f5282a082419b80c92caa016c3ff880b15c6320c11785cb07722bca2e5cb7f23fe50342a485a887732d8c1dc8b6b166e330447c85ca95fb2bf4c1e8b7a95fb2de457e862b15fd2de6319863916f125362c4894c9a23148c9044d0f8e261c7c5b2494d8ea225344978b3d273659a2685c1f70c9a09a2574cb8b16ce2ba45ba894d170d2b8e2be983315c533ae02e8128929b148c3ee894c87732cec5c383b9163133a638a871b170d33165e68639193d33061bb954698531f8c3ec8b8895d32dd4574858917152dae59a8b6b16e92c066608c288d7f1afc5804cc1998218eca4d4cc196f618f457e4cbf8c52188c5c94cbd8a8e15c24a6c751129a5972614cc2916a5328e65185590ab6364a651cd870aba36aa641c3310192033c18883952f0a12842519619087930e66418c392232052c85c4c83a3fa42a40a6910a987305940ac907c97ff3674b0e956916e2098c44a808f03e600a425085a897d347348218151213d2bd68e6904302ce3f023d2c7a5081e2bd404d4bd3981615746104b9b8a461f8c93b4b71893a16a25a8cf7b23fd1e961bf804f08a65e043778337023203840e09457038e1154661968b16e21e948e68dd916a24c140508e088f4b1bbc19b83352ede1d043a387a51c86391c6e78e371c720a145cd81f7181e08f436b8e4a8f4b5dbc0aa815917a62d443a393050aea1e947108e05058e0a7c5cd4bd39c324c147734b71aede1d043a38b7095eb330c02780e12d160dfc206975d08a65e040e381c10e8e1bbc3a0976f066e515c57a8b5116e32b8c5bf8edd1c8e3a1c1c987ba96a355e45a84af5901615d226ed76f0e8e2b8c70c8de701423a721ffc2912f3109c6206822b2f0104e6037848e809f013c263813884c70dfc06483fe809f1b6c1838af509ba098c02780e104e12dae1dc8b1296472e1c58d8b2303c6115a598c7dd17152c5e5b98b750fae2dda3ddcb331676148c59a476d930258644c185110a1a263cbb1898689bb03841bf876d28ae070426e476d86fe04941bf83370e6a1bbcb0e80e1062210ec0e0824b060e2dc2131c04f01c20dfc18883070db62c5c5b5876d2c3a0cdc3dd8b3104c61bbc39a843b04962dc23b6cb1701c20324a2b971b0286070424e876c96d70c1c5b54b17860e2dac02786db162d2e0e6ce8894970305840aa907c96630dfc5984b71a8ae04f4a21961c96d751dc95c80cf2c392d660eb820e96a32d445ac8e3b1d552d660b681551c892d461b0835d1c2e37cc0ac8e08912b22545a8902302d25fc25a8c89518712c7e064812495eb51dc981961c8edb0dfc09280e106fe0c449818cbd1ca22d5222bc21926bd04e61bf84dd08ae0dfc09c83370192033c07083070602))))) (q (q (q (ReplayFast.packedGroup 6 0x324c6508bc903664abc21b911884572c84034817f009e0f841f1822b010e0ee422383091601111e16f8087080e038416d867916ea2e1c2958d0f06120c045918ae287732ff416d422b810a01a4033817f009e0dfc11580cf088e1bac1dc803d024d1bae222806f024108ae033817f0456111e0ef844684570214033817f009e0f8418886eb077208ac05180a116060a847ac914312a210dcb9b43b9877245b2375c06f163d138e49b893112064dc42ff86eb09c52c86034872b0e82013c1bf83112caa1d842248439024a04a4bc08253298d01a6027837f00d21cac3b09655089212340944b1f809e11141bf812106560f8495c80671e6643bc04f8fa296073ba41508e1695eb2bd405280a31e0d2bd67c780a11e51113688c80a31fad076e2fb91d880d3019c02783e107c60dfc03481db15ea3704094844d1102111421b8e9b15ff6114bc04af583b6013c1f083e315ea132c4404af580d2019c03791d4888f0a9c8e5422b845647ca0edc06903b508ae14a91a083b705fc02783e106fe076c0928129019e0cac95c806f1745038665180e083b7013c1f0837f03b6586c11592b883b7013c222817f03b601c40368ba3086e11141f08b592f023a9470282951cfd076e027844506fe049c1958ba280d3076c033817f009e0f841ea83e306fe0b7c22381c7038201a409380cf0656515c95c8af507720bbcae48ae295eb220457f8af5173a2e645d08b9b173d2bfe62c8c53189e2e6c62b488191022bfc58f8c9495ff15742ad8c7e95eb2bd40978b0f16322c4c5cd8b1a95eb3c6c0508f7880d3111c0e08069012d2b8e5718b210ab6155c57b4ae3982230842ac8b028a9f1f8c3ec8ca8888f0b7c0ed837f0252116c0348095881e103404a43b9a32a0ee20edc06702fe013c1bf8449024a04a406780c900e201a440981da8773400414d8fa283b70f8495c832f065610e4223844907aa0f8c1888af507722ccc571888115fe058c0ab81db20f25364a25854e96672cd457f8b331f4a0a247cc4b359f7e3e142df8ba3110231fc2ae8c9496672bfc177829b1fee3e4c2df8b2197a62bea57fc88115fe156c58fc559190d2bfe5e789cf2acd0ee695c83b920023e8c7e0829b27461b5c59092eb1ffd0ee695c8af52f022bfc882914321de0a6436b83b9303a274257fd2b915ea028c8b691f30dae1b1424481db303a0a9c8f8861f30212bd657a848d10012bd63a28afd15ea328c57f85f71cd2393c0518dfc95ff38840b18e6095eb1d1474d8e171dd239cc14c92ea95d3128401448a191423eba570c1c716d922868c896631fed019e45081c706fe2c7c033449f8a8e150c05a40679142013c1f180670b9e12cc95184d727f9019e57088a106fe127c03348019d4239740518e1c893f0d740e385db00de116a033c8a1038e08a402783e300ce104440085cf096650842bc4067809e22840e3837f00ce0cbc092443da23a056c82b4067809e0f8c45081c704522b8424f83e107aa0dfc188843d00ce0ce406781db15cf103c9e94ae5afa62b8e6a68ba283b7119c18897812882076c01440678e02119c383803d00ce4bd2570c8a115bf071ca5e443da86610f2450c04f07c615d4b03804f07c615d456583e1007a22844a9c24d16b1228602783e30aea034c18888a1086e552495f48a1809e0f8c114857480cf00f403394b0876f4d1c1db8f7d02c642020bfc6d502fd08a61bf80d3024905fe1bf817f0452215e207840d013512761958124876f215c9a3417f809e0dfc1f183d507c2127466188a1129a5bac200817f081e05041db895301a60cacbec84b5099a5d6c034839492a70dfc450894d0249254601e940700ed05fe36a817e929b07049e948a1893a013ca5e8445038210dc35e82dd013522761b0970a893b1b5424e4859a30e446242bc14d02ae3e423d2c055077117267808fc504763e6a2c6c58d02ae054c7b5458da00a053c83743b986b20d841dc449d86fe0d64368845b03826112204cf651eee3fc2200c49b09461a6a1dcd56701310ede5b896e90b5108ae06781268453071c409845a82ff1b4422d40e196fa2d842ab8b6e809f0dfc02787a506b2114c0e080e104425dea070c37f009e1e941ac845510160dfc02787a506b21154407837f009e1e941ac8453038e5a2c2ba83b908aa1f540ce80e1076e05fc1148d051a2a2fb42ac88a084530ee41bf804f0f4a0d6422a87d508a607040e3819d01c215741148d03140a2ea45f5849d05de0ba462b8caf0ffe08ac1138d17072a1004b0e83370a1a080c37a8cfd17fe4a8a114c3b90aba0dfc02787a506b211543ea84530382071c0ce80e104522f945c6852308021ffc5f744018ed2162420495a8845315741bf804f0f4a0d6422a87d508a607040e3819d042e038411484011402127417782e918a632b4a0a87ff164208ac1138cff1a0e34041ca86392d121024b0e8337125e080c37a890727362ffc30d966908d216342858cfa893b473424e812d02aa2fa4abc8fc08803013c1bf87a506b21154229819d0aba1f5445042298faa22845d3417f876e0dfc02787a506b2114c0e3968b0aea0ee422a87d5038205fc2ae871b07761dac2e591cd128e25044a589331132215c11483370e6a0e5c2008d1117225a245db4401809e0ee41bf87a506b2114c0e081c708aa1ffc44e8bbd025a555a1cbc401072d) (ReplayFast.packedGroup 6 0xd5416e93a30e0a1c243398ae91d260d241ab84b32806151c2f5807d0e1737340508df280fb2ba41a980cf06aa0b7404d87050e1219cc25994030a8e0d5c2a0819b27f2177429c8177013200549d18e9306920c54188831715e6070406b870b0dbe09bc4058fb9058e082c62584dd1cd601f47408ead0bee239a385c6f70e160d5c32d84f52a5238444948e3095e70c541888af31f725ea436f82c50ca6197c1084af386260c441638c3f1bae02847034aef895e4aca574c0cf06aa0d4c16e809915c70054acd4ae188c21304a8d4adf8fae286a562c2dd2745254e00a969e92a31a44be7494d90e224ecb434949996218c465a42b980820ae4b8c49478d2a1f5c50c48838bca242447985fe910322b419e4859a946220c17a47c38ab61e422e4c31306222f641da8bde84e30c4c1888bdd06260c441d783c117ad033e35e8ec50d82033c13886c90d8a172435e8e830f860d2437b875f0e124e8c35986b50c1239b418a8317009600f4574907f2c661c2c1ab940d10b2169426588811d6a1d34766488194b629843168a2690b30d5c385940d1d6a3b343a68a431d7a13f475847c39d3e3be470d9183095e028c01e804b27a641fc72d95892b0254c40bb845f1daa39247768edf0a7e12fc2db84fd0af6522a2e4c6c10dee1b2435e82710e12077c30585eb058a17223b6cc27183630ac3ee87c28b93077c38f834906aa09a42e48bc529f639f238fcac51d81172633485c90cfe0b3448892e32e5d17ae2578e0a8b930d241aa81df04d22f1461d82e91d2509c6a6180ce845718c452d40cf8d8a033c1158ddb0142382a115c22b0d7a3b12115c6c1019e0d241aa82df04de09c411584dd0dee1d7c1a983570b9237c46f48dd30bee127461345c98d82029476086c106921bdc3af8ecd04562b14613874d1caa309c25b870506a602349ee8015031a02643e786b318562e4c3ee84cb18351376aff835506a60d241ab8de90472374a24ec74d1bc109c616f834906aa09bc13887090dee56e430742718dee1c24304422b80825cf2067c6c91d2503262d1841d01f21f3c381850a809f12741bf804f0251019e1158af51f81013e033804f07c20dfc06497712572033c99640c9809e111424e806706fe049c19580c90caa09aa064c49d2c0e013c21b81c1088a17ac27983e107c617244a38881010e03243a184dc8193013c1f084f307c61274b0385eb088a070421b85c9128e220457182ef06fe049c19580c922d60a348cf40c9809e0f841bf849d024e032406784372f02111427983e32c0e17ac0e085c9128e220404380670e6a1db4138977a8b93216402783e307c213cc222849d2c0e17ac1bf8127065610dc0e080670e3e220457182ef0ca6172242cc49d2c0e013c21b81c1088a17ac27983e107c6252438f888115c621640704949809e0f8c1f084f3093a17ac22281c1086e581c1bf81270656251c4408ae301c20bbc0318f2d051a3cd24a3d8452f023a6c0508de490b30bbc0318f008e3f385c57f45eb893a13cc02783e32c0e15d224ec94d009e0dfc24e85ea8c2318448ce82951f75184614482a11f5917ae027871f0872019c39a837f062221642f594410df6184242cc4670c23183c36586108bd70dfc033932d0192033c39a80290bd6216403b86550c1d2166246860e8f4b42840a790448e3f0dfc027849d0e3d1d463a88aed05ca2bba3a8c2e905de2c1238fc0670e6a1c7c307806706fe4cb406480cf08ce17ac02580288e3f0dfc36d8ae708b513ce033837f038e204c27981ff0612195422d835904d11bae246812a89e7071c1bf84f302511736a40861089e7132c57080cf1571111ea9a812a886b1034180845a880f05340ab8df887ab21647eb43b988221f3a138c40d04e2559a0d9c3b91f124b4c7b1417f90861c7c7bc8f67028e3e3a034cf731fae054c7b1406780d2581c02783e100d22b2c0bf80d30e6e019c1ea81b32f010f56027806901a60dfc21b812483671bf4279417f807a254a070c447080d01a62e680cf009e0f8495c86eb065606cc0bf83e300d23e240e38881088a5f4a034c17f0366013c2e6832b019e0f8495c80690dd60f8c070881306fe013c1f183d507c205fc0d985cd0656033c37592b91c1a0c4406487510f4a10d45aa47a59f3e3dcc7ee8fe11f76053414d878716350386440975f1fb61b6cbe94069809e0f8c37580e1038e01a42e64751a8ae5364a1a84a10f4917361bf85cd02491c7e38f93531eb91c7e0af814d1eb517362e681b3009e0f841f181c7088a1bacb1488811f760a247d646eb809e06cc03383e12c523f5a2e6c1b302fe013c1f0962a888f111c2ae85591acd111e6aa855b1a9d0ee61dc905302b644621dcc16302d240aa0d9c1b3038e0dfc09281b3038e01a6034837f0622033c56f881300de116c1ae93b28457021457a9105013e3cea0d9c04f07c20f8c1158881164201a41ea83b918e632746408c551936323c58a87e30e36149c0d985cb0b9a23ec4a443b9809e0f841f1822b11022c8403483d5074e0dfc18883b918e22c346268c6d18f231dc3b5871f0fc6148c3c88947128224cc44c875119820e5c3158bc1172e31d420792ae8773013c1f083e304562204590806706fe0c441dc84470db648b2223c067088d18ee579956e888f02148ea844d014207049e98f48877318b431b863b1632)) (q (ReplayFast.packedGroup 6 0x11fc48c42918a7651e2138c7bf1535095e024918d09fa230460a8c17105214bc03240cf838a025a03ec0cf04e20a4475182571d3e01f414082a51cce39f414a82931c06473402082b90caa5f3a152c271019e0a44751807d051e39f2148c0cf04ae09c43668e9e84e3095c03e829104e20a0c3668e8884e30a4413882570d9a460a148c27100fa0a4414d82891cc90a46148807d050258a470f429184e2033ca91807c84e309c498586cd04ae033c03e958f1c3509c612c807d04e20a84570427184b209c403e828106aa0d4c1a4831506ae0c4415286550522084a152c07d05020d541a98349062a0d5c188820b05230104a8b8e1e84e3033c03e828106aa0d24137840284b301f4140803d2f9e097c12b80cf00fa0a04ac7961b1c35095e067835506a6096435e82dd274601f412b8271050e2bca138c0cf1d25096612b80cf00fa096475182951cf9096612b808500fa0a84a7f42578c520d541a9834906ae095c12c82711c0201f4067828106aa0d24b0d826f080639b2138c291019e01f4140835506920a2470182711ccd0a46067807d05020d541a48e771c3e09c6201961b04dd096612b827104b239949858dfe84e3033c701930b1ccd096612b8e0b0c520d2437b86d10ebe0d4c35e80cf00fa0a041aa82dd2c3609bc9858e791cf613741678bd50e9a39c212bc257019e01f41588e91051639f212bc2572bfa033c03e835506a60d241ab952f1c05095e067807d04ae3a8c1418e8c84af033c03e828f053639f2067c07d0daa0a9406782571c3e0a3c6ff425780fa1b5406781df054e603a067c2a506920d4c36a807d05020d541ab80cf1cee387c12b8ded1d1a0a449018259013e397a067c0cf054a1b5436d807d050209c4201830912b201f414097a8819f0a9436a86db00fa0a0418983110566100c18483eb08ee0a5406744779bfe0aa474044038e121bdc188860904190ace152827100f90a96a3b8e6d2f461b6c03e828f1d121b6c03e828128ee5e8c38f86d50dee1c2430583550692586c13686dd0ebe0d4c38286c90f9a1bfc1888b9309960a9411d81e11be2338c66e87dd19c10a9603e97a3054a0a3c36d828128ee1c7c36a86f70e12182c1aa83492c3609b436e875f06a61c1436487cd0dfe0b7c1898311184e2f9c5ed8c251856306c1b7876d28c2100c34f87dd11362f44456830108562fd2138cdfb052a399212cc4452f51033e1498e0680fb0acc03e80cf0e121c1437b835306920c4436d86d50dba1bfc77b8efd0f9a1d7c12c895300ae554c23b82ff05f6182423d8271041a2bd4315981084b301f436d83490dee1b743af83530e0a033c3e6825905661b549018efd1dee1bfc037895111ce1c24240861704e20c1c18282af0c1639dc5c9823b09962fdc61887df185909c663a8ca51942132c3ee8c9084b301f4159806f12a2239c1aa835306920d5c574827112a6096436d86d50dba3bdc77e8e1f0902185c04f8e5f1d1a19ac49e93572ed23bc2138c3a700fa0acc037895111ce033c384835506922ba431389530db61b544ac8ef704da39dc11d861704e22f1c61783070b912ba61d3807d06260c44aa9830105f656dc4acc7050dee1b5436e87b492a70acc03e86d51dad12762e9818d27b50ace03e86db1d8201f44a982fb2aa63ac403e895305f6026402383490dee1b743af8305060e033c37f88e70cce19d403787090982185c159860b1726256426593af117e2494350861715d217dc3208dbb093a37c2574ce7b1ce21d346a042b380fa254c17d8099002a0c14159495380fa01bc4a986750e121bdc30483490dee01f436e875f019e1bfc037835506225c041368af515d23be49758e7a95eb326c5e48c45194218bcb834ae980fa01bc1aa834906225c0413683530e0a033c36e87cd15d2327c6248bcd198a5c1a574c07d00de0d541a483112e0209b437b86dd0ebe033c37f88e70cce19d43df87d70fba2ba46ed8af51726132cc254af586260c448c18e1b1dda00c4c1b93b929e6175c2e783b695d30d2437b875f0e0a604464e8c8f1dda173c3d94ac5996633243ef8cc692a701f406787090e0a1bdc1aa835306921bfc6ed8ec10daa1b74a3b86091d8a1f343af8ecd04da39b49758b9304760c1c15a84cb0f6a1c2a4a8c6d51bd9239e0678ec880fb01f4473955280fb01f474980cf158a0d241aa86cd2d9209bc37b86d10ebe254cacd89510e121bdc1aa835306920d5c3078cbf1bd2028470d495386aa0d4c4a94ac5819e0d541a98ac5165201f24a8c9512e79239e1aa8353019e0b72385cbf7283a1f6c3f287e71b6d01f67498ae900fa387c38588e715c302846f648e786aa0d4c1a4835727a655f4a5681772b42393477892b325b638ca385cae900fa387c749835506a60d241ab80a31cbd17ae9d1848d03f2133203ec353019e0d5416e93a315d23a4cb5b809b02ee01f438585eb11ce2b840508de295c30d4c067835505ba4e8c7498ae115e702846ea4ae18a7a055c1a980cf06aa0b749d18e9315e637bc5708dde95e7028474948e781021c2c1a980cf06aa0b749d1834906ae372c7118e0f1c02385426084610a7a54f48e7878711cd1c2e25784ab1c2917ae0678e9315d20d4c1aa82dd2746026c2f5870b1b9602946fb48e79c361b5c712470b8142028c6e845eb86aa0d4c1a4835703061c2a03ec353019e) (q (ReplayFast.packedGroup 6 0x8b42c28b2321d22ed455e458583ca0d0c55e8385038e4ab495f8d6922d64c7c28b8d6080f3103466b81e51af218e403c8343157a0e140e3817d1ad20e9c1f296930fc635ea1a1c1e50c720ddc02f824910d6225cbdd8b5a82fb47340ce81e50c721c4c1bb84550faa5a2449b893110de225c31f82492c160d0c02e80b700be2af40e381c1263e2d6c6b48bad1ac205442c2817c97630dec1f0845280f335e431c85f504660be42068cd703ca2c8c55e8bb5176201e402f8f22976b079431c871306ee2ecc124886b10e2225c49d960b02021d5a5d9c10501fe4d543ab4b23870a4fac22d83a716452ec618090e8975f086465d833f0686420c2148d7b07520ef4676948f18f52ea6324842f0de618325d3c21704321c2465d4ba586d2595466b4ba396662e86676948f197510162028bac973f0bbc04382aa973b0dc42f281e50e420c7c44889030bfd2e662a0857696db46b49d4417382e201940b94409881201945b64b9586da59fa4c4c97512f207944c4488d911a01945ca8f88972f1c840f2973a972b051c7b9473b8e761d525c8c717267d2e3e2978756971b0dec1f084549707044c0274b7d8e8a08b41b24b7b8fce1fa41798d7b1af24c5c6034b7982be05947b046e3a45e60748bf460185320a0c7d645fd8bfa1b8c3004b75a7460884b5c4b738502586c57240f786be2dcc07b4b07876a2c1a5b9c03d04d12dc6959905296c72dac5b14ac9813e41f2460c2210e111f06c1997b103911d3e2ef965e83f30624b58406582d201945b840a7899a07e49d1406580ca053c85b4065829e01940538f188e3f185c6cd40a78966056c0a7907d0bba029c24684cc814f056c0a7907d014e1c7ca56961127460b3485a90bd21761d2e5d794b48e3f056c0a7907d0bba059c8548e3d1c7e4304ab0943929564afca4e42578daa4732053c06502b6053c83e8257014e42da12bc5dd0bd61b3478f40a782ce053c0ad907d00ca095c25985dd016e0214053846308d258446e68f1d1b9e3c7c5c18b7d01121ec4b6984cd00ae2514aa995c91e265ebc2ba86bd0da23da40c482390a8a0114b5187cb1e42127c38584432fd5029e0a790b5029e42f40b3814f02b641f4032825702b6053c83e806502ce0b6c2ee982b0f621af436897af0aea150c2a296a30a061f2c117871f21be029c873422f8c4a4cd411780988e3f185c3a58f2121c21c7c9e9474b8e9a37146e387d91b5d1c7e30b84fd1b4e368c6cd8da50fb21f043a5874f0a5e1c7c56481c11a5d095e78b92032c221b349d193d3295a1af436890ab215a42c499a966d29e247fc85996f7240d01960ad814f20fa059c5b9806504ae3904869982b219e028484e86c90dba2dec36d90d521ae431486888298cce1efc26188278c2e3ae455942578daa028484e40898f624d3c25297ae80cb028403e810316e6056c0a7907d0066059c05b807f16ea120c5c180493056095c84b87a5231a13f404488bd1182236c41480650476421c41390a70d8a477c3a685b70a69209e71c86290d3a2dfcbd784a50a724d3c46c90a484af1774c1586c90dba095c8ff9207216624f4849425788d2120c314805d088a58540e6979f024e60cc979818b06fe0e245bc82af104e437c847823b04ad209e413908d212224f48424b838c5212cc2ee982b16fa425c84d8057128a554c0c4916716fe5ebc2ba854309ea2cd43798d9096ff1ec43d486de96fb1774c1586290d921b745bd90ab2192432c8639615088a1d342db87bf25e607346db818b0fa12dee2ee805729da554c818844b05f607441bf90a916f30fa4b86879f07492dd65b984b302b6053c83e85dd01422dd426690bd0db6121c84d4b7581422dcc0ad814f20fa17740b3982b16ea428c85890dd088a1b2436e918d039a438c87288bd02ee23bc6b94b75829e1b6c84c4b7382d22dc60a790b896df36dc6dc87e51a792db6833815720411dce05f83208ad32024346872d2aca1ecc2b485e90c111dc6ae187730ee213242534b6b96d631a43eb8c6696d71f7c3ed8ca696c732ac63587e5195119fe334828f0cfd2d8624d801b011d2d563d682bb08012cfe1b7915a96771cbc2774adf857a594ca648adf142d1eb63ce87ad27dd0cde3988336966f55949ec4b358b3e57a2599c21905ce09022afc53b0986157a594c3a507d92c8e3ea9692964302a49d54b1fa79e51ac58ac01505f6026233ec4ab0f0e19f4c1c4b0d827e22523fdc7fb0f991dae3b58396960b088413344eb815e010c19584eb01bd15262a484a696070a1c87a4b0195fe2d1c5a587dd16892bfe57f8b890fc22dca57fc7df0fd22dda57acf690335029e2db80a695e74634a4f946295d3185c16793148e7f58dc39f4ae18d060492537c6690526507a4acc925288d254eb89949692a32bb402f8a6e8adf0c341fd92cb0e0915a62b7856892330dd4473c1a32a9522ce28f81af2a8920460d780bb0a521f94aa2834526c51fde1c3875e8edb0e1c408887c8e3f06d42ad88b32a99106620c94708e131064b9847058e3a0f0418f46ff899e02f427346618e525aca2e4c54b0b4913763fb83e308a911de188804f07c20d7c1b1961d255a4faa201c3731126225c41088ad256e041a1a9c72b2cad0c563958381067103ee07d8d5a85731984b2a410d81ce144c08642b38e524c6a158c72103ca576c12242a58b6e) (ReplayFast.packedGroup 6 0xdce691837306d20dd466b84051af10dce18283471a460dcc66b837d03ee1dc46bd84051af21f948ef85df0876355c3268abd03862d6c5d683c71232473445583db11321dac676464d8a5247a4228c55d16b510ee691873715960cd455e83a707b633b45ad81c907ee13644598d60880b20349bc437386e61c7438b8d7b262e35e21b9c305068e348c0ce83731af60f0420287d50bbe0cf4457888f064202dc21d84f11aad10ee3b98b5a880b477c3f292fd1af10dce404869506e60e9c1ef8b5b19da0fdc202437382fa47321a3cd2305e60bac1788c07197631ec21d83730faa2dec6b48347071635e43f28d7b0d2a11442ee87b888a3348c1788c7b05e6301c1758cbb08760dcc2118b7b1ad20d1c1be8cd707122af41c58d790e2e05ec44b89311126208416f819d16b6072405c96811ac213646ab80db2f6614a4314810900ba0284264826b183a3d920bdc17b06410d1e69182f3180e0bac65d82f118f610ec1b98b7b1ad2108c11082df08a224c444b834704d2077c0fd81f71ade335c279c721063d0d1e3ea865d0caa35e46b787e50e2635ec34a877119ae5a0c05b8b5b0ee60d1a228cd2305e6301c1758cbb05e231ec21d837316f635a421187d505be114432e86550c9a35e46ba87e51af6523c67684f319ae1dc61f3982689e718a46b786950bca13cc34bcd570ada4becae144f38e260674bd98abd03862d6c5d6812f0ee602fc4488893120621542ff816f03be021416244519a460bcc60382eb19760bc463d843b06e62dec6b487d504420b7c515826904de07ec0fb8d6f19ae4bf46bc87e51af61a5436f87710bae1acc6ab8d752c6218ac3e095590a22358221dc36709e50dce1b988ab113222bc499888f1a460bac65d82f3180e0bc463d82df08762af4228837d0716335c6bc96712b8a578c6b48d570a3e358426c81c888a31614110826903be07dc66b84510e0a33b4a478d7a8b0b18a432e86551af235bc389875288770bac65d82f3180e08841788c7b05be0e2421d8ced0d2e114466b81f70b0a0c0a228c3a908a11a5e1c4807d04420e9c34b8709175a1db466b845188a235e498b865d1af609a40ef87048edb0e9c1f38b5b0ed635ea34bc3890dde1d046bc845119ae07dc19c85858232099a228d5072cfa18a40ef826888770e2403e822108260b7421d80ef290a0f6c997874119ae0e946bc95072afa18a498743739a460bac65d82f3180e08841788c7b05be06741b9838909e60f3c676841308a210ec16e44f386d20dd466b8d7903ee1974b5d4451874e0bcc603838905d632ec11082f118f6104c1ed8cd716b60da447380ef175a4cbc0c183a486e7348c1758cbb05e6301c11082f118f60b7c0ce8abd06e60f3c6768413291e0b746bd86b32d2e10ec1d383db269a335c5ad81c9074a02e40c681890e062e54285932f112635841c588212d0235e221dd2f1073e060c9d3877f058e1a5c9f943cf87ee10b41d383a9075e335cc138d7a85f30bac1fc843081ef35a43ea819d157a017407b8d790a5e59c449c8821021205ee05c8b5a81ef05ecc02807b04421d041c5880f039e01f417f865d01ee0d920bdccbb02f607420d6c65d2ca905ee03d8383087e11442248b5b02f631ecb0d82e5010e473403e8e0507920f3ca208cd71af64f9c9b7417b80f6207c1818cd705f22d6c55e807b103e0c0c66b80b9035a40a40bd85e1014d05ee40f8b5b157a01ec1818cd7017206b4814920702f6348c0e484f308760c148e6443b85d632ec110843a89e70db402e838b04ca35e482687170e9a4cea21dce291c564ec2181c1f72c2505ee1c1830302f616140e5845882f705ec66b837b0eda0d6c279843b060607dc19992cd103f00ec6a9443b82f6335c3b6835b09e60dec2c28bad180e21ac2068cbb08760ba48e6476d82f6335c31fc307171905ee0bd885b10e2301c18c819d038a071c5d68b5b157a0db405c80e50c7e017c3b681071af2207c41f485b87060c0c22a417b87ea102c207887119da2eb40ce81c716b62af4097836d017203940bd885d10b6223c44d83210dc20e5a438c30708b121ae6038abd00f6017c0d28f248c7f355c60381c701b62a8c55e807b1e1d1616207830708a90be65ad83a707660efc1e68ced05f2348a22ecd6f0e5a31ec3488a2b1012038a202c429115e223c1908773016e0d1e6ab856d08b9038e3da8d6b2ac9034607180ed080a0d1a02cc36f1456578caa3852f0a2e355c55e8d612d225b3c3a380f109a20344065805906ca5df4ade434387f210aa03cccd703ca35e431c871306ee0d0c0be831f00f2224463d886f166632ec17d82f323990d0e6bc8cd7210635ec0f286390e260ddc1d3831f1122225c43788ad166632ec03c8c7b291e33b45ad83f705e606c421440799af218e466b81e5173a35d41bb8713063e22444378b3319761acc1168897115a0bb403c863f04922ebc02e819d17662af4aea82dc80f301e46918cd703ca35e431c87130bea0ddc119817d063e22444378b3319760bec10697c082fb0efc5ad407999ae07946bc863906ee01e465d8219048221ac4388897127659f4b4483a70faa05f41838c7b20f65a1467682f9adbe35ea0bec3a708b20d0c55e838502fa2d6c20583b319d901e666b85f50466161410682f900f1161620681e51af218e42fa82332306198c03e83010e8a)))) (q (q (ReplayFast.packedGroup 6 0x35ec6ba83dd1afe33b41718cba81e3348c1ba87e92a8e355c069965b1ade1c4c3aa851701e2358202ccd791a4635a43f48375042a0164aa38d5680b335e46b48d230fd20854af185171ac205ec55e817d0e2e0dd402c821f180e03c405b832116b6225c0da888081e30e2407880f70249087e6bc95070c521c5c18c837500f218cc6b78d750e66179c6bf8cbb068622bc447831f03be183a02ccd791a4635a40bd8abd0fd20854af185171ac2541c0be871706ea087c44b88ad037a016210fc2df0c5228ac18f832103be08e405b8c0707124f0c49640599a4605f43f48375085a348c1fb8ced06260fd40bd8abd0fd20d1c17980590712301a10acd791a4635a40bd8abd02fa1fa41ba893b26922d6c0da88e7067a10b45d683f507f20fdc0768cbb19da0c4c1a382f305e2301c63d821f04420e2440a8e6306c905ee0be87170fd20dd4b388931112e05ea0fed34905f106b66b48d2301ee301c1b88347033a07f463d821519ae0aac6bc80790fd21c5c6b7833d115e223c499831f2a8e541c0ef8d570c5218cc399869103590aae1c6821519ae35a469180f7180e0d1c0ce8273067a22bc44782ab10064e7a155cd2306e235ec38281e51ade1c9c328860c84e71f543f38372842b07f463d8d691a4603dc6038371068e06745158273067a22bc456893310da24041568d79042a355c5ad83c30ab2077cb2983e707b60aac6bd43c38e561d041bf8d2301ee301c1b8834700fa18343148241174e073210ac72b06fe2b2c06981df040607cc3418214855b551cb448d571ade081456542ab99da1c6cb4641fd9ad2348c0fe82738faa1f9c3f48d7b273e35e20fecd2301ee301c1b88347033a0cf4457888f10da07f466b81e1254e59f418f8d6f1af21c3c30686290c8e090410d8d7483fb0d1c691819d067a22b44298d6903fa02dc0698b5b1aae021c2ac817483fb03dc6918c0706e235a41a3819d067a22bc49988b110fe07f46bc872b10da0c540ef860d0c522ccc1208cbb04362ea46ba4215824e183402e8629049107f61bf8c071456551cb448d571ade2b2cb4580d303ea077c1048683031e1d543ac87110c6635ec6ba83dd1afe2d6c6768cbb04e62e7a0c7c517024e358403b80512d9d03de1a38d23033a28ac07b8c7b079e35e41ba82151ad21fa41558cd716b607440e683c3067a22bc49995471aae2b2c06981ff03de07f46b787130eaa1d4c28b862b00d635846ba92f7031e4e02155c7e906ea1c5c1de833d115e223c49992a70642551c3aa8d6f016e355c28b87332636358210ac447080a348c1e78d7906ea03dc63d834700fa06745ad930d0786021c155833d08521f941fa834507f20fec1fb8d7b19762eb467682ff038647347028abd07ba335c5c880b90e9a3d7c7e296fb04290aae1e181df1ade22bc458888f10fe4a9c15682ab19ae35bc33c8d7b0cea3eec6de82ff07ba32ec1398cec888f0f3c6bc84051ade1c4c07b8c7b068e348c0ce844719ae177c39b87311aae35ec3f283c50cf20cf4456890108a21e522efc44719ae0df41e78d7901ee31ec1a38d23033a0cd419c83a7016e2d6c04385df19da0f746bd87e5067a22bc456884110a61f040ba855d1aad177e07b8c7b088e335c1be833506722d6c04380b7074e0f3c6bc84051ade1c4c6918375068e06741fb8429115e22b4499884110a61f040b78d57025e2eb40e18abd0a525ecc08486290c5601746ba822504d9111e2028d6f1a460f3c6bc837501ee31ec1a3819d077a4a9c0f38897115a10a41fc83fb19762eb417f81c316b62af404380b91f3651a481a44059a460f3c6bc834701ee31ec202864d115e1954447872116b6021c223812b239a47eca5d8fd10e9a1b4c90344479a46111c66b83cf1af21c5c1ba834701ee31ec202864d115e223c1908b5b017e355c05b88ad10a606741f985df09e101ae1c4868300d6049a223c3cf1af2348c07b8c7b080a0d1c32688af111e1c844568853108224cc1ba819d06fa5b74b2d80b716b6021c0ba816f0f82355c38a855d1af60f74676812f175a070c55e97b30c521a3422347c19a460dd40ce8acb157a0724b40879389b23582223cc7b080a1934b2d837d115e223c39096dd16b6021c2238c7b080a1934457888f0e421e4c45087c1201a1d342f090148f830a3c7d9874d0bc23e9a3c9cfa11f36460c3a686dd1f4d1c860ef81ff2cfa335a2efc5550ada2d6c6ab80870e2a05d43b985de8c9b067419e87d50fca35ec39685dd06ea0cf421487e507ee35ec676868d265510161e284051af5177e66b80b72cb50f3e1e7880d25f916163ba8cec879f03dc1a3819d262e0f3a21dc3c316b510161d383bd19ae07fc6b243cf9ad231ec6918d7b0fce0f1419e88ad12020f3c32c8d6e879f0f143f386790f26156c5ad4373a5aa35ea0d6d44f1ae903de1a3807d1a46067418283731ad203dc6bc83750fd2477c40a877119ae087c457888f12661614af195470a2e355c6b0872f09a259c455e8305035a077cb0580b709e9087e17c83cf174106b61c487e906ea28acb5d826904d632ec1af836106b2087c17c806b276a22bc07a89331ac2145caf140f786e635a4182834700fa348c0ce874107164c5c32e8d7b0fce477c5d281ad19ae0f0419e88af111e1c140ef826904d60d7c1ac80f70c1a4b249da86f51aae474caeb850d1ac1) (q (ReplayFast.packedGroup 6 0x1cac66b87291aae1c946bd870f0dea2af403c87d501aa348caa880d3112606ec0d388d51ad22eb40728d610a261bfa07bd4990b250356407807881a70db405e83c12aa2224c44b8821115a03c4af792b71ac22eb408580e50a4a35a203cc72b19ae1ca46ab8abd017a1c946bd870f0dea01e469195511116224c46b88d501ee035406940f7833a06ec0d38d69020e2eb206ac38b180e0d3c3958cd70e52355c3928d7b2aa2224c47d88211116241c3938d6f0dea03c46b08505281a15f423496051aea03545d680e51ad214942ab87e70b8d03563958cd70e52355c3928d7b2aa2225c45683c106da1bcc1fd842905ce10bc65d40d380f2348c55e876501a603dc5d681a701a903de3958cd70e52355c3928d7b2aa2224c46a888b11ae02f438786f501ee06ec6b4810781ca358428984cf01ce1404272857d0aaa178a07bc72b19ae1ca46ab87251af6554444988210dea03c46b080e51ad21494139913c81e3144c073811081cb03e4c0040d38eca1cac3948abd0e4a01e469186f1033a03545d6819d19ae355c55e8d7b1a46554444b88ad112621541e0836d017a2d6c2ae8171025a601c67683f701a503563958cd70e52355c3928d7b2aa2225c456889310420f041b680bd0e4e35bc07283fb020e10a497e8649180e35d40f282350e7a15ba069c347085101e63958cd7157a0db43948d57017a1c9c6b787251af61bc49808079172a224443792fd0c92301c6ba81e500be55ca03cc3a7076a2bac676405981a601646bc8d2301aa35ec03c8cd70fca1c445ad837502121d4c3aa80f1157a204428f8d571ac213645d68919115622643b58ced07b6481c07b834f06fa520c2ec886a81ef05bca0a8d6e81e318a4388837f02de35bc39a82050d2203dcb6e860b159625041ed87071aae226467680f10eda2eb20b7d6890c56301c6ba8305044a342a084c7e50e222d6c1ba8931127624049a488e7175a042455e81c301da08a46ab855d2aaa172c3b38ced07b65742084c7e506ea24ec9a488e7175a24e441081af102210b419e8d5707ee13646768d6107b65a0405b830305e6301a07bc20506fe2b2cb6e8d5707b615742e58cec80f335e469180d51af61f943888b5b01a601641ba831901ee5d043a9915b03be24dc49d80b7017221bc9a48abd11ce2eb40b781c3180e048c03c805d1ade1a4409586451aea086c179824681ef35e402c80d316b603546bd807d1a461f9438883750c5204245d6817b1ade03dc44b88ad02fa301c18281fb02de063ca168abd00ba06bc201418f87125aec65d82eb068505f61ba86331aea35fc65d82e7068503de18f81df01ed05ee18c8d791a461f94388805906ea01e43158c071aea1d14112817b2bc624c444b816f064105ee3f2871106ea05bc1908897115a05ec55e88110a3e1e4c6ab417b81da0e241b288c107ea32ec175842a82df02dc05c8abd03860e24b6841098c5235e40698b5b01aa35ec18c8d230fca1c441ba8919115e223c18f832103be02e455e80f71ade01e43158c071aea0c141c493c281ef18a4348812a81c71bd4ba140d580b2202434a86971af2348c02c80d301aa335c38b8b5b06ea1dcc44b88ad1262038c1ef8ced07ee0424a8380f70ead042634a880906ea28ac31481b108520b7c17586df1976132435985691aea18ac6b740f799da0fdc06a8cd70e2e2d6c1ba8773112e22b444988551122240c4458899017e1a54404874d01ee2eb40d18397025e10a4373876702e205bc16f8555010a1ecc162872d03be17fc6b740f78a22358407897b10e061c1c26b84c92d9619cc357955281e314a42888abd1ac2166c95140e39af2348c02c80d301aa335c38b83750ee6224c42a80bf0d2a20241409207019a11742aa8079180e0c148e6842702ea021416340d58d2a2024515873107ce038a069c0591a460e9c0848d7b16b60eb41df8ced19ae1dd4398880926b90336404936880b335e4691805919ae033449b886f01a6035463d80f101ee35ec084c3c716b503de1bf83a7282a35bc1ba87712cf22d6c60381df075a18e45d140f181aa31ec02c8cd701a60dfc6bc8d231ad21fa4078877107ce2d6c603968b282a06d46ab8d6f0a46156431c863a81e3035463d8d7900b2335c06689311202348c6b487e91af62054388920707b633b45ad855b2d1903566bc805919ae033449d93491a4635a43f4843b16b606d406a40d381a6301c6b48d23157a06ec6bc852f00b2335c066893b269224e441087e906ea0bcc21883452685034e6b48d23157a06ec6bc805919ae033449d93490fd2034c0fb8c7b08760356178833c81a7016466b837d1ad2348c55e81bb1af214bc066893b269224e441087e906ea034c1d383352cf21cdc6bd88151aae155c2ba8b9a81a710b419e92b707f20b7c0878cbb00ba2c12066cd231ad21fa41ba8a2b2a8e355c0698abd0a5e06ec3aa87590e221c4c3148d7b1ade03c4603965b06fa07fc05b80cd01aa59e411183a704da09a402e82df02124ccc19e40f186ea1d543898d6f0e2235ec3ac86290dca1b8439b83110e7218cc6ba87451afe179c65d8d7d07f20b9c30982050862039c63d88ab1ac2226426892b50b0a1c32069cd2306ea35a43f495471aae28ac1bf8acb2d16034c0788c072d120ab46b78c7b03ea0824341818f2d1235bc1d383750eaa1d6437087110c66) (ReplayFast.packedGroup 6 0x26bc17189bc85db0aac03e86290daa009c00d8401041e101417689b90c5626f43a0934126fe1eb44d4838703ce26b4217c3bd22e50bb6314862f0c66296c9a0937f13e60e1c0f08a1305da45a2202c9d10c5e269a155c6150c521b540d686910d1a0aac1b9833d080a26fc4de87e30c6226dc215c4cb135d101617786bd079d035605e80d4880726f43f189b6878718cc31a8a2685571af415543b5811e5c747e48fbb052e3e7a155d37b0d1a1a4430a86d5035a0d0c1e783f507760aac1e1828707690fee135826f06a25832086c10d13b90fd61e7801b053a4ae41e143cf88c6477430b91d086870d0c4eb89d513921f8c26589ce86470c8c4df43c388c63f4c30b8fde8777118c8fc861724090ed623191af0c2e46ea1b9c467004e006cab887270c1d0d1e3158a26863b60b418e8fc8868b009c00d934126f6082a190c32114c50d0e4ea863113a50cf64ea89d30c66269a191c9ad0fca26f2190ca610fca285218ecf9f05163eb2189cf3707263c62181c4ad2e2a158a11ac157215106b61818f53046a06b4186c09f22450c0e11a8303014601bc8ef4303835a448a11ac2351fc10be624d846708ca5914b5f42e3a5e601ccc0b42ab80365af211ad4c3035a448c00d8235279e48cc01096f9247616d4231921d1ea6025c0bb853b28f648a211ac49b0036023c231921d1ea601240d6912308be430c04080a523be55e4a3b82b520ba46248de9207005e03fc47a41ff8e6e13d20d6c23503fe06b4013801b08c648747a9922908fe0aac50e82e7091e525427c865713da26c410882e314610aae231921d245206b47a9847f046a07fc00d80250556123c17c83030a4a14a40818a4f20ba525406e4303a452009c00d89690a4625bca4a84f90cae257c108895d05c625aa17cc1ad08c608d4914921d1ea611fc155848f08ca575c17c850d0a22196c52742f9a452009c00d8a3d0a46290ca4a84f90cae27bc10889b3147e0b8e0f29188855728842868525143e58644b14241893608fec0b84cc846b06b42ee85d708c616bc010921d1ea648a4919923b0a7651ec0bb80968453006cacd41ffa45208d42ee823f1fc206b425184a10936119c23182412f5e13b4766921d1ea63b3c016964128524fbc90392450ede08a425782a9011607fc415923b116e463211ac23f1fc2137c00d8465004a13c427794af09420094231921d24660aac0ab90c3027e061c0e18234855712b40d68f5308c62bcc9c1923a847f006cabc93cf09e106b611f85dd245206b415684f0835b1194231823f0bae140c2ee81ad243a3f84919923b2af213f482e84e1145908fe0d6849b099a123411f82ab1fc248a417182e7945e09b451a42e3aaf250f427842ab80360084b25426d88ca118c297851712ca575c516423f89be06b42508fe12452556cabc82ab246508d69148463243a1194281923b09fa16c451e41ad8942006c01281ad240e08fcbd785dd046a090408c80d707c65e6a11fc26d010a0094156858d05c65284120905d08ca118c2818169251e497493b823f2ec90b8e0329024856314442948966855b006c232802502322a12155c4e120b909b600d802108c6026404b953129e2260c13989870bd64cd44c5826d0d6a264c2c1923a835b021400d802108c60e9c1148099012e54c403794f1035a260c4bb8273130e17ac99a898b04da1af4163426d88c659b41368583132509ce2658cda84db4a64931861725390906250846509e213d439797ae847f137c91982358942126cae5422982da48cc01284a102aa0e9c86195972f5d01464be89fd07762862026c051009a5032112c34f272d087ea7583a907822cf210ac6f5307d07fe2e793e1272217220fac0db2ef2035a0ddc09f223904a6032938d20a5041e094810702c205940ae8f66836b201c3fb41ada40e0a748ef41a7acaa4b2406e41a389824e520c7c389118105f63b787250fe21ed20bdc5832736235cb3483450f8905d638887690f8505c60f186790e3218e4b4489371262240c48085fb0dce1e3a0b7c36b047e54e418e4129a282041c7ae816b1f1d044654b85250a5e3212087cf5f02be3f02086c9e50fca278a085c7e50fbe30da084c7f32641041e083904b16f23f3a083d1411f0d03a62a697bc81cb47b40378f5481c31c54bd940d5899e043446984e681a706e408740d18e221f8c3aa40798e1e1c94394872b0e4e335c6b7830d00f20e340698d2301ca301c1b581e501aa4bcc31486491aea1cf410d80e1086a32ec07480b7024a048c068805d10d255ca074c1e506d60c3419182b111160174068812881c307941b58d571af606740e38b5b01c20f343b980bf172e2244449886f10aa0904050817481cb4bf406ac0d3101e348a069c7271ade1cac66b87251af60da4069870503ca039460340d380f2034c97981071116241c06a8bad00f2034c97987251af61cac66b83690e4e35bc37a81e50c9235d439e9605043611a42b795d701d23582072c07901a6197497940d580f2034c97986290e4a35ec3958cd707820da420f838d0e4e35bc37b874101da0354b688129016e017407281078cba301a072cba7056103560e181ac81a71cac66b87291aae034c05f8b5a81a71c3c3928d7b0e56335c1e083690642208c4a5889311aa1f543948d5701a61e4437484e881a71ca46ab87251af6155c4068d6880f3))) (q (ReplayFast.packedGroup 6 0x6cb5a42ab87f6101415e89c7010e0aac90042bd8daa0af416083fb080a025419f82e913b90cfe04381df0cea0fec19f8205142617f447f89070d2a286404a81ad079a2854486869d0d9a48049a0878b142e0d1491687e32cda173c50843cd88ce118c35992aa867f0254119802700360cfc3488210867f0af436a82c0857b0af41fd8095010e06b425080250d2a286419f89e92ca62b7c50b834513fa1f8c50883cd29b2051419d841d0b3a35421e6c6cd2f990cfe3488a130d2a286415e81e5079a45ca124c12f2151090e124833f048510aec2081e103c627ca202c6d508090fee36a83fb080b021c36691d88807105c9b544018806299c3f48a5087f70bcc04a43b58a2228f21b3ca690fb6299a1a2ca17128e286a191c41d26410b860d68a19142e1f5c3f18a1b2b822842139d1cd234a0a0c8b941b5836a4734213910a836b108c2129100812b1b3404386d523b23b0476181ad068a02543d6869524020b8421189c6812b0d140da8401012a4dec1b94095835a021c36a91d9012a09cc2008367069a3b04233846506460df41c48405076a285c4f489c70e221f5c3f183cb1436284490083eb104a4ca43bd85990e660fec5078a0d00ba144406a43b58fca0bc44ea427394320bc44eb41b5868a02541b3834f036a021c36a91d90cea06b42318691076a0e2c1be8389064209cc5338a1914ba27e44b88717084617942fc890511e6208c498938f2ab228dc28f8935148909ce04a83450d220ed41c581ad04e6100c50b840b8fc62842201c7e50fce293a139c1ad068a025434883b507160e24202837d010e1b548ec840304e510164b787e512c1100e21189e9079b0f344be4273835a0d140da80950d220ed41c5832106fa021c36a867524020aec1358273142617944f48a1706ce0d3c231871d0bf22414479882312624e3caac8a0d0a3e24d45074273810e1b548ec81ad0036109c139911c876b02541b381b5010e1b548ec8675035a26ec19189ad137e26e49a0838d0846179438c89a912ba17e4b5189051362208c9c74345812a021c0d6801b00420e1c1c18385137a25741a289bf0fc626dc0398f4d00c210aa1a2c69505c2269a04ac1b5010e1b548ec8ec11d8606b404a87ad2402108c34a82e1134e271c4e9845105fa4ddc91f89c30d3e2762170c0871d823b0c3d692010daa4764155c285236d025604a86bd010e1b548ec8ec11d8606b400d82ab08060ed417084232402566c15d8b551fb60d145b18287236d100e36a96bb274609aa1dac087076a1b548ec840308aa2b9c98444039d823b0c25184a100361194acd82bb16aa4d3c7ed960d245a1e041cd91b7217a0a1c0ab8976876b021c36a91d91d823b0c0d684a30942119488e842705c2116422d8359081609a43c0960d16a90b860d68a1b14321f5c3b28a1685571b5406e841b280102560d68021137e025419189ad0ebe03c437893250131025635e8095055606b417089c10f9a5d5437885d70ebe100a170c1ad0fae1d944de409580420252155c0870daa47640d68021223a109c4d6845b086a103c04e41b588ce118c311822d01bb008404c40878daa119c23186290556037404386950d1a0b8420281b50c7218dc5129387135d0b8623380270036118c5308a5b13aa187c9c386b3137a083c4f181e305c245a20dac0870d1a1a5403e82ab0c521b54251849b08ce009c00d8463080a18e40da87430ede524c3d6934b04260ed4217c6b10c3d0ed624d801b076a274a0dac07d035a10bc3ef87dd082206d423384630e8a188c3d6843b869a4c1a217c46708c629949c389c08823119c2318a15270e26b2202c68d00fa06b4233846314b21d1430f86230d621eb41a6835914be11543ef8a12810f0374155862908ce118c04384050d7a187a202c1ad14c2298c31e87e3144a06d62658a4c810f03741558629035a06d4530832114c626ec3a687d714ca4ddc4c584052bfa1a444e980871fa910160d6862901ba06d41558a6114c61f8c52683f50c6e132c51241b588ce118c0da861e87eb119c2318a59270e26e20dac46708c64e1c35889bd137e1f5c4e040dd8c52119c23180dd0c460d343b240f1937e1f6c4e040dd8c524d043a0807d0556009c00d89f501ba1a5434693310e4a1eb410789d3137606d40f0842f1429037631482ab035a298c06e8a650fb64c0450a40dd8556298c31486d501ba28543fb84110de21af43fd40dda68227d438e81ad00361194012846306d21f9c1e08a4d25e65a8c4b680dd14664e3c05e8893207a208421380f11482166428142ed8e860b8e3b793ee85570aac1718629080a100499882ed07760d1c36a86bd05e20f3a1ddca170c56284a176c2ab080a0b8c314840126620d1c17680270036084c30a86d507c611441fa83ba880b0aac0d6869508761d2420284cb0455114617e93770d7510ee17682bb0d2a0b8c15586d5035a1af41e783bb084610ec97e822a888f29743168a28887710ec97e8a668877132c0d692fd0876293a176c2e30daa1af4176443b942e1f649bb8a68880b18ac52487e314b90d1e4ea862b13a10bb63148b7504d508ae176822b14450bb6316834685c70aac31486d5004e006c176869505c618bc3198a5b26825a8c108862f146218d45118a5d0942126c35e84cb079e29242b882390aae45fa171c629003600844dc862d0c56) (q (ReplayFast.packedGroup 6 0x424251849b00360b6c27b877527ee139c1f3808f13aa01a43088e6f019d139e00d802501be139a27bca35010e1ee40848027003600943d9937d0e62296c4fb80df017e139c1ef821313aa13a60f3903889cf128424d801b004a050c272c08d00d11376250849b003600942288a4f0e861dbc03e93ef0e5e1cc42b980df146a27dc2ac84cf817e414a22fc4672d8105f6233817c88bb033c4ea445188a2295c3ef8a4e88a31fa43f08a68887b26dc3f489bc886b26dc3f089c0885f1b6c7a6440594921fa452d43db863647ea1a3ca1303be119c013801b08c627a4108967d2712224450a89030c5617942ff43438e9a47ea156c2fb079a1ad455a82ad0dbd0cb6010809701321ad4ae042fd8e5228dc1c5846508c61d94aeb84f90c9e29145148a6304e7143c235921082fb1c9c32886088213019c04381ad12fa04240be898f04e61f9c3f0899113261c943b787b284e705f44c78273292a25e2139c98702fa263c084806712fa021c251849b00361194012831906d209cc4ad80d705fa26443dc8725074e13dc3d987f513024fdc3ba89930e4602f49c783e912f64164829901f11160a04255853d1132158ca3088e50cd2245a17ec31902fa263c084806712fa021c0d6846708ca1e0c3ed868f13260fb416d93290f0e1ca482980bd130109ce0be898f0212021c0d6802700364bcc40296b313221c9c16d865d0f0e08444c4917e82fb019c4be81ad00421f943f487df04e62642084c06712fa06b4010810902fa263c3f487df04e7261c4c9954f256202720bec06712fa042404381ad08ce11943a08273130e1f844c9807d2c8a05f2139c06712fa0424402895b0ada2604012801b01b2128424d846508c654dca4a834f12f2503405e89830a264142084c1ad0942126c00d8465004a26442bc87e5131e1984a4a872901ae13d206ace2d2c89033e45483da812b440484c81472079019e11480d5019e021c16d8095035a128400d8021004a1b6c22c80dd086a0e141bd810907ae0f940a180d7111a26444c782730fae1e1c4c986b52eaa59242e780668213033c06e843506f60e141c18351079a021c04a80d50db6116403e81ad004e006c15e963d13aa04244eb87e30fae273c4ec8ab5055b132cb8b86628213119c00d8465004a59144bb80d7036503560678021070e10d404c40cf812a035432d849b019e133206ac08700fa03545b08109088a0af406782ac857b184416d42ad886e110c2228b61010e06b4233801b08ca00944ea89cf12ee1f743f189d913ae1d0caa1876f09ba5914a5087b300d21cbc06f410981aa2d8404381ad01ba033c180840d05fa5d741bd96e315ca27544e787dd02121ad44ec41098fba1f8c4ec810913ad035618380d5010e126c00d820f811a0b1a06ac4a1004a0f841eb83e5028610dc04a81ad0942006c23280250d82566cbd780d5057a09cc3e680690de257da06ac4a12f5e06b400d80250bae071c3e880d700d226444c787d7132502560d684a1003611940128463065a08a49808095041e0f841eb83e502865ebc15684cb0bae071c28180d709e201a44c08991131e25e44bf895b13061c6c158836f00c20352156c4a12f5e126c266827300d20ab4c0b42739322263c3f18986841f021c1968095088a0b6c1148611035a0cb41149301010e0b6c04a807d0942119c232802512ee083c1ec814304e63b0c7ed90bd2c8a055c916427393aa119c2318343270e09cc217434388ce274c19e83472b8e4e2a107c9d509425ebc4eb87d70f0e2764916833f0685025604382db26020cb4114802700361014183830904e6025410788a913aa10be4d3863913a11016202808726020cb40d686df044a114416d807d045212840108025085e476421e814307b2026430883cd068510be150842f014604ac88e973f13a1114603e8229094200941eb8143087a10bc162443da3b242648808149131e1d348e9442f8036008405080a31ca610f4793440580fa0cb411480871f12101436f82251f7610bc1628e0d003600840528f05087b02647b482d92e6e5022217c32d0452021c2028fdb05b64c040d6861113aa1d347ea44059fb60b6c013801b060e0c24139820f11525d7c4e84095a47a3f6c8db8095052a25da1fdc59d1049025604a8fda87b73f74b169184865b0cb418080dc867f119c231842e865b021c196801b00420374bae838500e608a419f8fdb07b6476219fc08701ba5d741c38229065a006c010838500e60dec23384630876188c24d823f08b2128400d8025099617740e280d7161a1afa196c46708c64e1c22883090dbd0be66008d0d052a17bc8d2427388ce009c00d812b0c120cb41054069825201a204ad11d1d823b0c21e814902c642f4916944b05f213b49f740878d7a008404c80870d9a3b047618273080a025411986d5081a0b741a6843b08b657f47ed833f07b702847a6433f80364f4c0e0945e857b0af419f8a570fae294219fc7dd0fc629aa15eca6714d21f6452740cf8042033a155c72f09ed09ce366827305560aec1fd8095010e460c15e89e903ca1a4450942bd87f6021c76082731d861eb450c82ab057e3f6c0d684a1004a4d041ed8a1712fa050c3f190bd1422055c0a4922d0bba4472155c40507f6025417789c684e710141fd809504661b5415e89c705560cfc1398297068b0a148af433f804e) (ReplayFast.packedGroup 6 0x2c400d802501ae019c24d897113f206bc05c83bf208e40ac1f6882529424cf42c640b1a92a01460d680b100a2032419684008193014408480d5019228141d680b1004a12840a181ad09ba067c95889a1025e38f417682490e620ab2064c051016203240da858506221cc417640c980a206b4200832d0161014605880250212128406a814301c2019c04381ad08ce118c50b89fd0e720c3c0b08a1900a20b6c19f87110f0a1e1c3f18321142205cc4cd82e1083a03242ce869d0d6a283c3e7810d0de208743048a130776179430c9217246a242427f86ec82c3019c50b80b101c201f4176872d0e62284c0b086390c5610420dac0b1035a006c01281b502c2037c3a6872f1d6a0bb2058c0250212128406a814300ce06b40ff8a1714361f5c50c8229040a02c415880688163019c0ff820513d2285c0d68a1b0fae2864100801b004a15b406f80b0840b06b403381ff0452285c50d87d7143206d417141ff835a042406a80e1040a07fc3ef8a09075a01f419d8347068648021a3c46708ca5914ae387451d86297c3158a6486770cec15885848677009408484a101aa050c11481b500d107fe0d6820500ce08040128109094203540a180870936006c50283ad00fa067c12482ad07ce11740ff42ad88ca2cec27342498212119c00d8465004a156c2b6964513ee037c51a80bf1c5d067e0848087003600943dc855b0ada27dc06f8a35017e411a06ac10900ce021c0d6801b004a067c1008249040a1dd42b495c301be161451a89f7017e0efc27b80d5208d09260d68067033e080408480870036009450b8a1b0fae28643ba85692b8627a406f8a0d0e2e02c405f87b926fa0e9c1ef8347142613a44e3420188a2508a0cfc067035a119c2329329104a067c1008401142e102c50c42018212021c250849b003600942b4872f01be15cc3dc83df011e01a4a5081b283ff023c034419f8672100a070c067035a03840ff8a1714321f5c3f18a1b14220ce4201810900ce07fc0d680e11432285c3f18a110fae286c19c808705b61e1c3c2878902e6266c36082e082e727f4250849b08ca04bc1cb90a92172227c1f6857910aa05cc0cf88fd12c107fe24d801b011a06b40708401040a0ce420181ff01c2019c1f6824883ff04240d680e10802081419c8067010e07fc100824907de0cac193833b2b820d9c17d82ad04424f4c13343678042027219dc6c30589092608481ad01c21004102833904921b04ae0424986761f94502824913410cee503824913450806233846504020cbc9944339894200940a183fb027d08161b387e50fbe29aa0ffc4a10936119403481ff0af103863148109010e06b425080250a02058418887310ad2050c17681b501c21f7c228822900d20ce42b68973147214a405d905081c30c4439882ed00ce021c0d6849b0036286c3ee8a1105c6023c3b883e7135a1ee419d94e706ee15542b681df040a25845068a130a52038438a84e285c7019c0d683110e620bb450d87dd1422009408484a1010e15a40a180690bba22320dac0870ad2042403381ad0936006c0da87b907ce0cac171808f019e1f7c4e341b586221cc417680250942050c24d801b036a286c4fe87dd142215b406c83a107ce0cac4e3808f019d0e86508849b26060e841e48b811f12052c7b943c980420ece0e18096874342a47e4812f0292266c0e1910a836b0c4439882ed004a12840a1849b00361f7c2288a090ada0eb406c837f05c642a41248335036a2692171c3110e620bb424d801b07ce0cac04780cf13b1058603381ad00360094231816101be035c39796cf056215b4171845106df1d0c3b7807d27dd0b8e5078a110a2e1f7475a8eb705c6286a158c01b004a037c155c72f08ca13ba0b0c10900ce021c232858513d20dbc38b80b10f720e9c0b08931112e1dcc1558a0c82c30dbcaac84f1141a038428889612c32283a058c1ad00ce042403e849b0036166450d87dd142215b450680bf01aa411c1e483b3138e27f4a478775074202c48158161011a3d8a058c025094204fc2328463038602c4a0682b120a10e8601083a1013916663b787430942126c2338465004a59149f7872f141a15cc05f92b1208e04fc1d9820113f916160d684650fbe161439784f48b0b042424d801b0b0a16642b785c7011a06ca2e3c109094200942c68143294220922ccc1090936006c272808720b21ee408484a10936006c012814307320f7c81d808f03663d8ca5082952a8627622c6c49b003613922c2c109035a128424d85730b0a16348238425077e0eb481589fb13ce174c412458d894200942b792b1027e08042c6824913ce02fc4ff4249875a09222c6c999017e26722c2c46708ca03542b7874300fa59122b7ca39017e27ea06ac46708ca38bc06a45018212019c0d68467003611940128a1709ba14042b68a350ab627dc06f83bf017e38bc716856e8ab706b40848067142e13742b68a35010e12842338465004a0c442b48143140a0eb42ad833912de02ec717856fac8a411a19cc7310622126c233846506fe539c19c9645183a38fc717814f1c19156e00d80250ab603622b4c7310eea0f743da455b86fe1cc426e84a1093600940a18a05075a117419a90a9025e26840dac1c3036a442c97c81491f91117624d801b08b914062328b3b0a0111761f3832b011e1172280c0870f72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe5e4db84630dae132cb8889ae85c3277c40989dc841f1f541b9849b00360f3450a89d30ffe203c5328a610e225a1c497939b05c2267c1cb965d14060f5c10743978afa160c21f8a4086f3294428b84cf14890cfe2be85890b06268c21f8a4483f70cfc11582f308c61b5c0fd84cb2e22282a19fc81303f505d61d3817512f1071e12089cf13aa2764b44892f12624e6c48082e1132e071c1d3817512ed09061f082c283b7076c16d422b80a20dcc120822b00ce0dcc23384630c521b1430f83cf13750cd631589b88483090431482b9b02e118c23386290d8a187c24d84cd101a0f0c512863d14c109061b9822b8dae47620fdc6d70481071e207801b004a0dec19a833308a61cdc5c180d8822f293c22b89de81cf006c0108073022e013a06ec1c7259d034e1cb89be81631c9c00d802100ee01cc32b860c80cf019c23284630162138c52240b180ce02c41fd846309962944c0b807112e206e402e84672712298c250846501ce146406e8a6706f2034c422893b03f60ae4315822b14ba449439997af09dd0ae652884a10936119419f870f08a108ae250846708ca185c3158a5d26261ccc35e84ef2f5e44ea0fdca6706f2294451b9547034f1f5402840ddb02e01c44b8801b004a4bb415c81a7146e27e405e90508163019c1fd846708c64e241b98a2901620374522851d0a36143c4b88a6727ea28da06ec01b08ca008406e40b180ce28a423384632712298c1fd83730036119401080b108d6291406ed6192b7a01d41d040b19452118c92684470c621964533406787f6119c231938900fa08cc1b9801b08ca008402886d101ba132c40688130bb617842ea850300ce02c403a84e503f601847a341fb941606dc88b40b188c6119428180b1045607ec5059117036225fa115ca15222e06c44c541fb8c62488a058c23308c629845138a171486445c23581a91da249348f089a107ea0bc4175818f025607ec4e1406780a2204c406846708c6102c272806714c2289c50b8a430a1e11ac51a9313131e08ac0d8912a80cf0144409880d0faa119c27480671416287c2888a1d01624c4c27889eb0456139a274c0510faa146c2938a0f148228b431880b109e227bc273c0b707822cfa272c01b0042118c03a896d12de258c31897108817102c513851d1485102e28f8531143d0e861a7835f04dd037624d846508c613341d080dd0816138e28195152819137617384dd0a52149452744dd92d209b44b7440b88224bb426e89670816259226ec4dd0816146451744dd947a1494516441189ba104451e852f148513764b4896f0a2e259a267c4a108ca118c2818439a81a03e42d440dd87420fec1b98021099e10041c180dd04de0886110809881bb0e842678401070603741fd83730042137421c8f6908a513761c180212d76026221cc3a1099e100402886c50042093404c805108720dcc16e44cf81ba445a1d0c49b099a0fec1d040dd893613341fd846301ba01c4247443f88ca118c07c850a81bb01440e8843f0d8a0dcca0080dc88bb119c38787110e32182452d44518aee13ba215c05d091d104628f8519149d102e289850d12d1100e2c1855724dd0fd611583f5144a18dc5304401880206dc0dc8a10880325840de896887f71b5c02843c9a6ce10c21e3c46323a10eb6bfa8098874301c4c0b439793520f044d643738dba01421b6c4a52a750d9e05393b28693029cafd426d8a4609b20bdc7d902f50d1e0378b7486870a14aae433f86f22e3a19dc7230ee50ce62328548865b12ac537432186da4e3a187c4ab3071029e66d80a685fb0f1466642e3897e5cd2170c7d90f75098e1c28cb881d703ac13142b184426092156c4b321b10926bf49500843b135c59a42198106473a102c11b23e907fe2559452836b020cbb641af88fa40720cfc0332f1505f6255972082e712b4609412f89565e52086c4ab28250426b76979281e31184bab40d5885626e44d481e7134d032610c821b13c102e62cd819a8163119447e4087810e4dec3288372810f1a440be406788ce118c5129389135d01460d680870212014406480b101aa04bc08682db00ce29ac3c3905309e215ba033c051035a04bc033810901aa043405884a1004a1f6c4fc80f112e206bc05c902b0b1a060c09f40f1810e01440d680c9025e019c0be8a5d016227e406a8109004e006c1c686612d6628dc17e97d5017e03c40f2903880cf0424028812f01aa04340588067010e06b450c89e905b61e1c82980b9017e25843308a0c825f04bc028872501aa1d0408484a10936119c00d8465004a54dc046834927de59143ba814302c305840328fc902a23dca0b0d047203e05547b1412f80a21c9406a8109010e128c24d801b0f721ecc9fb84e481ab02c4028801b004a0352064c0b100a2006c01280c901ab037c33080d68193019c06a80c913d228640288109010e06b42338465021a1a3c1f693290e5228342ae84ce81ab014404384a109361c943b782ed0f660d24a9b40c980a2021c250849b0036009405880c90cc215e406f80d50212006c058802500a2032433080df093612842bc89f9146e02fc829855914a20ce42c640c981920144058801b004a035c086808701ab035416d410d8942126c232857901c31ca427a40d5835a1e1c08483c70162019c04394270b8e0fcc0d99119056a109c99340c98212) (ReplayFast.packedGroup 6 0x6ac03e879905da1d1c3a293c901c2285436b86c51da63bbc30b8ef48357019c01081ad03564e7c0104071804201c40edc1ad273e071e033802103570dbc10040778e821d0c100407181620084250849b08ce11943d3807d0f320bb43a3874506a20d843a093c9099a1b5c30480d500ee01c498740778e821d1403b8e391d363814750815715f903561d384a1004e006c012814307ba0f7c1098ae504d227144ea89cd067a0354963407785e601dc75f40b18162009401084a12b2d05d605f90668163008424d80b1099a605c073c6d70d9a1ee2070ca0f0b06286a03bc077138102c60338021016201c407081192c320aac44a8983130225f44c389750a1a0bcc8e940e1816201c40338f6d12fa261c4ba82f3037a4402069c4a1004a1dd43cb81431ed9034615580208193077c23389f703ca078452d89d50e5a1a62058c49b0999019e0d3806680ef0f0c2c4899480cf008440581ac804303840288067003600840fd807300ee01741b984a10936118cb0c80d101a60324406880f0162196c9fa96550c1a15c438786c502ea039c2ab850d23c626cc1798a0e81cf26dc52489f11422086c31781e501cd05d6033801b004207ec03980770192196c306870f2caa4fd40588051101e034436880e100ba0dcc4d88a0d146227b410d82f30c5e076c073c3c119a9032606980c900ce006c01081fb00ee014436880732c32119c52180e70996194c52793130a1a28d2073c0c900ce006c01081fb00e6586452189bd01a60344070805100ba009c2328a5b0c5e05d40ef821111fa039c51a82430a1a21a452789072736204c3fe9605142e29a427e966a82eb034403380c9137a18bc070821b003600840fd80732c32290c06980510da201741b9846502ea06ac0f283c703c627dc27e89d511fa090451a8a170a1a0dc452782470ffa21a4534939b2cd506ae36b918282eb019c06489bd01a218bc0708719043607ec02886d100ba0dcc17780e713aa27dc11481e519aa0e9c16540d380a21b5c069922281cf07ec033837305de0ba417989d513c6285c20680e71761034e02886c5244e03442318617242103460648067003600840fd807700a2071c3688373004e26ec530880f0162196c50a8a592caa0bcc0ed821122d10326033801b004207ec03b8051038e01ccb0c80e10faa01741b9871103560324068817501a6474a0e3c46708c6192c362861e82eb0ddc10d8633129a091a069ca4d0a2e2902068c0c90356019c00d802103f601ccb0c80e100a201dc1b989b3136e145c1fd80d323d903260d580e100ce006c01081fb00ee014403980c90dae26dcb0c89b30a2e1b4423380270036119423186c50c3e26ec068817501a6071c47e93130421071e4db84a1093626c42b8855724e1034e23184670d8a187c4dd89b71366145c3a486d10faa128424d862b01a626e43ff93130b4a27044d88571080505d68c191930c2e462a068c46308ce187c4dd81df2446358c19a40c985e60ddc0d580e10e2201443ea8067003600840fd807300ee01741b980d1019218a432586532d0e24dc43782ef05d205d44e78a4d14920b84ab981e5081a077c23b89f082eb01443ea80e10e22032431496871262240449b886f00ce006c01081fb00ee194c32586cb035603441bb805d06e60ba4107821b048a077c1148175058a27420bac1df00a21ffc3a480e10faa0dcc0f281c7138a0b1c0ba89fa841f0384028820f13c103260d584a100ce006c01081fb00e6586402880d10ffe169423384630d8a187c0648633149a299452085830a2e4882064c46308ce01440fd86c50c3e1b4406883770356038438887d500ba5a1c49b886f0456091410d80c9149a0bbc107422b80a2019c00d802103f601dc36887ff03561d2407087d500e60dcc0ef86eb244608ac52482ef03ca071c4f8422bac32119428b826d147e23f40f289ee81a30ddc0d58067003600840fd80732c32038403b805d1422283c174851713ba03441e68937142a21bc10d8633048a488c50884a1093611943298a1303ca27a447e8571141a155c90f41ab80ce006c010964f03f50386033801b004207ec03b84cb00ce006c01081fb00e61194528822b0232586452281ab0a2e143453380e1146d06ae03389bf03562864179837323a508ae52881ab143206f403389bf05e6014400d802103f601cc1b9822b0ff2299c88196190a2e2912115ca51035628640de8067137e0bcc1b984a114d60cfc26785a5220d06ae5288067137e01443ea801b004207ec03983730ffe203c1c28a6b14ce0cfc1bc822b047e114c1d381ab01da013c4fc95e3125e24c49cd88972cba59f450381e107ae275a0d5c22b00a21ffc4078a6706f22944535833f094216a44d181ab226908fe0108f688457294402887ff14d60cfc033801b004207ec03984a10936009422481c10b5204fc11489910aee2d420fdc05103f618a415c81fb0c52019c24d823f08c6119c31486c50c3e26ec40684cb137a18c44d740d3935a26fc31489bd08ba0dd43158755137224c46b1845f112e077c4d480d3063d07ee033822b03f626fc1cb801b0042025c36286d7079e10fc4d98f4d014a02841d0959b200d0e862c183a113821ffc4d643cf804254c41158f4d014a44721e1c57d0b0610fc4d943a18afa10fc4d9858313821fe4a4489bd1356145c1fb83af2a89)) (q (ReplayFast.packedGroup 6 0x5f221bac32b2b490dce3c4941086e352940a1436f89da538a1b5c4eb2de2512cb944369ac1a0aecbed435d8a7a5d9a0a0c39b02810d4e00b95cc85d319c4174433fac6e0d0a086c14d0a7a043219ec4d70a050cee2a28142866f05dc9f84335ab3a05dc2d5431f82da5f8a188c2df074e108422c8bf086173d2cb698f3e860b3cc42fb8f4e85db00dc40b42e98a96050a173cf112a0a3c62170c5f3286509de16782768487090c8ef842523990ae601c950d260a012c9d182dd28020d34113820f00e50aae25d81ac84db13f451d42478f1a4f5a122c0ad28ce069a05fc31b09c2040405f4243884236020a5c14b27d90906040951e847f054483e4233838e154a00dc01b16d901ae00d806a8457006c59b4229803651ba111c01b0831084e00d97ea81f7006c07d420f80362b82100c01b044507f600d839483f7006c96e41f180364b620f3c01b2b0d078e00d968e83c3006cadd41db80364eea0e3c01b2ac906b600d95408357006cab341a78036535a0bac01b03e1050e00d84a68053006c014411782ae41f2083c9130cf503863bf83a281bf040c81540d582da50ea069c177032a51d483e40d18c2a1efc27d90be819301bc7a340c79256474a062c0c5018e34e428a8d30818f14ac28d8d2c818b347c68d85171a3102fe0638003018902ee25c93d50f625afa043c01b284246b43e7407780660194045407188c214eca264067895e52fa028c049090214ec9704027a05a40840a59048804b0d441ae845480430dac5cb401b80a200844048067004200940d381ad1006285c0338025034e06b4010801b0f2e1e8450884a108ce119403e87f30e1a1d1c9e48a0f01c202ea012c1a7003600842338465035a1ea43d08797004a01f4176870d004e3a9c25093c90e821d1c2aa8071010e0efc4f789f700ee02ee28b8edc810f263c4bc899313060dd438b85830a2e1cea03bc9fb0b0627ba038c9f1077e261a013c1b1037a261a012c02100361e5c3d087a900ce119c23283110e1a1d1c1a88741066e0094200841103a2395a012c4a109364dd200dc49b00360234012802100ee009c043870f0e5e1cb43928731017608cc16f806700421f54100954f06164da41d383df00e206f41b887e9254227dc064933680e3285c50989e900e2602a043c07d004a008417686dd0db6019c0d6875d0401009e03e802500ce008401382ed010e26b421a80ba810f01f401082ed00ce4c5c10080ba804f01dc01280670042119c013801b08c61cbc39687250e62021c50b8a0d142626b44f48523060a4e244e38213142a079c1dd891b23060e9c36c86cf0f71021e01087310e4a1cbc3878077004a06f404389ed13ee26a43f483750a461d5417f893b03fa276a043c0210e4a0094043843d0175021e1b48077037a008439887250e5a009416f830505fe021c0d687e9080a275405f89e3254e0fe49c240bb8dba06b2043c6dd004901de0338a1100ee06c44c3407780ce2844012802101a627c403b870f0e5e1cb43928a49149e01c405d89b703ca021a05dc30505fe273c4ef83f901a1021e52782df0c724d6408b82fb139d01de0338a1106d201f416f802108ce11941768a5707fa01dc386877514020ea421488af111e035405d81ad04024c5c04389b71492079427940d58d2a1a344e792a71491034e03e802500ce008439882ed01a61b4c36781ad26820802069c07d00421cc417680671422009405d81ad04021b6c9a040bb80fa0bb452b83fd05be119c23187d50d8e1b6440186090c3e293c52480bb149901de50882df08ce1d143a08077149a293c0d683750da61b642188609115e292449981aa81a30da416f8467077a10a4457888f254e0c7c52481df0e5a173205fc9f7077a275205dc375079206aa058c29f223d01c626e82e72c32148c1da402580ce008400d802500e210040e880b101761cbc3d18731295e041c4ad898112f202f605e902a817702fc03380710802074403e802105da02ec2678993094216944c18583223502ee05f80b100ce01c420081d100fa008423380bb0e8e1d141a883610e82394472c84070f4e1b5c83e860901a902ee23384650f3202ea05fc0b100ce01c420081d100fa00842338465130e078472880bb81a61c32058c06700e210040e8807d004212842338465004a06b403b80b11422261c05d81c70e1a1dd498b8143136e41f417993a48177261c03381d10042006c012872f0e4a1cc4a5781db074e041a058c1ad00ce01c40e884010042006c01280bb01a2036405887250e6202fc10040b18fc2019c03b807d0042071c17680df132628e42b780b081bf128c24d846708ca0c441a982ed0e1a4fdc0bf89928177019c03881d108020084155896112fa006c01280d9141a156405d902e81631564817407180ce008400d802501620e9c038872f0f461c9439881ad0402037c0ed80bf12fa283450b89e90ab2148c0ba40bf8036009406f87e92a9e28d44c789f713c6156405f82eb2085076e0338201004228444c38a2f149e27c40d883750676225caa788ad13be0bac9b940718162019c01080711422261c0d881db03c3019c50883a70042119c23287d50f4e01f43cc82ed0e8e1d143a08a57147a293452783fd06ea10b445789330356292430486290ca61d6428d8a2083571c4c315875280e302c403380210942119c232846300e2) (q (ReplayFast.packedGroup 6 0x1a8e30a86a28d4b528c961848a8d3f12b4a99469980ae0d04aa989452f4e08746c8469785420a9c8b545178a76145a349c5b30781145e25695130f0e145a31ec6bd05b50f560518f26822f02141ea863d022d191e04f914a833f19a414a819e87a710843c683d2847f12cc323415d82ba08fa347c4af00ed1a0e381867f8e0e19cc19c467b8fe61692214c21d09ae1414951834f06b610a2070d75301c2050a33cc6f51bd5198e9df93228cc313f45a7465da5be035232ccf4b0b623d2232bc4b303591956795810320651946270902a8c9f151c0a145eb896a150436885cf0bd508ce11981428177151c0a1836f017517e625985f88b971b042e5456189660ab42b085ee89ef173c2a093ff27c10a2614484f688df13f4237428f8bee0a3cbc8464d8e9a2b4229bc4e102be040429b45658d923f7a29bc53711a21592323c1ad0d5658ca29ac4b3048911be23788bd11b614d2322c6d1224518f6042816307a918ee23f848324bd019e95d80668c735bbcb65463389962d32318d5e123fd140e3ba87b30e5e1cb428146239ea63cfc18f93bf289114462218510899f118426741138226509230fc02f2a4d02fe0b580be8c3712fcbce45078966141a2fed2f30bf91866260971e86ab0d341aa41fb896a07ea0f8c4b503e10ef640a83bc80e312fc03844478cce3ed2188c19d062110c6349844684bb09747db435786ae10c2309c6dd1ea518460e387b28bff12b42ff41418aa20502130c61704c117fe0b4958a8a3f185c23e8d5d1ae2147c55b4533854a3f82296c4fd117a236c299404d8bba12cc01d8119091a5e6c36b80752726543c8b7804d0a5917f69a096a301b5059e01a816685530aa4b1a428389820a0a2fdd5932d4917e62ed97fe8bcb17947ed45ef8b9e2e622f5c2ad17321cbc98d85a68b9b14fc15245a78b9a169a2f3c4fd1ac1177e7f085df1f7517967ea84831e09177e2118fc88ba7118c6db45cd864616922e5c48f258107760ee80288b930c3c90345c78016000443181e88b53219c33f45998096025c0cc8099280258e416e458d860a08e460d45898a7a5dda2c2c8830c3515e658883f8840b025c00a82048aef0dfc09343998732515a122c547048915be0aa8f188adb0b54aaf449d8e9a1efc3f5400d8cd2003210cc53b0431078e2a096e703c612722b4c031005e40e22b0c72f26350bb617688b88abb0d7cb9c455b824e07422acc0052c6900360a6853d052600322a4c7a51f8514ae58880572e0a0b741a6822d08f24e04109452983065244a2c83c88a2f2444991433588c214f403f866709322134078891d1172185c97094a70d42002427d87bd0669145614a93f12a3220aca6d44ff8efa13fa288c3e906fe0742285d56b0d6e0efa228c39f0efa1142281d7ab2afd003600682468a031584a7294c0801b0e4c006439987324ab227fc77f028513de11c85f7006e5194b57952089cb544c415964c868705441a1853f09c90f1e3c583c689e700f4b9b8072853b0a7414391a489df13442b844eb9596151459441678636059c06040eb81d60d4a22bc7bf08ad13a637787b2886f110c21b836489cf14f46c244e587264f1a245c0350532022a168c48b05a247f2245c16d091508d611a91fd02aa42e211ac16d0469137614f82892349136eb828eb286d702b4bc2836a899f12fc464918c897715ec7d6405b80ae5adcbb9976100b507a611c85f703d1129ea78981e894753bc59043b5876a2c82250c14309371adc23c447781e222e4a5a446796425394ac544658bee460213ec4ad04f90f3629f83cc88c760843e58779028509e60ea828d1abe09e222bc2cf08ad117604184c30cd60b3c22e445f91be255a22ed76b288d115e33594a32c6e1a92151c16b1ec509f601a82a32fc90446088827c88a310140a14373853e0dca1b5d4e106d50bb604182ec848f12ac12340d58956035221ec4c1104d034e0c680d285070a0c57442198982086218fc4ad063d0d76255835c86ab0d5421e425984b25e32190c7230641111e03e879a8433118410c443f8faa1a3a21ec35f11390976a4a92d504ba083221acb570fbe2d6a218c04b012e3da401e834f06c603bc11481ed28bd10b664b8c610fb632521d8c057076109f654c827d18fd10a622a81c8883b2c7458c87dd16250ec604b8f69076105c63f28170883329c45a18b4688232e1c3ef8b8a875f2d2c5a487d7168d087e10f8b25165a0ebc593440f992a324c3f28c60881b50746848c1e8797107404343bd87820ef21e2cb1718522cc45c343c196de577c6da87db1a710ef61de9206876301f4aa994390d665b621d5cccf16362c1c58442fd875656dc17e8cd30762339a1dec3c1078a337c1de8d3a878b0f2c1e28cd08783310c64a83c118c10eae20f83ab2b6d102e14b8283234910163bf839e87fb0ff45f94403abfe4422200c41d2a850ff661087db18450fee0b597e287f32bd404b43f780760eea1fac21d08f10f861c983e08227010c19581132b450f8614281592c2e5e3c4514201840209a21eec4ad0a7a055c6b643cf8972151c0fd40fb81f614221e6c39323450f260c19456878f16f41e843c3897e13f42d896c4877f5e9c0a143bb815a00a21dad4b728e90ea679791cc8747136c05a43a1884e3fea1cdc01d02790e5ec0a8fd4872b055c78c4379839a063c0e84377855e) (ReplayFast.packedGroup 6 0x17c4ae981d103c253141d644d7b08a026caf681cc897b0b142ee84b3099a13ac3258653094a5d3436b982b0d82118c32d865f2d363564140818b031212f404c95d306560c945c6855a897b150c8ef82dd06c2044cb2283c50a92168c16d85d10a923eec33484610106019426b84bd2081174681f8fbc8b4712fc26191e689d70b142ee84b3099a60ac2ac90190132025c2758579a0321b7c35986af0286087423c848f1d2a09622b8c1d107ca15d22acd36d03a24bcc9fa95aa89d71ea43a786c5089220542a2840c89af12bc78a8f0d0a7e00cc03284e4897b12bc8c686ab1172406c416868e8273177425984cd0db604e220dc5dd2f5e13ac2ba413985f6554c09c43a98ba21124ad58545039a07449fa86ba856f017409142b3869a0eb212bc41b010d079e25e867503ce1bc4380867105d20acc8ff930b038e050c3bc82570d360adcc1786bd0d9a473490394c304d60ea437092050f7e30ac19c865d08761fdcaa98627186a18ac618433997f6042c3ae8c3484af095c0f342b38ce212f415f879d0d36095e98586cd2db50276b3283a5082a02720f3c6d504ae50f412b95fd0da2481c98581e705664f3c9ef946b27f2177400a86bd0d9a5724a9f869501320eb41d485750cba0d3443e870a85671af412b95fd03ce5a9457182ab8af202620f3d5fd260a4c2c25e81e70556587c2e7854125821b4436686872b9215c42a5920708b20ea415993cd0b461c2a12bc3392bfa095c26b85590b8f1b44ad34559a2161b542ac91cc84af1b34afe83390cda103412b4559814a3cfa26bc6892c35095e336866f29864c2c26b80572aa62514ab5969708f203e428282570dea0b7cb5b826b07521b441a6843b240e1edc3b084cb0e15135ea6191ff094e47ec25e848f260613c482391f91e06074cc01440daa7e1f4c1fac41b01350ce625e814307ea0ce4afe86d5081a171a239c0570ab110368e691ff09ae1c1c37a930b0da21af436687b7240e530c3e5826b0752183c2d986e1081a132c239822f0eba2e4a206c40d0fee0ff2370d1832356102490745c7897a0fd419c930b23fe45d48d486d5239a1b4435e9207081248321fac3f52bfa47f21fac6cd097a050c35e94c30b8e1b54afe91f900ae2514bb983f48b8f12f40a195fd26161b5413583a90b8e1b4490386e108b2442c12185c117e51b869d395a70aa5171e25e81430d7a57f423486d5091e08bc2e393a70bae154a2e3c4bd02861b44985826b239a178c2cb80970136611400a82dd25720d2c348876517263d0c05291128ab35dcc23c451f97f61f645fc45019b6a132c6bb44958e5e1842237c4bf08dd11c6b518fb729a911b61b0981882cf20e40b34457aa0a05e42dd8846889b12ac6c2400f801e125409944098986115a198c6f506a60cc405a43f78efe59921e9c53f02f211f417194790b8e23aa0ffc4e10a01059614f816507a6229c45288e5122a07fa1a3c7bf098616ec54d42718826026a0adc01d002a035a072c84f109a21ec41785592ae900ae0f584b300964f4c9d192c127f213340bb82cd0bb6477c01583632e0a3a5c74e8e9907f235cc32788f10cca2562015d3f900fa0d9c084802b007200f4072903d22023eec25984cd2582176c8ef93a3059a0b6c0ad97fb2c6a20c4492869323ad039603e8109096613342ed91df27f24b049d1869d0d9a11b41fb80e5220641048f584c304e2427432786850d6e0d1c5c943f7896613342ed86cd08da01f4084869d2582466c8ef93f900963da49d191d90d3a1d348eb903d22021efc08083f715b507ae0f591d500de3d220fcc8eb123a35ccafa869283d73d240fc869d27461b940f5844d24b2530c80080a3228631f4204444d83d607e437282df0d3a113423884892efd11c616f912701461b847f2444d896a1a749098409aafa4e8cb1986990d6e5b2a0f5c6e70da248cc0fc86e5089a1b9c36894ad08d21a7425a8463245a4e8cbc194c303d6133423d84090f7e48aa204c61727a611a4a7884c127460b346d38db30d4e247c45d8471001648ac27e96fd0c32470a0f5c61727a652b423494f10d3a530cabe93a32f06132c0e196ed08da147c937840903d51ba62658d6087ef5fb416e411580963da49d183f7044e0452370c4b500963da49d18039068e0b743708072889b1b9c81b844c8dcf07e491746e58d9a48ba30cc2870e7e18620fcc6e50dce44649d193d3091a31f426681c300fa01ec75d81f88dcf530c37291190d3a1b9416f86750dbe1b9c9d182cd295a55f4374922d0c2e484a374d6ab0cce484c91590b908c25ab2373d3a30912446463e85e109991b9605194c31fad1b8698197ec8a97152c0a146d992463ea22d2c611038e5fe22a5c36d0da6169221cc7030a961b4c21c85a48da7152c3bb81428d9f11847a2445f88be1fb21b8c819118e255448e83708d973f7c30b8fda8d4312ac29e94fd02191a4e333944686e31a8431587ea81b3036406d80ab2f5909ee439827a862f178c899913d0d2644d2059c31701665bbc1b844758a76565210cc4ad043111ce239847484e316ec13846c78db644da361c4b30ae117262e491fe8d7754fc40a46b18bea579a32ec43b2bd9019e01a806687331d8c57e42a782da1972033c2a70bee019c04542d383060b4c294844507320722355c53f099d14b6081847f0a5a463232ec65d0551)))) (q (q (ReplayFast.packedGroup 6 0x10247a9406780ce3c64b7a835e80cf04bc79c80671e9660ac1ea4067825e3ce41ea857d06163d3c257812f1e72142c34e93f903f2019c36b8f312032025c0bb92b3091e3c44021805a83f307e479f830b1e9e12bc333812f0d3a3d4c36f94492d362444a928f4483f30c2c7a784af00fe04bc34e835f30565bd41d4833f1e963c64b4d8f530a7e3d147a380f103f1019e185812f1e721a740338f3f07aa0cfe36b83a880cf0c2c7a784af06be5bd436b856f00ce3d32185cf37025e3ce419f83d51e7e1ec40978f391bba376c18586d11ea65ebc20484a50a8a150c1b48f30867f04bc79c82cf0cd60d7cc1586d12dea3d2c7a98f19067e511a28ac12f0ab5142e1438f3686bf04bc1ea8f38868f0d7c02983ac825f1b7409783470daa3d3c2a4869d1ea610bc78c85151e4e142caa986db1e8e3cdc7a685c30e9a15e426682ff060211ec2c781eb035a150423886b700360f0460f8daf038e18bc33985e91b51163e3c3810d0a6e239478893ad2af24c8c78245798cce12a425b84b31e0a07acc1d82950f0e4f0228ad5a7025d142e7a284c108c21a740978347085e3c640408f530daa3d3c3338f270d4245840f54469927e253a217d4f32a0603a21a3cddd1bb604bc2a483552a2a0d9434e85d70b9e175479382e303d63d1ca7997450a9a0654a8185ad126a5034381839f27a21104788812309c2040453f81a9154d04be234812f068e3d142178099059a3d2c36d86d51e9a3d3c3a58f46825f10bc04c84691e4e04bc7a5869d0dba0c042318f530f7e16ec69e81b116ed10be2348f27025e3d2c34e80571e8a10bc36e86db045e118c7a98f4d0f7e16ec24cc6171b6510be36e85af1e963d4c3df80571e8a3d1c24b842e88d312640978f4b0d3a03ec36e84cd0db6118c7a9847b1e9a0dc40f596f51e32020429f8469095e2c7c78244698f7e199c23494510b6e3d1a234c04700ae516a1b8c7bf0cce130c2aa853b095616cc3c38a5314aa36e41b893511b5903ee3338f4b09861a742d785e10bba3d1c8cd8f5303d61efc29d84ab28a2005400f805701f63d1423084fd148e11a2097cf4b098612a425b84b509663c147a781eb00fe199c29d812f0a163d1407885150bc23d1c0fc8f528a2b12d47a784a91e9612cc0f5853b096e3c1403f84c30cce04bc2858f4501e223ac36e8f530c4611d422295b28a17554c4a295e5059a05dc79b8f19072a1452097cf4b096607ac29d84b51e9e199c79385b5025e3d1402b94510f7e184a097c4b303d63d2c79384b71e0a14ec03f84b51e9e12a46c288dd025e184a1a3cf4b09863c9c2d79553128a0b340bb8f37010619ac1a384a9096e12d425984c51e0a3d3c0f595d9052a14ec27d962f2a3a23ac00897a4868f1b6c79b866b05c625140bb95531e960d1c36e85e2868f0b3402b84c30b5e176c3278f530d6e1efcb4b94471242126a171c5af1e4e3c641a38f0505c607ac2e785db1e963d4c7a384c30f7e5d4447888ed124a22ec0518f390a163d1402b9553128a0fe41668f3701f24a7c33597968a1752d421742e3868e3c1479382e30a16156e0518f388a1717547a98f1902921a7428588dd0ab613047a280572aa625142cd859708f25764a7b84c52f95156e78c853d095a020436a8f4f0cce36149f897751e8915260cc97088a173c6429e812f09331b547a742e3868e3c1434e8f4b09863c647938f4b02f214f42568555029202042f18f4705c623ac477882d11be21241f394cf001e000c24c808b0cee1b447a742e39e963c6429e85550b5e5c8c17184fb1e8a015caa9962f08f21314243850a89d73d1c78c8f27029a13aa1a3cf191e4e0d1c0f5814d1e8e55e4275cf11024613c4270810114e90d1e2e785db260a3d2c7a983471e21135e0518f048937164c2ca853909f6126cbf34497898613f430b94b5117e22f449288ef0b1e165424b81772a5a1aa2098c393052603943348789277212f40018130897b0a5433493232772244400292e32a5a542a005c6190016068a1fac7cd03320fd2234d4990b1d106eb1d93031e150f9e25696a8846301fc46c4207885a31a43f08caa83c712bc7dd408783c612ccb7a807d074e0ea4a1c9561010e04e49e7982927be005400c82070312026435986af0be6050c2a18e950bba10dcb22841b03a1021eb7a807d28d6021a0f1d6f50bba01f4140946b15ca08c47e38e0503c61b62118c28128d62b94b7a85dd00fa0a546c18ea503c70ea46c495610886144419283a50f3e0fca043c5dd096608c436281e32ac2021c8ef93f90d8211a470283e72e0a3a5a234d5611b12110c288855919322d8a1f3c4690462177425986c503c65584043943923be4fe436090190ab2123c04c8097083a15e4357806502860fdc2888d8904d2250c71343a98966177436f8b7f07521d3a118c5dd09ae062c1188545074a0f9c36f8b7f2c8d0f9e11885390bba12cc266982b2d36123436b91df23ae0a968ee91d31e720a948e842318bba135c0c584b3099a60ac3a785732f5e050c8ef86df0e5e1e0c3cf86650ce617b42f8969b091a197c1d286fb0e0e144427a93b1107601541188ae5059a475c7dd83e72646244497188cd28ca511c8b843e7a3ca42948f78f3d0b9a47da09cc4b30bba01f4b7a84cd0272473416284eb1ab21b0432f865309ae12f42b997af02860f9c1f2879f0ce6) (q (ReplayFast.packedGroup 6 0x1efc008406788621b0a01bc7bf092d00462658db726da13e47db8d3d05e60ff2003c443255a011c2f081d0800b00147a8863d019a3d2400380671e7d001e0038f4b000a3d443628f53019a3d242d980710c7a1e1c29d80112872131c36486bd1bba376c01b8c1d1e4e3c1415e95611b1205cc0238f10819b00147a8801109961b2479c86c11e9a1b147a980071e9637746ed80cd1e4e362406884431e8e123c2ac81d10b6e1d34aa980fd056234e417992fe81a3033479396f51e3200147a886c51ea618f436486bd1e7e3cdc9f28f050ade04c2066c0051ea2004426584c70d923ce43628f53000e3d2c0ce85bb084e028c7828071183a3cfc22c96a51e6e3c640708ce480e3004426580051ea21b2479c86c11e9a1af479895c91ac61632008c0051ea21b2479c801100e24fe479380cd109e135c0038f4b260a5a9417340cd800a3d443628f53000e3d2c03893f91e4e16ec36480111e723cfc211863d0f121b047a688e90fde1d347a34071800a3d440088f3f0c7a3d24033c06711ca4eb41968f3680cf001c7a580051ea21b147a9863d09560c7c1fd8f052af23c42008c0051ea21b147a9863d0d7a001c7a58ddd1bb600447a484ab0f0e00dc79395611b1250e40238f1100ce245447193e902d2054c78293a71e31019e0028f510c7a1b147a9878709561b2479c974b1e6d011e22192ad064e4d340e880db02b64bec04c95c32ccd00de0028f510d923ce43608f4d0d8a3d4c31e86bd000e3d2c0518f052ee255e479883051e220a6c0af867c80234fe479380110a8e3c640028f510d8a3d4c0038f4b0b7612cc3648f390d823d3431e8f472b5a3d1425f81d309fa0f4ca74849308363c12008c0051ea21b2479c84b302861abc051809915c63c12003c0051ea2001c3628f52800f00147a886c9000a3d440088f491e72001c79380a31e0a55e47fe84ea800f54540028f51287200dc79f80071e9e37746ed982b031a54c42eb9561086e3d2400a952b2daa1e1c79b959b00d212f47824037800a3d441d386c50d9200dc0c685d72ac2502a01bc0051ea21b1400380371e923d4c3648f391e9e3c9c2e081651ffa0c4a01bc0051ea2004632b86af2aa6172a003c0050d7a3d42002c12f1e72019c0f58005000e3ff478c80111e9e3cdc16783e10da23d4a008c06703d600140038ffd1e32056429e8081025e3ce4255878d2e4e244448a8d8511c63d142b183411e8e16fc7934007800e3c1425b800500ce07ac0978f391e96130c0088f4f0cce0a7c255972702fa244479380fb274e133478c803702b20cda008c12f1e7200140038f0526163cc414b8f4b096e0e9c03381eb0d3a1b343688f4d04d63d4c23182390f1616cc3df8bcd186e03346114007825e3ce41ea80071e9e001403381eb025e3ce43688f530b8e3d2c18f85b30f7e117a003c06703d612b403f8005025e3ce4b9395e11222001c01980a32d323c447938f4b030e0d0478c84e71e89001603381eb025e3ce434e8005096a079c78284ad0022011c7a5853b09961b447a984630b661efc52a845d1e6d011e7828011025e3ce4366848f06820f52008c4b5025e3ce436686d100223d2c9db83d480233d4c26685af00ce07ac29d87bf0022554cb4b95d9059a0342008c5af1e9a3d1424b8f46800b3cfc03381eb025e3ce47a78667095600440388f4b098614ec0748f0500fe0a84023950f01463c9c0788911105620d4a2a8f531e221124a4883951e8e022c32c8005000e2d1479b82eb286103c603381eb0956199c46696a11e8a554cb4b82cd0d4503a603381eb1e7e00440388f4b0a76130c7a784ab025e3ce434e97711e623cdcbbf86cf036901c60388f05096e3ff4b1382e3099901c603381eb1e9e12ac09786670d3a01fc038950f01d23c6429e85151e4e5b9c1a09511059a3d143de84c101e25b32038c12f1e72175c1ea401189960042023c0fb06bd004603381eb1e9e12ac79f812f1e72051c7a584c30a76004478c803703063c9c2da84d71e7e019c0f5812f1e7212dc98197711e6e3c44798815f130a06d201bcf4b08f6019c0f584ab0cce251404b8f45008e3d1cc0f865904da01c2008c06703d611ec2558667010200440bb8945012e3d1402380711e8d0046096808100ce07ac29d84c30956199c0978f3900223c14150839527e220acb1a8003000e51f2008c4c300ce07ac2558667025e3ce4bb895791e623c4401b815328fe4fc4008846110c23d140f484871e99051e0978f4f00ce07ac34e80e91e32051c7829579030206342754181aaf23c44bb88f3100ce07ac4a280971e8a011c23084c10c863cda074d4f3032a03a420b809b308a0b720a3d5151bba376c28a8f27031a611421b81cc80cf04bc34e84b303023d2c2e785412a2a4b040338f3f055a17bc3d48b7f0b4e121c49a406783f2019c78293051e2206047a5982b1e4e051c25981ad0cca15042e780a9025e3ce41d3842104ee3cc49858f4f1e6e137416783932b2209ec0bb8783279a535213bc1811e9660ac793812f1e7210840fc80671e0a4c147888147052e0c6c13b8f3683033cdc18583a703f2019c78293051e2204bc0c08f3126164f92185c57d03f204b40338f05096604bc79c869d1e7e079cbb88f37011a3cc400a840905560cfc7a941f980ce3c140978f391e323ff49e796a51e9601042fc8f311e6e) (ReplayFast.packedGroup 6 0x48a20bfd13d013e3fea013c0df243e059406f911701be45f406f80271ffa489485b810d11c220e446e92bd20a2053429e80df02ca02a4a368177034a06a49e98097306a0014091801523f603c4538959b02fd057604f8ff681e302940b84027804e215c36880df02ca03c40ae817f0372116c002834d27461af4af6417f90ae54540b2806f06aa1104002817f013e395472b836482ff384c708836482bb059436886d508b103c6afe94bb08b1009e25a80df02ca074c0788ffd03ce0e9c07086d52b360054013821f0d7a0acc1994027874e057401340f183a612d417486d101be05947fe817f0daa13c435e83f501e22da45b38b410fb6477c0ff913c81e305940788444856b473488780a31f99074e15a86d503a50ad625a86950121074e0b280df09e21b440dc800527a6567c35e86cd064605fc7db81d301e22da45a08b6508be07fe05183a083a713c4222913d16d22d043ef8b64837306e405280a11f1906e6881809f1f7d066606f8165222d05c606f91d281e3059406380a3014a0e5c00280390b31037e01994c300664f740788165000a041406f40f1833205940918005006612dcacd84f1002a02640788597028605c441984cb0d5e500415a8a8700c62ac20b8c033096e566c00a8099012203c42cb81432c760bec34482c281e306e40b28ffd187200cc25b963b099a074c048959b002a026417d80f109e2059409195152bfa05c45608a87158607fc24386c10cb61a0ca0688b4885b143454442b582ca1114216800483ff5ee42df8f5683a7197cae490192dfd05c601984b7099a13c41d381e72ee206640b281232a2a07fc45a817103a6121c3608683281905c601984b709e222d42cf81430e8e5dc41d381e7099a358c03e83550dba1b2415a86db29be169408890190882026417f842f02e22b4456c8ad70aae48ba0b8c52315522b4c0b88acc885f2a3c2918a8a83ff00cc25b84cd074e079cbb88ffd02ca196c9b6965503a61b7415a8fb7053e0faa0e9cd630246001406395c92bfe2a3405297b8837305940918005006612dcacd81d3012258ec00a80990372133453c82fb0a46031cae48a7d014a29b432d842f1ead06e60e9859b14ee143c2658a72806700ccc0a81ff03721754a8a81651ffa05fc01984f108a2048c09297f7071a0e2403793d316822d9457b859d05e62da422fc7df23bd07fe0dc81651ffa05fc01981ff000a4f4c2cd84f1302a2d7428e8632837354540b28ffd02fe00cc233845f09e260545af81b91f11119e09181252fee0e2403784f1302a2d7c5a08af7037a0bcc7c2445f82ca3ff40bf803308a313c4c0a8a7483ff04140818f5c80673ff4019816520fa07fc002806f27a605dc88c902b220212b429e8b03125107fe0b2803301be0594019911902ca00cc21781651086017409181d280670cdc7fe8451095a01bc22f8033020207fc051909888bf01bc051903c88a3114422ec06f066d114605191d4888b4464217c651222d10b605280c6828b1b74b7c819501360b5c36a8145099210ba0a2c1950a9a00740a2805300ae050c27f8683281a1ae2213c09f22b1106e2e784b30a8217bc2b0867a82cf545496085cf0966150424386d70a96059ca0644178b9e12cc2a085ef0ac21ea42a5423f847e141a20ac1e10ae50fee244800487ab530c0918a7487a716bc26643958bee16a414741ff8b7e07fa1b4c4b3093e15ca1afc7250ec50d6e38386f309e9053e14a814e86831114157832b2fe65c3c36e8502866f027c002433581420012102cf69035602620cdc19b2c86060c1028d88865b060c0e643199b125584a1c800686271ba4bf0419b879256040c1972a8277105409d819a86171bc4bfc4305890e5dfa173cdb11f6e36ba171cc931f6e10b2158c7bf0986015c4a295530db605dc166849b12421a4a14fc4ff07490a4e04086a085131e1c331810c830f12b40c3427b89821a820bec6dd0b9e1b240be42778ce2050a005c66b059e185c0054271992e0bc469e426d898611d211dc7bf093107c60f897c6842b11440c9827083f31ec436884b502ca177423186cd2be25a8c1e241e9852645da0e9c4f114e906d611d823d21d106362449712830f130419a4185805a00120bec4b30a8205f42a54181896615042a5848702fb10e433f940d09ee0d6c3e64167842a13ba0b2d5a702ce0d04a8a940f25ca1b74b73818d308a059416e417b895623620b3c6dd2a6217640c685ab0f8e0594b73805505b9059636295a6829f19a4bc441478e4a1eca098c5570b0605ec47b85c4825f159c26c84a0825b17dc92240ff80ba04b407f810520d504b632a913c806300c491440f18d22358a018d05d01e200c47f040fb895a119a018c4830c52017401890c32dea060c919816901f500c608184830c52017491d853f029e02a407d8177291a00c44258167240d03ee91d8945303e123c330921c806302a40a7812d020600c4314805d076a5234919884b096617749fc8839091e030c06095530142137c18c91df0ae6111417d83f707d103c682e81030476077c314805d096e4e9c861959b27ba024400a818901320b3417d91df04d603c40f382db237a19a414440f182a20c6c536857715e103a6020947700b5034625295810306007409f40cd8a3e1f9c3f08c368173015c4a295d91ed203e405c4071830a0b72008c5b70e9a))) (q (ReplayFast.packedGroup 6 0x27ca0b40f7828a05742f180510db6064c3e886d500de001407b9137250249fc93897870f7e1e1c6dc809f0f7220cc7fa40f78db60d54312814502ba178c02881930fa21b5407b9139250a493cbc3823a81ef051436d815d0bc601440c987d101ee49441b8924881ef01bc00286d5028a1b6c028815d0bc620a493a913b0b661e1c07b87b91066027c7fc40f780de0014240848f1acd01ae7708ee31da23b744148ee480a3057436d8193028a1f4436a835500a201ac312813d0dde1be43d981270376129c36d806f000a03dc0d041bb8bc60d543128eef03760c8c77341278e82051436a93a70306026c18082fb16c6049c7798e19052a3a1a093c18301360c043a082fb16c60bfc9d386fb0dde0d4436d86d500de16dc1e084cb024e14a41a0860b172639d470e41278692049c9a6413d86920d5403e819306ca051403584a700a2057436d87d10daa01bc002821901ee0684225813d269904fe3c58787240504f60c9806f000a1b540a287d10db60574028806b094e086407b81a10306560400e844b065a04fc2a884cb01360bec17f801f002a4e9c979837f041604f4202970d2b8656c40678c6e834316dc2f183a10f7e0c4c0d0912b0e9a59d21d0d155225e43f48a284ab04ff020c43c41a181fa16dc3df8da106260f645298a550a26449c3c384ab0cce157a07bc5b700de00140ce81050bc603dc241874d080659d43df925b24d614dc8319579013e3fb207bc06f000a04140ce85b70742495c9339265238214ec26187bf0f0e12ac333808314aa09fc0d080f6874316dc253806f000a13f4bf08ac7085e55e409142198db60d54035862500a205740a286d500de001410c85e3037604142e183a106464a5c3c3809f200e55e441981230f722b4a191c5c300de0014082863b06aa18943a68323077a027c30b929b201614dcabc9070877b01bc002863b24c214dc8309579013e3f9a1d0d28b24aa4a343a6861706471ebc56742198306112c19681c90326060cac0801d027e1544265809b05f60bfc36d835500d618940ae814525e60dfc09e84052e1a4df45c992348377178c89f9129229645348a487870b7a1d3430b82e680d701440ae86db00fa064c0a287d106921b541aa95e52e0a2514aa9836506020bec09d850500d65e1c1d0405182ba1b6c03e8193028a1f441a486d506aa48ec02895e52e0a2514aa9836506020bec09d850500d616e42d8914682775c1403e86f50e061c1c31086732d2e131c31c406b8bc6015c23c95d929ee1adcb9284c70e0e1bccbac81430c2254a409d837f07de0ef2028c1452476057436d807d0daa0d540378625094e06ec028806b033a178c22084b7283501ae253806b1fde4e9c898406ba47601ac9d38183202a404404d82cd0e9501ae91d84fd0bc6451c8a985b10e3d014603e815d028a48ec0dd86db0daa01bc002807f013e01ac10c914722a6455c2558050843301f40ae8145247606ec0378005013e01ac36d86d50306026c166821905a60c8c3a592930a5a41d2035c6db06aa18940ae807d0692064c76c925d226249a41b2958105a6112c00e8015003e4194196934d00d605a426592f30d7d06ee0378005252a3bfc936852d20ee0b4cabc842682bb1b6c0a283490daa0d5403780052dea12cc2fd864f277a05740dd8451087a109e213901688a3015ca228478887b051491d85fb2dea1b6c253843d08833fbc8088f9709fa185cc118d5c887b0514253923b0966193c33296f50db61b54037800500fe11748a99157226212bc27e8617087a133c6ae85811c690c4e3df847f09fa0c4a217d00f013e4542201c04908dd0ace6bc80790eb906ee0ae86db06aa12cc32793bd0bf65bd40c981450fa21b54037800503765774159874d085e402480987bf006e100c7f5442f80de0014217809f22a910be03780050c8e1d34aee86db06aa4ef403780050f7e00dc04f912d08075a5c18584cb0eba174a159d14f013e40320ddc6db06aa12cc32793bd0bf65bd40a2806f056616dc21781bb201e17943df8403094e123c2f38fe8880701bc20141bb80de06ec002442f85661b6c1aa84b30c9e4ef4b7a806f000a10bc220809f2241110603780050b6e00dc04f8403222910be03785b7096617ec7ef803708063f4a159c5fb2dea05147ec817f80de0acc002415d8db60d54259864f277a17ecb7a81450daa01bc002817f02ba489c910922300de0014414806f222e48442dd840385625a5a0bfc06f02fe00121ecc7bf2fc22b54082912c874316dc2de913e82bb057489c434980a6064404b4323828a48ec36a806f000a07fc94890730a5a49a213bc4b50aa209da16ac3d90279086691d8ed91df63a3c77f82191dd5064e16a819301350c0e0b6821e8573027c88b42b3813e446a157c09f2231087e016830283ff07fc36d927e83ff487c03e86c7030607fc55f922683ff4e9c3338fd52bca12ac0a2807f244246c475b92112d420a54169882b28aa41420e9c4af09c906e60b2806f047e0ae20dac2c515ca2bb2096d241036a04b48cc41b58bee46220d4c4b7090e5c4a048c4b72b362c5404841a5836a100a0cccad515a61f6c5544171855e110419296e129ea0fca013c0272c7e037c0cc80c99faa027c05180c923a503c601e8348804f037c0b2911701be009c002806f298605c40518fd4804f037c01380f10dba) (q (ReplayFast.packedGroup 6 0x5e2003c09100fa0d542b682db02ca1b24006827b290a12bc0378005005a0214028813902fe09d400386db22ba08d404586dd105e0684471810702fa06ec18f80f684f70034257807f00a201bc0028eb71d7e3b2c71f84db0cce1aaa0bfc09100fa53b413a80910ada04e403e94ed2aa60b6c006808511525c141aa806f000a0144003823505920bfc4a8417d8b9247f209cc2db001a02442b6807d02ca0d54257806f000a00b4042805102fa12cc1a0823505f2022c41588b702fe521419486db0dba04e20d0c06f000a003401692390c6248aa0bec0910d921b6c0be417f80de001475b8ebf231a136a0bec6dd02fa0ca409c417d82ca1b74231856d00fa0d540378005290a1d1c75b8ebf1d96136c1898ece8273112c12a85fd071d045e09c851081231b7400682db00a201bc0028091022e05fc0be830c82ff003403782af000905f6006806f000a00b40be964d013e43d20bec06f000a003441788e3013e0034028907d3076445a048c00d00a201bc0028ac905b605fc0bb894501360b5c0be80912236448413d911682ff00340378005057212cc16d800d00de0a4c0bf85410a921b6c96085cf08e2006c247955303420bec0489123223a43d43a6829518ce0b8c3f08ca882ff05fc006429384f60a4c2dc86c922410a4e29f806f000a0034a3d809f222a34d4890427b8a7e0034257807f00de001433386ab01224454118912284f3173c2a0854a84eb1774ac2424ba57a003cb8140e582aa0e4c072813482f701bc002800d005a09e20a2c06f000a003401682952c9a20c4415887b257a542203bc0a9001a0144032853f00de00140248461005a01fca9288cf1056214440e827500ed041e91a923d24820c3c916409188ba0032019c53b0a663f7a006c6d505b6024436e8fe1028a0034364803302ca12447ec8fdf04623f52019c24b001a01f40a294ed02f61b2422382cd006609ec1498fdf0d2622a448e81072dc10a4e3408fdf12222334349427b801a01f40a294ed0ada05ec17d830102ca19d436486dd0fa201449788fc9187e0e041bf81d10bba09ec3dc8b6284f719d417c4033801a05144a2818900fa53b402b817b05f60c041aa87830f123f24028806f2e1a0fbc19283272cca0114019424b801a05947ec414580de001400686dd0d92059436d814483bb14043ef8d2082f7554c00681650d921b7436d806f000a02440a241798d920594028806f2032123c04c8699060e11440a1413b81021aaa019c7030e0202d40ee400d812201bc00286dd0db61b2401981450dba02447f0800d09660d5436d86c90066014402b83f9128a01f41698f692dae4a7c9de81432bb2132cb7997052aa61c240d0813b0dba118c04881790b6e16ec7c64179abb212cc03782b10782489c2b588b4827702447ec8033801a12cc36486db0dba01f4048835500de173c0d695150a92150423893c9277a006c1b2803305fe0c2412a958d2aa63e247f0813d08d100ce33a80910dba003496085cf0db611c42a485410966006c0378005091e0684aa98f891fb63f847ea82fb020a170c3a682e315a2033c17c83770245003636e80911fc202440bc86db0276554c17f8fd7006600347ed403381221592006c0912d56014403780051f123dcc7d68fd5021a17041ca800d006623947cf8fc92c124eb4358413b81223f5c048817b0d921b6c028813b1f22403c7be8fe90cce0204230827a827702440bd8787095605e42a495150d9201f4028806f000a0a4c6fa8f751efe19042408ab30c2e199c7b788b926ae092c48982cd02763474ba442939fbe14f404084ab000a23647e9417b8d921b6c36e805100de00147c0901720224014bfe8fee82f31b2436d86dd01220144037800502f2111c7ec8323062e0a4c7c09017200a020429f817a852712fc230809100a201bc00288291efe3e54149900286471b2403e835500a2015c4a295531ed20fe416996d72bb24a7c263830682f3401c7c8900f20223df47ff83b70cce130c0bc84ab2ce60c3a18bcf751f163f947f68179029a12ac33384c327e223741878fee860f53dc2f683be85cf040c88b42d3869e5342118c66700ae459210cc7d30eee0cea05dc4b9017506ee0378005246606ec90941459fb63f640a28fe083ff484c91681bba45620a4918413b860e04ea0d0c3012aa5067e5a9806114f5064ebe1806100c629b20a2c1451fa505765fc80631a4105164148fde827b1b2c7e9413b86aa0c04bc09405013103de255806f000a48ec29d8fe1243a08c492340518dba0142035c5b10a76087a028c6c90daa01bc002807d0db6057402880f7033a060caf281ff01360b3403592872512494c333812789025b92035c6d5033a07fcaf293a7028a01bc002806b05a6049c937927b238a3fcc0cf9068824f049c942924f127a471a093c12708c212fc41492752392145c7fc4127a4923f8c8df819f20bd03de028815d0db6064c0a287d106921b541aa806f000a178c07b80572aa60c0409d850508f25764a7b9725098e1bcc30883170122027c7fd8ff51fe23fcc7fc83711fed03de0a2815d0bc6014436d86d506aa01bc002862501ee48ec9419287251244f493b92530b6a14ec25580490902185c52592e081ef1b6c1aa8625028a05742f180510daa01bc00280f724de49ec89a927d24f2492c3c397870c82185c8c782e728ee) (ReplayFast.packedGroup 6 0x9d40ff81572c9a18f205fc2c5106e02fc1619579274e0a845908274817f12dc0ff80570c3a098446e8861017e0b74123828f061a30740cc40bf858a12dc41b81e72616066405f9303054109b6465894502ee1b44180826d05110d5e29d84b50d7a0f4cb1784c3052504561d381e7058e1b4408a430f8912073a08ac2af095a058c14081150576066401a808b106221ec0ff830f00960cda187c19901320b34a6582898d7a0a4a08ac30105020b0403e82dd061e00d40c2819900964f4c9d183571ed213cc0c781ff022a0a2413a430f82c658d441788e3021a0c3c13a93d1056107ee0fd83a0809b55e40268fd2814f1234084404d81460284002804b007600d414c81df009a44540b280a71286560408c848d01fa06ec1be92132422485485a85b107ba137c06d404d83be445490889430bba013407e833b2f350eb61f783ed0656087a0bcc23d02f1033606683fc83bb2aec602405980b25e840ee433d881a1ddc2a88142836b150419e4007800e06d215ac0070569066e003819a8557001c15543a9800e11ca0f1c00703c50c16003830480e3001c03843a1800e0eb21c8c0070751021e0038086867f001c19f438f800e4f92152c007054907c600381f08057001c0154381800e19721bbc0070d2d0dc6003842886b3001c2ef4355800e56d21a3c0072bd90d06003852a8403001c100433b800e52ca19ac0072ee5016e003805a804b001c0124243800e090a15ec0070579037600380dc812b001c04a432d800e10ea194c00725a1089600382248647001c5b94317800e2002186c00723990c2600393ea8603001c8ef40c7800e031a17fc0072efd0bee00396b685bf001c36f42dd800e476a16bc00723d50b2e00391068593001c88142c7800e3eea162c00723a50b0e00391008583001c74a42b9800e4412158c00723ad0abe00391d48543001c81e429b800e409a149c00723b909ee00382dc84eb001c84c426f800e114a135c00708b109a6003845a84cf001c22a4261800e476212bc007058d095600382c08497001c1614221800e0b2a10fc007058907fe003919c839f001c8e841bb800e09a20d2c00704dd06860038266833f001c1354199800e45a20bec0071f0904e654180631549046e60787270c1a046c09c817d181505fe3a6943e82fb144c60a417b833205ec56e87e7155d05ee3ec87e11559043e003810e82f3098455941718bee0a6c5e24145926a5454b4e411b82362a2a09cc5250a32302208dc42d150d045e1c68708821f2d64a0383ac820f001c1a340fd80aa088207bc007069a0d6422d40c38796095c04d4091878201de03b87e30fba1fa46a5407780ee1f843f38dc880ef351c3ec8d4880df001c0d2406b800e043c7c24051995232ac3f18c96808b12bc15092b302ee4f4c19a40078daa001a006c11b2aed001e16d805100de0d54048816500fa15b4364827b290a0d3c003804500d6003429c853b217212cc9fc81430db64ef4228848e801b014400690c10cce42dc02284af00fe01bc00284cf216a08c436e90c280d70b6c04886c9000e011403e83550ada0594006827b290a046c257807f00de001429f806b20a2416c33386ab209e08c436e905c80d70b6c04886c9000e011429f807d06aa15b40b2800d04f652141c6805100ca01acaa9894501860b340bb91bb0cd20512035c2db01221b240068007008a0144032806f000a00b407b964d00ee20ac035921a81ef003425791bb0cce03da03bc2db0122001c16f807d06aa15b40b286c9001a09eca42838d008a030c261866700a2019429f84af010a01bc0028295079a01dc8d191f924220e4407d92130bba045a07bc00d00fe01bc00291b10d5646ba061c4c30cce02a4006805100ca14fc07e84af00de00140169553128a0b340bb81c3028a51fc12591b1130a263441b85230185011603e83550ada0594006827b290a0dfc08d844b095e01bc002802d00a248e485d90550cce019405480f72aa625148da82cd02ee0a540bd959107fe46041c8957b23fd001e16d800d01221b240b284af00de00140168051000e011491092392176415407b9553128a46d4166817707fe0ed48ff922b0bba585207bc66702ca014400690bb244212bc037921508c2130407b922b09624fe207bc00d00fe01bc002853d107a2c82022c6db008901ae45b800d095e0144037800508c2463425f90b72e5a46c2022c09100fa0d542b682db02ca1b2413d948508965884003809100fa0d542b682db02ca1b2413d9485089601140e781770dba0b6c006805102521b24037800500d6554c16680f7020e430c91480fb20b9041e29d800d00de00142d9830f0f0e239410f8925052a1a4c8dd40f780a248cc90f9231217214fc118406b85b6003404886c902ca12bc028806f000a01ac46e88b701ee199c08381ff2465041e26188cb08ea4fc486140f780de0014913918d243501ae16d800d01221b240b28085020e06ec18780f6808b01ac09c809102ca1b242f0919b05b600340038051025201f41aa856d04f65214225808500de00140b88193008a04ac1c594b9033e129c09693c52b6210d420c406b85b60034048800700a204a403e83550ada0594364827b290a112c037800503a2178409c819304aa04ac8ae819f025a4f14371843f00d504e6048807d06aa15b416d81650d9209eca42834f098a))))) (q (q (q (ReplayFast.packedGroup 6 0x50f412c8323043e3222043c30102ca0ac400482af2dea09d429f93f9005e00b416f848d054900be16280a7056200b40e78009055e12cc36884a70602030c01782c30bba1af404f402f8602029c158808700120abc0ce802f04860b1c98296a50542025413a810108ad029e0168009055e12cc16085cf0a821af4a8a86d100ce24d413c4087805a073c00482af09660b1404382c302ca177436882b1094e1af418080c3013f13f46d08292810f0b141d381e7058e002415787b1005a00bc15894d50d7a12cc368814504f100be01681cf00120abc27e85b90d9a1b44130830108fa00dca748293079e09d2016c02f0492001400482af260a015c25982c1013e18740ff82610d7a0b740f183950332010c016836b048900b60178249000a015c04f861d04c207fc00482af014e1af416e930503c60e540cc9553059a2514163802d04ea0ffc186808706565bec1fc409faaa60b344a2817700120abc162802f014e0ac402b84b3058201f414984c3013e02ec3688275060214fc2db87bf28a2164c33288f10286249410e94a90d4d027e00482af014e00bc17f848704c2015c7b4955304920014982807d05ba078c0ff8341072a010c0cc402f801200bc00284892b5a00ac149402f80120abc01796f505860354b5280f0805f029c15882750a7e0a8405480d5061a0d5400482af0582251416281770266212c4268839105e027cb0885dd000a00bc081861f0182137c18d819930520b1c15482dd0c7a019c06cc21d0751027e13a82a1015203541868355014e0ac429f894502ee04cc95e885f109620e4162805705860fe408085b9306a03e40df81992fde090c00286c5013e03a416340d5814e0ac402b8009055e03643d487b106020b7407d82750a7e25141628231052618740ff808701a903ee05382b100120abc06c87a906025bd416185bb05420b1408080fb0912121c265812304c23edc32640fbab5a0bfa06cc0a700ae002415784b3128a0364b5f96c70322520caec8487025e554a06cc009055e03642ee84cb017103664a2955300120abc053805709661334243857506b657acab6847881ab029c02b82d30aba0ec41d040a780120abc259818d000a06b402b80a7058e4c140d495530d6e158423c40a782ca003e04f82c2801315540078165058600240e782c501be092406a80048013003c0b282c3014e4af406c8177032a09d4040814d0a7a04d407d82930982113416e84b50012165c0a1866527e207fc256839303ce0b1a004c0a7001e03640ca8275010214f407d8293089a0b7425a92bd02ca0b0c0bb95f9001222dc266847b0d9a4ebc13040fb814e4af40078165058605dc0ca82752bf2000c29e946d0542053436283012af20b1c35e82dd029e07fa06cc0d9058903c604f82c681b34f4c002800f02ca0b0c2aa80df01ab027cabc82c6801f029c46588b705620b142d8800f039e463430d800502ee4f4a007c2b1058a16c407882c701aa0b0c16080d9033609d40ab84ad00fe14ec05392bd0aaa01f44a2824902ee0014007802d04da0b74b4c82a705260c6418640d981e20b1c158853b014e4af4150816901b209d4a46817727a6001407d82c481b3035416182b1014e22dcabe9581000a015c06c40f181aa0b0c15880a7116e4af4abc93a7054209d4a3a817727a6251400280d9839e463416240d5856215540ce80d5058e0b1406c8005020a03c401f82a1018e13c40af83d481e30ac406a959b058d036616280d5058e029c46582c100fa4f4c01c817706ce5d1c18740d5866e029c46593d302ee0b14ba381cf049212241ab82a101e20b74c18824e817f121cb0740a791ba20ac160807d058a052c16384ad014e035415885b10bfe0a8408482c30da2066c1808275063e055c34f830d09be0364002802d011602fc0218199051a07fa05fc07d05822374162814b058e035415885ff0542042416180a70da20c0418f830d0b62066c13a869f09be036429d80bf003a015ca6e8d89054902fe03e82c111ba0b140a582c701aa0ac42ff82a102120b0c05386d106020c7c18685b1033609d434f84df01b2001429d809701323da40bb8251039e02fc1a040d98096250c08c803b1ed203f406c410991ba0b140a582c701aa0ac42ff82a10a76029c04f800527a61b34124817704c2073c0d7828881ab029c25a814b058e12b403f82c5121623742aa82c100fa059406f82c3013e16fc00293a30d7a567c366824902121b44166829304ea09840e7847b0602130430b817f0a7a0f4423083c7118a17d43c1830d0cca045434d40a782960b1c16288dd0aaa0b0403e82dd01aa0ac40b280df0586027c002959f0492029c0848275039e098423d810d06021b142ea81870525035616e814b058e12b403f82c511ba20ac160807d0bfe0a8406a82c3013e058c00283e727a609240848177039e11ec230829109fa12fc000951d0cee58d206ac5ff05420b7429d85b101aa0c342aa82c100fa066c18c82750526055cc1d84c3060211242f0979b130a06140e981fe82970b1446e814b05ba12ac12382b12af20a84ac5815302be09d49d382c2848f12dc2aa930301bd052e45181e7261607fc0cc828b048e0ac40b286d11ffa0b0c1808275084a1e2c0a5424783ce0b144aa85b10da21b3435e830104c20a4c3c5849c817f015c41580bf058e00b404f82c32b02) (ReplayFast.packedGroup 6 0x1114bdc8c0c805712049084013896e4c0c9d3802b0026566c00a8039012e05dc8d9903b23620ed484a4013896e58ec0094083896e178426686d70855004e16d802b017e12dc98193a702ca004c024c0392b35004e2b4801322f640e48be91810a5a45fa009c669010607540ff84ab0026488485b9051242214ec0548461097e0124a2e40138026415480f813b209d004e12290bb242a02a459084610092004a122c4e10a5a16c429d90b502a6128a0ffd21f245642e48299213231a02a4230804905d902fe25b9303274e02fcaa9894501820b340bb80d901d25cbc43b8865051e415c9169223076a42f2074d039211645f41da917e81b3059405580e8805712dc98193a702ca0b6c11f838f279e60a42ee93df27f20854a358015007205dc0c4842b0132000436b86c1059a069412288f901b207440a1841f0a7200ac129825904a246040ff923884b345f40ff922684a745ec0ff921a84a34634a3d88b90b6e21d4b9791888057129c8d891b5237a46bc01591ba849b04740c2c18500e509263578142848f4fe410a842a848b02641568107034a23e41fc85dd0ae108fe15e823d850258a211dc04b023a0812114c04b012d0856b4d80ab0721080627f809c83db0df40fb819481db0d3c07980ed045201cc0f6820083c7050c0fd86af05bd052e3df861704761fa46e3406f80020284052814b00de108c0f18f890faa079c16f41e38002052c03784230faa003c0528107017e14240e7823d042a453487d81e323fd08f688690f703c644ba10ad1210626443c0f190f882971f540a541d381fa0e82037c001014a02840378f88839f00040e5c0a501423e22037c001039e1f5400780a5020e43d4167866b03c609ac0e982150812511c0e590eb124e1b34142888900de0bd210ad1ff21e20a140ffc2cf046e21620f1d7712236102487641d38002029487a87d5096e3074135930b039e003c00080a5020e0b3c88d81cb8faa1efc65b82df034a197c02e81ca839f000405291208297009c2f5814b05bd072e5fd805f155d06fe1a4943906c90356137839f05f901ae03580d50571001e278821f019e001c5878b0b05e6031a0d7c04b012e060c0bed7ed099601ea06fc3fb2bb1008e7fe816500463db40d48fd501be06fc0d781a3059a072c59781d3039e1b141218f971f063e3c7c3817d07c241f20e9c03b0096076c706819e839f0fec0af8fd3045e1b2c59c41cb80960e7404b4023804606fe09a81651f11044617c8257022106ae1af97bf29a9008e2a0804b034612cc2e7951525823da40d693c907f61abc21c81cb007606fc08e8415004606aa0e5c4b3035a173c2b0841b06d906fe0d184b3035a1abc0258f690076603403941b9837e010c0dc41bf81b6035c0fa8733066206e612b881b12a106be0b2804b01be00ec7b4830904de0e0c03941a99f923dcc1c98fac834b0d341a5827a82cf00f40b3815f0319068e025809883436034087419f809600ec04b8099024306340c7800481830fec4a940bb82ca177435e80c10175017602e8120833301740d2419580ba068203ac05d033d001603a8004831b2ae4002407380e6001203dc07b0009047e08f8004823b0474002418584b600120c0c265000905fe129800482e30934002416784be0012036c06d0009057e24680048233046400240398072001201dc03b000900f601e80048097012c002414f8faa0ce20a6d31105c5052e2e781808293196c2ac40378b6e00da0a2c16506e1050611c817081cb0a540724095815a0252043c08708c5045e3a08116826b02940004133896609e2098c5b104a104be10a80e0824f143409841238da20cfa08ac29d0001043620580008213180400040bf817e0c12082c0a1000101d6025807480e7012c039410383060502080c165032a41f207dc23d000103c61c1826881b30c2ca1784f4814f015c05340abaaa61abc05540d582d20a6a060c0d9128902ee35e970500ce0ea408394828157554c4a280570d66029eb4b8479098e0874b654095803a02ac1fc40878da60fd2015c7d5005501c60c181ca805b0b5c0b282c8801f56fc8cb40098d7a01c2000c0010d82098400086c50602021c161802d039e0b1423e874d00120014082800e80130254163826100120abc00086c506020b1404382c30b8600b40e7847d09664e8c11f82b109fa53a413a809f8d5e193a04ac26100120abc00086c506020b143a6802d039e11f404382c3260a0a84080800f005f50f4002400f810e0b0c00482af00021b1418082c50b8600b40e7805d0806172c1584001805e0b7401681cf00120abc25982930cce0004002800f04c2049c16f82cd0bb6026480c84cc801f0024157800f058e4c14149802f012a105c0b3409580120abc36b8301058a0004002802d039e12cc15884a70057030c189400f852600040028087001d000601782dd0cce021c161802d039e0024157805d274600ac24682cd058a11ec1308bab0e96185c48e82b1034620b47fe81b9000209d41638149057a58d2043c02f05ba00b40e7846100120abc0b296f5056209d404386c50dae0a4c13086670c2e025400293a329860b340f196ac812b05941588009055e5bd413a853f010200bc16e802d039e236432081e330520662043c009055e021c360830102ca0ac42ee93f9005e00b40e782c1058a129c24784fd0b6e)) (q (ReplayFast.packedGroup 6 0x57c9fc4019802208fc009804b00fa12cc0d1809702ee03540608125013e049c09782df035a50e409581e3069e0d8c0cb80f90322089429c85450a860fdc00c8073044603b40dd81d903de1c3416d806500ba039403384ed0221019e4468c3f083a481a032d64507e5006600880d5024a012c04b809f025e0b7c09580f300ce068c0c884b32872078c1fb85430a8a089407c819706c60d3c35781ad024e030499a807d047e004c00c803b007a17cc10f870d0266591404883f3025a1cdc0324133866630fc90391ff056a16dc0a6412f824a012c7b481a30d8a6034039803b083604940258f6903461b14c068073002e12cc15585470bf2069a093c4b304ca049c36281a52f7e06ac65e82aa824f004416f8765069e04aa092c0d5009603bc0928127025e0e82092c0ef01aa068c09281a5025f027c095c4b304be1332093c1a3044e0d84077804b0076078411d82ad012903560258f69034601f40af86c1074260341b0807b033e5fb205dc22707765fb204fc5db0b9e012c7b48097034612cc00884cb0276027c16f408981460002033c04b025605d401e807280cb323c6458c81193e049c64e404d81463f8201bc03d0309004600880bb020a00da008c0bb006e1af425c806702ca1b3406a93f908f600040089215246a46d400592388023019c0258f6903461af4c06825904f60d8425c80d50d9a5e0c11382530da209a40b284a70432025c9fc85dd2dea02ec01b804d02c20e04008809120b90136033804b1ed2068c35e980d04b209ec1b086d104d212e406a86cd2f061774b7a80bb006e01f49d095f10112150c02684f500ca1ccc0fc8afd248102a601d8072802305dc000812f0152487490d8011242d02a625f84fd0152430492385b705ed02a6bf09241218652d405494f9299904be91492232422489c3df861717090136033816509720354253804b1ed21af410c85dd0da2013482d905d2fc24142026c001209e01348bd40678972019c06ac6cd0181019e02586bd00fa12e406a87b10da2068c7b483a100ce60341b08d370c9e5afc1b7817c81ab04bc368826b03e2151c02586bd0972068c1348277067a050c0fd8f690a6a0694344868701fa5fb40d7809100e6481c01e833301a904be02586d100cf1af403340bb81760122033c0970556019c09940bbabfa5a9425c812f0d9a1b4498581e7000201d4aff80bb04d60514215802b06222f845f8842308650516afe96a5260a4c2c0f386bd0972015cb829553128a0ea419a8f690556069410e80a705d20ccc218868901a902eeafe86cd0da21af4a3593f90d2a5ebc0a283a9085500de05d804b0d7a12e47ea86cd0da2030404b8067026600da09dd80905a6001403d803d2d7500de7ed8fd31fb23f7c01b8fe080cf1d1cbd881b509c6134403340bb8d9a000405d80a51f1102ee05d8fdb1fa6120400080a50d7a12e4368822f1f12021c7ef8fe102ca17740bc8fd90e9204ea134c6cd04d2068a015d5b10056488a128c251222909a60d28764833301540259563280e0df40cc426590063eda130c38d19d5097e05584b3085640640d186af0cae193c1fc41ad81861ab40d6425b90ae09a2078c85701e1048e0af812284b300ec08c807284a701f43d586870d1a0b8421841818dfa154a0bfc18102fe4ec20a5c03b0232001209dc61701f61efc0a58c311a8a0e0c0a84033806604ea10ac675002507fe0f38012835312d4345814282ab215c227948482a303f40cc413b86264012091c01304ae059480c80991ed20e84c0681d701fe10ac01e80730342082c08c97b481ff02641d0822d012e041c1d49445014d000e2ee84b302ca004c0018215094e03fc7ec8e0d1faa3f4c09d8fdf0246118cbf08fe0827701f43608d89048e010207fc00300024fe423d807d0966059411f84af0142012c0d18167059a0e44362943903c614e40208d8901c303847424041807a0102070c4db1d7e3adc23080bf897e054202dc1051c19000eb7a84b302ca004c11f825701c2016c02581a302ce030404b8f69059a129c0bb805d095e01bc03f91b5217647fc33483ff02aa0e4c001959080ff059425396f50bba01fc6468c970afe03fa03fc4af00fe059425393f908f65bd42ee813b139632242c08587017e03942db8151236e46f423b86c523750546334857b286222e4b99413b8b1603fe05f84fd01cb46c485b80e523f502fe8d790b501ca47e2037c6b5043101767ec81a91faa3f4c27e8c5080b712ccb7a80e127f217740b2805d092212bc7ec8f731f5a06a47e48c5300de3d8c0218fd50b6e3f8436286d700b610aa037c1651fb200040a883432e9e3f7c42786c5114e0dcc7f0405d80025bd40b281051fb23dcc7d681a91f9219a402e81611ec64f8c1a18fe10d8a3f7a02ed6f51ee605947ec80431faa04ec7e980ab00b5010608f8184802702fc36080bf03fe004c25b959b002a00fc02080991ed20694c06825304b2021c134810700ba096c12f806101fe01bc5f88c070fbe1f6c60192d503b9097e5418a9322461f6c3ef8a9125aa2a3a12dc001046e0bcc02f90f300de04e212cc6d7017d094e05f813503fd094623f911683ff012c0d1803902be3da436081d5b01a063205fc0492c7e02fc982801300ea0004aff812b056e04d4bdc8a8d05ce40aa05fc0132c7e55e402480012bfe01d405284f10256) (q (ReplayFast.packedGroup 6 0x16cc165402fac52059401087d5005e017403684c9018501b6001800100fa31ac1798bcd099603f497e8c7b195201b403a804b029656040348b1c80eb04140308e0d15420e24a42406d82ca062c7b4981f00963234082851b1fa90176000816500421f5402e9561001e325c63587e700c901760008165004201f43ea805d04e231843a1800f2a860bcc6c4840f07162f0a02ec165004201f43ea806d0fc61f9c6338c6b0e82003c06192fd098e36241c6805c80db00040b280210faa0194aa18c690fd20bcc65392fd179501966558c6b0fd20bcc6549317179900be0018165004201f43ea885700ca110c1c3838306f60e1403a806d010e0304aa187b9154232a45e68c490d1a017c297820d005d03065e58a9f188e329c02f852f008200be12c802f22f9021e00181650faa021c2a7406d8006059401087d5192e01b4043c00f0d7a10fa03ac1c501ca025a036cc952a86325a032c00310ae0594010807d0faa01947068fd71fb252146c485b3308a003c0e28c9680cb215c0b2802100fa1f54082804b012e56040e281c100ca52146c480fd001e01d458e406580061d043a18e3f010e3aea010c00300fa1f543de802110ae019403680c102ca58a40728099012e56040e28189078a01a4073844301de041412c814b01fa197c2638437265e06040f140ef82ca01f47068fd91b121efc7ef40e7800608d47eb8f7302b23f22072c00310ae014c02a804b020a38347eb9485086e5e041c183851f92056c1518950818358a400180210faa096c1c280f100ca1ef40e7807b00e6132c01d80c080db000c01087d500da096c07883852c52073c07280730076009a072c00300421f54036825b070a03c403287bd039e01cc01d85e3018306cc20e40bd802a012c95c81ce80db000c01087d502ca01b49d395810306007402582d5020a1ee47ec87bf0d7a3f7a04fc6bd04f5021e0ab841c80db000c0b287d500da1ee43db84b50d0e08ca036c00300ca008442b87bd0faa0f8c221805b038a070420e806d0d9a19e400980691676036a02dc07d012e61149ee80530096016c1b2406d8006008422183e30002019442b87bd00fa1f5420e935100da012c0d180970382062403a80fd301a0d9499786bd09d101d6001825900e601be01c806880db01940a8820d2bfe2f243ee8bc280cb008442b807d0faa1d041c3825b04ce521402a80992b020e1cb3b94950ec20fc4378966480431f54010806d25fa2dac03787df00ca31dc03a807f02a201841c48a9c80ff000c03a84c927164bf464d8c7701fa01f402581a3012e078c2cb807f0652063c0e1930d0e8a0c5c3168ca080ff000c02580fd0346078c0e392fd153a00140db803b007a06ec1be8c4500fe184435e83a080ff000c37a872f0aa63214ac080bc80eb000c264938b25fa31dc07e807d0d9a1844377873100020bac61e80750096067c04b802702fe178a03ac061153a063c1c480972ac60652037c00300421f5497e8b6b271601b407e87bd18b6319c3ee8c63262218dc264806f0d9a039c24a8611074e317439885271882246caac81df126e24c44618897090a0c840ca8389152901be26492fd18ce316c03e922312a600ac298851b0096068c54a8c5f012e1d1c0c7406d8faa197c265806518c21f743ec8c67266231a2032c7db0fc21f7c64a9317192500863de87d50042132c03287e10fbe324c32d814c80cb01943ea8a95177e318402f87dd0fb2057c6338fb718d101963ea806518c21f743ec8c67273e31a2032c7d50fb61f843ef97b71929008602e80210fb61f843ef800105e62f0c5e488051795018e17980008043000c02e87bd0faa2efc62d80630096063404b803b007a009c0108c670fba4c440e185e28043000c62d80630096025c0d180ef0f7a01f43ea8117062a085c1168c4118ca18d40328c61099a1f6425a8207028e1ee4b8b83a70042318a032c1c32fad017603d800100ba017c179813880bb2a040308bc0808b030c00dc0870f92006c35a85a1013500660c1839b2b01005e0098f88802308041f84003802e000400180110026072a001c0110032000c16d401980220b6c0088013003100be1ed90508033005c000801127f2358c0178f9f003201d41238fdb0442050200cc01727f200647ef81651fb23f54259969b0dae129c7e980c306263f82017c105002d006605586c10855005e008804b00320594017809f002e00ec01e931909664fe40d18065012e3da406082db1ac6033c166817729e201bc036943907220a7c12b805d00fe01148da923508ca07a485d406d80320594017809f0076005c98c801105b600f4067804b012e05dc06a806509660304a78818927f201b47b481a30bba01f40e8936d116a55240aa84372f0208ac0f1816128e608841d5804481ab3f5485b922115de4142022c00102ca47fc7e49047008a42a204fc0190bba027c0e880110032027c03980fd05b60194001833a813f00640258011012e062400082db1ed2068c2ee96f503b600bc0b2811f0232027c06a8369040a3afc7178e0d008a38fa06ad5490e5e1354109409f803204640258011012e098c08f809f034612cc0b28f6900de177403281db102a15d416f95491b11027e00c85dd00ca099404f93f50ae9027e008801900ca019c36293f90bba05240d180730716048cb5d4067a5e64bf403940658032) (ReplayFast.packedGroup 6 0x3c25b84b505b61ad4360809b013205dc00a801f0eba182406a8211071254a2017c7d501220bcc97e80cc800b00b425b84b5004e006c01080330096025c01784c50386001401e821e805f000c00d8027005a00cc025809702ee560425b84b502ca00bc69d84c705b6052c69080d509e21484694402f8036009c01684b5096e00bc01980030096025c0bb9581096a12a40b284c705b6052c3c3922b16e242e2019c4b7096a1324082802f80060b6c7ea8fd70b7a50aa016c0270036059401087d5018600b4048807709960164017803f008e01840198aab0fae2aba019c10502ca070c4a2981f27ba00ac7e98fd50d8200ca01fc02f0122132c03b805900020bac21182f30fb61f9461a8ccb01fa00fc030810503da2b6c0e1838900bd00fe001804b0296025cac081c3007e2e22017c0030122132c03b805900ba00bc025814b012e56040e18005007201a4208402f80020244265807700b20174211802f01fa018408281ed00ca070c1c4809b00bf017c209805a80cb2b743ef8ad880bf4f741f68fc880bb00bc0488d4b008e01840828aad03860e249ee80ee808f000c04884cb0096052c04b958103860ebc01fc06f000900be04884cb000200bc0ae804b076601ea017c2f3021630ca016c01b004e00bc0164033800605940828fd900663f7a017c0030e4e1ca4378870f0dea1f54a4a874102ca030c03e92fd005e00fc6c487652e4a18a4366969705b6129c0238787243e48ac9099231062607aa023d697008e30646088c2f04e63012023c00105e634846998cd31a7e350c0f2821b08d6161201fc38d0eb601ec4a9802b03ba01e43ed8bf100be04e2017c00302ca196c80c8765013256041a6855303c500b63ea80210eba00b4366801304ad00b600187d50ec20e2c1c6834b069a1d743a0801b02ca008403e806d269a1b3432d8649008e0b6c03d96972d5604147ea8fd71fb209147b14027803600843ea802700061c9434a813709921842013c0030faa006c0b2805100421a549b482db0cf201b41ef8019004e012c0d1809702ee0624282802d0992131c0a5806901aa2bfc062402d80061a5433c82330d5e1692013c00300361f54010936907be0064036869505b65aac33c81650f06000401382330cca1a0448888b701423f547eb8f731fb2463429e8fd3015608c47ef40278006059426484c703a207349518177020a57647ea8fd71fb204c47e9401b800600843ea802d005e01b49b4800300ba009c3ea84b70036019401f80670faa012c0d180f1012e03cc07640678006017401387d5096e006c03285af1ffa00040528067099602e4128805880cf000c00080a500ba009c3ea84b7003601947fe951500da0984033407f86960d3404f4067899602e412880030faa4ba497e800103ba019c366911f027e1e2488840678faa52543a496a30566573c3ed95ff17e1019625b806d0faa01ac266809109f2196c07880cd25e6017c0bd405d800612dc03687d50bc6030c03584cd012213e432d80cd25e605ec02f803900cd00be01680210faa00bc032806b039e000c3ea85e300ba01fc078809080d7000c9b440659ffa073c01b81a3007601ac057806500963da40d1807d04ae095413d980d096a0ba41b080732c1a03aa035c0bd00cb1af412b402f805a0084017806b039e01f43ea80c70e860192063c7d501e2012c04b81a32a2a01f406380f30d7a00ec072821f049a0b62079c0910b2e132412440c78faa03c401d80c701da0242078c03b00fa1d04033815f033d03b60258f690346132c0ea40c78096025c3ea80c70b2e06a4001807d01ca067c26285a50285039600186ef0df21eca063c07d0faa1a5416f815f033e03069e584cc80d700bc04a81cf00963da403581a3017b012c01d80878052089c1d0406b800601ac3ea85e3005e01f4a1c86bd043e010c0e7804b02ce093404b806701da4cbc1b284e9012101ae01787d50186209402884b50759017602e81a2805f01ac01787d5006e030c41284b507da087c10181f303ee0c9410781cf00e501ae001802f0faa009c028d6610802026a017c0030faa00bc03a800309e201ac0288b4080d7000c278806b0fc201445b4406b80061f546c78b5f0fbe06c46c5806b25fa0bcc605407f800613c43ea80370bc601d403f80871b1e1f6c6c640878fc21f9c6cc407f9a5634a43ec8d2480eb000c063844501460e5a01bc003004d00be01385e2805b000c01087d504d6096c07883e5070e0e1401680370bc60f14036802f00a101b615f801280a3000c0d940378006009c3ea80f104b60e14abc802f839e02a2016c00304b60e1442b863f005a009c001815b01b6026497d8ab4805b000c12d8385070e08942f183b901861c0c97d84b5096e54a410f8fd5020a00da010c0030faa008401780bd1ed258a40e7802d04b603c41c3838500f601cc01d80270366178c0368051098e030a036d543163900b6001802f2c52073c05e809900fa1f54016874300ba009c032c01b098e067a02ec7d50d6a003a016c003005e00843ea805d000600846358b1d036200bcb1481cf017a025c03e87d50afa009cb7c8101005a3db464b859b191a019400082f3179a132c03f8c7b033e146c2038eda80cb1f545b1949507e500b60018c6b0fce06f403282b90b7a00b202ec05d0bc6325a02ec00318d61f9c0de80650572)))) (q (q (ReplayFast.packedGroup 6 0x47c08c84f100d2018c178802d004e03546c4818f15f62bdc07f850d30662be200dc105002b002420f80152af24e9c00d801d039a05dc00180052af24e9c024808320ba48a491983b521850076002800302ca178482e9229247648cc861921d094e13c40a984fd09c22d7200dc003000a00249d384b72af225140bb801b0bc241749149233218602341da80388037000c004894501b2554c9d384b702ca13340558307014e58a40368689049500560028003001205947eb8fe11c1a3f6436885e105b6005402b95811ee63f542d8801b01563f7a00dc009128a05dcaa982cd095614ec000807d083e130c333801d05e6006a00ec4c311d624742c896c309f61854af9401b84820de44da4015800a00247f085e10da20b6c7e980151ec6006c7ea8003000a38340cd8f7302ca3f647f08fd70b62463409888b902ee237cad7835d1f91006e0028009002a3d8c7f085e1083e006608c81d0802b001400180091fa63f842f081651fb23f5c05b8fd5094e13c41cb9598801300241d3801503fe3e2200ac0010142000c00080151606012c04b807d2232394c008819f2056515441592bd01a6446c1279116802311ec0af83fb223a44540089121001643d200ac0091f12003625b803900da023a004c001000a448c00486d10142005a004d10b0012005c006816d010a012c7b481a30162095c008980d05e62bb2008c0050d8a448a006c0050006451c0f586c5228900263228005800a0024000823f001a57f40f3810d068900260018009000a0a043ea930d0022006c11f84b50d7a1a6c366804501a2066400f8099012e3da407e81a1041a00f4021934100d2005400c401b800a0a04986802100220014140823f0d7a1b3408780fd003d006600480910996070c0c940158006025c0049581038a01a41e24011800a0a0498680090faa08fc25a86bd0c0e181430180450036006400a803d041202641d081a5003a03dc1969581002100760008009000a073c05082ef01de053a00dc7d5000a08fc25a804500121af407e92a927320e84025800102a206941c1809109960b940508fdb05e22524562401980060014140823f0d7a041c30284b5261a1f5400c83a105f60074a0280012682006c42b837b068e013c133825b01360dd40c180690ea1006e00087d5008a0024002809105de0bc402584cb00562fc200cc005050208fc35e81070faa12d430186050c0e01541b0834d03ae0264014875f041602cc00d83a30031006e3ea8005047e12d4022800905021af4986832b01ce0e0408a8359075d00663428142801300141408019047e006ca1c80fd00121a340874009801200141408019261a00860e7803c8037000c00d8005047e12d40e387d5050200649be801f8d7a06641d0401b800a1b3411f4019800a0034002823f00120a0495c81e70072000414b813521d9003e1bb97dc8013001411e8009001b0004084915f050e3e7a004c7d5000a08f4007800d2b02060c00e80550136002411f400d800a08fc3468003000a0a043ea823d047e003404c80971ed206240b280510d7a09740d081a5301a00f402188f9041a01a49b78b010996064a006c7d5000a08f4007823f0f3a0a0401080190096007c00a801d107655fc006801a8043012c1f184432ac6501400dc60502a100660018069009601540008005050200640c58093074a1d441f48d270142383200cc04b00a6026c0e4966511f20dfc1f4400f80060a043dc831d096a071c9a593650d7a0834ab181d2800b0094002801b0042003c0018857000205943ea806d096e4e9cb1d93dd011a099c42d80c302ee071400a8039070e01ac04c80e9046e01fc21f941c801f000c01284f1000a215c00d81650faa00b40078fd51fae0e5c2de801916be071406e84cb012e29d45a68061009500660018f631fae01f4034816b2b020d247e48055086d003e001801b02ca00940168005004200bc90f922b0b6e003c09482d107ae0062007c0030002003c22180a103d6010491886bd0441003e00181652456215c03e87d5290a3624c22800f24620714ac1402f80360594012802d000a0004010807d095a00bc91090510a7616cc0b481730f161e1c8fd802708860aec6c4917d23621a94913402f800600942788005003600040b285bd005e41540b484e116be02840e28228805f000c2de84ad00360594012802d000a0004010807d049e00bc82c803308860f5c15d8d89003240e481d905b00d21a92019c53b004a001442b801b0faa099c823878b060609f40209038805f000c12785bd00360594012802d000a00843ea86750f0e580c017844304ad00be42b816500fa1f54a428d89308a003c82d81c525ad00b60018ebf1d763834717824f1d6d0096001800500421f5442b863f003655e4016802f0cea580c01283d7079200cc3a087431d76383471f8157078900ce00184432af2215c03e948501fa61140e0821f01b6044c021873303e9009600195790c7e099c012885b069e0e140cd825901ce06e2017c7d510ae18fc016802f03820e1402d402f8006059406d807125f6134c16d84b50d12050a016c857038a03740ad8096800b00b42648004804f000c7ee9237245e48941279058800b000c00d807d0faa05940008027000a00bc00787431b1200b425b8021096a087cab087cf0e061bc438092fb04ae040c18c8325069e) (q (ReplayFast.packedGroup 5 0x1e0008069000e05940e540078002028400b8069000d005e00080310cea02840098fd4800f001c018806709563f647e9827f1f59001e00080310cea04d4050801700ae56040b2806b2aa60b34050970500ce00c433a80691faa00ac7ed8fd91ee603ec2d8800705f23f24006888506b9001e2f0844900c2001a035c0a1006219d436b8013005501a610a803080cf00c433a8013000202840294031921e041409a80310da200aa018c6cd26161b440288009003a0594abc803080cb01f4090406380fa067a002c005247500c6002803080c301f41bc405f80fa3622001c00300d1017603e8b7c80b701f41094059800a0c0202ac07d2761001e0038bf280a7000c7eb4051800a448a027c00524390136001922c8093000c88c4047800600149194045800a4172021c003243d00fe002922880670014767402f80063aea012c005248d008e00290c2803b0014920401b800a46f2006c00705e900260029188800f002400384210001001e00686d1003a0c34003800d0036012c01d81a30012067436280130046025404340238146008a00ec009026a003436b8007003a00340128327005e02a407e81ba805f012c0d181fd044e00ca012c003005e012c7b480070076068c00e9579001a01f4004819d083e07d408e80250da2087c66c40258076012c1dd846d004900be003803b0dde0cbc01780ad069208ec06b402f800e0cbc00687a30de2012c00e9579083e02741f586d1043d00760048135000e55e40178fd5001a0cac02181df074e02dc03e8009033a012c0d18167049a007401f8f6907f60094022827b0556603405e82170baa01cc1a980f50196046c0de81b105e605bc59540458d8a0032012c04b1ed206fc012403f80960d84019c6c5074100760258f690346010c00e818c805f0224004402b800a3f8200ac0050029001e0048135009200343688009033a00acbe880068057000c004819d00ea13c40db81b114e9001e0018009036200ac0258097034601f420f818f000d00ae00180370096025c7b48009033a13c40d881b700ea29d4c04800d007a068c004819d00531b14012c04b1ed20e84c0680bb00e5006e09a8008801b001418080090486013409a800c802b028c1804009800a00240008015003600a4012905c8053000c0028ecf2466059491d819b218648a40ab802b11960414025814b012e0fec014402b895a000446e946309be0284025811904b2025c06d80fd1a4d00a60bb83c32439009617880218006001491981652476093c914401f84b2012c7b481a3003b1b14c06401b8006002400d804b012e05dcac081a30bc21b4400a8085000201f40b2841f03a2) (ReplayFast.packedGroup 4 0x2c00a84af007a013476190bd00ca14f423d83fb236e485c23080bf011248d40b28010802b002411f400b801248f40048ec70002012c01880070026002401e806507f611ec90c91b900160054921400fa446003c0258031000e004c01e80011d6e019423d83fb242246c40058015244d003e03080132446003c00d84af0002010c8be90b7006a08e40ab800d25ce022a00dc0092449003e0098009001d004e0048013000e006c010803b006d008600b800700120184029801b2df2005401083fb02be3f4c09e84611fba3f7c7b984ab098202042c44021800a00c4003804b0baa0304032401b803a006c7ec401d8012004a00dc00900ce014c7ee84ab0a763f5400d8fd308c212fc1e184bb11d5006e0258007000a037c1fd969701f2141438386d72ada00c200ac6c50009002636880058062001c0258005005600e4b1f8009006601940af801d07f6013c02c801300360a0c35e8024800b012c003803100660164002800902ce00f400e806508f60fec027801500a2010402f80250016006a002c059000a028c028400580ce001c02c8299008e12b401a8023011620ac46581650042001401f80450786052c1fd804e8047005c023816302ae0144ac0802280cf05dc0254061859a00c202bc0171ed1012e00b80968063001c0d140178096))) (q (ReplayFast.packedGroup 3 0x4acc00f9038801b00240308013003a002c0678001091620c4443887b2e5e46dc03082390019003e0098001001e006e0518048801f007400480670026001c00580cf0002003c256801520fa14f4008892900c640aa00ac0a30025003e009800b06a20d840dd800f0112394a007c007001200740b28259019e00b2005c01300c2003c00584af002a006c010802f09b638fc23e853d01c2001400984db005e175436281871d9500860258031000e004c000803d00ca00840518010804300c402b8007003a012c004801b007a0624020805500b601740b88259016a000c37a80e30731006e018804b00c2001c0098001001e) (q (ReplayFast.packedGroup 2 0x33c00080151ca6446c127902b0022018a007c00b0026006c000400d9ffa000a005c003002e5602001c0050dae001c002801d001e178400580e70006112400c400b8026003c005801f095e003200fc009003a001c00280cf02ca007c013400d8012019c009801d000e0014005800f019e059400691812116) (ReplayFast.packedGroup 1 0x30062001c0058005000200f40144001803a002c00780010192445a000c01d0012003400580070026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38040 : (runProg 6 (evenMask 217) (s38040,get4 s38040 0) p38040).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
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
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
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
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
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
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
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
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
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
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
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
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h71 h78 h85 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u104 (R u101 (R u71 Z1988 71) 101) 104)
  have u40 := (R u104 Z2011 104)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s38040 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3300,Z7024,(R u1 Z3 1)⟩,⟨Z925,Z4488,(R (R Z7693 u34 34) u98 98),Z925⟩,⟨(R u27 Z1565 27),Z5377,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2567 u34 34),(R Z6052 u85 85),(R Z2567 u34 34),(R Z2567 u34 34)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3538,Z7303,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1095,Z4937,(R Z7828 u108 108),Z1095⟩,⟨Z1828,Z5475,Z1828,Z1828⟩,⟨(R Z2777 u56 56),(R Z6406 u85 85),(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨Z578,Z3776,(R (R Z7424 u34 34) u98 98),Z578⟩,⟨(R u120 Z1236 120),(R Z5085 u78 78),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2193,Z5688,Z2193,Z2193⟩,⟨(R u121 Z2939 121),Z6719,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z751,(R Z4156 u78 78),(R (R Z7526 u34 34) u98 98),Z751⟩,⟨(R u91 Z1424 91),(R Z5184 u78 78),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2385,Z5793,Z2385,Z2385⟩,⟨Z3155,Z6931,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3337,(R Z7181 u108 108),(R u65 Z27 65)⟩,⟨(R u91 Z967 91),Z4564,(R (R (R Z7749 u34 34) u98 98) u108 108),(R u91 Z967 91)⟩,⟨Z1620,Z5401,Z1620,Z1620⟩,⟨Z2642,Z6092,Z2642,Z2642⟩⟩,⟨⟨(R u8 Z365 8),Z3596,Z7338,(R u8 Z365 8)⟩,⟨Z1111,Z4965,Z1111,Z1111⟩,⟨(R u101 Z1898 101),Z5500,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2827 u56 56),Z6480,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z612,Z3822,(R (R Z7451 u34 34) u98 98),Z612⟩,⟨Z1330,(R Z5112 u78 78),Z1330,Z1330⟩,⟨Z2234,Z5715,Z2234,Z2234⟩,⟨(R u57 Z2955 57),Z6778,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u8 Z779 8),Z4244,(R Z7572 u85 85),(R u8 Z779 8)⟩,⟨Z1496,Z5220,Z1496,Z1496⟩,⟨Z2424,Z5822,Z2424,Z2424⟩,⟨Z3196,(R Z6952 u108 108),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3434,(R Z7231 u108 108),(R u65 Z67 65)⟩,⟨Z1011,Z4632,(R (R Z7765 u34 34) u98 98),Z1011⟩,⟨Z1643,Z5432,Z1643,Z1643⟩,⟨(R Z2670 u56 56),(R Z6266 u108 108),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z480,Z3651,(R (R Z7360 u34 34) u98 98),Z480⟩,⟨(R Z1142 u85 85),Z5022,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z1970 37),Z5569,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 (R u104 Z2891 104) 120),(R (R Z6554 u34 34) u98 98),(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨(R (R Z668 u69 69) u78 78),Z3873,Z7475,(R (R Z668 u69 69) u78 78)⟩,⟨(R u27 Z1365 27),(R Z5139 u78 78),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2304 101),Z5744,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6833,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z809,Z4312,(R Z7601 u85 85),Z809⟩,⟨Z1513,Z5317,Z1513,Z1513⟩,⟨Z2451,Z5860,Z2451,Z2451⟩,⟨Z3225,Z6976,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3488,Z7260,(R u8 Z159 8)⟩,⟨Z1032,Z4700,Z7788,Z1032⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5457,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2693,Z6340,Z2693,Z2693⟩⟩,⟨⟨(R Z511 u78 78),Z3745,Z7391,(R Z511 u78 78)⟩,⟨Z1202,(R Z5064 u78 78),Z1202,Z1202⟩,⟨Z2130,Z5640,Z2130,Z2130⟩,⟨(R u57 Z2915 57),(R Z6640 u108 108),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z685,Z4080,(R (R Z7494 u85 85) u108 108),Z685⟩,⟨(R u91 Z1391 91),(R Z5159 u78 78),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2351,Z5767,Z2351,Z2351⟩,⟨(R Z3101 u108 108),Z6906,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z894,Z4404,(R Z7653 u108 108),Z894⟩,⟨Z1537,Z5353,Z1537,Z1537⟩,⟨(R u104 Z2481 104),(R Z6002 u108 108),(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3274,(R (R Z7000 u34 34) u98 98),Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u120 Z3304 120),Z7028,(R u1 Z9 1)⟩,⟨Z929,Z4512,(R Z7712 u108 108),Z929⟩,⟨(R u27 Z1572 27),Z5382,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2588 u98 98),Z6060,(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R u8 Z262 8),Z3551,Z7309,(R u8 Z262 8)⟩,⟨Z1099,Z4944,(R Z7832 u108 108),Z1099⟩,⟨(R u104 Z1851 104),Z5481,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u120 Z2783 120),(R Z6434 u85 85),(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨Z587,Z3786,Z7430,Z587⟩,⟨(R u120 Z1245 120),(R Z5090 u78 78),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R Z2221 u108 108),Z5693,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2943 121),Z6727,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u71 Z755 71),(R Z4168 u78 78),(R (R Z7530 u34 34) u98 98),(R u71 Z755 71)⟩,⟨(R u91 Z1428 91),(R Z5191 u78 78),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2392,Z5797,Z2392,Z2392⟩,⟨Z3173,(R (R Z6936 u34 34) u98 98),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3359,Z7191,(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z977 91),Z4584,(R (R (R Z7753 u34 34) u98 98) u108 108),(R u91 Z977 91)⟩,⟨Z1627,Z5406,Z1627,Z1627⟩,⟨Z2647,Z6190,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z411 1),Z3613,(R (R Z7343 u34 34) u98 98),(R u1 Z411 1)⟩,⟨Z1115,Z5005,Z1115,Z1115⟩,⟨Z1905,Z5507,Z1905,Z1905⟩,⟨Z2832,Z6510,Z2832,Z2832⟩⟩,⟨⟨(R Z616 u108 108),Z3830,Z7456,(R Z616 u108 108)⟩,⟨Z1347,(R Z5117 u78 78),Z1347,Z1347⟩,⟨Z2239,Z5723,Z2239,Z2239⟩,⟨(R u121 Z2975 121),Z6787,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u8 Z785 8),Z4264,(R Z7582 u85 85),(R u8 Z785 8)⟩,⟨Z1501,Z5255,Z1501,Z1501⟩,⟨(R Z2432 u103 103),Z5840,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3200,(R Z6959 u85 85),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3443,(R Z7241 u108 108),(R u1 Z92 1)⟩,⟨Z1015,Z4652,(R Z7776 u108 108),Z1015⟩,⟨Z1648,Z5442,Z1648,Z1648⟩,⟨(R u120 Z2678 120),Z6278,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨Z488,Z3665,Z7368,Z488⟩,⟨(R Z1146 u85 85),Z5031,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u120 (R u104 Z2051 104) 120),Z5580,(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,⟨(R u120 (R u104 Z2895 104) 120),(R (R Z6562 u34 34) u98 98),(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩,⟨⟨Z673,Z3878,Z7479,Z673⟩,⟨(R u91 Z1378 91),(R Z5146 u78 78),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2313 101),Z5751,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3052,(R (R Z6842 u34 34) u98 98),Z3052,Z3052⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4332,(R (R Z7616 u85 85) u108 108),(R (R Z824 u72 72) u78 78)⟩,⟨Z1517,Z5324,Z1517,Z1517⟩,⟨(R Z2459 u40 40),Z5872,(R Z2459 u40 40),(R Z2459 u40 40)⟩,⟨Z3257,(R (R Z6982 u34 34) u98 98),Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z176,Z3508,(R Z7273 u108 108),Z176⟩,⟨Z1037,Z4728,Z7793,Z1037⟩,⟨Z1765,Z5462,Z1765,Z1765⟩,⟨(R u37 Z2710 37),Z6356,(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R u27 Z531 27),Z3750,Z7399,(R u27 Z531 27)⟩,⟨(R u8 Z1207 8),(R Z5071 u78 78),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R Z2142 u34 34),Z5667,(R Z2142 u34 34),(R Z2142 u34 34)⟩,⟨(R u57 Z2924 57),Z6664,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z689,Z4096,(R (R Z7502 u34 34) u98 98),Z689⟩,⟨(R u27 Z1395 27),(R Z5164 u78 78),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2358,Z5773,Z2358,Z2358⟩,⟨(R u57 Z3106 57),Z6913,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z906,Z4428,(R Z7667 u108 108),Z906⟩,⟨(R Z1547 u78 78),Z5358,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u121 Z2519 121),Z6014,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3283,Z7005,Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3309,Z7033,(R u1 Z17 1)⟩,⟨Z933,Z4528,(R (R (R Z7734 u34 34) u98 98) u108 108),Z933⟩,⟨(R u91 Z1586 91),Z5388,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2592 u98 98),(R Z6074 u108 108),(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),Z3568,Z7319,(R (R (R Z297 u69 69) u72 72) u78 78)⟩,⟨Z1103,Z4950,Z7839,Z1103⟩,⟨(R u37 Z1875 37),Z5489,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u120 Z2792 120),Z6450,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z591,Z3810,Z7438,Z591⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5094 u78 78),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2226,Z5699,Z2226,Z2226⟩,⟨(R u57 Z2947 57),(R (R Z6754 u34 34) u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z761 71),(R Z4184 u78 78),(R Z7549 u108 108),(R u71 Z761 71)⟩,⟨Z1447,Z5201,Z1447,Z1447⟩,⟨Z2404,Z5802,Z2404,Z2404⟩,⟨Z3181,Z6942,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3378,Z7198,(R u1 Z38 1)⟩,⟨Z985,Z4600,(R (R Z7757 u34 34) u98 98),Z985⟩,⟨Z1631,Z5411,Z1631,Z1631⟩,⟨Z2655,(R Z6206 u108 108),Z2655,Z2655⟩⟩,⟨⟨(R u65 Z443 65),Z3617,Z7349,(R u65 Z443 65)⟩,⟨Z1133,Z5012,Z1133,Z1133⟩,⟨(R (R Z1931 u34 34) u40 40),Z5532,(R (R Z1931 u34 34) u40 40),(R (R Z1931 u34 34) u40 40)⟩,⟨(R u120 Z2837 120),(R (R Z6534 u34 34) u98 98),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z639,Z3859,Z7460,Z639⟩,⟨Z1353,(R Z5128 u78 78),Z1353,Z1353⟩,⟨Z2243,Z5729,Z2243,Z2243⟩,⟨(R u121 Z2979 121),(R (R Z6796 u34 34) u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u8 Z791 8),Z4280,(R (R (R (R Z7590 u34 34) u85 85) u98 98) u108 108),(R u8 Z791 8)⟩,⟨Z1505,Z5278,Z1505,Z1505⟩,⟨Z2436,Z5845,Z2436,Z2436⟩,⟨Z3204,(R Z6965 u85 85),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3449,(R (R (R Z7250 u34 34) u98 98) u108 108),(R u65 Z118 65)⟩,⟨Z1021,Z4668,(R Z7780 u108 108),Z1021⟩,⟨Z1652,Z5446,Z1652,Z1652⟩,⟨(R u120 Z2684 120),Z6308,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨Z500,Z3672,(R Z7379 u108 108),Z500⟩,⟨Z1170,Z5039,Z1170,Z1170⟩,⟨(R u121 Z2093 121),Z5601,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u120 (R u104 Z2899 104) 120),(R Z6576 u108 108),(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨Z677,Z3885,Z7484,Z677⟩,⟨(R u91 Z1382 91),(R Z5150 u78 78),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2322 101),Z5755,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3073,(R (R Z6846 u34 34) u98 98),Z3073,Z3073⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4348,(R (R Z7643 u34 34) u98 98),(R (R Z829 u72 72) u78 78)⟩,⟨Z1521,Z5334,Z1521,Z1521⟩,⟨Z2464,Z5970,Z2464,Z2464⟩,⟨Z3262,Z6988,Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z187,Z3515,Z7285,Z187⟩,⟨Z1041,(R Z4910 u78 78),(R Z7819 u108 108),Z1041⟩,⟨Z1788,Z5466,Z1788,Z1788⟩,⟨(R u101 Z2734 101),(R Z6374 u108 108),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z548 91),Z3755,Z7406,(R u91 Z548 91)⟩,⟨(R u8 Z1215 8),(R Z5075 u78 78),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R (R Z2165 u98 98) u108 108),Z5674,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2931 121),Z6678,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z694,Z4116,Z7510,Z694⟩,⟨(R u27 Z1399 27),(R Z5173 u78 78),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2376,Z5780,Z2376,Z2376⟩,⟨(R u121 Z3136 121),Z6921,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z913,Z4444,Z7674,Z913⟩,⟨(R Z1551 u78 78),Z5363,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u121 Z2532 121),Z6026,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3291,(R Z7016 u108 108),Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3323,Z7173,(R u65 Z22 65)⟩,⟨(R u27 Z941 27),Z4548,(R (R Z7738 u34 34) u98 98),(R u27 Z941 27)⟩,⟨(R u91 Z1596 91),Z5395,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2616,Z6084,Z2616,Z2616⟩⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),Z3589,(R (R Z7333 u34 34) u98 98),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨Z1107,Z4959,Z7845,Z1107⟩,⟨(R u37 Z1888 37),Z5494,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2797,(R Z6468 u108 108),Z2797,Z2797⟩⟩,⟨⟨Z602,Z3817,(R (R Z7447 u34 34) u98 98),Z602⟩,⟨Z1307,(R Z5099 u78 78),Z1307,Z1307⟩,⟨Z2230,Z5709,Z2230,Z2230⟩,⟨(R u57 Z2951 57),(R (R Z6769 u34 34) u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u71 Z770 71),Z4204,Z7565,(R u71 Z770 71)⟩,⟨Z1476,Z5213,Z1476,Z1476⟩,⟨Z2414,Z5816,Z2414,Z2414⟩,⟨Z3188,(R Z6946 u85 85),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3415,(R (R Z7205 u34 34) u98 98),(R u65 Z62 65)⟩,⟨Z1002,Z4620,(R (R Z7761 u34 34) u98 98),Z1002⟩,⟨Z1636,Z5424,Z1636,Z1636⟩,⟨Z2662,Z6248,Z2662,Z2662⟩⟩,⟨⟨Z471,Z3644,(R (R Z7356 u34 34) u98 98),Z471⟩,⟨Z1138,Z5018,Z1138,Z1138⟩,⟨(R u101 Z1939 101),Z5548,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2847,(R (R Z6546 u34 34) u98 98),Z2847,Z2847⟩⟩,⟨⟨Z656,Z3863,(R Z7471 u108 108),Z656⟩,⟨Z1357,(R Z5133 u78 78),Z1357,Z1357⟩,⟨Z2276,Z5735,Z2276,Z2276⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6819 u34 34) u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u8 Z795 8),Z4292,(R (R (R Z7594 u34 34) u85 85) u98 98),(R u8 Z795 8)⟩,⟨Z1509,Z5296,Z1509,Z1509⟩,⟨Z2442,Z5852,Z2442,Z2442⟩,⟨Z3208,Z6971,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3460,(R (R Z7254 u34 34) u98 98),(R u65 Z129 65)⟩,⟨Z1028,Z4676,Z7784,Z1028⟩,⟨Z1656,Z5452,Z1656,Z1656⟩,⟨Z2688,Z6328,Z2688,Z2688⟩⟩,⟨⟨(R Z507 u78 78),Z3727,Z7383,(R Z507 u78 78)⟩,⟨(R u71 Z1193 71),Z5054,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u121 Z2106 121),Z5617,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u120 Z2903 120),Z6600,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z681,Z3891,Z7488,Z681⟩,⟨(R u91 Z1387 91),(R Z5155 u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2342,Z5761,Z2342,Z2342⟩,⟨Z3077,Z6871,Z3077,Z3077⟩⟩,⟨⟨(R u65 Z866 65),Z4368,(R (R Z7648 u34 34) u98 98),(R u65 Z866 65)⟩,⟨Z1530,Z5341,Z1530,Z1530⟩,⟨Z2471,Z5988,Z2471,Z2471⟩,⟨Z3267,(R (R Z6996 u34 34) u98 98),Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z191,Z3522,Z7295,Z191⟩,⟨Z1065,(R Z4914 u78 78),(R Z7823 u108 108),Z1065⟩,⟨(R Z1817 u103 103),Z5471,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2771,Z6394,Z2771,Z2771⟩⟩,⟨⟨(R u91 Z557 91),Z3760,(R (R Z7416 u85 85) u108 108),(R u91 Z557 91)⟩,⟨Z1229,(R Z5080 u78 78),Z1229,Z1229⟩,⟨(R (R Z2169 u98 98) u108 108),Z5679,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2935 121),Z6698,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z728,(R Z4140 u78 78),Z7519,Z728⟩,⟨(R u27 Z1404 27),(R Z5178 u78 78),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2380 u78 78),Z5787,(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨(R u121 Z3143 121),Z6926,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z921,Z4464,(R (R Z7688 u34 34) u98 98),Z921⟩,⟨(R u27 Z1558 27),Z5371,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2562 u34 34),Z6044,(R Z2562 u34 34),(R Z2562 u34 34)⟩,⟨(R u120 Z3295 120),(R Z7020 u108 108),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z3301 120),Z7025,(R u1 Z5 1)⟩,⟨Z926,Z4496,(R (R Z7694 u34 34) u98 98),Z926⟩,⟨(R u27 Z1566 27),Z5379,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2574,Z6054,Z2574,Z2574⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3545,Z7306,(R u37 (R u1 Z213 1) 37)⟩,⟨Z1096,Z4941,(R Z7829 u108 108),Z1096⟩,⟨Z1838,Z5476,Z1838,Z1838⟩,⟨(R Z2779 u56 56),(R (R (R Z6410 u34 34) u85 85) u98 98),(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨Z580,Z3780,(R Z7427 u108 108),Z580⟩,⟨Z1238,(R Z5086 u78 78),Z1238,Z1238⟩,⟨(R Z2217 u108 108),Z5690,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2940 121),Z6720,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u71 Z752 71),(R Z4160 u78 78),(R (R Z7527 u34 34) u98 98),(R u71 Z752 71)⟩,⟨(R u91 Z1425 91),(R Z5185 u78 78),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2388,Z5794,Z2388,Z2388⟩,⟨Z3158,(R Z6933 u85 85),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3339,Z7182,(R u65 Z31 65)⟩,⟨(R u91 Z970 91),Z4568,(R (R (R Z7750 u34 34) u98 98) u108 108),(R u91 Z970 91)⟩,⟨Z1621,Z5402,Z1621,Z1621⟩,⟨Z2644,Z6094,Z2644,Z2644⟩⟩,⟨⟨(R u8 Z367 8),Z3598,Z7339,(R u8 Z367 8)⟩,⟨Z1112,Z4981,Z1112,Z1112⟩,⟨(R u101 Z1899 101),Z5501,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2829 u56 56),Z6482,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R Z613 u108 108),Z3823,(R (R Z7452 u34 34) u98 98),(R Z613 u108 108)⟩,⟨Z1331,(R Z5113 u78 78),Z1331,Z1331⟩,⟨Z2235,Z5716,Z2235,Z2235⟩,⟨(R u57 Z2956 57),Z6781,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z780,Z4248,(R Z7575 u85 85),Z780⟩,⟨(R Z1498 u85 85),Z5221,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2427,Z5829,Z2427,Z2427⟩,⟨Z3197,Z6953,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3437,Z7232,(R u65 Z69 65)⟩,⟨Z1012,Z4640,(R (R Z7766 u34 34) u98 98),Z1012⟩,⟨Z1644,Z5436,Z1644,Z1644⟩,⟨(R Z2672 u56 56),(R Z6268 u108 108),(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨Z481,Z3656,(R (R Z7361 u34 34) u98 98),Z481⟩,⟨(R Z1143 u85 85),Z5023,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1972 37),Z5574,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 Z2892 120),(R (R Z6556 u34 34) u98 98),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z3874,Z7476,(R (R Z669 u69 69) u78 78)⟩,⟨(R u27 Z1371 27),(R Z5140 u78 78),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u101 Z2307 101),Z5745,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6835,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z810,Z4316,(R (R Z7612 u85 85) u108 108),Z810⟩,⟨Z1514,Z5320,Z1514,Z1514⟩,⟨Z2454,Z5861,Z2454,Z2454⟩,⟨Z3233,Z6977,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3489,Z7263,(R u8 Z160 8)⟩,⟨Z1034,Z4704,Z7790,Z1034⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5458,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2697,Z6348,Z2697,Z2697⟩⟩,⟨⟨Z512,Z3746,Z7393,Z512⟩,⟨Z1203,(R Z5065 u78 78),Z1203,Z1203⟩,⟨(R Z2138 u34 34),Z5642,(R Z2138 u34 34),(R Z2138 u34 34)⟩,⟨(R u57 Z2916 57),(R Z6644 u108 108),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z686,Z4084,(R Z7497 u85 85),Z686⟩,⟨(R u91 Z1392 91),(R Z5160 u78 78),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2353,Z5769,Z2353,Z2353⟩,⟨(R Z3102 u108 108),(R (R Z6907 u34 34) u98 98),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z896,Z4412,Z7654,Z896⟩,⟨Z1539,Z5354,Z1539,Z1539⟩,⟨(R Z2484 u108 108),Z6006,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3276,(R Z7002 u108 108),Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u120 Z3305 120),Z7029,(R u1 Z10 1)⟩,⟨Z930,Z4516,Z7719,Z930⟩,⟨(R u91 Z1580 91),Z5383,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2589,(R (R Z6062 u34 34) u98 98),Z2589,Z2589⟩⟩,⟨⟨Z272,Z3563,(R (R Z7310 u34 34) u98 98),Z272⟩,⟨Z1100,Z4945,Z7833,Z1100⟩,⟨Z1854,Z5482,Z1854,Z1854⟩,⟨Z2788,(R Z6436 u85 85),Z2788,Z2788⟩⟩,⟨⟨Z588,Z3793,(R (R Z7434 u34 34) u98 98),Z588⟩,⟨(R Z1248 u72 72),(R Z5091 u78 78),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2222,Z5695,Z2222,Z2222⟩,⟨(R u121 Z2944 121),Z6750,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u71 Z758 71),(R Z4172 u78 78),(R Z7532 u108 108),(R u71 Z758 71)⟩,⟨(R u91 Z1429 91),(R Z5192 u78 78),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2394,Z5799,Z2394,Z2394⟩,⟨Z3174,Z6937,Z3174,Z3174⟩⟩⟩,⟨⟨⟨Z35,Z3372,(R (R Z7192 u34 34) u98 98),Z35⟩,⟨(R u91 Z979 91),Z4588,(R (R Z7754 u34 34) u98 98),(R u91 Z979 91)⟩,⟨Z1628,Z5407,Z1628,Z1628⟩,⟨Z2649,Z6192,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z434 65),Z3614,Z7344,(R u65 Z434 65)⟩,⟨Z1116,Z5009,Z1116,Z1116⟩,⟨(R u37 Z1913 37),Z5508,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u120 Z2833 120),Z6512,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨(R Z617 u108 108),Z3835,Z7457,(R Z617 u108 108)⟩,⟨Z1350,(R Z5120 u78 78),Z1350,Z1350⟩,⟨Z2240,Z5724,Z2240,Z2240⟩,⟨(R u121 Z2976 121),Z6792,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u8 Z786 8),Z4268,(R Z7584 u85 85),(R u8 Z786 8)⟩,⟨Z1502,Z5268,Z1502,Z1502⟩,⟨(R Z2433 u103 103),Z5841,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3201,(R Z6960 u85 85),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3445,Z7242,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1016,Z4653,(R Z7777 u108 108),Z1016⟩,⟨Z1649,Z5443,Z1649,Z1649⟩,⟨(R u120 Z2679 120),Z6280,(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨Z489,Z3666,Z7369,Z489⟩,⟨Z1147,Z5033,Z1147,Z1147⟩,⟨(R u120 (R u104 Z2054 104) 120),Z5585,(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨(R u120 Z2896 120),(R (R Z6564 u34 34) u98 98),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z674,Z3879,Z7480,Z674⟩,⟨(R u91 Z1379 91),(R Z5147 u78 78),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2316 101),Z5752,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3066,(R (R Z6843 u34 34) u98 98),Z3066,Z3066⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4339,(R Z7620 u85 85),(R (R Z825 u72 72) u78 78)⟩,⟨Z1518,Z5325,Z1518,Z1518⟩,⟨(R Z2460 u40 40),Z5954,(R Z2460 u40 40),(R Z2460 u40 40)⟩,⟨Z3258,Z6983,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z181,Z3509,(R Z7277 u108 108),Z181⟩,⟨Z1038,Z4732,Z7794,Z1038⟩,⟨Z1773,Z5463,Z1773,Z1773⟩,⟨(R u37 Z2716 37),Z6358,(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R u91 Z541 91),Z3752,Z7400,(R u91 Z541 91)⟩,⟨(R u8 Z1209 8),(R Z5072 u78 78),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2150,Z5669,Z2150,Z2150⟩,⟨(R u57 Z2926 57),Z6672,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z690,Z4100,(R Z7505 u108 108),Z690⟩,⟨(R u27 Z1396 27),(R Z5165 u78 78),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2361,Z5774,Z2361,Z2361⟩,⟨(R u57 Z3112 57),Z6916,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z908,Z4432,(R Z7668 u108 108),Z908⟩,⟨Z1548,Z5360,Z1548,Z1548⟩,⟨(R u121 Z2523 121),Z6016,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R Z3285 u56 56),Z7006,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u120 Z3310 120),Z7034,(R u1 Z18 1)⟩,⟨Z934,Z4532,(R (R Z7735 u34 34) u98 98),Z934⟩,⟨(R u91 Z1590 91),Z5389,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2593 u98 98),(R Z6076 u108 108),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R u71 Z343 71),Z3569,(R Z7321 u85 85),(R u71 Z343 71)⟩,⟨Z1104,Z4951,Z7841,Z1104⟩,⟨(R u37 Z1876 37),Z5491,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u120 Z2793 120),(R (R Z6454 u34 34) u98 98),(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨Z592,Z3811,Z7440,Z592⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5095 u78 78),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2227,Z5700,Z2227,Z2227⟩,⟨(R u57 Z2948 57),Z6765,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z764 71),(R Z4188 u78 78),(R Z7550 u108 108),(R u71 Z764 71)⟩,⟨Z1455,Z5205,Z1455,Z1455⟩,⟨Z2406,Z5805,Z2406,Z2406⟩,⟨Z3182,Z6943,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3380,Z7201,(R u1 Z40 1)⟩,⟨Z989,Z4604,(R (R Z7758 u34 34) u98 98),Z989⟩,⟨Z1632,Z5415,Z1632,Z1632⟩,⟨Z2656,Z6222,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z450 65),Z3619,Z7351,(R u65 Z450 65)⟩,⟨Z1134,Z5013,Z1134,Z1134⟩,⟨(R u104 (R u101 Z1933 101) 104),Z5537,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R u120 Z2839 120),(R (R Z6536 u34 34) u98 98),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z640,Z3860,(R Z7468 u108 108),Z640⟩,⟨Z1354,(R Z5129 u78 78),Z1354,Z1354⟩,⟨Z2245,Z5730,Z2245,Z2245⟩,⟨(R u121 Z2980 121),Z6800,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u8 Z792 8),Z4284,(R (R (R Z7591 u34 34) u85 85) u98 98),(R u8 Z792 8)⟩,⟨Z1506,Z5282,Z1506,Z1506⟩,⟨Z2438,Z5846,Z2438,Z2438⟩,⟨Z3205,(R Z6967 u85 85),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3452,(R (R Z7251 u34 34) u98 98),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1025,Z4669,(R Z7781 u108 108),Z1025⟩,⟨Z1653,Z5447,Z1653,Z1653⟩,⟨(R u120 Z2685 120),(R (R Z6312 u34 34) u98 98),(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨Z501,Z3708,(R Z7380 u108 108),Z501⟩,⟨(R u71 Z1180 71),Z5040,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u121 Z2096 121),Z5606,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u120 Z2900 120),Z6584,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z678,Z3886,Z7485,Z678⟩,⟨(R u91 Z1383 91),(R Z5151 u78 78),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2325,Z5758,Z2325,Z2325⟩,⟨Z3074,(R (R Z6847 u34 34) u98 98),Z3074,Z3074⟩⟩,⟨⟨Z830,Z4352,(R (R (R Z7645 u34 34) u98 98) u108 108),Z830⟩,⟨Z1524,Z5335,Z1524,Z1524⟩,⟨Z2465,Z5974,Z2465,Z2465⟩,⟨Z3263,(R (R Z6992 u34 34) u98 98),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3517,Z7289,(R Z188 u72 72)⟩,⟨Z1044,(R Z4911 u78 78),(R Z7820 u108 108),Z1044⟩,⟨(R Z1812 u103 103),Z5467,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2748 u85 85),Z6380,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u91 Z550 91),Z3756,Z7410,(R u91 Z550 91)⟩,⟨(R u8 Z1218 8),(R Z5076 u78 78),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z2166 u108 108),Z5675,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2932 121),Z6680,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z695,Z4120,(R (R Z7512 u34 34) u98 98),Z695⟩,⟨(R u27 Z1400 27),(R Z5175 u78 78),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2377 u78 78),Z5781,(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨(R u121 Z3137 121),(R (R Z6922 u34 34) u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z914,Z4448,Z7675,Z914⟩,⟨(R Z1552 u78 78),Z5366,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2537,Z6038,Z2537,Z2537⟩,⟨(R u120 Z3292 120),(R Z7017 u108 108),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3326,Z7176,(R u65 Z23 65)⟩,⟨(R u27 Z945 27),Z4552,(R (R Z7739 u34 34) u98 98),(R u27 Z945 27)⟩,⟨(R u91 Z1597 91),Z5397,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2618,Z6086,Z2618,Z2618⟩⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),Z3591,Z7334,(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨Z1108,Z4960,Z7846,Z1108⟩,⟨(R u101 Z1890 101),Z5496,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2804,Z6472,Z2804,Z2804⟩⟩,⟨⟨Z603,Z3818,(R (R Z7448 u34 34) u98 98),Z603⟩,⟨Z1324,(R Z5100 u78 78),Z1324,Z1324⟩,⟨Z2231,Z5710,Z2231,Z2231⟩,⟨(R u57 Z2952 57),Z6773,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z773,Z4212,(R Z7567 u85 85),Z773⟩,⟨Z1483,Z5214,Z1483,Z1483⟩,⟨Z2415,Z5818,Z2415,Z2415⟩,⟨Z3192,Z6947,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3417,(R (R (R Z7217 u34 34) u85 85) u98 98),(R u65 Z63 65)⟩,⟨Z1005,Z4621,(R (R Z7762 u34 34) u98 98),Z1005⟩,⟨Z1640,Z5425,Z1640,Z1640⟩,⟨Z2663,Z6252,Z2663,Z2663⟩⟩,⟨⟨Z472,Z3645,(R (R Z7357 u34 34) u98 98),Z472⟩,⟨Z1139,Z5019,Z1139,Z1139⟩,⟨(R u101 Z1940 101),Z5550,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2858 u103 103),(R (R Z6548 u34 34) u98 98),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z660,Z3864,(R Z7472 u108 108),Z660⟩,⟨Z1358,(R Z5135 u78 78),Z1358,Z1358⟩,⟨(R u37 Z2278 37),Z5736,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6823,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z796,Z4296,(R (R (R Z7595 u34 34) u85 85) u98 98),Z796⟩,⟨Z1510,Z5310,Z1510,Z1510⟩,⟨Z2445,Z5854,Z2445,Z2445⟩,⟨Z3210,(R (R Z6972 u34 34) u98 98),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3462,(R (R Z7255 u34 34) u98 98),(R u65 Z130 65)⟩,⟨Z1029,Z4684,Z7785,Z1029⟩,⟨Z1657,Z5454,Z1657,Z1657⟩,⟨(R u120 Z2690 120),Z6334,(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨(R Z508 u78 78),Z3729,Z7384,(R Z508 u78 78)⟩,⟨(R u71 Z1194 71),Z5055,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u121 Z2109 121),Z5618,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u120 (R u104 Z2904 104) 120),(R Z6632 u108 108),(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩⟩,⟨⟨Z682,(R Z4052 u78 78),(R Z7489 u85 85),Z682⟩,⟨(R u91 Z1388 91),(R Z5156 u78 78),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2345,Z5762,Z2345,Z2345⟩,⟨Z3093,Z6901,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z872 65),Z4372,(R (R Z7649 u34 34) u98 98),(R u65 Z872 65)⟩,⟨Z1531,Z5346,Z1531,Z1531⟩,⟨(R u104 Z2475 104),(R (R Z5990 u34 34) u98 98),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3268,(R (R Z6997 u34 34) u98 98),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3524,Z7296,(R Z192 u72 72)⟩,⟨Z1066,(R Z4915 u78 78),(R Z7824 u108 108),Z1066⟩,⟨Z1818,Z5472,Z1818,Z1818⟩,⟨(R Z2774 u56 56),Z6398,(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R u91 Z558 91),Z3762,(R Z7418 u85 85),(R u91 Z558 91)⟩,⟨(R u120 Z1231 120),(R Z5081 u78 78),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2170,Z5680,Z2170,Z2170⟩,⟨(R u121 Z2936 121),Z6700,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z745 u7 7),(R Z4144 u78 78),(R (R Z7522 u34 34) u98 98),(R Z745 u7 7)⟩,⟨(R u91 Z1421 91),(R Z5180 u78 78),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2381 u78 78),Z5788,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u121 Z3144 121),Z6927,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z922,Z4468,(R (R (R Z7690 u34 34) u98 98) u108 108),Z922⟩,⟨(R u27 Z1559 27),Z5372,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2563,Z6046,Z2563,Z2563⟩,⟨Z3297,(R Z7021 u108 108),Z3297,Z3297⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3302,Z7026,(R u1 Z6 1)⟩,⟨Z927,Z4504,(R (R Z7695 u34 34) u98 98),Z927⟩,⟨(R u27 Z1570 27),Z5380,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2580,Z6056,Z2580,Z2580⟩⟩,⟨⟨Z247,Z3546,(R Z7307 u85 85),Z247⟩,⟨Z1097,Z4942,(R Z7830 u108 108),Z1097⟩,⟨(R (R Z1844 u34 34) u40 40),Z5478,(R (R Z1844 u34 34) u40 40),(R (R Z1844 u34 34) u40 40)⟩,⟨(R u120 Z2780 120),(R (R (R Z6412 u34 34) u85 85) u98 98),(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z583,Z3783,Z7428,Z583⟩,⟨(R u120 Z1240 120),(R Z5088 u78 78),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R Z2219 u108 108),Z5691,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2941 121),(R (R Z6721 u34 34) u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z753,(R Z4163 u78 78),(R (R Z7528 u34 34) u98 98),Z753⟩,⟨(R u91 Z1426 91),(R Z5186 u78 78),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2389,Z5795,Z2389,Z2389⟩,⟨Z3160,Z6934,Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3341,Z7187,(R u65 Z32 65)⟩,⟨(R u91 Z971 91),Z4572,(R (R (R Z7751 u34 34) u98 98) u108 108),(R u91 Z971 91)⟩,⟨Z1622,Z5403,Z1622,Z1622⟩,⟨Z2645,Z6098,Z2645,Z2645⟩⟩,⟨⟨(R u8 Z370 8),Z3602,Z7340,(R u8 Z370 8)⟩,⟨Z1113,Z5002,Z1113,Z1113⟩,⟨(R u101 Z1901 101),Z5502,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2830 u56 56),Z6484,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R Z614 u108 108),Z3824,(R Z7454 u108 108),(R Z614 u108 108)⟩,⟨Z1344,(R Z5115 u78 78),Z1344,Z1344⟩,⟨Z2236,Z5718,Z2236,Z2236⟩,⟨(R u121 Z2973 121),Z6782,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u8 Z782 8),Z4252,(R (R (R Z7578 u34 34) u85 85) u98 98),(R u8 Z782 8)⟩,⟨(R Z1499 u85 85),Z5249,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2429 u103 103),Z5830,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3198,Z6956,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3439,Z7233,(R Z87 u98 98)⟩,⟨Z1013,Z4644,(R (R Z7767 u34 34) u98 98),Z1013⟩,⟨Z1646,Z5440,Z1646,Z1646⟩,⟨(R u120 Z2674 120),Z6272,(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨Z482,Z3661,(R Z7363 u108 108),Z482⟩,⟨(R Z1144 u85 85),Z5026,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u104 Z2048 104),Z5576,(R u104 Z2048 104),(R u104 Z2048 104)⟩,⟨(R u120 (R u104 Z2893 104) 120),(R (R Z6558 u34 34) u98 98),(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨(R Z670 u69 69),Z3875,Z7477,(R Z670 u69 69)⟩,⟨(R u27 Z1372 27),(R Z5141 u78 78),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z2310 101),Z5746,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6839 u34 34) u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z813,Z4320,(R (R Z7613 u85 85) u108 108),Z813⟩,⟨Z1515,Z5321,Z1515,Z1515⟩,⟨(R Z2456 u40 40),Z5866,(R Z2456 u40 40),(R Z2456 u40 40)⟩,⟨Z3234,Z6978,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z165,Z3491,Z7264,Z165⟩,⟨Z1035,Z4708,Z7791,Z1035⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5459,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2700,(R Z6350 u85 85),Z2700,Z2700⟩⟩,⟨⟨(R u27 Z518 27),Z3747,Z7394,(R u27 Z518 27)⟩,⟨(R u8 Z1204 8),(R Z5066 u78 78),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2140,Z5656,Z2140,Z2140⟩,⟨(R u57 Z2918 57),(R Z6648 u108 108),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z687,Z4088,(R Z7498 u85 85),Z687⟩,⟨(R u91 Z1393 91),(R Z5162 u78 78),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2355,Z5771,Z2355,Z2355⟩,⟨(R Z3103 u108 108),(R Z6910 u108 108),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z898,Z4416,Z7657,Z898⟩,⟨Z1541,Z5356,Z1541,Z1541⟩,⟨(R u57 Z2490 57),Z6008,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3277,Z7003,Z3277,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z3307 120),Z7031,(R u1 Z15 1)⟩,⟨Z931,Z4520,Z7721,Z931⟩,⟨(R u91 Z1584 91),Z5384,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2590 u98 98),(R (R Z6064 u34 34) u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),Z3564,Z7315,(R (R (R Z295 u69 69) u72 72) u78 78)⟩,⟨Z1101,Z4946,Z7835,Z1101⟩,⟨(R u104 Z1863 104),Z5487,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u120 Z2790 120),(R Z6438 u85 85),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z589,Z3795,Z7435,Z589⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5092 u78 78),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2224,Z5696,Z2224,Z2224⟩,⟨(R u121 Z2945 121),Z6752,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u71 Z759 71),(R Z4179 u78 78),Z7534,(R u71 Z759 71)⟩,⟨(R u91 Z1430 91),Z5196,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2401,Z5800,Z2401,Z2401⟩,⟨Z3178,(R Z6939 u108 108),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3373,(R Z7195 u108 108),(R u1 Z36 1)⟩,⟨(R u91 Z980 91),Z4592,(R (R Z7755 u34 34) u98 98),(R u91 Z980 91)⟩,⟨Z1629,Z5409,Z1629,Z1629⟩,⟨Z2650,(R (R Z6194 u34 34) u98 98),Z2650,Z2650⟩⟩,⟨⟨(R u65 Z437 65),Z3615,(R Z7346 u108 108),(R u65 Z437 65)⟩,⟨Z1121,Z5010,Z1121,Z1121⟩,⟨(R u37 Z1914 37),Z5525,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u120 Z2834 120),Z6518,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z618,Z3854,Z7458,Z618⟩,⟨Z1351,(R Z5125 u78 78),Z1351,Z1351⟩,⟨Z2241,Z5725,Z2241,Z2241⟩,⟨(R u121 Z2977 121),Z6794,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u8 Z788 8),Z4272,(R Z7585 u85 85),(R u8 Z788 8)⟩,⟨Z1503,Z5276,Z1503,Z1503⟩,⟨(R Z2434 u103 103),Z5842,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3202,(R (R (R Z6961 u34 34) u85 85) u98 98),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3446,Z7244,(R u65 Z116 65)⟩,⟨Z1018,Z4656,(R Z7778 u108 108),Z1018⟩,⟨Z1650,Z5444,Z1650,Z1650⟩,⟨(R u120 Z2680 120),Z6282,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨Z495,Z3668,(R Z7377 u108 108),Z495⟩,⟨Z1148,Z5036,Z1148,Z1148⟩,⟨(R u104 (R (R Z2059 u72 72) u103 103) 104),Z5587,(R u104 (R (R Z2059 u72 72) u103 103) 104),(R u104 (R (R Z2059 u72 72) u103 103) 104)⟩,⟨(R u120 (R u104 Z2897 104) 120),(R (R Z6566 u34 34) u98 98),(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨Z675,Z3880,Z7481,Z675⟩,⟨(R u91 Z1380 91),(R Z5148 u78 78),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2317 101),Z5753,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3069,(R (R Z6844 u34 34) u98 98),Z3069,Z3069⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4340,(R (R Z7633 u34 34) u98 98),(R (R Z827 u72 72) u78 78)⟩,⟨Z1519,Z5326,Z1519,Z1519⟩,⟨(R Z2461 u40 40),Z5966,(R Z2461 u40 40),(R Z2461 u40 40)⟩,⟨Z3259,(R Z6985 u108 108),Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z182,Z3510,Z7279,Z182⟩,⟨Z1039,(R Z4905 u78 78),Z7796,Z1039⟩,⟨Z1786,Z5464,Z1786,Z1786⟩,⟨(R u101 Z2729 101),(R (R Z6362 u34 34) u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z544 91),Z3753,(R (R Z7401 u34 34) u98 98),(R u91 Z544 91)⟩,⟨Z1212,(R Z5073 u78 78),Z1212,Z1212⟩,⟨Z2162,Z5671,Z2162,Z2162⟩,⟨(R u57 Z2929 57),Z6674,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z691,Z4104,Z7506,Z691⟩,⟨(R u27 Z1397 27),(R Z5171 u78 78),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2367,Z5776,Z2367,Z2367⟩,⟨(R u57 Z3118 57),Z6917,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z910,Z4436,(R Z7669 u108 108),Z910⟩,⟨(R Z1549 u78 78),Z5361,(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R u121 Z2525 121),Z6018,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R Z3288 u56 56),Z7007,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3313,Z7035,(R u65 Z19 65)⟩,⟨Z935,Z4536,(R (R Z7736 u34 34) u98 98),Z935⟩,⟨(R u91 Z1591 91),Z5390,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2594,Z6078,Z2594,Z2594⟩⟩,⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),Z3570,(R (R (R Z7322 u34 34) u85 85) u98 98),(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨Z1105,Z4955,Z7842,Z1105⟩,⟨(R u37 Z1882 37),Z5492,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u120 Z2794 120),(R (R Z6456 u34 34) u98 98),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z593,Z3814,(R (R Z7444 u34 34) u98 98),Z593⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5096 u78 78),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2228,Z5705,Z2228,Z2228⟩,⟨(R u57 Z2949 57),Z6767,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u71 Z765 71),Z4192,Z7554,(R u71 Z765 71)⟩,⟨Z1469,Z5206,Z1469,Z1469⟩,⟨Z2407,Z5809,Z2407,Z2407⟩,⟨Z3184,Z6944,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3393,Z7203,(R u1 Z41 1)⟩,⟨Z995,Z4612,(R (R Z7759 u34 34) u98 98),Z995⟩,⟨Z1634,Z5416,Z1634,Z1634⟩,⟨Z2657,Z6224,Z2657,Z2657⟩⟩,⟨⟨Z455,Z3620,(R (R Z7353 u34 34) u98 98),Z455⟩,⟨Z1135,Z5014,Z1135,Z1135⟩,⟨(R u104 (R u101 Z1934 101) 104),Z5539,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R u120 Z2841 120),(R (R (R Z6542 u34 34) u98 98) u108 108),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z642,Z3861,(R Z7469 u108 108),Z642⟩,⟨Z1355,(R Z5131 u78 78),Z1355,Z1355⟩,⟨Z2248,Z5732,Z2248,Z2248⟩,⟨(R u121 Z2981 121),(R Z6806 u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z793,Z4287,(R (R (R Z7592 u34 34) u85 85) u98 98),Z793⟩,⟨Z1507,Z5283,Z1507,Z1507⟩,⟨Z2439,Z5850,Z2439,Z2439⟩,⟨Z3206,(R Z6969 u85 85),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3456,(R (R Z7252 u34 34) u98 98),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1026,Z4671,Z7782,Z1026⟩,⟨Z1654,Z5448,Z1654,Z1654⟩,⟨(R u120 Z2686 120),(R Z6322 u108 108),(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨Z505,Z3713,(R Z7381 u108 108),Z505⟩,⟨(R u71 Z1182 71),Z5041,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u121 Z2100 121),Z5608,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u120 (R u104 Z2901 104) 120),Z6586,(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩⟩,⟨⟨Z679,Z3887,Z7486,Z679⟩,⟨(R u91 Z1384 91),(R Z5152 u78 78),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2329,Z5759,Z2329,Z2329⟩,⟨Z3075,(R Z6865 u108 108),Z3075,Z3075⟩⟩,⟨⟨(R u1 Z836 1),Z4360,(R (R Z7646 u34 34) u98 98),(R u1 Z836 1)⟩,⟨Z1527,Z5337,Z1527,Z1527⟩,⟨(R u104 Z2469 104),(R Z5978 u85 85),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3264,(R (R (R Z6994 u34 34) u98 98) u108 108),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3519,Z7291,(R Z189 u72 72)⟩,⟨Z1047,(R Z4912 u78 78),(R Z7821 u108 108),Z1047⟩,⟨(R Z1813 u103 103),Z5468,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2753,Z6388,Z2753,Z2753⟩⟩,⟨⟨(R u91 Z554 91),Z3757,(R (R (R Z7413 u34 34) u85 85) u98 98),(R u91 Z554 91)⟩,⟨(R Z1223 u56 56),(R Z5078 u78 78),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R (R Z2167 u98 98) u108 108),Z5677,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2933 121),Z6684,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z697,(R Z4128 u78 78),Z7516,Z697⟩,⟨(R u27 Z1401 27),(R Z5176 u78 78),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2378 u78 78),Z5782,(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨(R u121 Z3138 121),Z6923,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z918,Z4452,Z7676,Z918⟩,⟨Z1553,Z5367,Z1553,Z1553⟩,⟨Z2541,Z6040,Z2541,Z2541⟩,⟨Z3293,(R Z7018 u108 108),Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3327,Z7177,(R u65 Z25 65)⟩,⟨(R u27 Z954 27),Z4556,(R (R Z7740 u34 34) u98 98),(R u27 Z954 27)⟩,⟨(R u91 Z1598 91),Z5398,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2626,Z6088,Z2626,Z2626⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z3593,(R Z7336 u108 108),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨Z1109,Z4963,Z7848,Z1109⟩,⟨(R u101 Z1891 101),Z5497,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2806,Z6476,Z2806,Z2806⟩⟩,⟨⟨Z605,Z3820,(R (R Z7449 u34 34) u98 98),Z605⟩,⟨Z1328,(R Z5101 u78 78),Z1328,Z1328⟩,⟨Z2232,Z5712,Z2232,Z2232⟩,⟨(R u57 Z2953 57),Z6775,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z777,Z4220,(R (R (R Z7568 u34 34) u85 85) u98 98),Z777⟩,⟨(R Z1494 u85 85),Z5215,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2418,Z5820,Z2418,Z2418⟩,⟨Z3193,Z6948,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3420,(R (R Z7228 u34 34) u98 98),(R u65 Z64 65)⟩,⟨Z1008,Z4624,(R (R Z7763 u34 34) u98 98),Z1008⟩,⟨Z1641,Z5428,Z1641,Z1641⟩,⟨Z2667,(R (R Z6254 u34 34) u98 98),Z2667,Z2667⟩⟩,⟨⟨Z475,Z3647,(R (R Z7358 u34 34) u98 98),Z475⟩,⟨Z1140,Z5020,Z1140,Z1140⟩,⟨(R u101 Z1941 101),Z5556,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u120 (R u104 Z2888 104) 120),(R (R Z6550 u34 34) u98 98),(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨(R (R Z665 u69 69) u78 78),Z3866,(R Z7473 u108 108),(R (R Z665 u69 69) u78 78)⟩,⟨(R u27 Z1363 27),(R Z5136 u78 78),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2285 37),Z5737,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6826,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u8 Z797 8),Z4304,(R (R (R Z7596 u34 34) u85 85) u98 98),(R u8 Z797 8)⟩,⟨Z1511,Z5311,Z1511,Z1511⟩,⟨Z2447,Z5855,Z2447,Z2447⟩,⟨Z3211,Z6973,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z141,Z3463,(R (R Z7256 u34 34) u98 98),Z141⟩,⟨Z1030,Z4688,Z7786,Z1030⟩,⟨Z1658,Z5455,Z1658,Z1658⟩,⟨(R u120 Z2691 120),Z6336,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨Z509,Z3742,Z7388,Z509⟩,⟨(R Z1196 u85 85),Z5056,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2112,Z5632,Z2112,Z2112⟩,⟨(R u120 (R u104 Z2905 104) 120),(R Z6636 u108 108),(R u120 (R u104 Z2905 104) 120),(R u120 (R u104 Z2905 104) 120)⟩⟩,⟨⟨Z683,Z4060,(R Z7490 u85 85),Z683⟩,⟨(R u91 Z1389 91),(R Z5157 u78 78),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2348,Z5763,Z2348,Z2348⟩,⟨(R Z3099 u108 108),Z6902,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z878 u85 85),Z4380,(R (R Z7650 u34 34) u98 98),(R Z878 u85 85)⟩,⟨Z1533,Z5350,Z1533,Z1533⟩,⟨(R u104 Z2476 104),(R (R Z5992 u34 34) u98 98),(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3270,(R (R Z6998 u34 34) u98 98),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3525,(R (R Z7297 u34 34) u98 98),(R Z193 u72 72)⟩,⟨Z1067,(R Z4918 u78 78),(R Z7825 u108 108),Z1067⟩,⟨Z1826,Z5473,Z1826,Z1826⟩,⟨(R Z2775 u56 56),(R Z6402 u85 85),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨Z565,Z3763,(R Z7421 u85 85),Z565⟩,⟨Z1232,(R Z5082 u78 78),Z1232,Z1232⟩,⟨Z2175,Z5684,Z2175,Z2175⟩,⟨(R u121 Z2937 121),Z6706,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z747,(R Z4148 u78 78),(R (R (R Z7524 u34 34) u98 98) u108 108),Z747⟩,⟨(R u91 Z1422 91),(R Z5181 u78 78),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2382,Z5789,Z2382,Z2382⟩,⟨(R u121 Z3149 121),Z6928,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z923,Z4472,(R (R Z7691 u34 34) u98 98),Z923⟩,⟨(R u27 Z1560 27),Z5373,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2564 u34 34),Z6048,(R Z2564 u34 34),(R Z2564 u34 34)⟩,⟨(R u120 Z3298 120),Z7022,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3303,Z7027,(R u1 Z7 1)⟩,⟨Z928,Z4508,(R (R Z7696 u34 34) u98 98),Z928⟩,⟨(R u27 Z1571 27),Z5381,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2585,Z6058,Z2585,Z2585⟩⟩,⟨⟨(R u8 Z261 8),Z3550,Z7308,(R u8 Z261 8)⟩,⟨Z1098,Z4943,(R Z7831 u108 108),Z1098⟩,⟨(R u104 Z1850 104),Z5479,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u120 Z2781 120),(R Z6432 u85 85),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z586,Z3784,Z7429,Z586⟩,⟨(R u120 Z1242 120),(R Z5089 u78 78),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R Z2220 u108 108),Z5692,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2942 121),Z6725,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z754,(R Z4164 u78 78),(R (R Z7529 u34 34) u98 98),Z754⟩,⟨(R u91 Z1427 91),(R Z5190 u78 78),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2390,Z5796,Z2390,Z2390⟩,⟨Z3172,Z6935,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3351,Z7190,(R u65 Z33 65)⟩,⟨(R u91 Z973 91),Z4580,(R (R (R Z7752 u34 34) u98 98) u108 108),(R u91 Z973 91)⟩,⟨Z1626,Z5405,Z1626,Z1626⟩,⟨Z2646,Z6188,Z2646,Z2646⟩⟩,⟨⟨(R (R u8 (R Z376 u7 7) 8) u40 40),Z3603,Z7341,(R (R u8 (R Z376 u7 7) 8) u40 40)⟩,⟨Z1114,Z5003,Z1114,Z1114⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u103 103),Z5506,(R (R u101 (R Z1904 u69 69) 101) u103 103),(R (R u101 (R Z1904 u69 69) 101) u103 103)⟩,⟨(R Z2831 u56 56),(R (R Z6496 u34 34) u98 98),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R Z615 u108 108),Z3825,Z7455,(R Z615 u108 108)⟩,⟨Z1345,(R Z5116 u78 78),Z1345,Z1345⟩,⟨Z2237,Z5722,Z2237,Z2237⟩,⟨(R u121 Z2974 121),(R (R Z6783 u34 34) u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z783,Z4256,(R (R Z7581 u85 85) u108 108),Z783⟩,⟨Z1500,Z5251,Z1500,Z1500⟩,⟨(R Z2430 u103 103),Z5831,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3199,Z6958,Z3199,Z3199⟩⟩⟩,⟨⟨⟨Z88,Z3441,(R (R Z7238 u34 34) u98 98),Z88⟩,⟨Z1014,Z4645,(R (R Z7768 u34 34) u98 98),Z1014⟩,⟨Z1647,Z5441,Z1647,Z1647⟩,⟨Z2675,Z6276,Z2675,Z2675⟩⟩,⟨⟨Z485,Z3663,Z7365,Z485⟩,⟨(R Z1145 u85 85),Z5029,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u120 (R u104 Z2049 104) 120),Z5578,(R u120 (R u104 Z2049 104) 120),(R u120 (R u104 Z2049 104) 120)⟩,⟨(R u120 Z2894 120),(R (R Z6560 u34 34) u98 98),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z672,Z3876,Z7478,Z672⟩,⟨(R u27 Z1377 27),(R Z5145 u78 78),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2311 101),Z5750,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z6841 u34 34) u98 98) u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z822,Z4328,(R (R Z7615 u85 85) u108 108),Z822⟩,⟨Z1516,Z5322,Z1516,Z1516⟩,⟨Z2458,Z5867,Z2458,Z2458⟩,⟨Z3247,Z6979,Z3247,Z3247⟩⟩⟩,⟨⟨⟨Z175,Z3496,(R Z7272 u108 108),Z175⟩,⟨Z1036,Z4724,Z7792,Z1036⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5461,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 Z2703 37),Z6354,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u27 Z522 27),Z3749,Z7397,(R u27 Z522 27)⟩,⟨Z1206,(R Z5070 u78 78),Z1206,Z1206⟩,⟨(R Z2141 u34 34),Z5661,(R Z2141 u34 34),(R Z2141 u34 34)⟩,⟨(R u57 Z2923 57),Z6656,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z688,Z4092,Z7501,Z688⟩,⟨Z1394,(R Z5163 u78 78),Z1394,Z1394⟩,⟨Z2356,Z5772,Z2356,Z2356⟩,⟨Z3105,Z6911,Z3105,Z3105⟩⟩,⟨⟨Z901,Z4424,Z7658,Z901⟩,⟨Z1544,Z5357,Z1544,Z1544⟩,⟨(R u121 Z2516 121),Z6012,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3280,Z7004,Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z3308 120),Z7032,(R u1 Z16 1)⟩,⟨Z932,Z4524,Z7728,Z932⟩,⟨(R u91 Z1585 91),Z5387,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2591 u98 98),Z6066,(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3566,Z7318,(R (R Z296 u69 69) u72 72)⟩,⟨Z1102,Z4949,Z7836,Z1102⟩,⟨(R (R Z1868 u98 98) u108 108),Z5488,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u120 Z2791 120),(R Z6448 u85 85),(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨Z590,Z3799,(R Z7437 u108 108),Z590⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5093 u78 78),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2225,Z5697,Z2225,Z2225⟩,⟨Z2946,Z6753,Z2946,Z2946⟩⟩,⟨⟨Z760,(R Z4180 u78 78),(R Z7547 u108 108),Z760⟩,⟨Z1446,Z5199,Z1446,Z1446⟩,⟨Z2403,Z5801,Z2403,Z2403⟩,⟨Z3180,Z6940,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3376,Z7196,(R u1 Z37 1)⟩,⟨(R u91 Z982 91),Z4596,(R (R Z7756 u34 34) u98 98),(R u91 Z982 91)⟩,⟨Z1630,Z5410,Z1630,Z1630⟩,⟨Z2651,(R (R Z6196 u34 34) u98 98),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z441 65),Z3616,Z7347,(R u65 Z441 65)⟩,⟨Z1132,Z5011,Z1132,Z1132⟩,⟨(R u37 Z1915 37),Z5529,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u120 Z2836 120),Z6520,(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨Z621,Z3858,Z7459,Z621⟩,⟨Z1352,(R Z5127 u78 78),Z1352,Z1352⟩,⟨Z2242,Z5727,Z2242,Z2242⟩,⟨(R u121 Z2978 121),Z6795,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z789,Z4276,(R (R (R Z7588 u34 34) u85 85) u98 98),Z789⟩,⟨Z1504,Z5277,Z1504,Z1504⟩,⟨Z2435,Z5844,Z2435,Z2435⟩,⟨Z3203,(R (R Z6964 u85 85) u108 108),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3447,(R (R Z7248 u34 34) u98 98),(R u65 Z117 65)⟩,⟨Z1019,Z4664,(R Z7779 u108 108),Z1019⟩,⟨Z1651,Z5445,Z1651,Z1651⟩,⟨Z2682,Z6296,Z2682,Z2682⟩⟩,⟨⟨Z499,Z3670,(R Z7378 u108 108),Z499⟩,⟨Z1152,Z5037,Z1152,Z1152⟩,⟨(R u57 Z2067 57),Z5596,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u120 Z2898 120),(R (R Z6568 u34 34) u98 98),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z676,Z3881,Z7483,Z676⟩,⟨(R u91 Z1381 91),(R Z5149 u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2320 101),Z5754,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3072,(R (R Z6845 u34 34) u98 98),Z3072,Z3072⟩⟩,⟨⟨(R Z828 u72 72),Z4344,Z7640,(R Z828 u72 72)⟩,⟨Z1520,Z5333,Z1520,Z1520⟩,⟨(R u104 Z2463 104),Z5968,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3260,Z6986,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z183,Z3512,Z7282,Z183⟩,⟨Z1040,(R Z4906 u78 78),(R Z7818 u108 108),Z1040⟩,⟨Z1787,Z5465,Z1787,Z1787⟩,⟨(R u101 Z2732 101),(R (R Z6364 u34 34) u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z546 91),Z3754,Z7405,(R u91 Z546 91)⟩,⟨(R u8 Z1213 8),(R Z5074 u78 78),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R (R Z2164 u98 98) u108 108),Z5673,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2930 121),Z6676,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z692,Z4112,Z7509,Z692⟩,⟨(R u27 Z1398 27),(R Z5172 u78 78),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2369,Z5778,Z2369,Z2369⟩,⟨(R u121 Z3132 121),Z6918,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z911,Z4440,(R Z7670 u108 108),Z911⟩,⟨(R Z1550 u78 78),Z5362,(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨(R u121 Z2529 121),Z6022,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R Z3290 u56 56),Z7008,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3319,Z7036,(R u65 Z21 65)⟩,⟨Z936,Z4544,(R (R Z7737 u34 34) u98 98),Z936⟩,⟨(R u91 Z1592 91),Z5394,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2600,Z6080,Z2600,Z2600⟩⟩,⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),Z3572,Z7332,(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨Z1106,Z4957,Z7843,Z1106⟩,⟨(R u37 Z1885 37),Z5493,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2795 120),Z6460,(R u120 Z2795 120),(R u120 Z2795 120)⟩⟩,⟨⟨Z596,Z3816,(R (R (R Z7446 u34 34) u98 98) u108 108),Z596⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5097 u78 78),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2229,Z5706,Z2229,Z2229⟩,⟨(R u57 Z2950 57),Z6768,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u71 Z768 71),Z4196,Z7560,(R u71 Z768 71)⟩,⟨Z1470,Z5212,Z1470,Z1470⟩,⟨Z2412,Z5814,Z2412,Z2412⟩,⟨Z3187,Z6945,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3412,Z7204,(R u1 Z43 1)⟩,⟨Z1001,Z4616,(R (R Z7760 u34 34) u98 98),Z1001⟩,⟨Z1635,Z5417,Z1635,Z1635⟩,⟨Z2661,(R Z6244 u85 85),Z2661,Z2661⟩⟩,⟨⟨Z459,Z3642,(R (R (R Z7355 u34 34) u98 98) u108 108),Z459⟩,⟨Z1137,Z5016,Z1137,Z1137⟩,⟨(R u104 (R u101 Z1935 101) 104),Z5541,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨Z2845,(R (R (R Z6544 u34 34) u98 98) u108 108),Z2845,Z2845⟩⟩,⟨⟨Z643,Z3862,(R Z7470 u108 108),Z643⟩,⟨Z1356,(R Z5132 u78 78),Z1356,Z1356⟩,⟨Z2249,Z5733,Z2249,Z2249⟩,⟨(R u121 Z2982 121),(R (R (R Z6808 u34 34) u85 85) u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u8 Z794 8),Z4288,(R (R (R Z7593 u34 34) u85 85) u98 98),(R u8 Z794 8)⟩,⟨Z1508,Z5292,Z1508,Z1508⟩,⟨Z2441,Z5851,Z2441,Z2441⟩,⟨Z3207,(R Z6970 u85 85),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3458,(R (R Z7253 u34 34) u98 98),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1027,Z4672,Z7783,Z1027⟩,⟨Z1655,Z5451,Z1655,Z1655⟩,⟨Z2687,(R Z6324 u108 108),Z2687,Z2687⟩⟩,⟨⟨(R Z506 u78 78),Z3716,(R Z7382 u108 108),(R Z506 u78 78)⟩,⟨(R u71 Z1184 71),Z5044,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u121 Z2102 121),Z5616,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u120 (R u104 Z2902 104) 120),Z6590,(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩⟩,⟨⟨Z680,Z3888,Z7487,Z680⟩,⟨(R u91 Z1385 91),(R Z5154 u78 78),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2341,Z5760,Z2341,Z2341⟩,⟨Z3076,Z6870,Z3076,Z3076⟩⟩,⟨⟨(R u65 Z859 65),Z4364,(R (R Z7647 u34 34) u98 98),(R u65 Z859 65)⟩,⟨Z1528,Z5340,Z1528,Z1528⟩,⟨(R u104 Z2470 104),Z5986,(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3265,(R (R Z6995 u34 34) u98 98),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3521,Z7292,(R Z190 u72 72)⟩,⟨Z1063,(R Z4913 u78 78),(R Z7822 u108 108),Z1063⟩,⟨(R Z1814 u103 103),Z5470,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2762,Z6390,Z2762,Z2762⟩⟩,⟨⟨(R u91 Z555 91),Z3758,(R Z7414 u85 85),(R u91 Z555 91)⟩,⟨Z1228,(R Z5079 u78 78),Z1228,Z1228⟩,⟨(R Z2168 u98 98),Z5678,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2934 121),Z6690,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z724,(R Z4132 u78 78),Z7518,Z724⟩,⟨(R u27 Z1403 27),(R Z5177 u78 78),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2379 u78 78),Z5786,(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨(R u121 Z3142 121),(R Z6925 u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z920,Z4460,Z7685,Z920⟩,⟨(R u27 Z1554 27),Z5370,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2554,Z6042,Z2554,Z2554⟩,⟨Z3294,(R Z7019 u108 108),Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3331,(R (R Z7178 u34 34) u98 98),(R u65 Z26 65)⟩,⟨(R u91 Z964 91),Z4560,(R (R (R Z7748 u34 34) u98 98) u108 108),(R u91 Z964 91)⟩,⟨Z1606,Z5400,Z1606,Z1606⟩,⟨Z2641,Z6090,Z2641,Z2641⟩⟩,⟨⟨(R u8 Z364 8),Z3595,Z7337,(R u8 Z364 8)⟩,⟨Z1110,Z4964,Z1110,Z1110⟩,⟨(R u101 Z1892 101),Z5498,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2824,Z6478,Z2824,Z2824⟩⟩,⟨⟨Z608,Z3821,(R (R Z7450 u34 34) u98 98),Z608⟩,⟨Z1329,(R Z5109 u78 78),Z1329,Z1329⟩,⟨Z2233,Z5714,Z2233,Z2233⟩,⟨(R u57 Z2954 57),Z6776,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z778,Z4236,(R (R Z7571 u85 85) u108 108),Z778⟩,⟨(R Z1495 u85 85),Z5219,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2421,Z5821,Z2421,Z2421⟩,⟨Z3194,(R (R Z6949 u34 34) u98 98),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3433,Z7229,(R u65 Z66 65)⟩,⟨Z1010,Z4628,(R (R Z7764 u34 34) u98 98),Z1010⟩,⟨Z1642,Z5431,Z1642,Z1642⟩,⟨(R Z2668 u56 56),(R (R Z6256 u34 34) u98 98),(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨Z478,Z3649,(R (R Z7359 u34 34) u98 98),Z478⟩,⟨Z1141,Z5021,Z1141,Z1141⟩,⟨(R u37 Z1969 37),Z5566,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 Z2889 120),(R (R Z6552 u34 34) u98 98),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R (R Z666 u69 69) u78 78),Z3868,Z7474,(R (R Z666 u69 69) u78 78)⟩,⟨(R u27 Z1364 27),(R Z5137 u78 78),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u37 Z2291 37),Z5741,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6829 u34 34) u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z800,Z4308,(R (R Z7598 u85 85) u108 108),Z800⟩,⟨Z1512,Z5316,Z1512,Z1512⟩,⟨Z2448,Z5856,Z2448,Z2448⟩,⟨Z3219,(R Z6975 u108 108),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3469,(R Z7258 u108 108),(R u8 Z158 8)⟩,⟨Z1031,Z4692,Z7787,Z1031⟩,⟨Z1659,Z5456,Z1659,Z1659⟩,⟨(R u120 Z2692 120),Z6338,(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨(R Z510 u78 78),Z3743,Z7390,(R Z510 u78 78)⟩,⟨Z1201,(R Z5061 u78 78),Z1201,Z1201⟩,⟨Z2117,Z5636,Z2117,Z2117⟩,⟨(R u120 Z2907 120),(R Z6638 u108 108),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z684,Z4072,(R (R (R Z7491 u34 34) u85 85) u98 98),Z684⟩,⟨(R u91 Z1390 91),(R Z5158 u78 78),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2350,Z5765,Z2350,Z2350⟩,⟨Z3100,Z6905,Z3100,Z3100⟩⟩,⟨⟨Z883,Z4396,(R (R Z7651 u34 34) u98 98),Z883⟩,⟨Z1535,Z5352,Z1535,Z1535⟩,⟨Z2477,Z5994,Z2477,Z2477⟩,⟨Z3271,(R (R Z6999 u34 34) u98 98),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3531,Z7301,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1068,Z4928,(R Z7827 u108 108),Z1068⟩,⟨Z1827,Z5474,Z1827,Z1827⟩,⟨(R Z2776 u56 56),(R Z6404 u85 85),(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨Z576,Z3775,(R Z7422 u85 85),Z576⟩,⟨(R u120 Z1234 120),(R Z5083 u78 78),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2181,Z5687,Z2181,Z2181⟩,⟨(R u121 Z2938 121),Z6712,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z748 u7 7),(R Z4152 u78 78),(R (R Z7525 u34 34) u98 98),(R Z748 u7 7)⟩,⟨(R u91 Z1423 91),(R Z5182 u78 78),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2383,Z5790,Z2383,Z2383⟩,⟨(R u121 Z3150 121),Z6930,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z924,Z4480,(R (R Z7692 u34 34) u98 98),Z924⟩,⟨(R u27 Z1564 27),Z5376,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2565 u34 34),(R Z6050 u85 85),(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨(R u120 Z3299 120),Z7023,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38040 ok38040)
