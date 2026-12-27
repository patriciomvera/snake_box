import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s42831 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2023639) (lf 1071934784022380558) (lf 57349)) (node (lf 1008911880453079196) (lf 3244397) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4362592287) (lf 8264898035527627112476) (lf 4362592287) (lf 4362592287)) (node (lf 140202833862871) (lf 1112519965414375528) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 783713206178758790) (lf 141304358985967) (lf 1071941381092147226) (lf 783713206178758790)) (node (lf 8560118009301034123428) (lf 963877533110681628) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1646665) (lf 8265042160611307880494) (lf 1646665) (lf 1646665)) (node (lf 134706081112293) (lf 96767761055776) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 14429708439) (lf 3293453) (lf 891809488611885104) (lf 14429708439)) (node (lf 35737416622121) (lf 1008913530592428078) (lf 35737416622121) (lf 35737416622121)) (node (lf 13893165199) (lf 1035951067114553440) (lf 13893165199) (lf 13893165199)) (node (lf 9150634525732254580904) (lf 129757136912476) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 121506840682645) (lf 3440961) (lf 1153051255569743952) (lf 121506840682645)) (node (lf 2023615) (lf 1035944475614822484) (lf 2023615) (lf 2023615)) (node (lf 66526426865689) (lf 1112470481216372748) (lf 66526426865689) (lf 66526426865689)) (node (lf 70926084202577) (lf 990868890010025996) (lf 70926084202577) (lf 70926084202577)))) (node (node (node (lf 1597575) (lf 2056315) (lf 9445453623052120358932) (lf 1597575)) (node (lf 95119098552483) (lf 3506547) (lf 95119098552483) (lf 95119098552483)) (node (lf 1581121) (lf 8486403079600620503068) (lf 1581121) (lf 1581121)) (node (lf 53332690051153) (lf 122055186694156) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 10035389090458612383756) (lf 70927023841393) (lf 1044923081460056096) (lf 10035389090458612383756)) (node (lf 7315267629) (lf 954870333990141982) (lf 7315267629) (lf 7315267629)) (node (lf 1900745) (lf 900825486107148352) (lf 1900745) (lf 1900745)) (node (lf 128108608643271) (lf 120957285662756) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 87971199107220) (lf 3424537) (lf 8781713125362212110384) (lf 87971199107220)) (node (lf 91882494649641645491191848) (lf 1035935128759353396) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14295916691) (lf 9395658764) (lf 14295916691) (lf 14295916691)) (node (lf 68727060930667) (lf 6493893502061884063756) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 86441664369572614550765582) (lf 3162443) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12953526453) (lf 123158389456992) (lf 12953526453) (lf 12953526453)) (node (lf 8255135771) (lf 1153057303823384590) (lf 8255135771) (lf 8255135771)) (node (lf 111225898279995991730552880) (lf 8560280119092047478796) (lf 111225898279995991730552880) (lf 111225898279995991730552880)))) (node (node (node (lf 11074117765) (lf 2072701) (lf 1062930883168206868) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 3383707) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953460897) (lf 8265042157312772997160) (lf 12953460897) (lf 12953460897)) (node (lf 53332287299617) (lf 127552879132686) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 46732801155093) (lf 70926621089857) (lf 9445732852826087604256) (lf 46732801155093)) (node (lf 15906218149) (lf 954870334661230632) (lf 15906218149) (lf 15906218149)) (node (lf 1925315) (lf 9150539933640156676168) (lf 1925315) (lf 1925315)) (node (lf 57731273498665) (lf 13288128580) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 102815008792731) (lf 3375401) (lf 1062977062656868420) (lf 102815008792731)) (node (lf 1466531) (lf 954870336271843392) (lf 1466531) (lf 1466531)) (node (lf 121510330785941) (lf 11006828580) (lf 121510330785941) (lf 121510330785941)) (node (lf 1135037413930598604) (lf 5903651734897633214476) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 8191075032088930599054) (lf 3359063) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 16845889723) (lf 1117019164512288870) (lf 16845889723) (lf 16845889723)) (node (lf 51133398294557) (lf 98417297195044) (lf 51133398294557) (lf 51133398294557)) (node (lf 1859795) (lf 6493974567954688507918) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1155085) (lf 141304224719085) (lf 8707583863400931000346) (lf 1155085)) (node (lf 8486285992611741450374) (lf 1026904287253135384) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681115943860034904130) (lf 7822320301741961707564) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8634112179769926238370) (lf 130851816718356) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 7822230220957885309074) (lf 1157564759124410560) (lf 990882084149657636) (lf 7822230220957885309074)) (node (lf 131403519221927) (lf 1008913530458210348) (lf 131403519221927) (lf 131403519221927)) (node (lf 15906611405) (lf 9150620998433449492552) (lf 15906611405) (lf 15906611405)) (node (lf 66527500509225) (lf 140750776959046) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 51129237020685) (lf 3424565) (lf 127550328864848) (lf 51129237020685)) (node (lf 466983) (lf 1008916280780783688) (lf 466983) (lf 466983)) (node (lf 1108007568553951382) (lf 14764925020) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 110621361578709332567638062) (lf 8560009903114404757516) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 53330676293661) (lf 3277151) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953428125) (lf 7822203197156533583896) (lf 12953428125) (lf 12953428125)) (node (lf 9298167940976811344076) (lf 129754385449028) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16712114405) (lf 8117360104038119899150) (lf 16712114405) (lf 16712114405))))) (node (node (node (node (lf 286727) (lf 113643749955258445950943288) (lf 8781713106670514438158) (lf 286727)) (node (lf 303139) (lf 3211631) (lf 303139) (lf 303139)) (node (lf 8523341883) (lf 8264916049926136627228) (lf 8523341883) (lf 8523341883)) (node (lf 140202699612375) (lf 1153057310265835630) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 7600842271574514024582) (lf 141304358887615) (lf 8117306070738196004896) (lf 7600842271574514024582)) (node (lf 1044936280432255140) (lf 1035935127148740636) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 48933703852103) (lf 7822320306140008218676) (lf 48933703852103) (lf 48933703852103)) (node (lf 1099008067021611234) (lf 10738139168) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 18143619768341) (lf 3244303) (lf 96762929479728) (lf 18143619768341)) (node (lf 62126769446959) (lf 107214061568046) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510223439) (lf 9298276029010826690656) (lf 6510223439) (lf 6510223439)) (node (lf 7449976939) (lf 129757271130206) (lf 7449976939) (lf 7449976939))) (node (node (lf 10537312397) (lf 3547567) (lf 1153042459476590680) (lf 10537312397)) (node (lf 9076653869361316282518) (lf 1144030866671910996) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 66526426767385) (lf 98415686483980) (lf 66526426767385) (lf 66526426767385)) (node (lf 62129722695761) (lf 891789697402585100) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 1335443) (lf 8523833435) (lf 8707601874500905631764) (lf 1335443)) (node (lf 99517413531813) (lf 3408249) (lf 99517413531813) (lf 99517413531813)) (node (lf 11806492703664705568816) (lf 1008892085954936860) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 70925010329689) (lf 140746884644876) (lf 70925010329689) (lf 70925010329689))) (node (node (lf 1812127763) (lf 70927023808609) (lf 891800693055733792) (lf 1812127763)) (node (lf 26941055082509) (lf 1035935127282958366) (lf 26941055082509) (lf 26941055082509)) (node (lf 876635) (lf 9150593972437638709312) (lf 876635) (lf 876635)) (node (lf 128108608413863) (lf 130852890460196) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 101165808427156) (lf 3244315) (lf 1062958370958917700) (lf 101165808427156)) (node (lf 106114751766697) (lf 1144021519816441908) (lf 106114751766697) (lf 106114751766697)) (node (lf 8043744303020015894674) (lf 12013649934) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727060930605) (lf 8707502790911056789516) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 122606352326811) (lf 3293515) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953526441) (lf 1144037463741677664) (lf 12953526441) (lf 12953526441)) (node (lf 16846135515) (lf 135799618699284) (lf 16846135515) (lf 16846135515)) (node (lf 2023669) (lf 8781650055176219508748) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1543626759) (lf 68727329366109) (lf 1044916484390387732) (lf 1543626759)) (node (lf 6912548903) (lf 3539327) (lf 6912548903) (lf 6912548903)) (node (lf 141300197695665) (lf 9150485872852442087464) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025212065) (lf 84672327663636) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 83418980840616371454885892) (lf 116061638510494949099438144) (lf 792723700276658212) (lf 83418980840616371454885892)) (node (lf 1433647) (lf 1035935127954047016) (lf 1433647) (lf 1433647)) (node (lf 8634058124478226382986) (lf 9371909869724328706120) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 66527500755017) (lf 14898937924) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 8043618171440365453450) (lf 3522857) (lf 1153051255569743940) (lf 8043618171440365453450)) (node (lf 11363446580124630417428) (lf 1026926277485690944) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1098999269653364884) (lf 1466436) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298226494919463764140) (lf 693631313797922828) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 8191210140077751713934) (lf 3211609) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953542829) (lf 136352529055856) (lf 12953542829) (lf 12953542829)) (node (lf 68725987057693) (lf 98418102501424) (lf 68725987057693) (lf 68725987057693)) (node (lf 2007157) (lf 8560009904213916385294) (lf 2007157) (lf 2007157)))) (node (node (node (lf 9887797121271134789636) (lf 17249050861) (lf 792718201376342042) (lf 9887797121271134789636)) (node (lf 10920940892388331929636) (lf 1144021517937393688) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1630279) (lf 8486403088396713525292) (lf 1630279) (lf 1630279)) (node (lf 59930162520133) (lf 96767358402586) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 1237015) (lf 3162371) (lf 1153011673150914596) (lf 1237015)) (node (lf 131403384938639) (lf 94565516730412) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465223) (lf 1144024264971518024) (lf 5436465223) (lf 5436465223)) (node (lf 128108608659657) (lf 15570108496) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 88521223397525) (lf 3359031) (lf 999920069864292432) (lf 88521223397525)) (node (lf 319511) (lf 1035937878545055816) (lf 319511) (lf 319511)) (node (lf 53332287348821) (lf 15570722920) (lf 53332287348821) (lf 53332287348821)) (node (lf 1144045712696983758) (lf 738667309266403340) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 6510092321) (lf 3375461) (lf 6510092321) (lf 6510092321)) (node (lf 16980025517) (lf 8265042148516679974936) (lf 16980025517) (lf 16980025517)) (node (lf 9298154428528259072156) (lf 108863664291910) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 16980549845) (lf 8781442890692871716878) (lf 16980549845) (lf 16980549845))))) (node (node (node (node (lf 1106053) (lf 141303956283625) (lf 8117261028144852451348) (lf 1106053)) (node (lf 1351717) (lf 3342703) (lf 1351717) (lf 1351717)) (node (lf 12953575583) (lf 9150395794262824747036) (lf 12953575583) (lf 12953575583)) (node (lf 9371954918371161194702) (lf 87970325725196) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 3288604687) (lf 140203773386943) (lf 792721500716531744) (lf 3288604687)) (node (lf 1342104577880981538) (lf 1144021518205829148) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 57729796874309) (lf 1144013269855240244) (lf 57729796874309) (lf 57729796874309)) (node (lf 1099008066820260004) (lf 129753110380576) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 48932092911641) (lf 3457297) (lf 1062946276331094064) (lf 48932092911641)) (node (lf 62125695672361) (lf 878304193998700596) (lf 62125695672361) (lf 62125695672361)) (node (lf 7583965257) (lf 9150621013826612281444) (lf 7583965257) (lf 7583965257)) (node (lf 909419) (lf 130857453863016) (lf 909419) (lf 909419))) (node (node (lf 8117288054694580748428) (lf 3260741) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 3825639449) (lf 117660831318102) (lf 3825639449) (lf 3825639449)) (node (lf 6376104027) (lf 1112516660705427468) (lf 6376104027) (lf 6376104027)) (node (lf 62129722499121) (lf 990868890010124300) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 1089541) (lf 16980599019) (lf 792714904183635988) (lf 1089541)) (node (lf 125906229469349) (lf 3506553) (lf 125906229469349) (lf 125906229469349)) (node (lf 11806492703664302850080) (lf 7822320294045380313118) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 70925010329633) (lf 90169483231246) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 10403111059) (lf 70927023611969) (lf 999887084515360800) (lf 10403111059)) (node (lf 11068532859376786243596) (lf 1144001176099864606) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1794253) (lf 1135012667536048192) (lf 1794253) (lf 1794253)) (node (lf 9076870068535266394278) (lf 11811815472) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 50031738724379) (lf 3490077) (lf 122052099571780) (lf 50031738724379)) (node (lf 105564995961004) (lf 1008913531397734458) (lf 105564995961004) (lf 105564995961004)) (node (lf 51133264076869) (lf 12013748250) (lf 51133264076869) (lf 51133264076869)) (node (lf 110016382146554406048989228) (lf 6493920523659648335884) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 122606352326799) (lf 3244369) (lf 122606352326799) (lf 122606352326799)) (node (lf 16711622825) (lf 125357412712548) (lf 16711622825) (lf 16711622825)) (node (lf 14967070875) (lf 135800021352474) (lf 14967070875) (lf 14967070875)) (node (lf 2007219) (lf 6493920524759159963662) (lf 2007219) (lf 2007219)))) (node (node (node (lf 10134610055) (lf 14020088513050675347548) (lf 990873288056700948) (lf 10134610055)) (node (lf 11745435815) (lf 878294296514854936) (lf 11745435815) (lf 11745435815)) (node (lf 1597507) (lf 1035920280788975656) (lf 1597507) (lf 1597507)) (node (lf 123709958095008) (lf 9932668948) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 117110136283283) (lf 141304358969569) (lf 891802890871013412) (lf 117110136283283)) (node (lf 7449485359) (lf 1144021519011135528) (lf 7449485359) (lf 7449485359)) (node (lf 7315529805) (lf 9150593976835685220424) (lf 7315529805) (lf 7315529805)) (node (lf 62129454227529) (lf 17180917828) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 18143888236557) (lf 3260715) (lf 1071965570347958342) (lf 18143888236557)) (node (lf 12416622757) (lf 107215269527616) (lf 12416622757) (lf 12416622757)) (node (lf 1761367) (lf 655411) (lf 1761367) (lf 1761367)) (node (lf 69826572574827) (lf 8707556834106585333772) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 35736342749209) (lf 3178845) (lf 35736342749209) (lf 35736342749209)) (node (lf 12550840477) (lf 1144050657881211000) (lf 12550840477) (lf 12550840477)) (node (lf 105181121531399715726917660) (lf 135802974158916) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 8121131061) (lf 738668409583337486) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 918828891447050372) (lf 16980549853) (lf 8707655920994969059354) (lf 918828891447050372)) (node (lf 97318121824421) (lf 878296495806578716) (lf 97318121824421) (lf 97318121824421)) (node (lf 98531217785703672605851654) (lf 8265096202707324796972) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 64328745918533) (lf 10335485978) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 5838725143) (lf 3326211) (lf 96762392510512) (lf 5838725143)) (node (lf 1071953480082833550) (lf 1144008871808360492) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6375989319) (lf 9150548947436481200212) (lf 6375989319) (lf 6375989319)) (node (lf 128108608430249) (lf 14764703832) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 86322065875085) (lf 3506487) (lf 1153042459476590672) (lf 86322065875085)) (node (lf 1515687) (lf 1117002671837872200) (lf 1515687) (lf 1515687)) (node (lf 66526963769431) (lf 15972810803) (lf 66526963769431) (lf 66526963769431)) (node (lf 1144045712428351662) (lf 8707601870102859120652) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 123705863954589) (lf 3539301) (lf 123705863954589) (lf 123705863954589)) (node (lf 1135012671697354924) (lf 7896161310237346398232) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 69825364451415) (lf 127555362160720) (lf 69825364451415) (lf 69825364451415)) (node (lf 16443416757) (lf 1071934784022282254) (lf 16443416757) (lf 16443416757))))) (node (node (node (node (lf 1597573) (lf 9445854497302812360888) (lf 720657308803399700) (lf 1597573)) (node (lf 55528894341157) (lf 3482023) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325179) (lf 7822320292945868685340) (lf 17114325179) (lf 17114325179)) (node (lf 9371954918370892693662) (lf 108861046964236) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 5436088333) (lf 9445881518900173848766) (lf 8707655924293503942688) (lf 5436088333)) (node (lf 1342130966965370914) (lf 837756401438113822) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1646790) (lf 7822320312737077985344) (lf 1646790) (lf 1646790)) (node (lf 61029808365639) (lf 11006410788) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 10330573028833030774806) (lf 3277077) (lf 8191345257408394657840) (lf 10330573028833030774806)) (node (lf 4362477609) (lf 963877534721294388) (lf 4362477609) (lf 4362477609)) (node (lf 6107603027) (lf 1135043453861691504) (lf 6107603027) (lf 6107603027)) (node (lf 16040943843) (lf 140753461313646) (lf 16040943843) (lf 16040943843))) (node (node (lf 52229017165847) (lf 3211591) (lf 52229017165847) (lf 52229017165847)) (node (lf 8120705081) (lf 1026943869671735392) (lf 8120705081) (lf 8120705081)) (node (lf 6376087635) (lf 1112485874513608718) (lf 6376087635) (lf 6376087635)) (node (lf 70926083956785) (lf 1071933684510752780) (lf 70926083956785) (lf 70926083956785)))) (node (node (node (lf 2483200005) (lf 17114816731) (lf 81369229721620) (lf 2483200005)) (node (lf 6641602578041397330052) (lf 3391869) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197744817) (lf 7379481348182792060968) (lf 141300197744817) (lf 141300197744817)) (node (lf 70925010313297) (lf 9530114062) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 1220629) (lf 70926889525345) (lf 1071944679627096096) (lf 1220629)) (node (lf 11879686285) (lf 878300894658461736) (lf 11879686285) (lf 11879686285)) (node (lf 1794255) (lf 9372081002112122585152) (lf 1794255) (lf 1794255)) (node (lf 1908841) (lf 127555160834096) (lf 1908841) (lf 1908841))) (node (node (lf 10404224882845128286226) (lf 3178789) (lf 140746078945348) (lf 10404224882845128286226)) (node (lf 483379) (lf 1116999922454822970) (lf 483379) (lf 483379)) (node (lf 51132995510293) (lf 10738393120) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104127639781) (lf 8191020978444014092300) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 122606218076303) (lf 3195219) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228341787) (lf 1135032463510175844) (lf 4228341787) (lf 4228341787)) (node (lf 1810525) (lf 1062937480976498720) (lf 1810525) (lf 1810525)) (node (lf 2023603) (lf 6493947546356924235790) (lf 2023603) (lf 2023603)))) (node (node (node (lf 13356032135) (lf 17249050875) (lf 8707854076080038838292) (lf 13356032135)) (node (lf 15503515811) (lf 878307490654584856) (lf 15503515811) (lf 15503515811)) (node (lf 1630403) (lf 783720900679024684) (lf 1630403) (lf 1630403)) (node (lf 6913040483) (lf 120956211920916) (lf 6913040483) (lf 6913040483))) (node (node (lf 117110136348821) (lf 141304224751809) (lf 1062939679261229092) (lf 117110136348821)) (node (lf 7449600047) (lf 878307491996762156) (lf 7449600047) (lf 7449600047)) (node (lf 5167947789) (lf 1026930673720262728) (lf 5167947789) (lf 5167947789)) (node (lf 57731139051561) (lf 122059079008326) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 51129237069837) (lf 3440943) (lf 8781695123058330501190) (lf 51129237069837)) (node (lf 16443154597) (lf 1135014321366990912) (lf 16443154597) (lf 16443154597)) (node (lf 122609976631495) (lf 1466456) (lf 122609976631495) (lf 122609976631495)) (node (lf 69826438324327) (lf 720652910756888588) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 2214830105) (lf 3293533) (lf 2214830105) (lf 2214830105)) (node (lf 16980074653) (lf 7822176175558769311768) (lf 16980074653) (lf 16980074653)) (node (lf 123709890928845) (lf 16576610372) (lf 123709890928845) (lf 123709890928845)) (node (lf 7852564565) (lf 792711604306575374) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 3154239495) (lf 70927023726687) (lf 8191246166121964421146) (lf 3154239495)) (node (lf 128104984289445) (lf 878307490923020316) (lf 128104984289445) (lf 128104984289445)) (node (lf 8486466157489772093634) (lf 9371954890327439704108) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 107598678076773038304280612) (lf 129752707727386) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 14429659287) (lf 3178765) (lf 1044931877553078320) (lf 14429659287)) (node (lf 1450033) (lf 878307492130979886) (lf 1450033) (lf 1450033)) (node (lf 6375989263) (lf 1144030862041284692) (lf 6375989263) (lf 6375989263)) (node (lf 136904835670185) (lf 15972810840) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 121506572230797) (lf 3522875) (lf 1062977062656868432) (lf 121506572230797)) (node (lf 1466535) (lf 1144024269602144328) (lf 1466535) (lf 1466535)) (node (lf 53332287332425) (lf 17181892736) (lf 53332287332425) (lf 53332287332425)) (node (lf 62129856946257) (lf 8117360102938608271372) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 123705863938201) (lf 3457383) (lf 123705863938201) (lf 123705863938201)) (node (lf 1135012671294636188) (lf 8265105198911463276568) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 105785658228184424664121374) (lf 140749501890640) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 974935) (lf 78071231807502) (lf 974935) (lf 974935)))))) (node (node (node (node (node (lf 155653) (lf 2039929) (lf 1152999578523009038) (lf 155653)) (node (lf 1008911880453079192) (lf 3309933) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8523358271) (lf 756690506821730332) (lf 8523358271) (lf 8523358271)) (node (lf 123710025162911) (lf 1153049059969204328) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 927828394254614662) (lf 141304358985951) (lf 1153006175592775706) (lf 927828394254614662)) (node (lf 1044931881915957412) (lf 1008913529384468508) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 44535120453701) (lf 8412616113201252728878) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307766132901) (lf 10737975328) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 14429642887) (lf 3326221) (lf 891809489148756016) (lf 14429642887)) (node (lf 3288719401) (lf 1026916381881040942) (lf 3288719401) (lf 3288719401)) (node (lf 16040845519) (lf 1117015860944175200) (lf 16040845519) (lf 16040845519)) (node (lf 1117020816129196200) (lf 130856648556636) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 10805813389) (lf 3473729) (lf 1153052355081388112) (lf 10805813389)) (node (lf 1368215) (lf 116561319690324) (lf 1368215) (lf 1368215)) (node (lf 66526963769417) (lf 1112477078286237708) (lf 66526963769417) (lf 66526963769417)) (node (lf 70926084202545) (lf 999876089398984716) (lf 70926084202545) (lf 70926084202545)))) (node (node (node (lf 1204363) (lf 8523849851) (lf 6493992585651732906004) (lf 1204363)) (node (lf 99517145063587) (lf 3539315) (lf 99517145063587) (lf 99517145063587)) (node (lf 70922862534689) (lf 900805694897848348) (lf 70922862534689) (lf 70922862534689)) (node (lf 70925010329693) (lf 127552744914956) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 1225023082331373582) (lf 70927023841377) (lf 1062937480237973536) (lf 1225023082331373582)) (node (lf 3020201997) (lf 1008913529518686238) (lf 3020201997) (lf 3020201997)) (node (lf 876621) (lf 9150485886046581620800) (lf 876621) (lf 876621)) (node (lf 128108608643239) (lf 122056797306916) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 828750302635278484) (lf 3490073) (lf 108857020432452) (lf 828750302635278484)) (node (lf 97318524526761) (lf 107214464221236) (lf 97318524526761) (lf 97318524526761)) (node (lf 14698602707) (lf 12013633548) (lf 14698602707) (lf 14698602707)) (node (lf 68726792478821) (lf 639588117464072204) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 88521357615255) (lf 3195211) (lf 88521357615255) (lf 88521357615255)) (node (lf 12416622761) (lf 1117015862219309152) (lf 12416622761) (lf 12416622761)) (node (lf 104576584825608357357961242) (lf 806234503185203220) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 111225898279994892218925104) (lf 8707854071681992327180) (lf 111225898279994892218925104) (lf 111225898279994892218925104)))) (node (node (node (lf 11074183301) (lf 70926889607277) (lf 81369766690836) (lf 11074183301)) (node (lf 8412526040113757855876) (lf 3408255) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 17248559281) (lf 8412616109902717845544) (lf 17248559281) (lf 17248559281)) (node (lf 70925010280481) (lf 129751902421006) (lf 70925010280481) (lf 70925010280481))) (node (node (lf 46732801187861) (lf 70926620958785) (lf 8781713116566119088160) (lf 46732801187861)) (node (lf 130303739076749) (lf 1008913530189774888) (lf 130303739076749) (lf 130303739076749)) (node (lf 1925339) (lf 9371900862525073948744) (lf 1925339) (lf 1925339)) (node (lf 66528037642343) (lf 655428) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 6862900449933387776138) (lf 3408169) (lf 1071984262045827140) (lf 6862900449933387776138)) (node (lf 1466515) (lf 963877535526600768) (lf 1466515) (lf 1466515)) (node (lf 134705007206549) (lf 16577232932) (lf 134705007206549) (lf 134705007206549)) (node (lf 1135037413930598572) (lf 6051225687487578062860) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 8191210140627843104918) (lf 3408215) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16845856923) (lf 1135033563021803622) (lf 16845856923) (lf 16845856923)) (node (lf 68725718605853) (lf 1153057305299779620) (lf 68725718605853) (lf 68725718605853)) (node (lf 1859763) (lf 720654010268516366) (lf 1859763) (lf 1859763)))) (node (node (node (lf 3020005381) (lf 141304224719069) (lf 6493992588950267789338) (lf 3020005381)) (node (lf 1384489) (lf 107212585173016) (lf 1384489) (lf 1384489)) (node (lf 97926090784102505085681668) (lf 7896107278036934131756) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 140747421515796) (lf 1876069) (lf 1876069))) (node (node (lf 7822230218758660702340) (lf 1157564759124213952) (lf 999889283538616356) (lf 7822230218758660702340)) (node (lf 105015240155279) (lf 1026915282369413164) (lf 105015240155279) (lf 105015240155279)) (node (lf 14832738445) (lf 9371981927318366765128) (lf 14832738445) (lf 14832738445)) (node (lf 108807751488355205487820872) (lf 720976) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 10477894764999764770828) (lf 3473717) (lf 129749620555856) (lf 10477894764999764770828)) (node (lf 466967) (lf 1026930675532202056) (lf 466967) (lf 466967)) (node (lf 1108003719927611542) (lf 16577691740) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 110621361578709332299202606) (lf 8707583855704349605900) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 4362346521) (lf 3318163) (lf 4362346521) (lf 4362346521)) (node (lf 16980123821) (lf 9150395792063801491480) (lf 16980123821) (lf 16980123821)) (node (lf 8265136760400524181660) (lf 135805524607044) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16712114389) (lf 8191147080333092323342) (lf 16712114389) (lf 16712114389))))) (node (node (node (node (lf 286739) (lf 113643749955258445950812216) (lf 5903651739295679725588) (lf 286739)) (node (lf 11208532131) (lf 3260783) (lf 11208532131) (lf 11208532131)) (node (lf 8523341871) (lf 774704905331245084) (lf 8523341871) (lf 8523341871)) (node (lf 122610245099679) (lf 78074720927756) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 2214715405) (lf 141304358756543) (lf 8707601881097975398432) (lf 2214715405)) (node (lf 3959808045) (lf 107212853608476) (lf 3959808045) (lf 3959808045)) (node (lf 57729796874311) (lf 8265042163909842763828) (lf 57729796874311) (lf 57729796874311)) (node (lf 9003074085041039229092) (lf 120957017227296) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 48930482233367) (lf 3260687) (lf 990888681219424304) (lf 48930482233367)) (node (lf 7583703087) (lf 1116999921649516590) (lf 7583703087) (lf 7583703087)) (node (lf 7583965263) (lf 9372063005305799114848) (lf 7583965263) (lf 7583965263)) (node (lf 7315742819) (lf 130856782774366) (lf 7315742819) (lf 7315742819))) (node (node (lf 121506572181645) (lf 3178821) (lf 1153043558988234840) (lf 121506572181645)) (node (lf 1515577) (lf 1008923977362178134) (lf 1515577) (lf 1515577)) (node (lf 103971162662587912732344344) (lf 135799081828364) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 62129722695729) (lf 8560181039900245147660) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 1597587) (lf 8523833403) (lf 792714902841458708) (lf 1597587)) (node (lf 95119098552453) (lf 3424633) (lf 95119098552453) (lf 95119098552453)) (node (lf 11806492703664705568800) (lf 9371954881531346681884) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 53332690018337) (lf 81373390077966) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 10134659219) (lf 70927023808577) (lf 8781541979780278698016) (lf 10134659219)) (node (lf 59926672416805) (lf 107212987826206) (lf 59926672416805) (lf 59926672416805)) (node (lf 12175328519692063703106) (lf 9298167925027583557696) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 131407143526599) (lf 140748495257636) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1269787) (lf 3277083) (lf 1153030364848504900) (lf 1269787)) (node (lf 864788446912544936) (lf 878307492936286266) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1744981) (lf 16577052686) (lf 1744981) (lf 1744981)) (node (lf 68726792429613) (lf 5682263784414951669772) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 88521357582479) (lf 3342667) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953526425) (lf 1035953267949748324) (lf 12953526425) (lf 12953526425)) (node (lf 14832853147) (lf 990890334245060628) (lf 14832853147) (lf 14832853147)) (node (lf 2056437) (lf 9445732841830971326476) (lf 2056437) (lf 2056437)))) (node (node (node (lf 2617368583) (lf 14020102025499227619436) (lf 1062930883168305172) (lf 2617368583)) (node (lf 6912598055) (lf 3309953) (lf 6912598055) (lf 6912598055)) (node (lf 141300197695649) (lf 9371846801737359360040) (lf 141300197695649) (lf 141300197695649)) (node (lf 141302345490593) (lf 87970862596116) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 83418980840616371656237060) (lf 141304359002361) (lf 8117360116132747804708) (lf 83418980840616371656237060)) (node (lf 3288719399) (lf 107213658914856) (lf 3288719399) (lf 3288719399)) (node (lf 1679437) (lf 8412724213885960978504) (lf 1679437) (lf 1679437)) (node (lf 66527500754985) (lf 15570108484) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 8043618172539877081226) (lf 3162411) (lf 990900775847329862) (lf 8043618172539877081226)) (node (lf 11363716797751741530148) (lf 1026927930309902400) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 134154714497172) (lf 2023492) (lf 134154714497172) (lf 134154714497172)) (node (lf 1135037413527748780) (lf 693631314334793740) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1318945) (lf 3277145) (lf 1318945) (lf 1318945)) (node (lf 12953542813) (lf 138551552344176) (lf 12953542813) (lf 12953542813)) (node (lf 68725718556701) (lf 135801497845808) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389599349) (lf 8707583856803861233678) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 95118293049477) (lf 17249050845) (lf 7305703371390492999706) (lf 95118293049477)) (node (lf 10920940896786378440740) (lf 878288799225069596) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 56630687899719) (lf 900814490990870572) (lf 56630687899719) (lf 56630687899719)) (node (lf 59930430971973) (lf 10335322138) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 1677910035) (lf 3227907) (lf 1071946878650351652) (lf 1677910035)) (node (lf 131404458745999) (lf 107213927350316) (lf 131404458745999) (lf 131404458745999)) (node (lf 6376005711) (lf 9372062992111659581512) (lf 6376005711) (lf 6376005711)) (node (lf 128108608659625) (lf 15838576720) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 88521223397517) (lf 3408183) (lf 1044956066809086032) (lf 88521223397517)) (node (lf 93696104730989123072213014) (lf 109960491827272) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 48934106603593) (lf 16577790056) (lf 48934106603593) (lf 48934106603593)) (node (lf 1144045712696983726) (lf 738667310071709708) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 87046201075363972919820312) (lf 3391845) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 16980025501) (lf 8412616101106624823320) (lf 16980025501) (lf 16980025501)) (node (lf 9298167940976408625308) (lf 12013207632) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16980549813) (lf 78070694838286) (lf 16980549813) (lf 16980549813))))) (node (node (node (node (lf 1138821) (lf 136905641238713) (lf 8191048004439824875540) (lf 1138821)) (node (lf 29140078370853) (lf 3375473) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114341567) (lf 9297969746852769595420) (lf 17114341567) (lf 17114341567)) (node (lf 8265145767599913156766) (lf 90169349013516) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 5436088335) (lf 9445881521099734106334) (lf 792721501253402656) (lf 5436088335)) (node (lf 1342130966160048162) (lf 878294296917508126) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 57730333745221) (lf 900822187572265018) (lf 57730333745221) (lf 57730333745221)) (node (lf 1099008067021611172) (lf 130852622024736) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 10330428900450345598996) (lf 3490065) (lf 1071953475720052784) (lf 10330428900450345598996)) (node (lf 4362477613) (lf 878307492533633076) (lf 4362477613) (lf 4362477613)) (node (lf 7584096337) (lf 1117018059967430756) (lf 7584096337) (lf 7584096337)) (node (lf 16040960235) (lf 140753058660456) (lf 16040960235) (lf 16040960235))) (node (node (lf 1302559) (lf 3293509) (lf 1302559) (lf 1302559)) (node (lf 8120639541) (lf 1117010368419266646) (lf 8120639541) (lf 8120639541)) (node (lf 6241869907) (lf 1112519959240359948) (lf 6241869907) (lf 6241869907)) (node (lf 70926084153425) (lf 999876089399083020) (lf 70926084153425) (lf 70926084153425)))) (node (node (node (lf 1409392645) (lf 16980599003) (lf 8117360107336654782484) (lf 1409392645)) (node (lf 125905424130181) (lf 3539321) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953575601) (lf 900806794409476126) (lf 12953575601) (lf 12953575601)) (node (lf 53332555800657) (lf 96766553096206) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 14161207443) (lf 70926889590897) (lf 1044923081460154400) (lf 14161207443)) (node (lf 11879686309) (lf 1144021518340046878) (lf 11879686309) (lf 11879686309)) (node (lf 1925325) (lf 1144019866925006912) (lf 1925325) (lf 1925325)) (node (lf 9076843046387410583718) (lf 11811881008) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 32437673615379) (lf 3359007) (lf 127550328799300) (lf 32437673615379)) (node (lf 105564995961000) (lf 1026922978950807610) (lf 105564995961000) (lf 105564995961000)) (node (lf 51133264076821) (lf 16577151002) (lf 51133264076821) (lf 51133264076821)) (node (lf 110016824881924623630434348) (lf 666609715228344332) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 122608365609119) (lf 3260753) (lf 122608365609119) (lf 122608365609119)) (node (lf 16711622809) (lf 1117018061242564708) (lf 16711622809) (lf 16711622809)) (node (lf 14698569883) (lf 1112485875721568288) (lf 14698569883) (lf 14698569883)) (node (lf 2056439) (lf 8117234003248553295886) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11208351879) (lf 14020102025498824900700) (lf 1062930883168370708) (lf 11208351879)) (node (lf 11342766215) (lf 878296495538143256) (lf 11342766215) (lf 11342766215)) (node (lf 565315) (lf 9150620980841263448104) (lf 565315) (lf 565315)) (node (lf 1153045214564941984) (lf 108861583835156) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 99516339658901) (lf 141304358969537) (lf 90165322743844) (lf 99516339658901)) (node (lf 61026184060943) (lf 878297596391964716) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436448781) (lf 9298167929425630068808) (lf 5436448781) (lf 5436448781)) (node (lf 62129454227497) (lf 13288210502) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 51129505521691) (lf 3309867) (lf 1153030364848586822) (lf 51129505521691)) (node (lf 12416622741) (lf 1116998270033264704) (lf 12416622741) (lf 12416622741)) (node (lf 52232775721031) (lf 1466448) (lf 52232775721031) (lf 52232775721031)) (node (lf 69826572574823) (lf 9445426597056309575692) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 53328528793625) (lf 3195229) (lf 53328528793625) (lf 53328528793625)) (node (lf 16980074677) (lf 1144052853146370172) (lf 16980074677) (lf 16980074677)) (node (lf 105181121517887267174711324) (lf 12013142084) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 8389566565) (lf 738668410120208398) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 918828892453707914) (lf 16980484317) (lf 84667764604954) (lf 918828892453707914)) (node (lf 128104447402149) (lf 878297595318222876) (lf 128104447402149) (lf 128104447402149)) (node (lf 127008023060679) (lf 8412670155297269645356) (lf 127008023060679) (lf 127008023060679)) (node (lf 59930162274341) (lf 120956614574106) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 10268893331) (lf 3514795) (lf 96762929381424) (lf 10268893331)) (node (lf 1071961176731410574) (lf 1144021519279570988) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7449731143) (lf 8486511196778003169364) (lf 7449731143) (lf 7449731143)) (node (lf 136904835899593) (lf 14898937944) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10537361557) (lf 3522871) (lf 1044957166320730192) (lf 10537361557)) (node (lf 1515671) (lf 1135017070347386952) (lf 1515671) (lf 1515671)) (node (lf 53332287348761) (lf 15973376110) (lf 53332287348761) (lf 53332287348761)) (node (lf 9372022478413690945710) (lf 792710504794947596) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 106113677910169) (lf 3359079) (lf 106113677910169) (lf 106113677910169)) (node (lf 1135012671697354908) (lf 8265096191712208519192) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 69825364418591) (lf 135805256138832) (lf 69825364418591) (lf 69825364418591)) (node (lf 991351) (lf 891790796914212878) (lf 991351) (lf 991351))))) (node (node (node (node (lf 1138823) (lf 1153058410315284664) (lf 8117288049742616723476) (lf 1138823)) (node (lf 55528357404677) (lf 3359091) (lf 55528357404677) (lf 55528357404677)) (node (lf 12819226783) (lf 7896107269240841109532) (lf 12819226783) (lf 12819226783)) (node (lf 9371950412022486253726) (lf 9395896332) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 5436219405) (lf 9408965512754617893054) (lf 8781442900588476366880) (lf 5436219405)) (node (lf 1417261) (lf 878304192522305566) (lf 1417261) (lf 1417261)) (node (lf 15570903238) (lf 7896107289032050409536) (lf 15570903238) (lf 15570903238)) (node (lf 108203214782563847118798886) (lf 108862657576996) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 88520954929301) (lf 3326229) (lf 8707854091473201627184) (lf 88520954929301)) (node (lf 62126769446953) (lf 1008913530995081268) (lf 62126769446953) (lf 62126769446953)) (node (lf 102157552558725185994768402) (lf 1144050653250650224) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846282987) (lf 5682236762817187397644) (lf 16846282987) (lf 16846282987))) (node (node (lf 52229017165839) (lf 3227975) (lf 52229017165839) (lf 52229017165839)) (node (lf 3825541145) (lf 1026943873429831776) (lf 3825541145) (lf 3825541145)) (node (lf 8255168603) (lf 135799216046094) (lf 8255168603) (lf 8255168603)) (node (lf 111225898279995991999184976) (lf 1152998479011381260) (lf 111225898279995991999184976) (lf 111225898279995991999184976)))) (node (node (node (lf 4630683653) (lf 17114816699) (lf 81369766592532) (lf 4630683653)) (node (lf 8412526040113757855906) (lf 3416479) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197744801) (lf 7379562412976084877352) (lf 141300197744801) (lf 141300197744801)) (node (lf 53332555735073) (lf 9530179598) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 29138736029715) (lf 70926889525313) (lf 8191345248612301635616) (lf 29138736029715)) (node (lf 15906250925) (lf 878304193193394216) (lf 15906250925) (lf 15906250925)) (node (lf 1925327) (lf 8265096218100487585864) (lf 1925327) (lf 1925327)) (node (lf 62129454243941) (lf 129754184122416) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10404368998033204142098) (lf 3227941) (lf 129749620555844) (lf 10404368998033204142098)) (node (lf 417811) (lf 1135014320964337722) (lf 417811) (lf 417811)) (node (lf 64327135043605) (lf 16577200160) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104127590605) (lf 8559955859918876213260) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 122606218043535) (lf 3391829) (lf 122606218043535) (lf 122606218043535)) (node (lf 8254873627) (lf 1144039659006836836) (lf 8254873627) (lf 8254873627)) (node (lf 53332555817045) (lf 98417297096740) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056419) (lf 693632413309550606) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1155211) (lf 139105067180253) (lf 9445723839029763080212) (lf 1155211)) (node (lf 11745419399) (lf 900827138058944536) (lf 11745419399) (lf 11745419399)) (node (lf 1728707) (lf 8412526040109193527340) (lf 1728707) (lf 1728707)) (node (lf 15504023779) (lf 122055723565076) (lf 15504023779) (lf 15504023779))) (node (node (lf 117110136283269) (lf 141304224555201) (lf 1071946878650187812) (lf 117110136283269)) (node (lf 7449468943) (lf 900827139401121836) (lf 7449468943) (lf 7449468943)) (node (lf 7315628109) (lf 9150611991234194735176) (lf 7315628109) (lf 7315628109)) (node (lf 66528037642313) (lf 127556637229126) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 18143888187405) (lf 3178801) (lf 9445777909713082318918) (lf 18143888187405)) (node (lf 16443154581) (lf 1144019867797536832) (lf 16443154581) (lf 16443154581)) (node (lf 118211661586583) (lf 2023512) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826438291503) (lf 720652911562194956) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 35736342732825) (lf 3342685) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953493677) (lf 7379472332187444281368) (lf 12953493677) (lf 12953493677)) (node (lf 139103322218709) (lf 135804584968260) (lf 139103322218709) (lf 139103322218709)) (node (lf 7852564533) (lf 7305703364793423233038) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 3154370575) (lf 115457138711704186634747966) (lf 990876586591518746) (lf 3154370575)) (node (lf 128105521160357) (lf 900805696709787676) (lf 128105521160357) (lf 128105521160357)) (node (lf 7896134315035445444742) (lf 1026915280557473836) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 130307766132963) (lf 130852219371546) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 10671546515) (lf 3195149) (lf 1062946276330995760) (lf 10671546515)) (node (lf 26941189365801) (lf 900827139535339566) (lf 26941189365801) (lf 26941189365801)) (node (lf 7449731087) (lf 1008923971792142422) (lf 7449731087) (lf 7449731087)) (node (lf 1117020816129425608) (lf 17180917848) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14832345243) (lf 3350935) (lf 1071984262045827152) (lf 14832345243)) (node (lf 1466519) (lf 963886881576763476) (lf 1466519) (lf 1466519)) (node (lf 66526963769429) (lf 806222408020246540) (lf 66526963769429) (lf 66526963769429)) (node (lf 62129856946225) (lf 8707655913298387664908) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 123708011454621) (lf 3309929) (lf 123708011454621) (lf 123708011454621)) (node (lf 1564735) (lf 9150548914451132366872) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424395685918) (lf 140754065293392) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 2040055) (lf 990869989521752078) (lf 2040055) (lf 2040055)))))) (node (node (node (node (node (lf 286725) (lf 70926621024345) (lf 990869989521817614) (lf 286725)) (node (lf 1008911880453062808) (lf 3342701) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 4228341807) (lf 9150341751067296202780) (lf 4228341807) (lf 4228341807)) (node (lf 140202833862863) (lf 1153057309863182440) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 927837190347636870) (lf 141304358985919) (lf 6493992592248802672672) (lf 927837190347636870)) (node (lf 1044936279962468516) (lf 1026906486276390940) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48933166964805) (lf 9371846805035894243374) (lf 48933166964805) (lf 48933166964805)) (node (lf 134705812644005) (lf 108862389141536) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 7895918115861830975622) (lf 3162383) (lf 8117459201921619902512) (lf 7895918115861830975622)) (node (lf 62125695688745) (lf 1026927929101942830) (lf 62125695688745) (lf 62125695688745)) (node (lf 14966972559) (lf 1135030259722092640) (lf 14966972559) (lf 14966972559)) (node (lf 1117020815994978472) (lf 140752253354076) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 121506840682637) (lf 3506497) (lf 999920069864292440) (lf 121506840682637)) (node (lf 2023591) (lf 1117009268907638868) (lf 2023591) (lf 2023591)) (node (lf 53332287234073) (lf 806241099718197260) (lf 53332287234073) (lf 53332287234073)) (node (lf 62129856716849) (lf 1044912086343778316) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 1335435) (lf 8389615707) (lf 738671707312914452) (lf 1335435)) (node (lf 125905424130211) (lf 3252619) (lf 125905424130211) (lf 125905424130211)) (node (lf 70922862469153) (lf 9150485866255372320796) (lf 70922862469153) (lf 70922862469153)) (node (lf 53332690051105) (lf 129751768203276) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 1204243) (lf 70927023841345) (lf 1071944679626932256) (lf 1204243)) (node (lf 7315234853) (lf 1026907585788018718) (lf 7315234853) (lf 7315234853)) (node (lf 745551) (lf 9371846814931498893376) (lf 745551) (lf 745551)) (node (lf 131407277777095) (lf 127554355527716) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 101165338640532) (lf 3162395) (lf 108857557303364) (lf 101165338640532)) (node (lf 106114751783085) (lf 1116999922052169780) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430134419) (lf 9396215820) (lf 14430134419) (lf 14430134419)) (node (lf 68727060930661) (lf 7305550241306580729868) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 88521357615247) (lf 3244363) (lf 88521357615247) (lf 88521357615247)) (node (lf 12416622745) (lf 1117015865977405536) (lf 12416622745) (lf 12416622745)) (node (lf 14967087323) (lf 1112479277846396948) (lf 14967087323) (lf 14967087323)) (node (lf 1007733) (lf 9445723834631716569100) (lf 1007733) (lf 1007733)))) (node (node (node (lf 90169886736517) (lf 68727732019293) (lf 990873288056635412) (lf 90169886736517)) (node (lf 1368103) (lf 3441023) (lf 1368103) (lf 1368103)) (node (lf 17248559265) (lf 8486403086197690269736) (lf 17248559265) (lf 17248559265)) (node (lf 70925010214945) (lf 130851414065166) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 83417800140907063963435012) (lf 70926084087873) (lf 792723698934480932) (lf 83417800140907063963435012)) (node (lf 15906218125) (lf 1026913083346157608) (lf 15906218125) (lf 15906218125)) (node (lf 1794187) (lf 8265105225299742343240) (lf 1794187) (lf 1794187)) (node (lf 62129454243913) (lf 720964) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 8043492070650799079562) (lf 3424553) (lf 1153049056546455620) (lf 8043492070650799079562)) (node (lf 1482805) (lf 1008911878976176192) (lf 1482805) (lf 1482805)) (node (lf 134155184283858) (lf 12013928496) (lf 134155184283858) (lf 134155184283858)) (node (lf 1067481769849749676) (lf 6493947545257412608012) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 8191210140627843104910) (lf 3490135) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1126004372998078618) (lf 1144040762276560998) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 68725987057749) (lf 98418102403120) (lf 68725987057749) (lf 68725987057749)) (node (lf 1728691) (lf 720654011610693646) (lf 1728691) (lf 1728691)))) (node (node (node (lf 3020136461) (lf 17249050869) (lf 738675005847797786) (lf 3020136461)) (node (lf 57727649128485) (lf 1116999920173121560) (lf 57727649128485) (lf 57727649128485)) (node (lf 97926681079912863791333380) (lf 8265042159511796252716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 59930430972003) (lf 87971265249306) (lf 59930430972003) (lf 59930430972003))) (node (node (lf 7822230220957683957892) (lf 1157564758855778496) (lf 1044925280483409956) (lf 7822230220957683957892)) (node (lf 131404458762415) (lf 1026927928967725100) (lf 131404458762415) (lf 131404458762415)) (node (lf 15906480269) (lf 1117002666804641864) (lf 15906480269) (lf 15906480269)) (node (lf 108807456308923179341512744) (lf 14764703824) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10478164982626875817996) (lf 3506485) (lf 130849266401360) (lf 10478164982626875817996)) (node (lf 516135) (lf 1026930679290298440) (lf 516135) (lf 516135)) (node (lf 1108007568553853078) (lf 14899634270) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 131407411994799) (lf 8781370831999322030092) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 6509830169) (lf 3342687) (lf 6509830169) (lf 6509830169)) (node (lf 16980123805) (lf 7822284261949826400280) (lf 16980123805) (lf 16980123805)) (node (lf 9298167940976811344028) (lf 130853897093188) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16712114357) (lf 8560081961807954444302) (lf 16712114357) (lf 16712114357))))) (node (node (node (node (lf 548883) (lf 113643491687329514818043960) (lf 693635711039127572) (lf 548883)) (node (lf 15235063971) (lf 3285391) (lf 15235063971) (lf 15235063971)) (node (lf 12953575611) (lf 9371720694350722990108) (lf 12953575611) (lf 12953575611)) (node (lf 140202699612319) (lf 81373255860236) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 3288457229) (lf 140204578824415) (lf 8781388857392947822624) (lf 3288457229)) (node (lf 3959791651) (lf 1116999920441557020) (lf 3959791651) (lf 3959791651)) (node (lf 57730333745223) (lf 8412616116499787612212) (lf 57730333745223) (lf 57730333745223)) (node (lf 1062977070778040484) (lf 122056528871456) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 31338296188949) (lf 3326223) (lf 999895880608383024) (lf 31338296188949)) (node (lf 35737416605737) (lf 1135014320159031342) (lf 35737416605737) (lf 35737416605737)) (node (lf 7583965261) (lf 9372081019704308629600) (lf 7583965261) (lf 7583965261)) (node (lf 893035) (lf 140752387571806) (lf 893035) (lf 893035))) (node (node (lf 14832345237) (lf 3195205) (lf 9445732885811436437596) (lf 14832345237)) (node (lf 4362543157) (lf 1026938372113596502) (lf 4362543157) (lf 4362543157)) (node (lf 103972048137830297449857048) (lf 98415686582284) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 70926084186193) (lf 9445624755439914237964) (lf 70926084186193) (lf 70926084186193)))) (node (node (node (lf 1597603) (lf 8255135803) (lf 7305703368091958116372) (lf 1597603)) (node (lf 125905692598437) (lf 3449251) (lf 125905692598437) (lf 125905692598437)) (node (lf 11806492703664705503264) (lf 1116978477548830748) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 70925010329681) (lf 84671925010446) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 10403094675) (lf 70927023743073) (lf 87966836457504) (lf 10403094675)) (node (lf 59926672416781) (lf 1116999920575774750) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695949) (lf 9371954901322555981888) (lf 1695949) (lf 1695949)) (node (lf 131407143297191) (lf 11811717168) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 32437673631771) (lf 3326235) (lf 5906235460) (lf 32437673631771)) (node (lf 864788446912544936) (lf 954870335869190202) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 51132995625029) (lf 12013699092) (lf 51132995625029) (lf 51132995625029)) (node (lf 110016824881924623630630988) (lf 5903624713299868942348) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 122606352326807) (lf 3178833) (lf 122606352326807) (lf 122606352326807)) (node (lf 16711688377) (lf 1035953271707844708) (lf 16711688377) (lf 16711688377)) (node (lf 14967070931) (lf 1112510064172433428) (lf 14967070931) (lf 14967070931)) (node (lf 2007267) (lf 8781695091172493295628) (lf 2007267) (lf 2007267)))) (node (node (node (lf 4764852231) (lf 14020102025499227619420) (lf 1071938082557263892) (lf 4764852231)) (node (lf 6912532487) (lf 125353654517827) (lf 6912532487) (lf 6912532487)) (node (lf 141300197630113) (lf 1026913081534218280) (lf 141300197630113) (lf 141300197630113)) (node (lf 141302345474209) (lf 90169885884436) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 99516071190675) (lf 141304359002337) (lf 8191147092427720228900) (lf 99516071190675)) (node (lf 4228259887) (lf 1116999921246863400) (lf 4228259887) (lf 4228259887)) (node (lf 5436448837) (lf 8486511190180933402696) (lf 5436448837) (lf 5436448837)) (node (lf 57731273269289) (lf 15838576708) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1286173) (lf 3195179) (lf 999907975236288582) (lf 1286173)) (node (lf 11363716797751741530132) (lf 1035935129564659776) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1098999269653364884) (lf 13289021510) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1957999) (lf 8117261023746805940236) (lf 1957999) (lf 1957999))) (node (node (lf 2214846493) (lf 3490139) (lf 2214846493) (lf 2214846493)) (node (lf 16980123835) (lf 139651063988336) (lf 16980123835) (lf 16980123835)) (node (lf 105181121531399715726983244) (lf 1112516663121346608) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8121131109) (lf 8781370833098833657870) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 774704907278172292) (lf 139104664527069) (lf 792718202181648410) (lf 774704907278172292)) (node (lf 10920940896786848227366) (lf 878294296783290396) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 98531217821735768226848834) (lf 9150485875051465343020) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 59930430971941) (lf 108861986488346) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 2080579607) (lf 3293443) (lf 9445777891021384646692) (lf 2080579607)) (node (lf 855780697969049742) (lf 1116999921515298860) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7449747535) (lf 9372081006510169096264) (lf 7449747535) (lf 7449747535)) (node (lf 136904835915977) (lf 15972810832) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10805813403) (lf 3424567) (lf 1062970465587003472) (lf 10805813403)) (node (lf 1515699) (lf 109964249923656) (lf 1515699) (lf 1515699)) (node (lf 66526426882133) (lf 15839158380) (lf 66526426882133) (lf 66526426882133)) (node (lf 1076488969238724782) (lf 738667310608580620) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 88521357631641) (lf 3424613) (lf 88521357631641) (lf 88521357631641)) (node (lf 16979959965) (lf 900803495874592792) (lf 16979959965) (lf 16979959965)) (node (lf 1826911) (lf 122057803939920) (lf 1826911) (lf 1826911)) (node (lf 16443547861) (lf 1044913185855406094) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 1204357) (lf 141303956185273) (lf 9445426601454356086804) (lf 1204357)) (node (lf 55528357437477) (lf 3441009) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819325103) (lf 8265006121918684200988) (lf 12819325103) (lf 12819325103)) (node (lf 9371954918371161194654) (lf 96766418878476) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 5436219407) (lf 9445881521099734106302) (lf 8117360113933724549152) (lf 5436219407)) (node (lf 1342130966965370924) (lf 878297595452440606) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 57730333810761) (lf 9371846811632964010042) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892455) (lf 140748226822176) (lf 1892455) (lf 1892455))) (node (node (lf 84628054252200188107210772) (lf 3178773) (lf 990888681219489840) (lf 84628054252200188107210772)) (node (lf 62126769446957) (lf 900827139937992756) (lf 62126769446957) (lf 62126769446957)) (node (lf 101553901350691461298487368) (lf 1117019159479058534) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 15906726115) (lf 130857722298476) (lf 15906726115) (lf 15906726115))) (node (node (lf 18144022454287) (lf 3342661) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362543145) (lf 1135024766928781398) (lf 4362543145) (lf 4362543145)) (node (lf 8255152219) (lf 1153057303689166860) (lf 8255152219) (lf 8255152219)) (node (lf 70926084153393) (lf 1044912086343876620) (lf 70926084153393) (lf 70926084153393)))) (node (node (node (lf 2483134469) (lf 16980598971) (lf 8191147083631627206676) (lf 2483134469)) (node (lf 125906229502117) (lf 3187075) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575585) (lf 9371846796239801221150) (lf 12953575585) (lf 12953575585)) (node (lf 70925010313305) (lf 9530015758) (lf 70925010313305) (lf 70925010313305))) (node (node (lf 14161240211) (lf 70926889590881) (lf 1071944679627030560) (lf 14161240211)) (node (lf 97318390243469) (lf 878296496611885096) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679499) (lf 9298276011418640646208) (lf 1679499) (lf 1679499)) (node (lf 9076870068535266164902) (lf 120958090969136) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 50031738740763) (lf 3440927) (lf 129749620490308) (lf 50031738740763)) (node (lf 105564995944616) (lf 1035935129162006586) (lf 105564995944616) (lf 105564995944616)) (node (lf 48933972254741) (lf 10737836064) (lf 48933972254741) (lf 48933972254741)) (node (lf 110016824868412175078228012) (lf 666609716033650700) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 87421577519247) (lf 3293521) (lf 87421577519247) (lf 87421577519247)) (node (lf 9150449853405299277976) (lf 1117018065000661092) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16846119067) (lf 98417028759584) (lf 16846119067) (lf 16846119067)) (node (lf 2023651) (lf 8707529813608332689422) (lf 2023651) (lf 2023651)))) (node (node (node (lf 13355835527) (lf 141304224768237) (lf 8191345242015231868948) (lf 13355835527)) (node (lf 15503532199) (lf 878300893584719896) (lf 15503532199) (lf 15503532199)) (node (lf 581699) (lf 1116985074618597416) (lf 581699) (lf 581699)) (node (lf 140752589668512) (lf 9932767252) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 117108525703317) (lf 141304358772929) (lf 90165859614756) (lf 117108525703317)) (node (lf 3154436111) (lf 810742500255236140) (lf 3154436111) (lf 3154436111)) (node (lf 6241755205) (lf 9371954905720602493000) (lf 6241755205) (lf 6241755205)) (node (lf 66527500738633) (lf 13288276038) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 15944730714125) (lf 3326251) (lf 1153030364848652358) (lf 15944730714125)) (node (lf 101716973625493) (lf 1116999922857476160) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151126) (lf 974928) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129856897071) (lf 6051252709085342334988) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 4362346527) (lf 3244381) (lf 4362346527) (lf 4362346527)) (node (lf 12550774941) (lf 1144052856904466556) (lf 12550774941) (lf 12550774941)) (node (lf 105181121531399715324264476) (lf 16576544836) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 8389566549) (lf 8117306060842591354894) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 7527046286980775231620) (lf 9445872513900345131228) (lf 990876586591420442) (lf 7527046286980775231620)) (node (lf 128104984289447) (lf 878300893853155356) (lf 128104984289447) (lf 128104984289447)) (node (lf 127008023109831) (lf 954857686519414828) (lf 127008023109831) (lf 127008023109831)) (node (lf 64328208785445) (lf 122056126218266) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 10671562903) (lf 3547567) (lf 990888681219326000) (lf 10671562903)) (node (lf 8781505959783715618958) (lf 878300895061114926) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5302181903) (lf 1008922872280514644) (lf 5302181903) (lf 5302181903)) (node (lf 136904835899561) (lf 15570108504) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 121506572230805) (lf 3359035) (lf 1071978764487606352) (lf 121506572230805)) (node (lf 2023609) (lf 1144024265844047944) (lf 2023609) (lf 2023609)) (node (lf 66526426882121) (lf 16577839214) (lf 66526426882121) (lf 66526426882121)) (node (lf 62129856946281) (lf 7305703363693911605260) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 123705863954585) (lf 3408231) (lf 123705863954585) (lf 123705863954585)) (node (lf 1135012671697289372) (lf 954846691403137048) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 105785658228184424664186958) (lf 129754385449040) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 1040503) (lf 891790797451083790) (lf 1040503) (lf 1040503))))) (node (node (node (node (lf 1204359) (lf 1121531563521933496) (lf 8707583860102396117012) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 3391859) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325167) (lf 8265042150715703230492) (lf 17114325167) (lf 17114325167)) (node (lf 1843297) (lf 9395961868) (lf 1843297) (lf 1843297))) (node (node (lf 5436219425) (lf 2105473) (lf 87966299488288) (lf 5436219425)) (node (lf 3288703013) (lf 878307491057238046) (lf 3288703013) (lf 3288703013)) (node (lf 15570903238) (lf 8265042170506912530496) (lf 15570903238) (lf 15570903238)) (node (lf 108203214782563847118569510) (lf 11006509092) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 101715631349909) (lf 3375385) (lf 8707908134668730171440) (lf 101715631349909)) (node (lf 7583703081) (lf 1026919680415924276) (lf 7583703081) (lf 7583703081)) (node (lf 14430150867) (lf 1144052852273938544) (lf 14430150867) (lf 14430150867)) (node (lf 1126030764565946594) (lf 5903597691702104670220) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 52228882915343) (lf 3260743) (lf 52228882915343) (lf 52228882915343)) (node (lf 8120639529) (lf 1035951072684589152) (lf 8120639529) (lf 8120639529)) (node (lf 6376087579) (lf 98415820800014) (lf 6376087579) (lf 6376087579)) (node (lf 111225898279995991999184944) (lf 999876089399148556) (lf 111225898279995991999184944) (lf 111225898279995991999184944)))) (node (node (node (lf 4630814725) (lf 16846119099) (lf 990873288056537108) (lf 4630814725)) (node (lf 8412490009117514285188) (lf 3539325) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953526449) (lf 7822320299542938452008) (lf 12953526449) (lf 12953526449)) (node (lf 70925010313249) (lf 120955809267726) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 29139004497941) (lf 70926889394241) (lf 8781641058972081029152) (lf 29139004497941)) (node (lf 130304007577741) (lf 878307491728326696) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695883) (lf 8412670170690432434248) (lf 1695883) (lf 1695883)) (node (lf 66527500755045) (lf 130853695766576) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10404369013426366930962) (lf 3309861) (lf 140746079010884) (lf 10404369013426366930962)) (node (lf 1482931) (lf 1144021520219095098) (lf 1482931) (lf 1482931)) (node (lf 102762974726248130400632900) (lf 11006271524) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104127590573) (lf 8707529812508821061644) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 122608365592719) (lf 3490133) (lf 122608365592719) (lf 122608365592719)) (node (lf 11585104751532957909018) (lf 1144039662764933220) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 68725987057755) (lf 90167939989540) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056403) (lf 8707556835206096961550) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1171595) (lf 16980599021) (lf 6051252716781923729434) (lf 1171595)) (node (lf 15503581351) (lf 954870333587488792) (lf 15503581351) (lf 15503581351)) (node (lf 1859779) (lf 7379562415175108132908) (lf 1859779) (lf 1859779)) (node (lf 15772475619) (lf 127553281785876) (lf 15772475619) (lf 15772475619))) (node (node (lf 6641530511650192507012) (lf 141303956119745) (lf 891802891542118436) (lf 6641530511650192507012)) (node (lf 91277957943850287122137102) (lf 954870334929666092) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6241755149) (lf 9371972920119112007752) (lf 6241755149) (lf 6241755149)) (node (lf 66528037642281) (lf 129755660517446) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 51129505521685) (lf 3375413) (lf 120952453791824) (lf 51129505521685)) (node (lf 9002839869819446395028) (lf 1144021520621748288) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976533143) (lf 14764703795) (lf 122609976533143) (lf 122609976533143)) (node (lf 110621361578709332567834702) (lf 720652912099065868) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 4362346525) (lf 3162463) (lf 4362346525) (lf 4362346525)) (node (lf 12953493661) (lf 7822194189957278826520) (lf 12953493661) (lf 12953493661)) (node (lf 123709890928797) (lf 127555362160708) (lf 123709890928797) (lf 123709890928797)) (node (lf 7852433461) (lf 792711605111881742) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 5301854223) (lf 115457138711704186634616894) (lf 999883785980477466) (lf 5301854223)) (node (lf 128105521225897) (lf 900827138327379996) (lf 128105521225897) (lf 128105521225897)) (node (lf 8486430125394151096454) (lf 1144008871808729132) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108474425509) (lf 140747824168986) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 14429642899) (lf 3244301) (lf 1071953475719954480) (lf 14429642899)) (node (lf 3288719405) (lf 954870335063883822) (lf 3288719405) (lf 3288719405)) (node (lf 14966972615) (lf 9150593984532266614870) (lf 14966972615) (lf 14966972615)) (node (lf 1117020816129425576) (lf 122060555403356) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 88521223348365) (lf 3375425) (lf 1153049056546455632) (lf 88521223348365)) (node (lf 1564839) (lf 1008922877850550356) (lf 1564839) (lf 1564839)) (node (lf 53332287332377) (lf 1112467182681440268) (lf 53332287332377) (lf 53332287332377)) (node (lf 70926084202601) (lf 8781442889593360089100) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 123708011454617) (lf 3178861) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362592315) (lf 9150593950447406153752) (lf 4362592315) (lf 4362592315)) (node (lf 123710025195735) (lf 135805658841176) (lf 123710025195735) (lf 123710025195735)) (node (lf 2089207) (lf 1044913185855504398) (lf 2089207) (lf 2089207)))))) (node (node (node (node (node (lf 155655) (lf 113643749955258445950943320) (lf 9445777878926756741134) (lf 155655)) (node (lf 1335331) (lf 3162479) (lf 1335331) (lf 1335331)) (node (lf 4228341791) (lf 7822194192156302082076) (lf 4228341791) (lf 4228341791)) (node (lf 140202833862815) (lf 1153057310131617900) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 927837191354310794) (lf 141304358887647) (lf 738678304382681120) (lf 927837191354310794)) (node (lf 1044936280432255142) (lf 1026927927893983260) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 57729259987013) (lf 1008901981559586862) (lf 57729259987013) (lf 57729259987013)) (node (lf 134706081079461) (lf 10738073632) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1253401) (lf 3211535) (lf 8191246178216592326704) (lf 1253401)) (node (lf 4362477615) (lf 1035935128356700206) (lf 4362477615) (lf 4362477615)) (node (lf 16040714383) (lf 1144037459111051360) (lf 16040714383) (lf 16040714383)) (node (lf 1925227) (lf 127558247841886) (lf 1925227) (lf 1925227))) (node (node (lf 14832378013) (lf 3522881) (lf 1062970465587003480) (lf 14832378013)) (node (lf 2023575) (lf 1135023667417153620) (lf 2023575) (lf 2023575)) (node (lf 66526963769369) (lf 1112485874379390988) (lf 66526963769369) (lf 66526963769369)) (node (lf 70926084186217) (lf 1062926485121695756) (lf 70926084186217) (lf 70926084186217)))) (node (node (node (lf 1597579) (lf 8389615675) (lf 738671708118220820) (lf 1597579)) (node (lf 125906229436579) (lf 3375481) (lf 125906229436579) (lf 125906229436579)) (node (lf 11806208975238511067168) (lf 9371846795140289593372) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 53332690018385) (lf 130851279847436) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1812111379) (lf 70927023808625) (lf 1153009474127560736) (lf 1812111379)) (node (lf 7315234829) (lf 1026927928028200990) (lf 7315234829) (lf 7315234829)) (node (lf 876623) (lf 1008911877164236864) (lf 876623) (lf 876623)) (node (lf 131407277777063) (lf 129753378816036) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 101165808427158) (lf 3195163) (lf 1044943972181000260) (lf 101165808427158)) (node (lf 106114751783081) (lf 1135014320561684532) (lf 106114751783081) (lf 106114751783081)) (node (lf 14698569875) (lf 16577036300) (lf 14698569875) (lf 14698569875)) (node (lf 62129722662957) (lf 639588118269378572) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 105014166282395) (lf 3260747) (lf 105014166282395) (lf 105014166282395)) (node (lf 16711622837) (lf 1135030264486920288) (lf 16711622837) (lf 16711622837)) (node (lf 14832853203) (lf 98416223354900) (lf 14832853203) (lf 14832853203)) (node (lf 111830139851395718072385586) (lf 8560289126291302236172) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1105927) (lf 70926889492573) (lf 999880487445594132) (lf 1105927)) (node (lf 3154452519) (lf 3473791) (lf 3154452519) (lf 3154452519)) (node (lf 106115288670369) (lf 900812291967615016) (lf 106115288670369) (lf 106115288670369)) (node (lf 141302345490653) (lf 140747018862606) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 83418980732527781374738436) (lf 116061638510497148659695712) (lf 792723699739787300) (lf 83418980732527781374738436)) (node (lf 1062946280693858444) (lf 1026927928699289640) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1925259) (lf 8412679177889687191624) (lf 1925259) (lf 1925259)) (node (lf 62129454243881) (lf 14764703812) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 8043618172539944263818) (lf 3457321) (lf 1071986461069115460) (lf 8043618172539944263818)) (node (lf 31339638464533) (lf 1008913531800387648) (lf 31339638464533) (lf 31339638464533)) (node (lf 120960574963860) (lf 16577331248) (lf 120960574963860) (lf 120960574963860)) (node (lf 1135037413930401964) (lf 693631312992616460) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 8191210140627843072142) (lf 3539287) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953542837) (lf 136348770959472) (lf 12953542837) (lf 12953542837)) (node (lf 53332555767837) (lf 135801497747504) (lf 53332555767837) (lf 53332555767837)) (node (lf 9224480056518695862450) (lf 8117288046444081840142) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 5167751181) (lf 141304224653533) (lf 738675006653104154) (lf 5167751181)) (node (lf 89464347826477860678582308) (lf 1135014318682636312) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 97926681115943859833552900) (lf 8412616112101741101100) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 57731139264581) (lf 90170288537626) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 7822230220957885309060) (lf 1157563659344150720) (lf 1071946878650286116) (lf 7822230220957885309060)) (node (lf 131403519221903) (lf 1035935128222482476) (lf 131403519221903) (lf 131403519221903)) (node (lf 129757137707148) (lf 1135017065582559304) (lf 129757137707148) (lf 129757137707148)) (node (lf 136904835916005) (lf 14898937936) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10478164982626875768844) (lf 3522869) (lf 140746079010896) (lf 10478164982626875768844)) (node (lf 516119) (lf 1035937874786959432) (lf 516119) (lf 516119)) (node (lf 9076798001593970114710) (lf 16577708126) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140203773452463) (lf 6493992581253686394892) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 53330676293657) (lf 3514795) (lf 53330676293657) (lf 53330676293657)) (node (lf 12148121757) (lf 7822320290746845429784) (lf 12148121757) (lf 12148121757)) (node (lf 9298167940976811278492) (lf 135805658841156) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 16980549861) (lf 8707655914397899292686) (lf 16980549861) (lf 16980549861))))) (node (node (node (node (lf 9518817198302440767492) (lf 113643749955258445145505848) (lf 693635711844433940) (lf 9518817198302440767492)) (node (lf 1017911383462019235) (lf 3309935) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12953575599) (lf 810733702350274588) (lf 12953575599) (lf 12953575599)) (node (lf 140202699579551) (lf 84671790792716) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 5435940877) (lf 140204578824383) (lf 792721499911225376) (lf 5435940877)) (node (lf 7181131821) (lf 1135014318951071772) (lf 7181131821) (lf 7181131821)) (node (lf 48933703852101) (lf 9371846808334429126708) (lf 48933703852101) (lf 48933703852101)) (node (lf 1099005867797004452) (lf 127554087092256) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 48930482233365) (lf 3408145) (lf 1044931877553176624) (lf 48930482233365)) (node (lf 3288703017) (lf 1144021519413788718) (lf 3288703017) (lf 3288703017)) (node (lf 6510223433) (lf 1035953266137808996) (lf 6510223433) (lf 6510223433)) (node (lf 8255299691) (lf 129757942218856) (lf 8255299691) (lf 8255299691))) (node (node (lf 14832345229) (lf 3227973) (lf 8781713156148537688168) (lf 14832345229)) (node (lf 3825639465) (lf 1026938375871692886) (lf 3825639465) (lf 3825639465)) (node (lf 1794139) (lf 135799081926668) (lf 1794139) (lf 1794139)) (node (lf 70926084186161) (lf 76971720179724) (lf 70926084186161) (lf 70926084186161)))) (node (node (node (lf 7158066364012550996100) (lf 17114833147) (lf 792714903646765076) (lf 7158066364012550996100)) (node (lf 99517145063557) (lf 3473785) (lf 99517145063557) (lf 99517145063557)) (node (lf 96718788228421268019740704) (lf 1144000075715706908) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 53332689952801) (lf 87970459942926) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 14161191059) (lf 70927023743041) (lf 990879885126402080) (lf 14161191059)) (node (lf 59926403915789) (lf 1135014319085289502) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679555) (lf 1116998268758130752) (lf 1679555) (lf 1679555)) (node (lf 9076870068535266394310) (lf 108863462883376) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 32437539397651) (lf 3391773) (lf 120952453726276) (lf 32437539397651)) (node (lf 97318457409704) (lf 963877535123947578) (lf 97318457409704) (lf 97318457409704)) (node (lf 46734814781461) (lf 16577101844) (lf 46734814781461) (lf 46734814781461)) (node (lf 110016824881924623630630956) (lf 6051198665889813790732) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 105014166282383) (lf 3211601) (lf 105014166282383) (lf 105014166282383)) (node (lf 12416524441) (lf 125353654616164) (lf 12416524441) (lf 12416524441)) (node (lf 16846151899) (lf 98416626008090) (lf 16846151899) (lf 16846151899)) (node (lf 2007251) (lf 5682263785514463297550) (lf 2007251) (lf 2007251)))) (node (node (node (lf 4764917767) (lf 14020102025499227553884) (lf 1153002877057892372) (lf 4764917767)) (node (lf 11342766243) (lf 878287699444989976) (lf 11342766243) (lf 11342766243)) (node (lf 9445602264933327044768) (lf 9150611973642008690728) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 140752589668572) (lf 96766955749396) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 117108525670547) (lf 141304359002305) (lf 8707655926492527198244) (lf 117108525670547)) (node (lf 3288719375) (lf 1135014319756378152) (lf 3288719375) (lf 3288719375)) (node (lf 6241787981) (lf 1008916275210747976) (lf 6241787981) (lf 6241787981)) (node (lf 66528037642341) (lf 15972810820) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 18143888236565) (lf 3244331) (lf 1044943972181082182) (lf 18143888236565)) (node (lf 93091568007182266614972436) (lf 105562445316160) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 134155184283796) (lf 16577511494) (lf 134155184283796) (lf 134155184283796)) (node (lf 62129856929895) (lf 8191048000041778364428) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 35736342749213) (lf 3539291) (lf 35736342749213) (lf 35736342749213)) (node (lf 12550840493) (lf 1135043458626453624) (lf 12550840493) (lf 12550840493)) (node (lf 105180088500219139439820828) (lf 1112519961656279088) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 8121131093) (lf 6493992582353198022670) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 918820095354028164) (lf 16980549869) (lf 8191147086930162090010) (lf 918820095354028164)) (node (lf 10920940896786848227364) (lf 774704902311346204) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 98530627489893313900199942) (lf 9371846803936382615596) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731139018789) (lf 10335420442) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 5838675991) (lf 3318163) (lf 891809487940780080) (lf 5838675991)) (node (lf 1071961176731410598) (lf 1135014320024813612) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5436465167) (lf 8265105231896812109908) (lf 5436465167) (lf 5436465167)) (node (lf 136904835915945) (lf 17180917840) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 121506840682651) (lf 3473719) (lf 1071977664975962192) (lf 121506840682651)) (node (lf 1564857) (lf 1117002668079775816) (lf 1564857) (lf 1564857)) (node (lf 48934106603545) (lf 16577822828) (lf 48934106603545) (lf 48934106603545)) (node (lf 1144045712696787118) (lf 8117306059743079727116) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 106113677910173) (lf 3457381) (lf 106113677910173) (lf 106113677910173)) (node (lf 864793395117523100) (lf 9371846792941266337816) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 69825498701915) (lf 135804584968272) (lf 69825498701915) (lf 69825498701915)) (node (lf 16443547829) (lf 1062927584633323534) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 1335429) (lf 1153058410315284712) (lf 6493974571253223391252) (lf 1335429)) (node (lf 55528894308389) (lf 3457393) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325087) (lf 864776897878818844) (lf 12819325087) (lf 12819325087)) (node (lf 9371954918371161129118) (lf 9395798028) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 3288604685) (lf 9445881521099733975230) (lf 8560081971703559094304) (lf 3288604685)) (node (lf 1342130966965354530) (lf 878300893987373086) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 15570903238) (lf 1008908578629353530) (lf 15570903238) (lf 15570903238)) (node (lf 61029942616135) (lf 96768029491236) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 10330573028832560988180) (lf 3227925) (lf 999895880608448560) (lf 10330573028832560988180)) (node (lf 7583703085) (lf 954870335466537012) (lf 7583703085) (lf 7583703085)) (node (lf 5839167571) (lf 1144040757645934694) (lf 5839167571) (lf 5839167571)) (node (lf 16846266603) (lf 140753327095916) (lf 16846266603) (lf 16846266603))) (node (node (lf 52229017165851) (lf 3162439) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362543129) (lf 1144031966183538774) (lf 4362543129) (lf 4362543129)) (node (lf 6241869851) (lf 806241099852414990) (lf 6241869851) (lf 6241869851)) (node (lf 62129454063665) (lf 1062926485121794060) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 4630618117) (lf 17114816747) (lf 8707655917696434176020) (lf 4630618117)) (node (lf 125906229436549) (lf 3219847) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115691323553) (lf 1008893185466564638) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332555800609) (lf 108861181181966) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 7748434236364146507923) (lf 70926889590849) (lf 1153009474127659040) (lf 7748434236364146507923)) (node (lf 130304007577765) (lf 878297596123529256) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695939) (lf 9372062987713613070400) (lf 1695939) (lf 1695939)) (node (lf 9076870067985174806694) (lf 122057602613296) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 50031738707987) (lf 3277089) (lf 130849266335812) (lf 50031738707987)) (node (lf 434227) (lf 107214866874426) (lf 434227) (lf 434227)) (node (lf 64327672045637) (lf 12013797408) (lf 64327672045637) (lf 64327672045637)) (node (lf 110016824881924623227781164) (lf 8117234002149041668108) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 105014032031887) (lf 3342673) (lf 105014032031887) (lf 105014032031887)) (node (lf 1531963) (lf 1135032459752079460) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 135800424103968) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023635) (lf 5903651735997144842254) (lf 2023635) (lf 2023635)))) (node (node (node (lf 13355901063) (lf 141304224768221) (lf 8560280123490093989908) (lf 13355901063)) (node (lf 11745419427) (lf 878304192119652376) (lf 11745419427) (lf 11745419427)) (node (lf 680003) (lf 7084333445201925619756) (lf 680003) (lf 680003)) (node (lf 140752589652128) (lf 9932832788) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 117110136316053) (lf 141304224751841) (lf 990882084149559332) (lf 117110136316053)) (node (lf 7449468967) (lf 878300894926897196) (lf 7449468967) (lf 7449468967)) (node (lf 7315497029) (lf 8486529204579442917448) (lf 7315497029) (lf 7315497029)) (node (lf 66527500738601) (lf 120959567364166) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 51129237069845) (lf 3457325) (lf 8781650087062056714310) (lf 51129237069845)) (node (lf 12148056213) (lf 1135012668542779456) (lf 12148056213) (lf 12148056213)) (node (lf 103367511405016791359471638) (lf 2023504) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 69826572574767) (lf 6493974566855176880140) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 6509830175) (lf 3277149) (lf 6509830175) (lf 6509830175)) (node (lf 16980074669) (lf 7822122132363240767512) (lf 16980074669) (lf 16980074669)) (node (lf 139103322218715) (lf 12013207620) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389566517) (lf 8707601871202370748430) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1171471) (lf 2089087) (lf 1044919782925172762) (lf 1171471)) (node (lf 101716705222821) (lf 878304192388087836) (lf 101716705222821) (lf 101716705222821)) (node (lf 127008023044231) (lf 1008900882047959084) (lf 127008023044231) (lf 127008023044231)) (node (lf 107598678076773038304280644) (lf 127553684439066) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 10268893319) (lf 3383707) (lf 999895880608284720) (lf 10268893319)) (node (lf 1071961176664227982) (lf 878304193596047406) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7449862223) (lf 9150593983432754987092) (lf 7449862223) (lf 7449862223)) (node (lf 128108474212521) (lf 15838576728) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10537361549) (lf 3391803) (lf 1153043558988234832) (lf 10537361549)) (node (lf 1564851) (lf 1144024264971190339) (lf 1564851) (lf 1564851)) (node (lf 66526426882073) (lf 17181335680) (lf 66526426882073) (lf 66526426882073)) (node (lf 70926084202605) (lf 792710505600253964) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 123708011454623) (lf 3424615) (lf 123708011454623) (lf 123708011454623)) (node (lf 1135009372759752860) (lf 9150539907251877609496) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 105784551419033653416149022) (lf 135805658841168) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 974951) (lf 8191246159524894654478) (lf 974951) (lf 974951))))) (node (node (node (node (lf 1335431) (lf 1153058410315186360) (lf 8781370836397368541204) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 3424627) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325151) (lf 8412616103305648078876) (lf 17114325151) (lf 17114325151)) (node (lf 53332690051161) (lf 120955675049996) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 1225005489071439884) (lf 70927023841401) (lf 990879885126303776) (lf 1225005489071439884)) (node (lf 3288702989) (lf 900827138461597726) (lf 3288702989) (lf 3288702989)) (node (lf 15570903238) (lf 8412616123096857378880) (lf 15570903238) (lf 15570903238)) (node (lf 131407277777123) (lf 11006574628) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 828750302635278484) (lf 3408153) (lf 8781695110963702595632) (lf 828750302635278484)) (node (lf 7583834161) (lf 1026927929504596020) (lf 7583834161) (lf 7583834161)) (node (lf 14698586323) (lf 9372081032898448162936) (lf 14698586323) (lf 14698586323)) (node (lf 1941613) (lf 6051171644292049518604) (lf 1941613) (lf 1941613))) (node (node (lf 86440483642843358226989070) (lf 3293511) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 8120639513) (lf 123154631360608) (lf 8120639513) (lf 8120639513)) (node (lf 6107586587) (lf 135799216144398) (lf 6107586587) (lf 6107586587)) (node (lf 111225344864161882050265136) (lf 8191345237617185357836) (lf 111225344864161882050265136) (lf 111225344864161882050265136)))) (node (node (node (lf 10000375941) (lf 9372081034554964132026) (lf 1044916484390289428) (lf 10000375941)) (node (lf 8412526037914533249156) (lf 3359103) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953526433) (lf 7896107275837910876200) (lf 12953526433) (lf 12953526433)) (node (lf 70925010280529) (lf 122055320911886) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 46731190542357) (lf 70926621089889) (lf 9445723845626832846880) (lf 46731190542357)) (node (lf 11611185293) (lf 900827139132686376) (lf 11611185293) (lf 11611185293)) (node (lf 1794243) (lf 954873079682203720) (lf 1794243) (lf 1794243)) (node (lf 57731273498697) (lf 140749300564016) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 87421711769747) (lf 3326245) (lf 1044956066809086020) (lf 87421711769747)) (node (lf 1532083) (lf 900827140743299136) (lf 1532083) (lf 1532083)) (node (lf 102762974726248130400632852) (lf 12013830180) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 130307497500845) (lf 9445399575458545303564) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7010483411371519295630) (lf 3539285) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819325083) (lf 126456924340326) (lf 12819325083) (lf 12819325083)) (node (lf 53332555816989) (lf 135800692441124) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056371) (lf 6051252710184853962766) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1269899) (lf 16980599005) (lf 8117288053041151606810) (lf 1269899)) (node (lf 15503515783) (lf 1008913529116033048) (lf 15503515783) (lf 15503515783)) (node (lf 55531042054213) (lf 864785693971841068) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007331) (lf 129752305074196) (lf 15504007331) (lf 15504007331))) (node (node (lf 7822122132367603810436) (lf 1157564759124410592) (lf 90165859713060) (lf 7822122132367603810436)) (node (lf 97318524477583) (lf 963877534184423468) (lf 97318524477583) (lf 97318524477583)) (node (lf 7315496973) (lf 1035937872975020104) (lf 7315496973) (lf 7315496973)) (node (lf 62129453998121) (lf 130855172161606) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 51129505521677) (lf 3391797) (lf 122052099637328) (lf 51129505521677)) (node (lf 516153) (lf 954873085252239432) (lf 516153) (lf 516153)) (node (lf 1108007568553951430) (lf 14765416540) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 110620845065368920025317422) (lf 8117288045344570212364) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 6509830173) (lf 3211615) (lf 6509830173) (lf 6509830173)) (node (lf 16980123829) (lf 8412490000317058220056) (lf 16980123829) (lf 16980123829)) (node (lf 139103322218653) (lf 135805256138820) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980582645) (lf 792711605648752654) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 9961593105864873598982) (lf 115457138711701987074490430) (lf 1062934181703188506) (lf 9961593105864873598982)) (node (lf 828759099802173604) (lf 954870333855924252) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 8486466157489704943750) (lf 864786793483468846) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130307497681061) (lf 90170691190816) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 10671546503) (lf 3260685) (lf 1153018270220582960) (lf 10671546503)) (node (lf 62125695688749) (lf 963877534318641198) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040714439) (lf 1144031961552912470) (lf 16040714439) (lf 16040714439)) (node (lf 1049465172316979368) (lf 127558113624156) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10805813397) (lf 3408193) (lf 1071986461069115472) (lf 10805813397)) (node (lf 1564823) (lf 1026937272601968724) (lf 1564823) (lf 1564823)) (node (lf 48933972287513) (lf 806225706555179020) (lf 48933972287513) (lf 48933972287513)) (node (lf 62129856913489) (lf 76971183210508) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 864779649745649816) (lf 3195245) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 4362592303) (lf 7379454319987958022172) (lf 4362592303) (lf 4362592303)) (node (lf 140202833862875) (lf 1112519964609069148) (lf 140202833862875) (lf 140202833862875)) (node (lf 2023655) (lf 1062927584633421838) (lf 2023655) (lf 2023655)))))))
set_option maxRecDepth 524288 in
private def p42831 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfcc11487f106b94b2632485e6935726ac25552c7931a26ba40dc7fb10354b1602e928c8a9f1fec2a7481f8ff6207a95bd2b700ba3f0402d8f57011e4242961ca3713fd47463fd91d0a4c7498c1a652c18766474295fc05f00ba104408081be97f3009c0128013003612f407c8bf8a57b1d0416343bd867204b41de52bb86720ef295cc05f00ba0dcc1b781be956308b41634a9987fa100c54c8967156128fe5208a3ea56f016c02e92b71e4202647ee52b78116024c7bb52b58ff60ec440c52b38b3a067409d52b186fe113a957c0a70275263651b898ca55b04ec8de88f88a9f1be42a752ab8a3a158a954c90312f62652953c9dd146a26b28dad1b5130f261c4c48a3c92c328b44b052a581820d324baca4112e94a8e20d82eca543385c0478e34a53f0564806529d82b2399294dc2550d654a664bf8426a51b103c9465297a0323ccc0a8900ca52b19ec3e35293a4ea0d3292ec7fb24b94a461f68744a4bb0ec492e4a1b94360d32946c251064e0bb293bc7fb0dea20625cfc7fb24b92d4e3f9839324ed2d3e20e876c968b2d145cf8bc711862d3a5a2cb53251a22fc5a2528d9182230c5cf52878fe61f3c8d9880d13834a344e0496788324a1a47ac8f512cd0d3619b834ca51f1ff44178892a4df02e402f805b24de017c02d815b029e05747a6528d9482289a93ec39d0fe649f24a3ca19128d4a2e02f805d2513181c0e0528780be4a1619f883b07894a0e4c08a2b945a28aa16ec07b05b94a0608c88f3146149fe0608e4ca4fb09b4406927b928e28645175279873a1fcc19b87d1042649de406834b24eb257c51441c58132494a0e0c1c106fe0712937d26f02c23d060ab8f40a497107c925527391ea261a938c08f1ca949be02f805b1ebe406c0aa905e924328b4490524b80be0174080924a93f328644fc526d8ff61f849328371103149ae3fd87e5074e206250dd2670229247e51d891e91ef23dc50d87a6a4d348c448e526792be247a932c65b0d65498e4bf895f9476257a930c83b112d25a647b896906d5497e4c08945945a25124f9ca4113e5270e4e191b2a4bb1f7c40c4a179432285a92dc15f201549663df8388a4af20bc3e352558fde4912929c08f1c5d49464be842697a71ff420e889711321efc170838897473ac45adceaf09063ab25a9cb53118a2e8a5abcb57117622845ad4b5796ae22bc5e9524f820a0e22491c15902a2406a479c8f31245493674e84831d31492e30781c8a4930cfc3fe883b0f8d490e92192490906017471b82db1dbd492602e92479c6a0b6c7674ad595aa08541098b1c95ab2b8c10b8ad4a48b0cf41ae524380ba3bb416d8e38a48343ec42390f4a47b016c91e923f85460a947bd523d80b63d9e86782a71ecd48e61ed823ea46f017402d9237247a026c91c523d80ba016c719923b811e385291cc0951c1548de02e805b1c7248d670d808d1d6148ce4f98a41128148c652089c0a45720bc44a42f385e648ac1528e24a45f023c71b522d80b648a4915c2a305e548a670d8e1709063862179c05b1c260a9c75342f185e20df41795227a446031a912c20b04c1488e4c88919941a2462910c51d0a95487e2d58144a43b200407c851d0ac12fee3fd87e117f547e63fd921c8d271fec8fc468d8ffe096432f86b082531a343d68692824304a41b98120a37f12ac03491bf134148761d887e31039486e6568d071182342a90cc3af024e0e0c1424d19995e34644528d1aa42f1fb4344521591aa104c44b5213875e0a1a908c127024a483e0be805b007e01ba906c3ab03e6049a21cc44908720e224fdc9930dca23be47789faa417016c16184e5008201c2904ca01131f28944c7520789c600fc0c5806e93930eb440f4959931a28dc4e442dd85ba0dac4ac8a2d12d911f622c847ca40b1fec2a7c3b1103d151e2a387af0a9d480e3d587bd0a89480615a8070a3ff0ebc5fec0f9024d0a2612a86b485070a0c1b8828897f70ec440e4bf981ea03cc30984c5005d2fde5fc8bf717f615a45fe51fd81ae152a8fdc3b3103d47e61d9881c97f32fc45fc856d17e52fc62b8857b17e147de02e8084a3eb097432d86b0a3e71f8440b51f18202183c20f85610f7a225a8f7c78b23d547b651a894aa3d7135c3358730a3d323fc8f3ca0d13ad4796229867308c9478e22984d70ce600f423251e18fce1f1a4a9c8ef12a5477e38984c8a3bb00f42298465043e476e4c9893d93c624f28ecc5ad0f8d475e43687c6929b28dc4a651bba37625328eac5b10991474e38882d1052547463ef881aa39f00f4132866f043947361d5844ea39715544e1c7a7138628ec50e4997946a265a8e4c77b0e61471e3868730a38b0dac4ae8a4112d1470e016801f0d4a11f28e0c94b237f28d447c51b1883e20bc8d84905946a24128deca35124946ee51b8906a373280c4f18900a36f087447e893b944a24ea1b3c66d0e610d8e1b18367085546d62e287d5109946ce28b8554a3631ff430388cd112d46be2818770a35b1ffc12a838890ff1d5c457887ea357141c04451a9844a08cc01751a7875e469607c8124a3471ff43b391a184ba1ada8cfc6bb0d7e33928cec2550d61466e35d86590cf146661c6833704320d2a8cbc0f90ac1465613e82750711464e02b847ea3230e34214422b8cb21a6a110c221045600ba403c7f3100d2f8e1c6839717c5) (q (ReplayFast.packedGroup 6 0x4f2982c69708e1267e507899ea5e702b40a252ed85ce47da96bd19506654ab60d68388a50f13fc9795201823604741c451fd89fe11ea8d9c67d0d3e19828cfc2e70a0e021a8c8c50100aa02228a6c70d059e0a525f8c6a508f92d4e28080550105292e13c833493f7114c4fd4a4180664ab251dc7d116a528e62b6928690ff100c43f4a378a064bb251ac507263d28b62819316944b1fdc96b4a23853a48fa491c155124528863f891fc943f016c9004a1d8b0e2fc2115c7f704551a763fb869c8d371fdc34d446388a6118a233c45308cd1186229846088cb114c23245558ff2155250cc7f92365202e3f9880a901f1fcc40748098fe62022406c7f31019155e3fc855690fb1fd443e487b8fea21ea236c45508d911c622a8470941b1af48cf4349866e0d221a5c33706950d3e19b834e88df11542374a0787fa46424f6c1692609279e4c4914c93771414997498989d226ea4bcc98912f125264c48948934f28b44d3496b945a25aa4bdca2d13d9003e4bd800e92ab25ec4aa493f92f624fa496c97b1259246e4bd891a921b25ec486451b946e146a4d0ca37134126964f389a4938b279c4e249bd93ce26f2498c9e71261244e4f3891293df28644f749579432255a488ca19122127ae51d8a1c93c728ec51c49dd947627aa4bbca3b12ed24be51d892e9267290449949cf93c6292a4e5ca0d139523ae51288ea933728944cd496f946a25ba474ca3511d1273651a8a06937328d44ee47a794461e9a4d4ca210f4d269e50f87a68b47273c2d149a5939a168a28dc9b90a3512ae4d384aa9347269425549a1934612aa4b8c9a9095525be4d084aa86d725c41b5496d92de0daa4b5c96d06d523c64b5836a801f23c400748ed91da003a475c8eb001d23a6474800ea6cb017c02e81c0a697135c9a5536382d601bc2588144a5831fec96052cf88164b3a94dc7ff25354b4629292d0a4571ff49155277876249da936c6e724d949963ff9264a42b1ff490a521f80be487a8f8c7fd23e147ce3fd91f293931fec4e451f58ffe47d2144c7ff0511051e02f81468287017c0a1414980be05220a5c05f029511fe22c847e88f3116423c408180ba02028d5c05d2355022602e8088a32711648c948938ffa224a5f1c39917c50f1619f83c491371ff444d48958ffa22520a2c05f028914a622d852880e7016c039407580b601d2036c05b00d920763fd881c90331fec40c48178ff6205a44cc7fd113102de1a180b68d671ffc35951a18ffe468235bc7ff0d6d1abe3ff86aea3331f6c8cc519d8ffe4672358c7ff0d611ad63ff86b488f7116423d466188ba1982107c341041d470e27f91c281070174041407180b601c2037c05b00dd465e40091968abf20042af45679002159a2b0c8010ac115964008564810b141c04252f78f724bda54cc40115312fee37a8bfaa6c31d842fc8a0b13c328344f052ad82aa029c956806884c31ab4130535f8e1a47aa9aec389023a0d5406e535b89fe13229a2c5a926894c1602e9304a6b3154c255846f134628dc4cc535780ba069490f8201003a02c421b844701024d5616f8388941f278c507535390f21d8296ec5050b4a192496e535185921d7a9a7c43705ca0cca97fc05b09c64bfa9a6c7090ec148ce9198266a6971194121d2090e6108ee13d8388802f090c00b823a810b017402982e901094d261d083ab01b94d1e0da8388a68b169c3e3514da29a13c4279917492e70dac4c48972924f28dc49353438052038a9a0c7050e06196c35b533f89321bfa997c05d0b6206e499748fb946e23ea99ec45b09914c0e02f9302a6772d1c5ae88a916a9275e4eb8a0d13214cbe9978144a60b069498253259072225a4a5d325129547ee3fd91faa64318f42e849258f8e4c8422e84c8922b24940638a351229158e400856293ef28b44fb53398c92080299bc51d0f8d287650e87a6a66b00fc0b880ad01c94cce34a86fca663007c11e532f803a020a903c05b240d4cb604b8f98a65718dc2e749ff93fe28dc4d7520d81ea48328dcd1b900d14ca612882ee922f289448b5327924a4c9651a898aa6470dc417752c98b4a4b22955c80125554c8638d87190f8d4c7e0d892ec810f0174043531da5ca0e2440a88e6a2af0d541c4514d9376454427b914c937713b42759156923f247c4dd531b8c6a17327c4cf89011a3fca98cc02b09914bb632592eca62f224430b5315910e1dba989c45d0f8d4c4631185d0a61f1074177530da3da27f2481c97b120524de506893693a728dc4e9530b80ba4c040088082a613169430b530780be4c16056921ea60702b42d88144a603138c02e92ff830a01ba97ec8010ffa186a97dc4b1095a4be640087fd0c214bde1bc87c30d614bd625984ad25e71a943b649fb93f61192978c18704094bbe40987c69257283449552ed910e185a42cc85910ca1f1a975c4b3095a1a943b452e985660caa973d2d513b14b9621d844b07114b8e1a18341005d4b868dc87329407278c5018732a5bf18cc77952dd8362184a96dd2db25ba189c319918ca5bb4b6c8b8861f22ed4b6e314863f0c6a45a296cc1ab035e0e2296bc24904554b564f18a028c330ebc09346158c3212e430a52d38976130c30952d181fa1582930c7fd0832498244bc7fd112d4b3e41187f511421d5c43d52cd830e05fc2a452cb8f7a1eac2a5435d87ea) (ReplayFast.packedGroup 6 0x48543de919684af00bc9718257071153fe13694fda4be10ba418c83110661322a7dc3b3024d53e6205887aa9ef1af411554f59c1638cc04d8e38a9e7004400f8240a9e30bac0d78086a9df0b4414a54ed89c606142f154eb905e233443a54e98fa22032a73c82b257553963ea85cb10994f4e02a93d2a9c7208c43d54e18faa0e5c95254df914a100c21554dd8f561ebc300856106fe225aa6dc56d143153663d487b70a95535e2bd880aa9ab030408a54d389d6145495385f4a9a3100445b839910164a0c21554cf8e261d1aa66c82f112d4c462c89310a997169428184c8a993188428a51af910e46baa63c41f1135531631c87810a29530e38388410e8d16f62de872ca98305e403954bf8bc617ac2c78841297b25bc4fe8732943f010450f52d389764b4c308841f112952ee13394b9928e258aa59c267296619e2a5bc1b104054d5e0b79356a96b130c3a254b393ba250aa58c4c30bc552be0288438a95b20249418428a95700fc0c58074a5e705c497954a9830a503aa53c5ab02914e8628193a0a94b12ac8f385cca94705a40d492f2a9431fec37e53ff8e961d1441893fea93f09e415b8334a93b0a8c104806911d623f22b4c46f0ad215cc063549b8a0a06c40415499a7161644a1e549783620802a4ac8670c9a179c2618740a927113419a490d921a26daa48c96f1359523e0538597270d523615284d10f121c343368731291224fe49f8a04a91726b428a421d920223e449e899708e21b1c35d821ca913082410e5487933626c2a42c71305ce141c04293eb0e895206a4092eca9071414309548180a651eaa3fc1b1233d51f64d88514a76706c49d9547ba33e0b9c96c844704ee0caaa3cc6470bcd51de2d881c6a3cb135c8f25475920e263423154738e261dbaa38ca090ebd4c0e0dc9302a65f4cbc4b8546fa7e217daa36c2ab0e124e0ca1d54578e1a26ac496895528ad476e8ed821ca3df0a848f753ef89e64fbaa35d35528d306ec04154678cb61f1aa2bd457027551962828082a8c700f43398466a8c31c344b7545f807e05c4037545d8e1a2682a2dc70d05420a4aa2cc70d0525515e0058292a8ab138c0bc806ea8a7135429c93c713ae4ec2a28c847289f18f42ea544d872620229a5c66b2695512e4a58464a893135c23154478bce178c3f488310f8d51160539424a88720ec20c8894a78f00ec9e3544193c6212aa1fc2bd00e150f68f384aa8ad315e42b4846ea65714c4995543b8ce625628e4c1010ac9256638491c88b17118c4ac858aa873165ca128625237a4e028f7c70d23dd50de2ce943589ee25ba9aac08326aa47daa0bc535282e488c2315433a80601a2a18c91b13b550be2a09400a85b06ec0de8388a6ab106c9aa542b8326020a9d8c625276150a60ba80ad0291087e2ac8528814b029400580e5068a087aa13c227005d50960cb859d0275508e3888292a843141c041541f80a2014c1c4530589e64c129a3c1b7268d48ce12492331449507600f823e938f25a44a0826c92e725cc4e3541188b25042a0bc535282d506e02c8388a833029c0635417821e031aa0ac4e110da150c2f451d58e26017c8ea4bf189fe2fc2a09c4e50586010403a54118e264d6aa07c4e5057a01ca9f3c7e527cd50362a99406a81703743f880dea81319342f352ed8a0e4bb2a03c4f30d2e11b2a02c73d0669500e9548464a8031c5c9ffc7150f8d4ff63a384c91082163c2e952b3814e055495953fb933627529fcc55308dd4fde15193778e2208249bb51d789c213242f3871723ad4fd69a287c70e2e13229f9c66308c94fc64d089dea7df1c444d053ed8d621f042b053ab89e64eaa9f5d2650ed94fa63899286a7cf0e9c40d53e5805208f2073c55108dd0386073801501c14f8e0d28088a7c316cc3e353dfa33e0b9c04281af03564b648ca844706654f764fa89dd0cf14f6e2708741267b21b442d9345267a1f1a9ecc1a526f54f5e388896ea55f055495753d58e260adc3a253c789aa4f1a9e9c50123ed4f4629a8462a79f121c9e453cd90c21f1a9e5c4e110ce1d029e4c66f08c94f1e29c8462a78b239c472882f11354f0e20c883b11354a563409294a783196c35853bf895a12ec3a253bd810601441c453bb8a3a15829dcc92b09554ede3318744a76b1c4c3a253b38a0a185a9d8c5910b9d4e2e2c8938aa75f4eb423153ab8cde121c9d553ad932e262a9d5c4650d2e262c4cb8470a7531a0c3a253a78bee27844ce5393a7264e7a975c88725d54e9602082b500d94e8e29080b6801f003c4ca537d946e221c9be53a1910e1842476d2d511d94e7e053815702754e7633980a709ae114c3868209095626ac4d1892b127e263c09d821f0186119a9cdc0fb01fe00ba9ccc54b0bd146ee03f91bb05254e5e0c284e300e54e5601f806ca7274c9c9b6539184120a4a9c7c6a508f14e364c5859712dd4e2e30f85cea3ab140c8ea538989b6211c3c78732a70f1c341049385801e26aa9c1c96f13f94dfe9bf8292a70327442e7537f92aa26aa4d3c87d134e29129bec4c30ed146ce10691b2a6f705a497953798f7a158a9bbc2db05254dd6105802ea6e71134199537182c200cc034536f8b6228da9b6c53908cd4dae32d868aa6d3221c4715367a4e610b29aec04326b94cbe507875e801b46f42cb800d02754c7e29585ce801b00344b75317814e))) (q (ReplayFast.packedGroup 6 0xf145995647904e4aeab22c41d113121f6452882310f90bce571805b004a004c11e82f2ac8710541e2523d80b648f41638ae2a58b0c2c18f831d2589590601280132c7f4f9c902823eac7b0bf4189830f258b2c0c5a492c5158958ee4be8a3f10f5523e01c948eac732924939842eac6f58b419a563590d6179ab19c38305ed58c6415887cac5f1fc4910562d87461fbc118924480971f94b1540498092012c4b554fd872a53f4133562b874e2072b14c3e90bd1589e4348746a70b28fc4a0428f8f7a2252146c28d051e4e12b12c8730e8d588e153962189be01a2856c05b00ba3f147ae808f2159587e4c789a2ac3b016c02e8e1d1dc6586e0478e3aac33116422d9588ac2f232c8e85363834a05ac9b1806f003a12b404156158fc61a4ab09c88b0366185ab08c18f0bcd583e0c795feac1b08248e9560b90e21f1ab04c055005d581e43595c8ac0b179c2f184c910e2217c2a09312ac070d4413d8238abff0104aff560180820afc03855ff857e01d2a77c71129dd57f6280805516a611ec0c995fb8aa217da985c50503624c2aafcc51d01c557de04e90a28ec701544da8763141e12a43ae553d899e54f2afac55108fd57ce0269304abe3130401755ef85ce4f4aa48d4910a2957b6073861aabd702b49bd85b3243e502ea05854501bd57a601f9510994722c4651533180224cc2af3ca0f0ec1579600f868d08f9578e3af8a1192aa2842af0c21721b1577e32d86aeabbb022c7f755db92a64fdaaecc879100a33aaaebc1070c3a080a978c44125e157564a98296aa23060ca8855d38162068c0a255d1830601b2ae7c3570471573602a8bf0ab9705cc98155c982fe11141fc55938e22564aae3c6870cfe1f1a9b0c08323ee064c16493608ec714044da89ad141e26e42fc85f503261544044847f05921a543b155c583e22d4aa5ac4b12969570e27684cd278e4b1ca6255c18126390aadfc3a501ae0492adec04306ae08fc01483412b77082c9ae55b98a0e0b9c3b6531980be16d41e1931890271f8c40991d10bc156de34184e505864ed28f2c3590f8d477601e91e51326254c96a867309ae0824152870d23ba544c39a8345076e21041fb55b589ca0b14039413b8b2e054c09d55b393fe1cc2ad8c4d9006e118aad7c4632b5b275c2e655ab881e0bbaad4c0830406014402992e4ab4f04042b055a58d061d0aad1c1a516a556862d88559016a14a2acfc2a32a7f54fc034559d83622d4aacdc98f08c156664348742ab2f10f413b8334ab2b180c5f454d587225352a0dc3931015015e02b941aab2721e43ae559189e611ba9a1c04326860902ac7c2672b1749ec406453f8a2e14fa8b1c6d724f944ee89d8eeb091e3b3289dd1632b1644ea9adc45926b5563602a850108f54e3e27f938eab17123c77b558981f2158aac3c9dd14514c6698c8148a83b0044a0e5585a4ea0d3aac1c04301c65606014823eaa5b13d4a96557f90e621c4344557d831a0382abdc5810f9e202aabcc5db0fd221d2abbc607083e2262aa7c7f3073e03b44b54c45aa9e31243618c44aaeb0adca6755738d4a1db417680550ac211fa6c2c33f067a3612ab8d57118ee144463255718a1e144c6355559830e0fd27f3c0f11471367e06b8fe68e6f395477595591cdd03ce07b80f3005d1cbe39784a30e6d35f66cf8d7d012a363a6cfc08d0136367aab7cd6909223522ab6cc331d8555ae0c3886b0bc936160c3844510d60fca6bdcd7b1b0953d626b866b092211927dacf3d011e3ed26cbd4f524763ac26c2cdc91b2e023c6c24d7b9af6023404d8d9c9af7363404a8d7a9e473dfc04a8f22aad324f44808068aacf19ec9a2556581fa00baab1d4f5246b48ec91a55618d5611faaafc7ff0ffa1dca7f3c7f124893dee7f38f7b1e5202547cb4fe7aabe44440478fe6aabf026c0468ffeaabb38d404a8eacaab7556c7ca84cd1f09556e26c84d322651e9e47a87a6aab3137c5205557809a13d403f523b812a48eaaaac08d1fd5554e27586270a29313601d951698873134621544d8fa25132aa8ca2b1429553e36e86c719c1314e36286db0dbe314aaa6c4c30972552e3ff87fd0ed133f602b847c99ef010c06e4cf181560372677c4891de9324e6198c93091a3b8a649ced31867122c24a8ed497ef324c611812d186528765fb8a1d19de15cc2b78cf699df33c42be8cfc943b160450e857719dd313e3749264989b3134aa586df0da2313aaa5cc4d18aa1b646894c4d8db61b8436a8c4c9887310caa58cd90dae3392aa5c6d30dba336a621cc4718921b3c62155498e1213b44b755478e4225baaa2c1930aa217eaaa1c2ad0ef61ccaaa0c1590b2e04eaa9fd1e90b9d54f62c884eb134117ae02684708bcb179425885ea8bab479c2ea553b831e54e615c8072aa6f26e44c55535875e0a12970c4df25c201a2a99c441066154c60b7921eaa5f154ca96c04d08dd54ae0c1940ea73f165c9cf55298a664e2a2e9c9d70ba5549e49689daaa4b23e40345523823a111c102552188c6275c2e7551f90f230aaa8ec5152a3751744d7551986e20492a8bc4cd08c554561a980dcaa271c3414b5511857201b2a87d46113a150fe272943eaa1b2264449836f0f56206a3a5c7cd100d1d0e3a184b30e95542e2418ee2aa13097435855078dc2162493e5505905e540e3009214aa0316c40a351978c02) (q (ReplayFast.packedGroup 6 0xd343e887d717662edc1d99616824f02e4090411382262ccc02f805b1056539c0968a8507da2edc3eb88a5069a213405c85b90321044e4b383d707aa2eec5db8a850fae208c452834d109a16e493740eb80c60bcc0748b4900be01740ec80eb1666259c20b8bbb037e100c07a804881d7018c17980e91692076495c83fd009202ee07a81268093016c1798025002608fc58e8337158a03a45a4839506322934011805d14c2078c70884271cfe34e47488e2f09be00d44c08049124202ec0898e4b01d603740a6949c817700d405e80bb293907669b285ed158a0e5418c805f00ba58741f483cf07ce2edc5998a8507fa0774213897d147e21f45dd928b2496107c5cc8b8d037e15cc07a8a6081d32b1401280132472017c02d805d058e0c941ed83c908660f845818b1d16662a14123840501d22a9403d81cd025a3eda074c38f066e017c02e92bf037e2e3407480f50ff225a4530891d03b202f4089424d854a3d8a051c05b00ba09347aa8f1f0126028a126c05d033e022c1538fd6833f0a9c8454063833e09345d9806307620bca031c24d1766067c57192372c3a018c5cc801b097a1104285828d04f21be43778b6308fa48b2146c335246d09360318b99246e067cb0e858714c215c45c6857b16fe03e4adf8b1d0fa20e4c17c81cb08822d244618431130225841a5834d15aa02e48d38ac4833f48dc17c961d00c62e640e5819f08822d241268bb30b06161c2b8857b0732230c5b18a61171a2dfc21880f90a3a158c4c095bf08e628ac58e8bab289a1b0c5d7424da46e1104b0e8b99098e006c25e835d0766142c12683230df21bbc5818b6308fa1db4921424d9732587491b844106ba0ecc2858b4905f22b141468395049a2c72285c81d0fc62dfc250857916c50d765cc8a61040a15cc2be8b8d16fe14743f192cc851b48dc2208b491732131425a83b3051a474440d8813176e1f8c45e8b7f0b8a3c12146c3b30d7211045a48ac5072a0be45cc81cb00ba22742188baf066626044c1851312c2285c3d0874d051a08041f6817f11c6049420e9632851b1d341d9805d01ea106c09282f7017209741a68bab0fae1d4c5db9617177509365a48b9903960fa41e783e727ce0e9c5db8b33040a22746cf8827086246d45bf419f856648da0b2c70d041223b439841358b0e04ce3e8941a8147016c7b582a51f2d018e0318441246d019e3ef881680c72d2403181cb175e019c05181f503f22a9454c8a8502662c0c191923682672d2418f805f00ba01ec03e8b33025a38b203ecb4912ce0f5c03e8b5726ce2922051c06700c62d245d7831f00b601746cb832316062d241ff8a61072e0c7c0e5842712fa28fc03e8b33025e2eec0998bb7104e22ec0998bb703962d241ff8a61072e109c4bf89e3130624444c0892114562584131805d026a07c41f38aa5163a01ec3eb834b013e390c0518e47006a5234468944d176504d65db8b4914c20e5c0e58a8503fe0fcca72924b067a0e8c5bf8b8d06ba03bc05c811282670fb48d881fe825f1d5c457882b29f101f64b383d717764b3c5db406796922ebc031829b03962b1491b83950666019c53082b300fa2ccc4b383d707aa0f3c5dd8bb7150a2c74a6f80bd0fae498a03ec2c9072a0c7c0e5805f00b6017419c83fd084e260403e8e0f1c3638946928e0b1c261e34285870d0092082471491bb0c960674710407d872a0c7c1fe8427130624444be8a3f13020b24526805d00fa0eec0978e4301461e343c4877929fe391443d824917761d9c5d5412f8672023c7758d551d3a0124104803528b2253c4a988eb120204bcb11407d80be0174716808f1cdd019e5a4806303ea07e45528a99150a2d241ca831f0396109c4c0897d12fe251451f893313c601f40338133025a0564599896707ae0f3c5dd8bb716ae2c7441187d7109904ce02f805d033e3ef47dd83690f1209b2033c05f011e019c737407d872a0c7c02d842712fe24bc4c1891112fa28fc02f809f00ce3d2c0b18165017216e4299854716fd019e096819d1666259c1eb8bbb10fa2eda031c2f3246e110491b83312c962d2454c8aa5175e2b8cb1e81cb00ba09440318bbb115e019c5d5807d05ee1d34b24838d07320e5c58e8bb314c21bbc3f2869280fb58f40e5837f082a2ccc216897d12ea28fca739631025a17b42f98a85171a07e42b2856114c211cc28e8b6316fe15fcb0e4067975e2eec45784c7097a017434a87530ed20bdc20a8b33105658ec21640639692017420e82f70ece2eac031838d07322c745d988d127cd018e5718b4912ce2ccc54c8aa5175e58f430e81cb149a017c02d842712fa25fc4ba892f00c629840fc8a8500ca04b47a5816302ca3d447a492bb0a661c3426d87290a161654a52406383962d244b38b33153258f4213898114561fdc19c8aa5149a041c07681ff12d609340318729176e177ca7587df0fd22ecc5bf88c12af5018e4c1895712fa24cc099806300ce072c02f805d030e05fc09a8fff22da412c83f807d0b2e029c146413580c6019c02d805d011e142c7da819f0342029c2ce828c8267017c02d805d1e523d441588f9702fe01f409981350a1a3cf401c828cac972ebc571963d039601740fb81f503e22d245308397246e0cc4128841b05ee1d34b248bbb12ce46c41fa564980be100c457842f12fa28fc43d88211056) (ReplayFast.packedGroup 6 0x1384ae7c8730bd126de4aa89b6ab2714140d88086aaf700640168238aad7193c10055618ac6186aaa4c351002d550e1f8953b82da0f12a97c7ab0f761a3a9ded2d9277903fe17385070e2656e4976876f065e0cc404380ff083e0ea48d65515900204041c4550b87e205041fc54ff90d25332a50c7ff294153ee0bf920103fd527e341949f04f21d0c1ef8016a9e31a94adc54e9936a1452a73c4e110e6061c964535389ee4d4a68bc6970efa21e468b54df8fce1a3aa6bc43d0669534629a8c4ca98b0d5c00b523981fa48e2499c03d126552ae0b495eaa93b00d4a4e539380764e4aa0bc03b282d17ce94785f288671f4c219407d916e01f2a51c4f72b25525626f9542a8c71344aa4545389c25252a22c7cb29a150ee27694c4a75700f49d5543982a650e29bec50326f90cee01d833a9e53135c7944b7f89aa2dfa43ec39310f950ae8f99640a837192cb09541989ea54ba677c48b19dd314e242950a988b314c62253cf8f9e535a9d4c03d279d3f5e15b93a88a37135c7eb445788ae146a8a6c2a122994db601d936c94770cdc51d4f4b89ca3d2a25ec6bb0979018e1c980628bd713d42f5540b89fe55829fcc64d2ad54e2e271953aa6eb135ca315371872653a29b7c0f929f54d9e20494e6a6cb141ca78534b89ba4dc2995c1a926dd28963608a248487135c1218464a627138ca55530789c6583a981c8d72581367e1d28d9ea55703e495551b38e3246ca968c80125a149de3f09276a59f12ec3a352cd94121d82962c711052d4afe2709624a577110419a52b9890e4c1295bd2c708c94abe2d5816f0bcd4a2e20782f4a4df21cc7e541a3834607fa925c5910bed490e4cc9304a47b0a8c9bf523981f2156ca05522d8a621214ad852198fde1a225a7cb4f0ed1476e34087c6a36b196c375919ca34f4804a8a51578c92178a856c0432b9d0cee19d83370a720322830c175260d3f5e155943a9f9716ac0bd85e89f7b1334276877f279e3eee96385149f6f0574a294fb582da0efc0d381429ec706a47b14da19bf636540478da09ec716c47b0c16d02893d2e162807092534abc29a8929131e56c2794c53528c53c7e20d82ee9b731a0c11e4d978766206a5fcc9af0a292eee2cb8bb789aa4caa5d9c5330b9d2ebe24191e29757051425c8082973324ec4a74b8d89ee4cba5bfc53127152d8e023861896af465419a4b499026455a599d3e70e092c762c885d09607116c9894ae3808e50aa56ac14f28892b161618748954b05c49814a99829e5062542c7e3102d298622a859109e225ba526c76d0ed6107c38d89678c0e225a49cc5b1294524ce8ed8464923b00fc03a49118a3a157a476c591286923ae229934a90ff1c243ba87308ee313f428186ae8bb317642a3476b8ee212ec3b5487d80c649d4a26481d815a050a409c45900b24dd230cc4f127f117ce44c926108260fd22bcc827109914363e988270e4a212a285c7db06990b563e982d4897b092c3aa822a88671cac425435d8f9a1b5c179c39d10110b56395882710950a361cf957a83b30e7436e880e833f1d3443d41278f96202a089c101039103a6077811481770f1420a832c8153091c13340a38fae0d3203ec3990f96209c215898710950096012923680c71f441a5404991b20eb48e84025804a0aec25a84c70e8a0096031804901462d2401281d503c62a9453080f50c31009605482f900fa018c02480e9163a028c5a4838d004a0c8c0898b03175e2a941ff936503b217b45dd87f5115e58e443f402580b60094009824101763d52089c05d06462c0c03d82b31f7d02ee012801315c609040cf40a980c64adc9628bae80fb018c02480a31692016c108807d058e48f41898ae280fb018c02480a3169202a413e807d03aa078c55280bb14c101f6031804901d22c740518b49071a0be40898ae306462c0c1ff8baf00ba01f42138b3312fa28fc0978bbb03b22a94075c07b1c5d02a617c821100c601240748b1d01462d241c6833704c6017c02e811315c60c8c5818baf07fe02a4075807d084e2ccc4be8a3f024e04bc26f803517760764552807b1f6e5224096956883b3017c02e93652496107c9458b8d037e2e645fc90ad0ae62982093c05b1ec21e247ad40eb83c6486453040a980b601740548f291ec6024c7cb40a987fe098c526805f00ba00d40758db91f9641842139489041201e416a8981127225ac05488e881d7017404c808b1ffd028e0748025002603ac57182410146044e15182a500b63892075c329246d03a60748b49078e2ccc02e928d16060f6c1458ae281d30e8cb0e805b01d203ac542811315c608a41f483cf058e2edc59982f906460ff44138b03175e22ec216897d12fe25d451f89e325764b3ca72812d17762dfc552924b1b3e4a2c5c68a610ae62e62089c0eb150a0e8c074805b00ca3842075c3a301d258741f383d107d62b8c5998bb72c7a03ac1ad80d301b229845bf85810afe2ecc5b186f92c5503ae41383fd00be016c0c885b9024229841cb842712fe278c5d787291176213a074c1d503c607745528a61150a03d406981228093018c56282f301d22d2418c839501d62a9454c81d500920fa45db83cf07ce109c5998a8512fa209c09689752575012603182f301d22d240758aa503aa2a64562839506322c740248427130225f44bf896112ea278c0898bbb024e)))) (q (q (ReplayFast.packedGroup 6 0x264c4c792d513621cb428a88410c3a5842ba3c4ed0ef21334229863b0a2a26bc4d6898d2e224f1c7348aa51c9d5d160c58bfca5e7432c29890c8a3575cf463a91ab25e63a5c8f1899312a64e86b7b93d2a5e701547408507099a3accb9d86410aa25d128d5cc751d025cf42668eaf09d24bcc74b91e3131646ac75b862f27423ad49038e4f1d665d0e2a99700a7431c3453051aba3c6263c4d8899312a6262c26684531d66190428a878d1d7e4e8475a870d054a0824b72896f2a260b242c78597076e46ac73452f39d023abc27484cd25e63acc24c86410a2a1e3475f97431d6e154cba2d7012e06393aba1ceb31d024e8475a85312e063acc7408e4f0a8e04840878be6a743169490386472742393cba0c5512e015cfe9e3853902ba17562ea8990a5e71c340208eaf09d2133422989af131a5174b9f8eb71d6653449798e4eae7f26b44d7953d2c9a3ad4a2a8e68a5e7163c9838eb50b2e4bcc734573d98ea3aeab9dc47b08fe1a9425057398d5a11fab9bc4a108f92ff696880e501be0e945fe57358e1a0a8439955838a56560a63ac4cd013a3a4463a96e11cfd31d69838e91054231d4725970380825c0a63ace8b0f2202e429c82bf0a8e31d2b99c6211d1951e62d29478ae631a9423f572f8e121cca391c4a9131a274c23087230b995cb6446883eae53010415f9728ae5700a4072572983120d5c072972780520902979c1b925e54f7632c93dd0d355c9670a809d1c215c8e0c6835708c6119429586632afa03941d79580ae43135cb7090e6ae3f1c243bd9704ae3b116424b56dfadbe478ab84c2092e115c6e33996c0ada71e2cb69571983722d4ab54c59d27e25aa2b80c10f2e015c5e053814f282d5c561f3823eae27000c8de813aadd71e2cb7557118b2e518ab87c193264d5c3631985972d735ae428a570b8e125c12397c99325aa1cbab63c70d2d8e090c4fe800523da516ab84c67312655c1e33996daa4f749ec4045705807a19cc1558242ae070afcb7d5701807614d42c556ffa9a24f1c8c356fd807a4f22b7dc18900d95be632385e49387013c4e156f785925b92b7ac17302915bce15096c723a6198c10396f186ae08fab77c0f507115bb6b2789aca60b265c98256eb85925b4ab74d1e32dcf264c4a996e58e1a0a949c856d38cd61c3415096d3000a090ab71d2c723c55b868f1803d2dbf19ccb6ed6c113255b6e3848242adb31e243bc911eadaf554c96394d0adab1e143cb918eada747bc986945aada314ac23056cf89d618bc28a56cd882a0bbab65c029047155f61ab957c85d70bac8c84b4980ba05d483080ad01ca06d40db8b48acff1404b3f56c185564b5438696c12d8d55a628281b92ad2052ab64ce9d0a363bb2b63c2a1238d5b064a9893d29120c149c856938b2e5b02854d693215258a66298ed2927f1c34a44893f0e6952f6384877b29794cd699a817109c616acb149312ad8b0edcb61c2bf06ae06241fb56c182a6173ab5fd4551dc95af62ce93b8ad771674a3656ab85561c34b55546d88a651b29c0ca610b2218940ae853927015ae6a3189acad6f0d4411c423b84e608eab55d6ab2d395ad604e8eaead6705e4881c5ab0bd142a6241848f2d26440c04e90a8ad631c24b5356af8d4e4892b56c53126e95aae9869390ad53065c2ce85f6ad4f16749dc8ad4ad4b13dc38484d708a63a74737851b2c9a27f24bbc97711e14ec60ae93b0ad4702b40b98cf6ad430afcaa4569b8b22057425591e7276314e49d8546f8b221894a375693ad365a4ab4fc50100aa11f43548f1ead3b19cc1558730ad371404240805508fa1aa4ae68f1f96a63c7c9e9569985924f4ab4ad6952d2f3ba42438ed2ad2b12442418edaad2759242489693013a3ae2b49ce8709223a3aa78ce550a6a3b8aa14c71329e1496e2d59428a0bf0b8c04384110661248e491925b02b6058482f525b9246496c8085427846e509a9f2c01527c95a4619e834104815a3e8448149016a5002b46c4d9006e0564b4591e900d151a60289468ad17165c0ac85d0a35706e48d5801d02955a261ab817f2d0f11041fc56858962130c3a3568380a64d52b40c05516a606ac9aa567f8ffe200402a847eacfb06940a3566d856e1a0c13c94a1002e0cf4b36567b8a3a1512b3cc4ed0f0218fc28a567780d24aa4231567585c606bc04056738b2e164473a5327a78e4c9c9cf567189da13a476f4f0d8c4218e4786566da77e59b416f82e3277a59be223827d066959b68fb8087065e01440d79194acd713a42758ed881ff0b9cac993650e26141c3b780ff06621efc2268896acd30aecb33c8730e8559967258e8b2cc74f1c954934aacc33a5431c8e8aacbf3a4c3c08e94a15713b427490aaacbb120c74250c18c4218e4860565b8cde59661048932acaf1ffc23f565585764afaa11c20928454fd627093f4a59f12b4967565389da1dfc28a56519caa39bc56a8ee6ac9f13acb26c59d12dd592e72a961d1cdd592677184931dd159067738eed286b16443889434ac7b09dcaa456398b2e164483e5633867a0cfc1fb508986860cfc0a4505da112056482e518d8c5e19148c65631810606d49aa562b8a0a06e4041562582de069490f9569803a020a8e7c4d9006e0aa4ab491ceac3b02b40b9804306ae03929f0c5b527c1585e29580e0ac2712c42618748ac1f069c409935cabd7) (q (ReplayFast.packedGroup 6 0x3ad42cb86330a62359402a8eaf09d21334229870d28ba25bca5289af131627fc28a4d658a6218cc266845329363adc27591ef0e1a25bca52898b13ff1c9423045f78a0e13342fb879113fe0044020949b010647dc0d282c91aca5b7a6b3d6e32aa535963c884cd08a61c34b558e9f1cce2fe6b76955293ff1e442668453260235940238055266a27fcb088ef11dae554ca43861893ff359402893630f2213346b38791099a114c4ff8ef32ce62fe24ffd59305921e44266870d05424df42c78597146a39c473e8633271227fc28a537d85421c343c884cd08a651744b7937f135e27f44c580050a2a5c94b9a53358f22129c27497052e81359e980808526ca141c6af8d631dfa4ef4ac982c92e025bac11d82a12d8e198cb504d65a6024d8c3c884cd08a6526c6b284eb1ace59cc9be4d679de24cd47394d658a0e47dc16480830356064ca4d930126c602149b28e751ace359477e96c52dbe0a8499393bd04765b1c72d866302fa4d741aa9580a6fb546c8e54bf9a8ba18cc5fc45f78a0e3bdc9be8011007e526c0418e5f1e12064c0d294d109d6189c73c898b0b3a26e4ba485f6a6fb4d9404285071ada35bc9de83731dee4d8c9808e791e02165c9be8f092d7a007402380552dfe3b744cc8618ad7b4df478484eb1dee4c04780863326c639e42cb9365010a141c6b68d6f277a0dcc266808303264c9c72f92012e96554c3cc87971e2e3c3c40a96bd13be492cba4c5512e915d2e78484eb1dee3c0431989af135a5bfc4dc92d124965d26b9d85531db94df677b93011e0218cc9b18e790b2e4d9404285071ada35bc9de8373099a06c4ace949b1dba007402384e92dfe26644d784710a2a1a543cc937d1e2d5bfe77b8f010a6218cc6b78d6d099a274c4c685cf2dfe545c0a68e5f007a4d74753574589da13acb38959d1e155ca6b9484ed1e155d0674d95d1857e5742b9ecea32e163c2ab94c791099a114c7858e751dfa1c2416885972e220a849bf898b135a52f400285152e4b1714a8b5701ad563a82b75cefd1dfe5bacac956dfad563a8ab62d6d31e0d5b0e16887112d7f08249bf56bda6ca141c6b68d6f010a4ef44c693c71cbe05f4b5e827b07463a9c070803d0a56545ab5ec43f06a60ed2b2cc4cd2a6319bc14e965888df11bca64c48f1c39516e4d08a0888df11bc70a52efac3e478a391c38904764bbc37e446f821638943c88e1d0e46387c2378e130e1a5c12391c791099a114c319853123de3884a4d80551c3213a428a89af135a263439194d11c1a24e44b785971c1d47be2988633099a114caa989af0e4654f2237ce1d0f22348c69384cd23de0074023805100a6015470c84e908de26644cd898d13625344aa985151c1a388431f81810a0a1694714941b26b911be30c846f1c42154496e51ef9c3a1e44266845323de38344f68e0f2936388499ac4eb2aa61674a8d51ef899a53444c789b12aa6526c71051cb89d65322854c8cf245533ce0d295308a6f053429b4c759362554a5fecfbb278d2a9602e84590a024f4c5a981af25b2095c12e92d108fd042e8548c7502164cd254cc177137527e626b846524121cd234ec70911d914de42085e48a5b11ec252c6e908fd0b2e38484f312dd081e38484f3134104ee29a8a98822314dc29691ca8217114c7758e871d62135c771810b1dda1c243bd97051d3a04ec77384f70c5604447728fb70b2214c472a82cb000a23b4a52898b08c21cac10342cb89ae114ca24943513150446758810b02223bb209dc10b1dda1c2477184d71d0e114c1658003007639545528e6f240e3b940a98597176e27448de896f027613cc166c19316a63b4a165c10b1dda3b8c74381111dca14c4a24899123ce5b7c2cb8e6f02ee2a9472a81210a8e043c0ae8bd682231c243bd9705260e3a72085cee309ae3a1c2298507021600140018031007600f472a8e9d05420444773862b240e3b942c88531287239bc0b8820709e23b4c02a973b17fa48e49dd42078e1a25c4a52895310825b1414b411185421c345528e6f260e3b9431b85972dbe054c4ec92d512a64e2414b8eef076e0afc0c483572d860fbc46d8c088217141c77184d71d0e5afc25296bd1dce13c43158ed300aa5cec2a897011caa5c94a24858b1326042c08892d512a6141c76980552e765c94968845900ba00fc01782071dc63a1c773862b0e9a35446aa91ef28b63ba416482cb059a1a948c8896d020227e42b0869d0a3a33ccba28650ae4b00fc771852b0a625d1477256bd9dc6135cb5e89931322479cb6f8ee5260e5c6c74e56df976e05740a98e55154a39bab5ed1e32d7a3a72b5fc4d72dbe3a1cb928ee709ae114c020870d2d7a262c4b7964d0b225afc737572589ae5c94b6fd6df1d395c962838ee309ae114c38682a12d7a264c4c592d512de163c9838ee50c6e165c9c48e6f1dde06e455288871caa5d0430d56bd89ae1194a2486630a565ca4a7856519dce39bcb5e9650a66b31d470d51ab882622625a4c043169131d6854972518ea5cf48d59334ae8f1de43848673054a090ab08c6210b2254724d2c9a513514cd626684531d023af43bc84ed0e12584475b96cf135e26b44a6898d2c9a39a475994d11c9e4cd44768eb4a66b4c4c99a925b053614ac1db9449000a4b12b08d7471d6a1de427687090b4a58449838e96ac23138c26691e30ce6) (ReplayFast.packedGroup 6 0x331c1168c3f06325bac64d52e386e6355c331866b1dd209ec0bf95bc92b3042c2c593630a0e0014156970709b200dca4d9469010a4d946a98d57003a256472a93d12cc6265477289032c4a01a40aa8e6e92b305fc9ae458b82163b8c00282ad2e0e042c26c803708a6162c97196291dda1404384895913fa28044c784670a623b94ace96251dce50dc73752e3855a136401b846513265b1c776458b800a0ab4b83810b0b163bb4971962900aa1404b5e52e3855a1c2497184d9006e114c72a8ee727a2598cb8d89931dca39bc4a985ab02de59f41db94eea5c7567415684d929363b4c72a804709e64f44b31898b1dca265c07392dc8b17042c2c584812c525a7cb24458b82163bb4002970702164b8c9918b530086136401b845313ce3b9c7698553267239bc4f694ab1dca041c298861f0b154ce638482ad0b3a081c4d5899912aa186400491d2a6470014b83810b2b3a24e428282ad09b200dca4d94691aa6355c7378ed3003a014c9918069029a05649ae8ee5086a4ce2991c9391cde1c2426c8453120223e447e92d50596263ca4a85972b622104772852b0c925b82971c66b02163ba4b8381ab036206bc021805d2de6116402a967f25c64f4c9918aa4ade75c1c0d880050216136422989e71dce06940d581af0ef61c240218d531aae39bc11d859d286e26ac4fe89552de55c6e0aa94372a495c1e08596a500094d8e2409362963b189458e5701876e496a999c81526655bc61ab818d2e565bc2b7fc7090eea47aab76d6bb13155bae042850726ca10fc9de56e7829a05540a38e6eadc306042f256df82de16acb3e56c582c2211c97056bda936020c7738193034a1cdc2ce8e6ead7713c4b2656a5812e3a1a387c70f22f5439e87396eb20cd57463bd878b22f5454622e820d005d4396339866b21c91c3e24391508b371c3c2cd896ea84b0544a12551b8ea217d2a5ec7e70d21515e27696bca7270554734491f81323a0229fc115123e14fa475c3a1071111be3c488ea8217026c002c453021611bc00284812dbe28d49c9913b2c523bb426b80550a02567423e93d30e121a541648ee71cde2e343bd8eb0a7270014240846f26c758a402a8bf12c914c062cb9392971b16745c652ef80aa140423e8f1fa7a6097478f4dc99dda5a947734005800a11bc08596df146a41fc83684d717565b848334bab8082574251acbab26c50016237810b2dbe00140088041007e526cb768a3525de135c22997211caa5c04384877b27a25c144c5943721c528d6b7684d72dbe0014008803f008211bc28391f71caa0b2451a9109218e5b9c9e84a3589ae5c04b8593d0800b042cb6f846f26025bb46e48b532dfe28d4a5e85972d8a135c22997212e021c243bd85312e0a437427982cb05420b449bf898b000928d69808507010e0b247728a35218e5b9cb834a358b2e135c22997071326262c96a89530a0e021c1648b53030601b4037829b09621c34b72896f2712437427890e9146a438a6e4d6ed02165b7c980846f032606c4b7f8dc925de52f42cb93272d7605f4036829b28ad3726b7f810b0362064cb7684d72dbe4c04095846f0a0e5c6c6e48dcb2212442c863910d0b2e4c9c29891e30c3e40bc4c8817d23ce1734420951aae3711bcb7696ff2e1b5c1cb85c99309ae3a7401e971aae0f478c74e570189ae5b8486f56ff82165744b6f56ed88de3baab75c709286d4f4601d93d0adbf11bc70d56c7a5aa2562b62c4d708a6431c889910123c60b2c4c554bda1c245bcb8f910aa5df135c229910d218e444c27b92eea8af165c26b84532e421c243bd970521c613dc47682d1297a262ca2b937f0b9600160028462ad77135c8239027209a13dca3656a189aa165c22993c727af4f5c4c556118a0a06c404445f78ece1bf2237c10b08de17dc2478eb30906123c26696a12c225b140208bab227639c4ba28ef91de65aec74f56c5891e120cb0896a109021334229936322761e4476a8e712e8a3be477980550a024f4c23e859d0e120b2434a932eaa4f27fca93939ead7b1c243af56a18906124424784811dea573476a5611ab3a3b52af6c7792e0d4bbe2ce870925dd560638692eeaa374d9404293bd24020d4c21f80e107e6480c1e2537da78e275c4ff533583262d4a5d5c011002a06940b58baa9acf1c341214bf98106007406e83a103fd27fe2cb853902ae173a2fbc10b08de133422985f713fe5d145fc8ebd1d661de499a80110082526c74b8d671d6d4cd63bc9363260239a4b868eb497f317dc4ff84cd0f222fe40088041007e526cb9e93352aa626bc4c691e329a2393299acef92e163a7a5fcc9ff0f2217dc266845326c64c045fc93352e52472c8f789ad1ce25c4477c5335a6c65d1428281b12b3a526cac9804700a60b24266845305de10749be858f0b2e506c73d8e711cda39f499a967897f34c049b189ff0f2217dc26684531e063bc473987092a362fe477e551ba60227fc3c885f72e8a1334229850503625674a4d94692b263b5c023805305de0dbc20e840f266a145430e82030c2e12c49085335935e26b4a2e89970b1e57b24ffc5f7099a3c54ba28ebb1dee1e144ff8011007e526c72f96d71e1127fe266845326c64c0473c8f010b2e27fa6b2d2c72a2d27fe3198711292117de28385f71d7627fc008804123ee3a5c16496e893ff3acc9b193011cd2))) (q (ReplayFast.packedGroup 6 0x471c047935f8e1a3bbc3c391eaa38f5cac153803709b219ac232899325aa52ac29b935f238e400ab95d72b29565c82b95d4ab1c814e369c693c6ae5335ac6b48388ae4b015c2ae847eae4716044065721811e3ba2396c7090eee1cb2b8fc7090eea1cb2b86c7fd0ed5471e3c391c6ae1716442e657078ce619ac752568b8c725a2ab7bc731094e1452b79c3d302915bc674f85311d414d76056935cadb73954b318ee48e5f19cc39791e2ad9318fc3c68514ad7b1ddcb9756ad811e3a72a55c2a7267252ac04780371d3a5a2633991e3132624f4a44826323c6264c4a996aca9574ce429b80372d123f4433991e3132624f44a98fd129565af2b63c7772db55af67e896adadee11041995689806e1364723878d1c6238ec33991e30c7e090c4c784a728f917ae9d685eaac1f0b24195537b8b56574c9bd55db856653129bdc1810086017c2d5937b015a583aa01c84127414c8e2209322a673110499c53638ff61ff44724d67a1ca359a2f2c66b1acd14de29b93632d12500cb24803709b24394232899123ce1c7c09484531d3a0abc2f2861d0c96193477384a11dc63b9427c859119b214c4aed87210b99179601b84d921ca11944ca89031d3a0abc034871f02521794772816102b23954737893909423b8c773861f1995179601b84d921ca11944ca89031d3a0abc034814d089a081443585e4a8074d8c29b8ee92806124c77155f9ad5a0812a01c53726c63ba42269403054e19ac01b84d908ca265448180692696354c6ab814d02b239547378b63015a3ed4159811b26ba09c419a5403854e3ba4335803709b211944ca8903089a01a4772814d0c9a0814afc85e5a8061792b56c0f504015a269b18e38ac2b17941029403ac2a239a9d0c2b32d114d8e04793628b7b1c24b2985bd28c54d8e29b82a726bf4d8c4c992d51c821e249af5363806e53d472047358aa6492a34ec4e9091e13643198fbb245914de9b196bd2d8e0a9c9d084d908a63a7429b864d0d3a3b8c772898b2d5914de9d08eed1d3a500c9ba8e9d27423bb438484fb2d923b94339803709b214acb7889fd11f21cd429b8068ade33a74b75d1ed27ed5b26339803709b2114caed967d26e9576e4c9898b132a4b544b789030e6a170c0345403abb6264a34ec64b0c9a3bb4773869d1dc94e8615396c90902355c6a9962909fe1a94a018cfd27424652b70d5d323295b2601b8e9d0ce6478c4c9893d12a61c349c894890592098c9b956c79c725af604796bc8e671c243bc8732ad7b3fe404796bd04c64d8c26c8e31055e5c22b5ed363089a023c71891e313260ccc4a996f69ff3123c71d4ff5a7c2052a7f9cff51ff212147f94ff5891e120c7fa56a3a83615741c4569f8326555a8dfc1590b2e46fab3ec5311dc557e642095bd8e1a27e2ac1c44d264555f633991e3132624f44a994efadee0ccca55c263291152568b7853122c9500e27f86a517e21c0c67e8059102a0e249d0c2e511121daa9c9c7050e06196c3485363889a4ce613c932385660cd2990c05508f54b8e77884851dad440e42393209b9300dc2f085e70a560534b3b4c3f8fea1fdc3ae4bf98b5605ec2f34b6386ae5a8a2b2c1752205042e9639652800b042c75d810b1d6600141538dc90aca2d8c085800517f2123c26c80370a0e393ca689663132a3ad44819625272601a25fccb63000a042c2b2848f09b200dc7278ebd29a21de44ca898f120626c40349553029a055475b89bb1cd1159600282a70ac92a964f690628acb00140858b63154a247c24784d9006e018474b867323c62fdc4c9898b132a3af44a98997120601a40a693a11a8e35149b280852402141c9de8eaf09321594008804717f2186497145659d5e351c0428d450a0e4d949de837329363adc2b282c70aa6318a5fbc7792db52a9600282a700862d8c247810b000a136401b84531b92351c6a2870d08de3ae45fb80552b3a2d4c75b81af0356069411d8aa51cd20d5408e964f131630fa5fbc10b1b92001401b8b63091e1c342378eb91a8a351c02184d908a63abc2748bf70a0e02149b293bd24020d5413d8c3f131626544b789030b1e01a49ec814d1cd22fe4b2792e383623ada61fc4d9006e1194ad886632b052fde5b1810b1b923abc274870d1a8a351c247800509b200dc2298ebd0ef22fdc4c9898b132a263c96a896f120626c439980692aa6170c75b8eb50a0a06c4a4d94692b2600740298c3e97ef2d8c247810b1b921c3400280371d7a1de4121866309323abc2378eb91a8a351c02184d92b6248b42958eb52afa06044f683572de25c8c08d8e6901ca09cc1c4801d25b22fdc20a80809b932d8c002810b123d331e386846e99375bdcac94c3f830219249ae840f04012d8e0858eb08b1701a433194028217042c2c58eea92b31bdc250458bae0e042c002858b1dc62564a788e9d2e164dd24accb631d3a30fc9b18958987f3a7433984d9006e5b24500898f08ce14c4772959d13da37225b1d6292e192566b8591e28b17042c771810b0b160014156970712b230fc5b180550a0e5af25b1d3630a0e13647738e551da64f444c5899716c65af261fc04312b2162c28397070216354c6ab808526ca4ef4900837306aa30fc02a973b25a257e42b04c3f8b160014085970712b202146a98d570a0e4d949de83731dce4d8c15684991da615942a98c6325c6) (q (ReplayFast.packedGroup 6 0x3a740b2894b064a0c8c2cd86b903960be43bc84991942311c1ca843124be09ba4fcc4992681252e2cd82c9054e179424c8c6b0ef23a722cdc0a505c60b7c1648709054e059401b84d908a65674b3f8b53034a06ac2f28eab0b360c8c4a5877917ee3a8c3318d3f1cce0e249998b8c92971c2401b84d908a6370487190670712439cb8d898b204e5124900817f06a6585a2f2d1e31296508a2cdc0a52cfe1404b378d3f2d0114de0b4935c82cb166c29b81652c91166e153853702ca02942cd82e70a0e02149b289f90bca1e1c6f98df1277a111c13b83328bcb059429b82a70b3602944fc80370bca02146f98df1056651ea4fcc0371ace1e1c774459b8a6e3bb40b28537054e27e405280370eee5b1c3358b330936166a599cdf11be61404b408277264527e601b90e52d8e3bb229bc16512f20a9c29b878d0e3e12844fc8b3302525c1c66c4b33814a059401b82b3010a1c342378d691ad651ea4fcc4a1113a3c4477c866b100a33648f98ce492f312442478ef48a6f059429b82a70f1a12842cdc2b318d514de0b28709006e0a9cb63846f2e550d26159963c851f0e74ac7416582ca0a3c05283490a6e1e9c24095cd11910d263d3959d0e0105961478847113a029401b859b04f20a9c1a4897909322ccc1738507233e4d94874833303561c1c22389f90cc60592599c28f054e0d244bc84990b3616e444e8b330c9e3c2c31182b318c92cce14782a70b36211c44e80a5006e2ccc33195bc92f3211c052959d16a64f4c0d282e71e16188cb468e7a86930a3c15396630b3609e4423889d014a00dc26c84530e9a1c24b6387772d7a198c1a489fd166623b4aed90468b370a3c423889d014a00dc2cd8979187e141c8748c9b0e0e43b633989f8987f211c2dc803709b23aa433991e30e5e27e44c8878d0952479ca4a931b22c925e6423803709b2114c38496c70eee5af433992e113fa4b540a6815911da26d4751943b1376419a2cdc28f055e3a7c423803709b218d4298944900ca1752147c59b0902029414785fbab9a1e9a147c59b0902227405284d908a60a3c38087a7119221e42808b5327a60154990847d0e121ddc27b8193034a0b242a8869526a62e345058e6f13c218b42fd48c99dda123c77c47a798a658a42478ed48e033b9c2478ef2851f567414792e28b374ce44bc43498e12029444e8663166609e426c84ed069243b424c8879127e4f4c4da82c92bcd166622092e886931c2433486710cc609e4108889d006e136422990ed10f224fc31689af136a26b447d898d1342283c4e7859b00d251242cc8c3f0eba1a54380880327ce54344648c8f18960e5419b80c30f4e0d22876cef32cf226bc4c693d12bb6396a599c27929365674008801f09322ccc11f50e985ce564c9b2954b21d21dba4bcc2a7014a00dc4bc9689193543a69ef87bf112d326e6a18d3f27bd2806b3c92c727a125e615380a509b225e4500889d014a00dc38496c70eee19cc64d90e913ce3a8c74e84d908a618b428a8e9f1d4226bc4d6898d286e4f4473389ed1c99326e01b96c70ce61ddc384889d014a1364229959d16a64f4c75181a5035e0b2419284f710f222649a98cb31412283c961945d136a5af42ce88bd0a2a419a4bcc2a7014a13644bc8a019d5219cc8f18993131e4b544a989b119363c2c776878d0c5a5bda4bcc2a70eee25e450050e9851e3a82500c49918d525e601b96c70ce61ddc44e80a52b3a2d4c0d788991d4621e463e493f8c5a1452147c64929364b740d885a50a0a564c02885630c2e0b8c147493b8ce619ac876471989b24d2c954936c8b47257c94c453789ee52aa052d61b014a168c8e385372c9209e424096290d4a470c5f8870300224f9c353c2b304710296b0d80a52c92471a0b2c6ff0e0a5284353881b0f620e22052d1c70b46586c74e8673054e120429b803709b2114cb148bf10022011c10481650e32240447c88fd127a23a44c793750a5653c40bf80a48e3313fc3528cfd271e354c7778d570e3e01a40a6893b12f2098c8ca86f5127e10dc1728b4f117622e4459876b0e3232a4a6e869092f313fc3528cfd17e24e3c381934f0fc2110402b869107661f0438c82050ac218043b4493b89fe1a9467e8d531dde355c37f86fb04c609f48ca881b23a224fc1728b4f0fc6211c97a84c30bd23b920b2c70d0ce600dc26c84530e6205945008a051276263c481937500d214aca78814d014920b60c383f28b47586c776961b238e5924b0d85371dde1ddc29b961b1dde38e427d8709054e00dc26c845321d2198c39889fd140228148f689cd12de263c481846700d214642e082db052a4d4c9a6882d0262168c4bc9366a1d343a48e3961b0e120a9c29b84d9006e38e427d82db04f2120422984410566576c195801727ce314c7698e550e021a54354875f265e0bdc504858f082a106c47d96e700d143a6b0d8eed08a6136401b8537054e586cb9d90e90e120a9c29b84d91c72516439887771ddd5166b7589fca1d31c247e890e909f61ddc16d873113fa281448291ed139a25bc4819459052a4d4c0348009076e04c4871814d00fe419c0c99500ae77586c3398e9c8197264448c80caae5f1dd43bb917cae5719cc752561ba38e123cb0d54ab908e1c2426c84530c46164447694a513fa117c39651c7806e1364b95866b08ca264c96a82a70a6e) (ReplayFast.packedGroup 6 0x47b66948d2b03021384b34867b0d024d14ae751c7857656628e1c8f10ed935a626185e8998f04246b48cc6a2e748341fc5161815a05a406e514f854639fa0d1c275232a48040d1508b8546422a874c6832bb537066e0808b21cf026471c50e5a96a16cc94a50dd90aa1f1a6e0cdc11f9a0d5c14d810904f2005c34193391d213f36b908e409c0b21cc27087489c07023c7434dfb85920cba6fcc2a321c11ede3db85449b83359c6c2c2a32d5935a60478eea9acf0a8c7184cc78212390a2e0c5c108c5327e0478fcc99374f9c40d87e1047d3236209876e91e30b84478458b829a162a641c15b00d131ee3d8881a987f1ffc3fd870297ef110c19a4b99867a0d0411c49eb8886292a478c2e507110a560288411052923ae0af815b1cb11ee671e96631c551cde72585351d111a9e8ca832e8ce309dc21e832a852b528414a4669a3a2206c3f185e88a5f10f41994295847e0cf44754109814a00dc26c8109052a3a1c774866b08ca264c4ca92d51206022c71c82a70a5e090c0348e9d1dda05440af815b26be0b9c2838e6f1dca39544358443010e0acc1ab950a852b042415380a5006e331c04c8e8e84bf0acc0bd93e5243d0426084825f014a3a1c153852f1d3a09e45cc410984be029474382a70a5e3a7438681090f7200dc26c845305920b9c14a8e5502b601a447e898f29e2512214ac2791aa6355c05c829500d205440af8e6f1dca592caed925b0a82150c33e83c30f8d0a567768ee7120223e44a99641286e0a5477297011cdd14be01b84d923c6264c4ca8953120601a40a8815f02b639bc7728e5524b60edc086c2092a2504263dc85050d4e021c12f87b9014a3a1c1538bf71d3a09e46a88d551aa6355c38f803709b2064c0dd81bd037239bc0a8806911f223f48de8917131e1194a2486630ce219a415983492bb6005c1c48e550e6e0d1412280a70a5e168409c80c513d60ee4084810d11e11a9e12f87b9014a3a1c1538bf71d3a09e42828d531aae0b7c1718c3f28d2020c1c48351003e00443534c3f85be354c6ab803709b206e4a168e6f02a201a447e8349131e4fca5fbc03709b2478c4ca890300d205340a889bb1cdd1a8e164942284bf02643dc82a7014a136412f86a304c609e4b848e7e97330acc19746a38a0e0b9c0528d371a764bb4042808706660144208843d0711097e05287b9054e00dc26c84531d261c245fb86630ce639fc63d8c3f2cca392c13c8d371a760acc1a48b9927ca005c998832b07060df491286a306b20f1c1ee808104be4d140a481c2987f02947498037054e2fdc3318673187e39fa12fc505285a097c8fb4c7b814a1ee401b82a717ee198c3398e7f04f21c2426c845305be30fcb328e4b173334ec159834927ca4cc45cc808309721414746971b1cca05ec0a24c3f84f2576a5cccd37268e50b4732971b1d192e3602996ae9667235c9f34979931a4fca3dfc44306611ee63df87b89297026474a493b811e391a3dfc0a503891ee6052871d9c72139e0458e8682cb023c71840a5814a05949e987a709cd05960b284e70bcb25e4b244165a672029416484e70e3e00dc0b28263054e1c743dc8dc10bc91ee633996e51732522238ec32305ce1c7c2f2871f0f621f0c6b98d3f0d221de43398c7a8bcb120413e82df0bca2d4c3d34165814a0b8c16f84e709021c7c15381650f4e1404ace967f16a64c840d585610f5e1f149c988152779059616484e702ca1364755870d0ce65b948f689fd0e621444777459b82da07fa273c71d014a139c8cf81a505ce564c9e9859b089a0cc415382b3006e1364229870d2afa1ee4872906721ba438cb7684648f7300dc2378ea48b371c7405284e705ce467c9b280850a0e059401b82a70f721c343da84470b3611bc6fc8dfb27791ee6052816509ce0a9c38e82e727a6126c04281cb05f21c7c01b84d9025224ec2328c83132a240c03484410666327c14283af07460ec41ff838b17d6323466d842f0fa202f4931471d814a139c15382e727a602148cf871f006e1c74226937304f209f43dc957d1a7d1c7605284e70a0e0b9cac9936502ca43a438d88970ed61ffc6bb93de89cf139c7768037054e139c38e870d08de3c423dcc4990bc91c7627381650e3a09e4ac18f188e3b139c1538165006e3c64226957d1d51166e22684471c06381496c44e78b36139c15381651296113438e87b585660cc238ec03704865c1c5fb8ee88b37139c2cd82790b31166e05284e727a6564c4f382a70b361134199826304ea09f43da861d09321c740438081097200747b084d92e123a7438484d908a61de428a8ea31cce50dc4d6471d84c61c7c2f287b90e391ed69b1871d01020804101805102fe049238ec4d925b25c2469f45e5835e06ac96c91ad0f521ed43fd86910df5166e0b280371d5619cc5fb8eee89cf166c05282a70bca139c24d871c84871c24335877504851c7616f86b505c60accacb8c6918d61d4c3bc877518de453c6f98df1277a14148b091731136154c3de855f18c5139e0b282a70b36252c05285e500ba1c7c03084590a025674b3f8b53034a0accacb96810f8a1efc3e18d850e3a139c2db84c892971c2401b894b048619ac789494b8ef25cba2f2c70902ca00dc26c85e5089a5c1c232824313261dd449e895329de3a922f2c70912762fdcb9782428b374ce416482a70bca))))) (q (q (q (ReplayFast.packedGroup 6 0x23f25f4c2b70d06599a4e1cc530212139c775475d9d8617c66338be92906384470684831c46349469084cd0a764d44b29453b8e221dfc34b803b090613342798455135e26d44d6898d27de283c4cb951708ca534428c875d2572501c29d8667105217c44e1410b899a18ec08593c6a9072fa463385731c22383427394831c4910e6525832f05be10e2a41c483099a520cad9c9af131a534470e54838ef213cca35c51526a3190470e425f86924d1c12f4dc98a0a51aa5f6c5b10372520a5f4cc670ae611a45f4849b0132120c08484cd09e63a447258e8f056e1a5c3bf8bed1b923a2450095e31d293726747877f0d2e120c234874d2bbe337a5f6c7111c9604247488e8b2b864f1c74a8993141e4d443df4be998ce120c2b980990212139c748493381323a0a475c7790efe3c3a39bc2b313d515ceaf685730c8f355c47545738e6e15ccad984690242126424184cd1c1a3874320810f2e86280429a8be91c4238a45f386470a8d1cde2b98e108b17471c44d866304c624ca2b9c0992b66120c01e84690242126472587371d1231344c589970b163a3c3bf8fbd280e15cc5f6458ba29e120c0848e91099a3a247258a011d2a34dc69d874d00ba59946e488670576599c22192cf2d0a226c82f86f50b152fe62708bf8abdb3a7473f80991c25579e267943aabc7219c3a14927832e2b542ce8926abaf195c63b55cf89e6115438893ef286a1d742c785971c4221dc70785050372186a606c879181956f604c8e90ab673b0c633ce8317b7026470b48eb97b63b0c63388eaab1f1414a34905f289f4d549dcd1950b41319e27984551d0e3bac27282bd0e2201c4008803f1caa4e2c77284d527023b9c282962b010639bc0c993b891d73b0c4758c67289d560e0cb85f8a89f00f47438e1b1dca13640af84f308aa1c441518069120223e44a9896f258a163c2cb83b72b0639ba633c8eb1d862f6c234874d00ba354c7758e1b05760a8c6298c8309363ba4337869718ce577c6344c8390e6063415d84e12cce5954b4292cf0cf61a0426085e90a824fd2475cec317b6320c7438eeb1caa386c4758ee509b214e415d82a326961c6447f866323ce471c3a18eef1082513a641cec317b600f47438eeb1caa386c26c82bb0546320c47e898f2cce198c6298464ab0702b4b7a4bdb9d862f6c2cf84690f4e042470d459f807e167a396c8470e594ee62cb93b9273d523e26d948e97b72f6c743534d873a099a5edd58317b63b8c72a8469093255f4090810f0a6a2f9c2a3938b1c352f6e89695832afa04842348bda963b50d44e88b1c97b740e424c8f7f021e4d3415c8bdaab0755f40848ec2aafb55f46298ec4aafb1214761550ba8023812641c03319054d3e151934ea9df0a94a7751e982c24d2c8f49528a9df1c3433687892b661452a6ec1a5010625ce25c814a868f0d1c4b954d789be13447bf523d8e22082491e54ab88da1d3caa9547189a25b3a4f2c92d13c9503600689d098eb122c3bf8c75091a5032351c2c90d4625343889470a8471c44af1942298eb266c63a549f854a0a9c7b4546395ae085c572534d854a434a4dbc9b70a294b1610492c4a2b312b48fb49a78caa341a2d0c2bb29ad167e15c96fa84af017417182568773029c0a7877909da264c4c58991131e283c8de9463123226c49a69457027216842cf80c5018e145434c83b90fba19144d3470f8e1e120c2489158a8d31414a345495807a57b2a3dc03d2e8d51de22e84af09821d1ca6f8744924f249c4ef85f8a89700f4a259422a6f7263c2335373899a13547c8536789da13ac7d4505d82be41729afc793127d170626c803708a623ec4c689a10b8201a22cdc1a50b3537262d284e109b2191c6e4489b85762fda2c5c4e109b200dc43388e111361ef43d587bb0e2e152c9ed858b0bd11efe15d87be97f321cc5fc4dc990ce37229aec6030ac14d3e03491c12845217e42f960aa667052c0a283cb07aa0cd28c6c63b2319496631e91688f671ecc92c532f82fe0d5c1f752e3988a339466f86cb188d45ce0a6815b02be054472a8ee51cde0d5c439906122e62d8a970c7c10d1d4aee0c0937aa55351dc0a4529987ce038a92fc5350a6241628c3c5390a6a461a2ccc2c91f9a1662912c01727ca5bca7e6c27704e20e220d1c1a31f9936169e3899123ce246429c9327014e27fc0c995d7018d359e23286630e851ee60c38441057621cc1fc96692c5a4aea273c2b7293d096e12b825b0711068e66381a31ace1ee46c2808b2db6139c7434d859c721ee604781c50f72139e15d84e69acf331c14d8d67293e36126b3c29b293e359a273c44109c221ccb3481872b4a533c34096872c5a4914196837109cd439e15d87448347068cb9090e69b834b04024820489cf0dbc17b41a3a1ce139c9128cc71b82497c7728d531aae59f426c80370346118a786cf0d1dfa18b478252638c7e18e477844e7811e139a912ccc7244a439a92fc08f21cd489627082bb031a21ccb1996692caa5a1434085e90a8250040478d56a43f198c49950e7a1ce39028abc5a50302455a873d0e71c7547b60bf84410409439e8738cc71b8238bc8f6921e834726544818069029a05640d18e6ea43f136401b8d2b1a5238f42988463132a240c034814d02b238b40d1c2bb088202b419a8fb5034547b66948d2b23da150c2a094012ca9) (q (ReplayFast.packedGroup 6 0xcec04c805d018a0cec1a38d271a46320a224c6812acd0d1e1a380991c490d1e279846908920d1c2aac5550ae604241578e988ae713443bc8e171c26478c4c789b128d5155604c853b9c2e525470944498ef213cc2348279031a0accaed81d70a561264103866309a231ac15384399c2e387423086411f750ee62418108868f0264914433b818a11a43a68e1b0c8e3b0c021833b2d2e126c77481090d2e3bac15b8289031a45cc61042898512577c346823c8677354c6ab805d18a6320c77542d98b3e031212bc15120e9075e02182b304f20d5c0728029215904e626c9372821709e487440c987f210f46e440c589e611542b985f1018a03247488e4b0e22139415e80731d061334241938b02ee3a2c9c68e648193031408585f11cfe0a9474184832929031608585f10ae6032412b8139018a3b2c24581d685af133ca9e89af2395075e27984551d963b3438884e5057a01c4008938b1d8e18ec2679653135e54f44d08ec90b2e58ac73540c589e61334241803d018a397c72e82bd0e221a5c3bf866f275227ec4c98263141e37ec3af40c5807a120c26681d70d2e1dfc9d5866f27523ef40f28007009e264c4c589910c8a190431781df11de265c48c86e3280e031406381331382536a0ebc4cd05723c3c272807100224e2c77f863b1f6e4df4783962b1ced04e627984691d4a34fc6a08d3d1c9a350c7538e990efe122c29d84e5057a133428a96cf00e2126c3228ea303d200447558dc908923282064c5f10ae61cb412b80c91ca23b1c26784f308aa04e47668d4b1a92139438881d700e20044ac78ec92d4e05dc735429982ee56d2064c2570e5a17c42b98455099a120c0648e5f1cb2139415e871100e2004414c8e63287626bc9f7953d0b2e396cb158e48853334b4697874d10d2226c22191c70e8e4b3c13e86f50e2e020c6e494c711c103262f88483099a095c396810b0ae613cc01d843911d6057431d973f2b8614e45fe937d108254840ae93c71322246419d85930b1e12a44c589971326254c7db853904120324149829905360edc16b8e791a6239f4b398d33259e226ca3483b885af05dcab495b51e11032601d84f305ae1d5416c847108da001c02787f9282e03241a3855491d715cc2f8872d04ae120c01d84cd09e6358c6af8f010e22139415e8071002223ac32287810a2a26bc4da898d141e119433193bf20be47dc16493531dfa51a49dc8dc891d715cc15e84e500e63c1444d91c702ee21a43df84432c5a1d1c17183f10b7b1c5c1e24439899a3a9c75084e5057a18ec7db807126fa3a8c008962b1ccd0ee682f919484af042c39685f10772095c2b985f102161cb41dc8e5107721de474c84391d8e057415282b9181510e63bc84d109e611540bb8ec7270218eca4543b989060ee4a3d8e4c8773120c268877909e62ff4a3d8ea084af122476242078912120c76241d780e604e615e8ecc821717c42b9920b143e132c271810b0272392c0eb84831d05075e74884550ef23a2c7478e831a7234d4335853b278e264c4c592d50b7904e60858573143e138c26582b5241617c422a81392032407480d848322a2402cb8889eb135a50ec81041398ae60ad402082791732042c50f84e3099617c422a8e8b1d0634ec24193c72b86262c74a9435087251a4746410b8ae6287c27184cb274a482c2f8810b09e611547288e5f1cb2120c3bc863b0a2a26b4b8881771c91042e2b98a1f09c6132c9d2920b0be2081c67788eb02723b34780810b1e1d04e60a684f308aa05dc09c863b0a2a26bc4d6898d278e4e0209cc70909e611547638eff1aba3584739803b048614ec05396a729ea594c4c581e503ae46f41dc828b0271081e2b98a1f09c6132c9d2814d056a482c2f88455040e120c7638ecd02ee39ac9c089eb0b2e27448818ed0840f15cc2f8920b056a287c271804104f22e641038ecd1e0235bcae18fb71e2e349478442078ae617c415a8a1f0996138c0208279095e12b427984550ef245444f5937b0a2a26bc4d6898d2702095ca348206a7033b1cb888e6a84af00ec9f98256a6f7191431d8f0484af4cc49f2834923ee020c12b81931ac64c9c69942078ef21c242798455231a14544d782072ce63bf4b538e72a2a305dc9d24bfd8c762ff2692d469087117c62f886468e5b4e2c2b946478c8e3a722f8c57324164e9450f84cb09c617c4690872d1ca9348623496971d851cb67618eeb08aa3b949e3898b059605dc2cb8e6e8be339547438d210cc615cc15a804104f22e6450f84e309964e9490584550e5a17c489a472d856a010413c8b99143e138c265920b1aae3bac772871126da4e044c98ee725aa51a439684391ddd17c66ea912f0be251a421c91390e5a27f4165859702ee41ca21cc279087117c60bb85f09a4311a42b982790082017415a93e5266245443a68a1f095a47dc8d0933e8be313cc22a913522625ac483940cb8196118a2b9c5f10ae6386a4e1c5ab04f24f9400b817b04be052416f83c706591d761ef832c8ae717c42b984f308aa11a43a6875d1aae354c7438e551dd2056c01986971d86126c26c969702123bac15b8711138659a433195df08ca30844c58997257205ec02396512b2e37224e1c4d91caa13cc22a8ee527024f1c773898b132e25bc95c8597008e58ac737475d8be215cc4e1875c98a7314c0844c67a6f6) (ReplayFast.packedGroup 6 0x27ae6af8d312d1635da4edc33f067a110415d83ee8e630aec39849c38a064c524e0c2b704f21a0c00b492d90361bf248bc2652a612456272920e91fb0b0439848ef830656d21a0c05d06820d0c22c960891db05bc14448eb8e261384a6547c5867e0cf415c87c48cfb0cfc19e82bb0cf90cae17b832a8f8b11041f747c3867e0d0c0d2875f82da050a398c33f067a21cc0c383f68e5b0cfc1a194dc8dcb0b041f846e389c2063443985a50bd1199e43487408c8f1cf4348411f9a6e027408f8d29012634da08fcd450cce047c6b6943f09ca0af4008803f00e64bb46a48d2d1ae6114c26684ed0e224e2c0bb8d5f1a62191c9c646679a6e0264691411f8e3e351408f8d3f0f861ec41a0833d056a010433386890481047e6a2871f0f861ec410882a51a921a44339938b0572167c19e8c5b0f620db43e2837b023e34b42a68bdf018231ca333c2b50082199a350c483198d18ae0c6862a8cfb21a41f8466784f22e62323cd49091e3562315c8732c65189627094108ae7123cb8b4555807e50fa21cc2e70a0e1c4c3b642d982f60a262d59088836b137426c912e82e70aec13c86832b4a0fac00b40cd89c24ffc436874281931a049fa40c58192031402783ba819303140b980c9036a0a247118e170cd6124402a850108b213443bc84ed0e121d3402e84a11c3a10e423e95e50c821a54b2989af136a4b0c4c68a0f11de47aca7a94570dca1b8c14d857300620b241318581047200bc8c880cd0c490a2604c80c483af075c24784951d95075e76284911de906d606480c502e60264b3f84d10ef21c2470b8d231c42388c229866b092251c44d789ad131a50dc8f184611c1e384c2958b492a7a387a064c0c509a21de42768173013206d470b8e1d08a619042478515135a032470f95cb2e22383a064ce1d091e13b426887790c8214544d7898d23c6384c69180c8836b05cc06280990ef2385c7108453036a387c0eb848123de38720ebc50109a213b438493210aa2075a0dace211c2e114c69184d10ef213b43848e1d091e51ac2aa89ad286e06d470740c5809e3b4c0b98e1b018a3b0cae58e6f02a200dc77182891dca165c5db89db1206588a144c2d900aa1404084848108fa1a849908559006e137c6a9967f0e120634064885f1d3a0abc3398069120223f496a898f0e624dd43bb852b2df23bba062cee709be14043848ec302121204990855105123b9406296488513114c27b81d7a66a51ba062c5011d86042424093210aa2114c77384f709be1c2438f8ee30c565aa40628e6e836f02b41e196f48193063402a967f04f2576c159835703ae19f42a0885f019106d6b3f8b632c3a4874144417591ce238c40a888b0711031683081b524b60cfc0db967f232a05d402a8501264211f42b086a90f5e15040628b4927264dbc1d380e08c4b1404aca93208be324549cf45c1a77617a22c9c65d0d61162e3f787c68a7745c4312917684bf20541da417384be2f6c0b980991c190eee04c8e1882e71de4276817301325324ad9946a868f05747c0425f84be386c76182d9ac92042212fc25f1caa386c7618e9d05b223f44c78f291dc5097e0b98709009e395470d8ed31aae354c76180330a020154229810909024c8423e86a905b223e447e8917131e097c77288ed26da3b9c331855d06923b8c062810f027639ba12fce55009e3b4c16c88fd122e01542808ec30212120423e86a92642056c0198d531aae0484a788ee3021e04ec12f8e6e85b3056c019962284bf09e40bd825f17ae1a14910428980aa1404159932108fe1ba44e1420ba9720d2a0b9c4d729ad03169a3838905c60222027c0c50b3e013a088c6330a29013e0008e8702223a3c245877f0d2e38442698e83006e05cc00084691d0e3844741804f1d220314088849b05763a3c245877f0d2e1d34021859282e739fc7de93a90cde264c4c588ef132e1b8ca0385711d1104460008e111d0e0314279846902223a0a09ec6331d11044669b8d3b00ba59740848e911906042c73f914f1d16042474884d30e2208242e089af2876162c74a404facba0422003c1712749000616c820b000233bc69040018416000400380991c2e388c70f84cd0d2e1dfc31d9653135e26d44d68a0f132e501c2a895ce800f11a4105849b0002031427984550e9a386c6aa8d511dca191c7618ee909ba057c0218109006e1a5c77582b705121c4461081731cde165c9f7896f135626644c5892d2572501c91695b108ca001c0278667284a04f41dd8110841711a41059229013211a4105833b8f4e3b0a105c33b17b60cec04c8001067603141058e131c3e0d1c01e8d231a4e133422a82a51c4a14ec4d7943b1c52471c3df889b0cc60b8c2329195131651a4a1a8e208a771c4422a93ef2a7a165c71095cb1c1d0d1e000833b1c3e18ec062820b1c2614ec71282bb099a08242c58e290f02575a105cbdb09e611542348099099a09e470f863b041638943bc8515135e26b44c697111c1e576cb0e86632da1082e13c80430e9a0adc341823d041a082c35b933e8677031470d86471d86042413c90e91dd5000619d834719de00045ed8cef0132384c711803d26a23ef2000c0c5068e0cec04c804308d2126c3a68e171c461a5c3bf80010536164e1448cde8003388c34b84690e9a000471282b7051231a2000c2432dfe000498289fc868f))) (q (ReplayFast.packedGroup 6 0x3f94049910e8da31b4436a509589ca1d027e3d095215e02547e352e39c7a025477252a99cde02547164617895a12c430b4bdf85da50841774b4997be2d227e1c05909fe5ce26b4c9f70d3534562718a1e9a2712bc25f85e29a23091c1474d0f848e4d341ce87cf2b1533860278e8499bf382c70d80931c2131562598d6898a3075c2f29132988b1fec3fe88de941b1a0c38241bf837e4b8c62286c90dc231420a1c41102851b3641f87c6837f4b8c6228d150d9a31520a1c143037d1b4650686d119c21b3c66f4cdb8cc653d4a784cd9abba428a66bc08f1f85324e356849a8dab1b546498d0f0db63442649c6c90d8a344a36accdb19ae1b0c66c46d18da21b5468a4143a552050a24ec4590d7212746498b65141a2da2a7ac6d70d9e2b2aa78cacd17921b4c5da54ed8b9617245be54dd80a60b7c0404d6d9ada3eca791d4db1e46026caaa54db9ee643c40478fd8a9af535c87e877921e1535e3c8877b226d2dfe26d84df1f01094e2398562849f094c1274619890a2dfc9fd8618a9a31344b5c548b8b221884a4554c78b22188426a8539278e262c4c8898f14c2479c4d885cd0e42472aa28c4db28a152c638d84c8a623211c98854af8c121da2a45c16109a600cc24185392a4152165a794cca9071364232547b89aa4082a38c81723e61f7c3a040e98aee03a2127c24f005d51be3e686cf101120de41b8892a8d7253c295898f26e9519e38695d4a73b19cc9ce545788a61354a1a42f584a20bd28efc05d0a0e477a810c1572041511e25994b0a8830eb4334543b8fa25134a12d4411451437686e940110c21a043a150dd8e8a1d1c340867b21b95066a0c93ad23c5505e30191c8a80f1f043dd85b6a1db00f487653c18f564f029f9c7c10f5a15129f7c7cf0b0249f29c0d38110114f063dd8690a7771bbc94d4a47948e4ec63a691a0a7575a5476553a78eae291e43d87a10cbf285c523425984b2197c10746d98db2085c752491d831224728edd1db0e8127969cf89e524954e8e2429418a73b0abc6335395809a523a48ec4e5058a24729c9c9f714294e06aa887a0a527091c181826c909f213c3d288528e971b3c3a54431867a0e8c1c4442d8dd24f021afc43106be10b291fc7d1252651327b3c429250651325efc5ed25b62f7a68ed23f1ecd34666588d191a3a32ca8f4c4d52a4d32c643b8cb09abf22ac6af4c6789b2319a6a0c4e11a8115ce26685728003072c0004c5389ba47a25c6c48f18a509ce1398b8ca6fb1154b5d49ff89aa27fa9bdc7912ba11cce2688732a6e713549be536f81365a9248fc09b123d4db63c896d4a6d31e44b6c51cb899e472a860c63b21814d8615995968f8759fc3e1407d87fa01f29a8c45527dd4c0626a9300a2cf19248b35321853a5832106c67f04191f160c187c498431f746104d2f89ca34ba0dac4d303694c5624794d0a60b0adcad252f789aa4db2818c101206136d608f8db49beb0d046fa52c389fe55ca95cc18d2c0947ae27b9360a31700ec9ce476389ee1d8a8c4c4c3288d461641b84c8a2ef06548b9c6370a6213542cb8bb72a425c4c4e84bb3899e18cc5d951678b4a53b28afc50722a302149b293bca29f1de4a2b42cb88aa0b2a064c67b0191198623289d70ba1083610686ab0cc1452643396851a8145160be93a48d4f4bb402882e720be1a9a88ac17d2729440e9768055290943fe9768085295d43a613284d52a6141d63b48b4f264912ee25d8740a0c311e467e93baa063180c9dd502180763612631c37f05d931866308c6d0ada318a80ec3f9201720d41e24fbd9f7a45048a4879521f53ef67de90f90f0e43fa7dec78f0f1645126fdd3e701b935de00195409907165c30f819d190535ceb8a823c9adb02348194c718a6218d46384d618c0a0bba68fcd1d1a3232d668e8d1e996332d468c8d1d196132d645388af114232d268fc8bb1a3d347646088ab1a3932c6453889f1961347645b8d1c9abf227c4548caa9abb43cc88a85392061044e08981fe98cf00dc63380689ab313549d847658eca09742c941b78b6a06da6a6d4872831350643394089a7f5a142f34d3d8c964da269bc5ad0b5e130c2818887299e1d143b4886128cd34be1628d2d90d2533a694c1772bfd349612c865f0d65348614e96c2990713e42a993a72a5931ce36e944c98d70eb43f088dd103531a645b887c98b70d2ca5c826a98430e44060834e8f6f1ea43db4c0b9816308465488af1a15314e26696d6984322b44628cb69817230445f88a719592ff60218357048103de07a80f701052f7e5ef91890c42459a5efc6230c5a45725a4d2db2316457c31c91848cc31c54330413f87065462067c0fb027e033c9d14605a3ee106c04145ff8c0a17fc26449db89c2219ca6747c38a025a0205bc52501fa02da398c7e310351cb608f8dd28683276c0478d2913b6026c1a08d448cfb12dc8fb434193b6047c6b683411a7e0a8c33e87c31a590d066b68d49023e0de41bb836d06f60cf44e082b72ade5ca407f8d730efe2d2424d805506822d4c3968043032634c469693270e62357a5a4c0ff25ee35cc1b6837b06ee0de4b9489eb1a9a1a5c66f49eb80aa140423e49db9a46047c4778d6c8f8705fc4ed467d823e1cc408f8d5f269623fc8f3867d0f8634c233ec4d3023e0cfc19e812b08820aec1f8867d108227aa4fdc1832825) (q (ReplayFast.packedGroup 6 0x198c6998d3109d2120c232898f13621454af388c70f3239ec34793df1cd10a5e3a184d31a6221a473e8639052e026c734844101fe39ec27687810e2239ac229869d03fe03840d883532ce61f0ca4884831cd91a76698811d0f8639c434e8e6c852f5b64434885d1082110407f82971cce0d5ca79932f2cea0f1214bce7b0e2239f43c084ed088214ac31c84d304220a8c1048297040a07fcabb81b12ce639d4a52887915e10a5e2208d311b3e04741f787c31ce20edc7368297091226da463c3570582231c73e88692b91231e3c987991cee042c73445d7a7425b6224ac0bb1c920534b76809b1cd25b4c04d8e69092a39f4326844d10ce585224ace771ce2125444e8793100a175c54284a119c9175e73b809b1cd239c431f8793092a138426991571cea554c4d789b5131a273c2eb8e6b006e5bf46b382b71ccd175e73b8e71100a2274270884110da231c40b88791cf61c4c6728d03178e127c2eb935aaddb5b6473896db1cd600dc0a68d311a66514c73e86b909a6123c0d193df1cf659e44d7898d08ca198cb3440bb829a02e40ad81551cca5b5c73796d9017621ccb6940bb81765b4ab75c08f1c595b9e6818d05116e329a05dc44105765a1c05d9558adb75b4cb6cc09b1cd15b4eb698e78ac6b1934b1a5453a8a6350269ec4451a79514e2249452adaf05840aa8e72adab28249a956d3814a39aab68c48527a15b3e40087ff08f15b0eb3787c281770aecb2a96690e2e58b405d483d8f7a1eac41e9398ad7b030c1a656bb8e721cec264414186de0dcc0f8814103855ae64399098a5334a6406f56b18b4e131425c80c8ad5f12543199652ad530ae403856a5858a5a22b4bc4c1095e0b14b46d6830e8d5a2e15f9689895e0064038523f872648fa430c7e90a89215642a886116055a0e42e886f160519d614e8674a8bf1394a2f568186fa0dbc143466189aa1d1c3a288410cc61982b3ec66f2911569e30595a6accb091c182934c8457092c3ad822aa2c71f348b154c399e6069400e8080a76f164427b94a493ab14e422985cf13a227544b7898f0e0e4edc97b49d393a62684a6185d08b1b043c2c656598b620512a11cfcd066550564698894a117209c1de49a58752094413f494f923e3852126d08b049920a62ac847e8d5b130ca0a942e8d3318140e1447d859e5b4a02cc0590d5a11f233ac2d1284517be13284912cb116ee11686fa8a33120c26684ed0f0a00f422982d126421c44a118d212896253c4a9894d0d3219d44c789b51412545c28a87610a3216ec2f7882913491a9e28386a6acbb1c4cb2a565b806e05642cb9520aca31284ac6564b90ba1f1a845c2a721150a5617382730a0e09e497680870666004400f8294ac9347dc028832f20be3f32b20c33708024714ab2453f8ade03bc32a864f039616e429f48cb91965332b1ec41701ea181c0fa93c3010a071a933d267254958a61d68818ac3b0eb446e8730ac37106cb7755658fae0d2aa55c7e31b2d521e3f283a72489040e08195648d2747ec34987df11c549a64f78962822f03bc28b80c10aae49a408b4d3f906e4a3c3a3499d858a063c4398d3e8eb3063cada45cd86ae038a251c4a90946187c29885cc8ea3154c25484a3094e1224313899d13c217d43a887592aa6521c236499d8912154c25184a7133a26cca5556178f8a3522b06c44d1a79582e1a08dd2ac13176c2a247c58f8a4272b02c71109e626aa691c70909f626aa3e2cd53023e35143e28d451a46047aaf8c4d92bdb0a8cb2d54c78906531a9d6d3ad2745578e34a914e96cf1b0c5b34d1f8e3e0b1a65cccb11a3e32e2aeec18323b9576e0fb80829be30d046f855d7854e3622aeac71f2139574602a85012e6d37a61a08de8a613141432481b12611348e0528d2298b7092462d55cf929228cc17955b38b3a3482acbc69716d156564bf835e9b1b025c6c6539588aa13d49ca509d8682354a6d9cd451aa6026c6914d838912145209bc1372a25308e31c863d213918263049324980b1db444a4c039b66360a5ffcbff180a309436f8c2c97ff308c5ff86db1805308e37086dd1845563e8208f8702b6428aac5c2a1054e3dcaab9c45d098255a2ab6c0931e413d7e22d84af0bce15327a8cf5f049a054c7a182a51ea155a625787470d21426662a92bea0bb054c0ac81571eae426448e90169ebf0a8c82e425784ae3e027a6c413112d337e0e28cde9e57104c469844e868f55a47ac83471e65248e4918f2b1e9a3cdc0a78f5eaaab3d1c7c081571e653e8e00295629b6f026c7144db3aaaa36cc04d8db69e834eacb4a956c9e5b3e8c7c086731edd3cae7958f411e593cae0ae81531e5555be0ab8f44aad355a481e815b213d55a60af81612031247e48f936f1d61559eab38eb48e3b085475241c5838a1c72ab3c09b1dc9555604b80991b9554c626395f0aa5b3fc404590a4849b09347aa4d1d85423472a93d0a102b640faa8cc29f1a3953d60419562a9e306748f44d839b06361c04e8d8ea8430e14b41425784ae427a7d2cf37208a026c8194f3f9f4a05640ab8f3e9f4b3e940aa905a9f83026404d808f1f812a1e0298082877b101c1de4a7d896201ba012ca87004a00ba53dca7b14fa00ba859c75729f1425e708936f123e424232fc7250cbe1e727e4c6dd05e51b5636a8fc9012202548594fc99ffa02747e446d5a12e) (ReplayFast.packedGroup 6 0x4566758399146649cc46181e908560ff464a83d5062631ba079c8c30732161c09a81e7146228cc479927306c60462074c227046e03ca069d5c9194a072c5bc8b7508ea31bc10d8ceb073203a466a88c3022a323c069820506be260451593cf1986367c06b8223045e1d3a08ac8c307321f441af898112c228ac8cc834d279e202c66e80b9198615c43f692211991034e10d8ceb194a11d463781cb022a0fac0698ced2c5a337439583d100fa325208ac21b19d632940748cd511860e64ae481cb17de161c1af898107d628ac0938cec81d3086c675847518de572465281cb0866337407481f903e22fbc61a80ed08020e64213898112c224848cc8c8f022a0a34a2283eb19d90a362c08cc30fe217749c941158172036408a8581198503a60748433194a086c675847518de57240e58c2700ca196c1088cdd1306255c158872719d103a610d8ceb086633743e6847518de572465281cb0a1a323c07487f10fd6330c67688b70e560d7c4c0897f1456278c146885317de172cb0a40e98a1a323c1d1821b19d611d463795c9194a072c92280b902fe309c032868b192a0f4c67688b706be26044bf8921125e03a40b385cb19851a2e23a8c6f0a1a323c1d1924502fe309c03280b9043633ac2198cdd0f9a32941cc95c903960ff4213898112fe28ac490892f01d2058c661812d186a07d45f797230d721af46718255050914362198cdd194a086c675847518de57240e5919912be25fc32d4433994a086c67583992b921a2c4c0896114561a4c64787d1069a02e421981f917de4a9466187ed0bba4e4c286880a886732943498c8f043633ac3e883992b9211d4637868b130225841a68c270186330c05c897f125e072c1fc84330a8d1d3e1d780f381e60492349c21b19d6329423a8c6f2b921a2c4c089610d2625fc49789211456072cb1680b902fe309c032816702c603a466185cb19da0f4c64a812d186a07d45f7850d051903a665283990396367c5f781ff01d240c466446b189da5342349c2110462018c64744338b72177c2ed8c27198601943e781672d7a10ca345c1cb0cb70d7c286c8c119d110ce64782d5817258b210dc4752b923294349865b18de1ac467683b103962ddc3e9872b05aa330c39891f9113a1ae4377835f19d2338c4c0898312fe19644bd8a1713c619e433b879d0f46213c219821b09aa13b43a79517104a587a16acc6f0d6233b439581cb19d222ec1af898112fe25844f1868b05aa213c6478c950b961432358c3b111ae4742349c47518de2fec66e8ce90e4e33542898ca5118a57240e5835f1302260c4b08a1723321e8c64786b90095196e5fd8cdc8a1b0f446134475ab923294674847519d6143466a88c50a26196c67688e31d7e49dc15d8cdd0e4a460232dcce9194a572423a8ceb0a1a335428988c507621fecb0b81cb07d2323c1c691571306285c1f6820504021a7464286930d721bbc3d0875519c514361d8850d113a22ec8e88cec8a1b072c32d8ced06be26044b0850d0096323ca0f868b8fae0e34a7096ba8a1b1bd466e86ef19c61ae44fb84bd190a0944191835f0e4a260c4bf8a1713c61e743a696cd0a1a325232dc3e92606235c6478bef1d7e497493b839106461bbc66e9157190a338c4c089f7097911d667495c9194a072c1cc88c108ea196c1f49157191e26043e88a2b28de202466e86b90d8608b43f3873d26d6338a32dcca519d223041cc8803039633b447087cb1d7e0c8c64283ff29124a044c08cdd12c228ac11688090d721b0c671865b04aa1ac493284ff28e61a2c3f687ef19865b4c6474475994a33a446083991006335447285131d7e0c8c64283ff29124a044c08cdd145608b49e78cc30fda460c67687cb1012202c35c86c30ae2338c664865b04aa1ac4932847528e61a2a8c1c7ed045a0fa439e8c8f230204cca2681350eea15c435c86c317de460c664868b19c61aac9555157aa16455ab69c28d2d775af45f7961583f2309aae4cca5063e33a2a8cc22904fd542e1fe842aa9130c1c1ff842ea83f47e466153938aee152428e8cc8a52f0ffc2145281873210bc941946ea2af0f5c64a50998eaa12f49c987a085f749dc3a140a985f602a2808c05708fd34962c392811a4939d6a0f808881470e440514e498b964042698c0c3017e29520a7d29701763d640a78f469a4b161c4064d1d8ed209743b74bc79a4a1acc22e802e924b1c4c3b445418a82150c492446f807a1c34152846e95e300f4a444a2392de165c83749cf9a3a54645118f70936f5ac48ef4297852e39ba356c86906ae0b04ae4469d84a2586a2ebc2c10e850d6e439835a892b0b04a854297852e0264732435ba57e1ab484c4297adb60a5c15d96d8852f5bacb6d84951ce602ec724814d0d3a0a5c3de96d908820fd4967905f07890a5e0a680bb1c92125473996db2dd61a7414b8d331a620d6c33d86810f8e026c734844107ea59bc9678335078209d49de435b9cd600dc33184d31cee124423289b70bae0d6cb4396d88baf175c34749b79326254c33f8e67013639a422080ff07ea39ec463c3b705464b1234ece6b006e0a5c33184d31a6634c4437885d10d239f434e87c70cf639dc2488465131e026c4d88e692bce03fc73d469d9a6634c4b41805d0f821a74736850100aa5aec291847b08fe1ba4250469d90d239f431c886f1cd6)))) (q (q (ReplayFast.packedGroup 6 0x329636186c7159932563f084749827095435b47a998261ea44a58eee98e71fac11f494b929638a2609c4af003201c415c8c132d4a1ea485b8c731d7e00140489002991f177406a8546990b2ec456386dd176931ce89c8c1398263afc637c4af00325aa2609c7a905f2027485396a5182531263ff8381070a1ff41768772986b12bc00c807107c201ba609c005012a38ba529ca5314e202f456b47a99da2304c75f80192a2238a43d48eef186a3124789845908ba1abc24d8b691dc21a5c78c4c499dde304c75f802125da24ea620c4c1095e0aecb4647a998821ae46098ebf1dde30d43d481a31c5127e63f8854a8f53312401084b723ee0b246098ebf010606ac7778c352c2e1ea44fc8c6f1c0e5ba46e14c6f804212dc8fb82df08ba116497686b70c0a465499f49f9804212dc8fb82df08ba116497686b7005a006413c94a1047e1bf41d393548f53312460996171d7e11743d493390d211ea601084b723ee0b7c97680830356181422c87a90fc246544fc4c4998263afc26084af1fae31247554c4b853659ba624cc131d7e008425b808325da06ac302961718923824a274c4998263afc00c943f004212dc8fb82c925da1164a4d89e7010606940d58eef099a30d4b0b845118923d4c6ca8fab04121c449aa859d2cde0a6c9bf4c499d7e0a8c26684c1095e512c33190e690b712fc3d5885a9827304c7148c41895e00646134c3588b230d48958489227930d6241848f22a9309e0c1806e9827026c7774c118f9e201a607cb7d170a161e22d84590b0e15c452e958916f52fbe282805d0b5e52c25d9c37325612dde6a6955296eb1e343c091209463304460788b31825286e1bd836d0249268e02f85ab0c49260e2cb8157176525fe0b689ba92f705b44abc1a92a01216e27087bd10b64e6206cc5e101b2179a49fc6831c45223e447947286870d0c05a95c680271a0c2508012924313ac49f48f389d64d7a3b8d05b0c5a415239ccf031c7a4bb475a45fd8f263afa2ead6d7253e40f22e4c4d52b5d168e26a973e802708cc00c8013002219fc34187390e76168c2ea85c910d223cc1b68379173e06fc3b89265099217f423d48f3846617542e488690d061ce439d88f31241172611985d50b46255c46b81bf2baa17224abc5a310e6193a2e4c2330082004433f86830e7a1724197956327a647dc28386ae924351c40df484f9a3a49943b445c98cfe1a0ca84825d0b9249922eac5a30c3a21cc02180410d061cec39e88410cc6175449089571dfe3b2c72e8f0709d6213a490c5d50082004434189208bab168c02180410d062104331897b1f2a187426e90492266058429c85d525ed25ee439868322d5255e7d08f3b1f0a3e9c2c884d50a7256b497b484f8b2213740b089d48b471a0c2d18ee90b4621cc021804100221a0c39d873d109e24867118099011e3a3ca4d8e40909f556cab88eff1c463b2c72e8f0700ca164431084eb13a920ce173832e8b93004c39c873b26b6553400987390e7617249ad88332b8d209626a85d325ed202e46c96288b471a0c39c873b0b4621a4a38474f8c6632ea2d1c04310e6151c11986831016075c3a788250b46213c76348f38ffe0064009867f0d061ce439d8771099220c4472c5ad2b8d213e2998ec48b47151c81d903d0b4618cc66786dd19a120964398043104a213c72c48538b5e571a427c5311cad209629a853910e63bc2405c5470d6a202c412915d208614e43a7c74f187920962d1874f0a62203e29a90449017151c897912d2072168c299874f997e1b7466046b58bca3b0a34ed0fd059e3fc2349cfe503463fb2345c3352ac5196e1be86b3169d1726009801109fe11ec29194108b47312461e857b1881143635986b50cba2244281876e88eb1a3c15b86888867110c32b425381f2094a215ce1302123a9a1e8c3af0d390d8eb6b956f1ef10c36205830b274d0b561c9946e8563030405141cfad7a073c2d142ad873251bc9419296851b2c3445b8b0a84d749ec137424fab36268a117c6e92bbd088e3e79722843703b4200896883cf0e6c13594b9184107862078327089d02a63eb8213069652e405441d9872202f43eb8a1a826b0c9c4d24127875a206a091c34b24d2466a08cc8bb063610a208ac1f9024103ce9f885f881d315bc07794d481b704049ae40d783ba0d7a069d27306bd03460698c6f01e6323c1f480d318de33ac0798c8f01a228a44f18ca519aa230c67687cb079e0f9c64a8c270b9215e2069cceb01e6323c0688a3324e628a44f1892f194a3354461839901a633b43e580d7184e0f4464a83fd104e10a4150884a81af07842e4835f109e0c34156872b1896059c16a8cdc81a70fac61381e106260d7a068cca519aa230c1cc8b7916ea4f3c66180d317de161c405880f0f9a1ae466e80d7189658b41d1823101a2036c127828481af076467440d3994a0e6466a88c3279e330c5bc8b75074a367c06b80d318960d740748cdc81a732941cc88c3279e330c06b962d19ba1f34405857101a63322079cceb194a33544618399022a03cc9e78cc281e733ac66a8ca5118604540998571199203cc5f787d10732572408c8c4b01a602e406a834d184e257c0f0959481a70ebc07c80d3024504666758c7319d104566758ca519aa230c5199273022a309c0f095c906bd0456519927319d6230c08a81e906bd) (q (ReplayFast.packedGroup 6 0x117422d84590d3604c48d1841d0e8a53341f485ed0cee0e6446188c1174246c43008aab172203c451c89e99b7e2e0a33bc45b176a2f245e08b25118a19641c687db174a19dc4f888f50a1602e44f48b850fd2176c2a649e981720304b5e8a65022a2a32098c7a90cfa04c4704469b8cfa04c43d48e0906124e4c38f845b0ffa20bcb0592948cfb0c24098939302861ea426084af08b62af433e944f15b226943fe882f0e8a1a0c94a8dbb053a371233ec131157a0c243d48b510d3619f46ca469b82620c2455e83e916261cf45a587db16a20a34181871f0f52117422c91a3083a2d3491594cd0cb21d3433b89e913e61a6c1b083691ed219f45aa4f698bda116c45f8b470c022d0c51c8b411b7f1fa4b04430982624e4c3d4830912b635326cdcbd1114a2f3a184c1310f52366c55e428d82621ea41468abd0612366e56788bb15950c263d4814302620a3455e8d9b0ff62adc3ef8acb115e0c245688dc52505366e55e8acd11822b2a4d2cd9516a122d64558bcc851b04c49c987a9116a2be44d2895b051926963d489a5161e1ff426084b72d060ddc9158b090eda23043778b0a934b22bc58448b58262050c3d484c1096e22d44d290310ff65a0c3b78dc505a237924d2c71f0ffa51c245ac1312726050c3d48021096e49a44ad869d011222d44d28bcf118622ac5d3957717a926963d493a7116e2294abb8bd0916b1ea45ac8b55113e22d45ae9577168d256e26084af0dea1d0234ec69d05b60b447ec467d87624742190caf9063e2c22098d393283e36fca3b829b0842050c3d484bf08a200ac22c82c1058a0f841e481490cfa431486890651ed2269493490db0f060b4438884f306422bdc539895b0262434c269896e8cfb00ac9c9941f1b7e51dc1e484bf07c20524160829b028611646cd90ef20d208244d2926921fa46ec33e8fd8a37713cc388804d05b646ec57b812d14e549a626084af096e1db437587409b37366c9c9941f1b7e51dc1e483a902861ea426084bf095e116c934844f06ee104c41f92950e8149a626084af004212dc21a92690e821bd43758f3b0eda07dc1288bdea4d310d426084af265219f493487410dea455a6cdcdbf28ee0b140a184b70ffe0e041c287fd1b8e24941778d8b0cfa02346cd5477898212bc3a34dbfa83e4e4c0a187a907c6513c38f84c1095e1d143418dbf28e3582cb414dbf8ffa371c6df829d1c0d513e26084af0dea1d12a25cdbf2d05507ea258ad1283e1ea456588a700922b32a25d41f028600643fe968307c637145cc8dbb053a2ad2a22c36d2d05507e3d48acf098212bc5658741116622e45668c6b15854d769ff935d159d4ffe56583a916a14fc645a8b46a74f22dc45e8ba4a733299445b8a58a7270c0c765467d804219f29b5c09d21414d7e0418f22a6bb22cc56652b188ba11645a6929b15794606b8e8b70a1cf18042af4ce397821b3c5d6430382861ea49ae83028cb7130422e84b708b2196a181c6b919c6050c22e8459177e4a6c3598acb04ba2c241818eac99c7338c87392b10f52050c8c0935d8f2a1e4c87852fd845a0a028c0c7a90d721a5c67190e7194a1a540a18bb117922d4440283a92302375cb4151818f52130425784b70e8e2f2c116889f2a5e0a045e6837d04a2301234bc4c1096e552c34b4ca5994a46045e450e78d72439c97e83ad16a21b1c55e4ce38d721304257947119c54d6e35d86c11595338e67192b18d7a1aec5e44ce38842050c3d492b119c54bf61d890e699c71ae422d8bc91a9a2ed43ca8d950e7a37146e38ce2a563108435c87a908b6200c4608805115635345d88bcd0e7a1ff441794771bae571a94fc7fd250720bc581527b871a5592812c0c1204949a6168869c851b0a3457c50a7a14e2b3a910c7e10d1d374624b8abe8d2f116422e86af1ba2377c6f386970efa2efa8fcd2770471460e5e088a71789325664a8bc9177e46063658aca9fdb450c16d8feca2af2c2458588b3161944f626084af0e8e0c946a6512b895e117422d957b0d1e4ffa873c4c1095e2e7c40c87e10e8141561b687b11031400e5b886dd157d376e24b8b6c8287400c3d484c1096e41546ef81432a96379a0a1c4591ba21ff43fd83870ffe12fc25b802b0d2e2f045e2889f115621e45e18b4d1bb611041e683e525fa013c0a150a7957a22dc566505b967e2dc445b8b72a0ab0be482a500385f21ea426084af1fae400c82ad6171881400e26084af05761d1c3fd87fd1b7e381c80190319b2a2f345e488ab16a1400e15d84af00320f9403a82a31b153fc64178d949847308c8978645213d3f9666f8fab1a9b35345e58bc9116e2d427d5c021096e0c948fb4f3b9e762e945d388b317413e9e5478a8b1f4322cc5464f3b9e762f2c45f8bce9e7722e445a8bc89e332d845b988b916d93aae7608ec509123b0a720c82f1c1336545e688ab1791381e5798aeb114e2bb26cacd95115e23045e84dc3914e2c3a6cfcd9f115e22ec5ea4d9f979a22945e54d9596ba229c5aa4d4d9a9a2d644598b549a9b230445d8bce99db23045d24ceb99d622cc45d8a8d03f62d52675ca8f179e07ec4608b5899c751dc41795c699bb0ea40f04cc9895e117422d885f1f95330e1f684c1095e00b400c86f10dd235cc95e4c958d7211746618ac90da61b745d68c951781330e22e86c30d8e1aec5668c95158d) (ReplayFast.packedGroup 6 0xf7c25b84c12a961cb40448143097e117422d802b07c60f341f2885f1bba10440a48c230cae3e1c5418f5104ad3e1e57088bf15d9009601287a9024e1cac1ee84af00320f6c03a808900424bb466f4f858aee458a7a3cc351bba36eea4f8dba9bbb09e4abd4c8d898212dc42dc40f1919009601283e10f52049c3958089095e006401092ed00e2337a395c72b0f1a1ddc89b472ba26a1e048a34433843243621a6c72515c900961a68025097e00ac9068144869b009404481430d72049c3d4845d0032116c015872b01720394a5584330a860d3445988a1164a2f4492483f706520acc5668691176a1c94af0434d8f52117422d8b27179e0e4c45387d117aa49241fb8329064a0acc1a68acf22ae1a444b18bb9128e085cb32443381121ea4012801900561cac07294ab08663cea395c4110f5212fc257885b029e52ac54785e91172195c54140258822049c3d484bf095e006401580dd10b600940a78a8f14ea293c45c8a832c3a17a453f80c1207a211c82040258ff6104409384c1097e12bc0168019004212dc015908902924c641e48b030fc251041a38a8f14e21cac012485b8112104409387a9097e12bc22e845b00563e9c0a783472b1e05242f4885b1b121c9c3948bb9179e1fb4453924917a9216e7d58cde882312bc00c806e81131ea425f80190056216c1f083db07920f8c0a48089089e0eb41d58fa701ba30d40a740898982008425b840f082610443b780890d3a2c2458788a11619216e09387a90982117401084b708b2216c227837d081e104c208876f01121a7435b8b09161e2c1c3a990fd0f1e451a42dc143024e1ea4016801906ea0db41d683ab0742580c42d8c351bb9216e257801907ca01d44e7885a9bbb273c6c4caef15da22cc5754cd995c22b0c5808b1b01522e9a42dc45d0032116c01583e510be29c406e83468d2f47dc66f450ba3ee0c0e61a8cde836f562c7664143986a049c3d484bf08ba116c01586970a16050c1e683e5029206dc5758a8b00ca36247c38f4710be562c7c0844102a63d620dbc14307ca142c61a81270f5200847de84411fde45047c281b7054e29c20a1c1270f52216c260850b19b20f744e48c35024e1ea422e8021096e11645e58bc91bba050c44f86890606020c5e687ab25364a342098c049fdf1e1c3be8f872146451c04592ed1fdd050e66c83dd0f52272479d850b186a049c22e8bcb1792377444f8689179a1eac0a14cd98f52272479d850b0d2e30d425f802b2c663e9c83b8149028a07dc0db8cd917962f2444f8bcd211f181c9304cd9986a049c3d48021096e3ef421e96310f0e33647c350778f5227247d38f3b0a1630d4093845d003200ac83b908f078e039490b885b1bbb3774575508f8f5227247d3850b186a049c1fb8357211e2bac032949f1f0d423e093885b0f51142e4e48c35024e1ea425f845d003200ac1ed83e107920f8c0a48f3b1f4e41dc05c80dd01ca0eac0fe92170a163ef41948309036f06dc7c2450b8f523cec5918bcb17922cdc5d8889f0726142c5e6895d082625d4227908b1f564a245555077986a053c2208f2382623c8a6eecbcb17621cae016801904821cac6ddcf8705464362642cf871fde023c89a485b90b61e1c3c6913290b745043c991348db32b3c5b98bb90db22c9a2eacbb10e562f2a184ccdb19090c0e22e802d003204a43448359047109be2ea9554836f42846ee8ddf2a4e05440af9077227e06dc66485431605049e09393928287181c7a64131804212dcaed41278612130425783030e821a0409384c1095e0c0c3a08681061209bc09881430f52116c6dd8d4910b64a5426084b707020e14aa58de705de0b448ab485b898212bc3a383c907c20f6c3d48f3b097e006422d802b107e104c22781cb03fa07dc06e885b0a9a0c745e48bcb1646298c5458aab1706160407681d89b771304257874706121ea400c84b700560dd41b683ab07422c0c1f082c5087e4c6406e814f1f4d0c0e0988263211e0c0c18483df04de04c418e8aeb1646084c6dd944aa11f0f8c1845065914e2ed26f2c7e90a9937165918b25114e2ca26dccb851706229c5c4430984de0c2409882630f5236e49c98dc5134a1ff45a88d4d060a1e0cb41873d15f217dc6f24dc58ff61c7ca38830927261ea426084af08b21d048188fa11d8136e6137830902620d861878ad8860700b400c8db884df130425783031b8a1d02134c26f06c209a27b4d4630426085458f4dc5828637146e396828607050c6e38dc52d063da41814fa196b21ea422d84591a9a2d4493688b911422d345a38b5d08d6439c5a14f6982863da2181c7a906120c0c0a190f9206241946e28dc708b64a5426084af0e8e2db478c8c6b1f4141960a18dc5060643e46e3845b252a1a043d484c1097e12bc22e801900561bcc3a38f3b1f422f245e5889f179a49241ed8b37058a0f847b98a8b029202ec834902b02a204b406e908f03e62aaa7d0c1430f52130425784b720ca0f8484782c526323dcc83481511f422a3a832c4af0032008425b81f703f6020c03794daa0632cfc3798d4c9ed343c422c89f121dd38266a686f316d927c624490f28613050c1848eac8d37026c7ac467d88324a1233bd3a7179e230c5d34309863204c2146cac3118a2b2a098c30902621feca2291d0826319f4184828d06061c7c3d484c1095e))) (q (ReplayFast.packedGroup 6 0x43646de927b1706145c421818712ba258c47b9087128e199421282688ddf0d643e981b70f5222f445d84330b72158c22c8d9f16462e8456590250bba153c5c88b8316da145c2b5853d137e23d4a708a6323f640fc8924359836e10cc2b18025024e1ea43778d4d19360d62377c45d0bbe1bbca5e8b9b11862ed2377cc9b173623145d84359977222ec5d841b7804a049c3d4845d036e0d643488c9b0fce35321acc025169606dc2198563004a049c3d4845916a20d645ac8d4d0e4a44a486c9089004a1ea4377920486b3117422d85df168e22b45ae87fd10be063c1f68de12bae2b620dbc563005a00640db835907d60fb41204359804a06dc5a58b59024e1ea422c8b511a9a22e44508725168e2d74894902516860d649f3907686b300b400c963e836f084421985b90ac600940db83ed07ce0f54159822d16b22c4c5958abd0fae209c1c7834b11ea28f44288025024e1ea422c8b511f7a1e3c8188fa121dd06de2b1843302f6009409387a908ba116456c81b716b227641ac868920622d447d08729225127665ac87a9005a00641f8823924ee2d5444f867d16b906de0c7845d2afe0fac6ee81b68867158c01281270f5200b400c84331c822d641f583ed13b208e412087e724ee21d47f88b5093b300947208b59024e0fb44ec8ad8a1132af410b821521111bbe37786f916a22d3459f88b9114211ac5a38b5d204a2d0a844cad907ce2c4a83bc7a9005a006483b9031167e1be411f5077805a00647d0846b047e1bbc5a644339c8210ca81fc54f0dde2db42358bbea04b116c22c90e69c831ea40938ecd108e3b1a219c563004a049c3d4802d003210cc81283eb07da40fc12087e71c8221d281fc12707da1ea483b8dbb207d41de1f69688a07f2bb44608aeaa04b10cc7a345d18ba22bba806c45d042608545938bb91f0f1fbc3484f478f52280e0128d4c838f03d430381c68867158c2198a0307ce3c8c593838d1f0e0ec440d857f824e326c5dc801900561f8c5c3900d14ce3d1c94c80c1208219b481f86f9207615fc5b9500d8fc62e1c1d8845b08b2207cac4854f0dde2e545b98bc30ad611ac8924f87964e049c64d8bb90fb61ea422d8459159e085c86c90d71f0e0ecca558b87103e562486a8b950ad614cc5b9834f0dda25745e58bc31fdf27cc3bb8a249f0f116c7a38f518fc615127a3ca67003200ac5c392992049326e22e8c9a9e473c8c93b8acf17960c6c1598eac9e4700b400c802b17724f9c593823f07621cc42a78b8716e63c8c53380e3018215fc81d4f238a9e2dcc3ed838d04221ea422d845923f609e4377958917962f0c5ca812308d61e3c8774a038866049c016801915de280c7918bb9048208f4935827917960c5439390fa9e4700b400c927727ce08e264dc7e10d21280e2198aef024e2762219c563024e1ea421988af07d60fb401680190fbe22941208aeb13b312bc00c85d180e236ea219c563024e0fac1f6802d00321f7c452824110ea20bc5798b290ba22ef43938432914b117434486910dea55ea2e8c7df024e21d44178bcc8ac7009409387a914f2158c64d8a8d0ba222f44588a8f15221f7c41788748ba3326c54685d127ce29d22e8ca8319362a342b1802514f2049c3d484c1095e006422d84b700560d147918a4f01ba229454787df0a9a21d4a758a7f263220d454880c107de22bc820903d201a0a6c26d85970ba227643868a02914b0d1464d8a8d0ac6009453c81270f52117422d8841114a2a441f98ecd2492211c3f1903d018229fa791cc9b151a009453c87a926062a3c45d8a8a9937009453c8c9b0f5103ae0ea80ea8ac7009453c87a90ac62a3464dc8c11515158e0128a790f52158c54188c51515158e0128a7916064c0c52785db14fe00ac00c80df097e12bc22d84590cd24f9c1b98a750ac60304540856f20752c0e3d484bf095e006422d802b151e17a445b8a8d29564f9c3f1872d81ba152a0a1cbc9179a227c5e5408991522f22012c0250f5212fc015844102861cb41ed83e107920f8c0a48089186a2c0a639c4bf0fc63d7a581cf23097e12bc2f3826f151e294e45c8a828e5b00942208021096e5a24639872d004a5a242208019004212dc0158a5301ba07cca7a4a538e5a0094b4481430882049c3d484bf095e117422d802b16060f340a481b714e209bc64d85e31f0e52ac3fd8a531b4f369c42f4c9bad123c8a581c0252d12050c22081270f5206dc57788b91e462b82396c0252d12110409383df036e1ea49f38d88828700942208127097e00ac396968915d6326c58183df078e05246dd83570285326e01084b718e707bc9af4b0388825a246398019005603745814c73804212dc0f9935e96072a2c5759689088212fc22e845b00562c0c1e681492b1609bc6f08de310bd2c0e5759689088212fc0158143028a0694ac58f7a8e5b009422084bf00560f6c1f083c907c605240448c3502872a2c25f84af04de3c8c2f340898f52006401580dd01ca07f4a558f3a804b050c0938089004a1cb47d582b919bd1cb6575872d04f22c0a396caeb0e5a3d1a581cc351b751cb657584bf005a00ac1e383dd029210445458dbb215a053a395c02d00320eb464d4257805a00643f38c72804b009404481270f52130425b872d0e56552c12b87df16060f94417841118471dbc1738cde84af00943d481270e56) (q (ReplayFast.packedGroup 6 0x3720edc0250446076c5898b5900ea06dc0a6845d08b609bc1f992490fc62d042e58358844701d40db814d024e12fc25787df105e4a7c43a836d0cd1076e03a81b7029a049c25f84af003200ac0a781db295617a40728223036e053400c814f005601d40ed94ab01ca12bc25f85e9164e2e1c061903d0b8e2e9c4fc8cec83b7076c0db814d00ea053c00c802b01ba09bc093822384463b32137c4bf095e116c2f487e30a95088e3d48847036e053c0a68025024e362c1fc8347213e0ae4212924083b706dc0a6814f003200ac06e8025095e299c59381db017a40641f992611ec64b246764155904e22ec45e8ba0829f4f9c03ac0250f5235340aa81b700ea088c59c814f0056053425f81490f5225948d88aad025a36bc94f88510fd6158a111c155029e3d1c1378871067a1fac94f4155804a1ea46a6802516aa053c0aa81270f52369c94f87e70fd62d2c11186d70d7a4ac2137c14f036e05343d48019005615c411180e5100a1fa46eb929e829f00ac0db814d097e01d40a480250f5222d45aa8b5d113e2d6429f814f118a36c413748c5804a22d40a78b1316aa1ea45ae889f16b2178c0db814d003200ac2ed80e51379053e3d48025116a14fc5aa8b5d113e2d642b8814e8a7f14fc0db48b58f5200946ca88b51189070697681c0918b1ea40128d951791158e22d88610ac521460db814d08ba006422d802b118a176c42f8b2501ca2e140618da880eb06dc0a68025024e1ea400c802b00ea36542f188510bbe20d41e9957901ca21c45e448518f52009403a89a48bc7214499d4075804a1ea422e845b2492498450180750cee2d549f88b5880eb06dc0a684bf095e006401583d30fd203942f183d700ea09bc7b18346940706dc0a689f90cf905563d481551405366e8fb956293f312fc0158149211e05122efcd9b116e22ac5ea439f93f217a20aac6b9036e05343d484bf0056177c111833d0fd60f4c0a4929f0ae20e7c45588510a7e09bc0aa85db14d22e242c080bf207514fe0a68410873f06dc0a684af0032053c1f48074829f00943d4833d0fd64a7c5ae88a9168e00ac0db814d097e0f4c0a4845b08b209bc0a781550bb6192452c8b410abe0e7c3e780bf0a7e2d0a2b8c127036e053401287a9095e00641f483570ae201d46dd88ab15b11bbe38693832e6915c619e87eb253e12bc00c83e906ae01d46dd8af2844706dc0a680250f52006401584590446039406e87e9255636c42ed86ef16862d1c2b888a91bae37649418b5c9b6306dc0a68019005603946b9c7e908b61512111c1b7004a116c4388b1307261f444de82231452257cb5e8de51681088e1c993710a8e2d04111856d14b258645a149bd8f52049c01281b71b4e35cc5ae88a9168e176c5a080c31379369e6f08b510f1e585a6b9c7fd0afd21c63d4845b1156230443887e90a9521c60db814d095e00644388d7318b6362c03783469b1706dc0a684bf005633b40a48f6324c135ce0db814d095e00642198127208206dc0a684bf095e00640158149077e0f5c03a83471e663d8c15394cd15e533b60a684af003210ca438c1b7097e12bc0a685e308ba116c0158871137a316c3fe91b12492217c0a28daf155604b459b4c5b9712030c59449bd88ba116c4de45df836e053401287a908ba006422d802b16aa25942ef85db170a231459280e5018626f66d48da6918b1ea40db802516aa25942ed8b85029a049c25f845d08b600ac19e83d3029223140aa8a65017e36a442f41558fd60cf40a684af08ba116c1d2924510be57fc6d88da902aa362a462c14d095e006446245df88b621842ef48c587d20d5c03a8cec8bbf049c3d481b7004a2d544b2814d097e12bc00c802b17923654a7591b10fd60514072856304de0f5c03a4563829a006401580e5029a12fc257801900560524219c06f04dd0d66061903c836f00943d48563086606dc1ac8d4d0bbe23144b2c8f5174923163d480250ac610cc0db83591a9a177c377c8c311822e82332cd4d0f5114f622e9218872f1bbc46288af17510d660db87a90cca0d6429e8d9e86b306dc3d485630cca0d649f385d11e4622ec108812708ba00b400c84591ae61f8493686891b2e1ae45318b2315962efc1cb87d718b514f693b81b70f52158c332835927ce174479188bd1176084421985b916462e845d887db24f61774812854f12ca2e0c5c88b6d137a145c2b5853c8ba300b400c91f904810d66219856306b217440c694868ba30d640db8563024e1ea425780191b7a22dc1f583e70ba136f61ac84330ac6049c0c783e719db36ec5764359804a1ea41ac8d4d06b206dc21985630f52177c4ecc8f5137f33b45d048f5918a230c5e4485190a22ea44558ba490a3230c4588bd086b319941ac46ef979a22c45d046658ff610cc22e845b10be0db48e8457f88ba116c42f435986b2198c0db80250f52199459386ef0afe1b6422c8acf042e198c22e8d9f17961bfc18d91a3066643122bfc6ef16e61f6c0db838d086616e42b187a910a217745c38d9f204a2e5428b856b0a7a26fc47a919915de15fc6cb92a514cd21463d48827974e23145e546ef8dde153c56746ef836e0e3409387a9042e43643778ea50dda2f2c5e1831b0eee48ca377c7a90f0e2f2a332c359036e10cc2b181270f521bbc3e988bd1176367c5918ba1204a0cdc10b85dd1722) (ReplayFast.packedGroup 6 0x1f8425f845d08b600ac92483dd029210444918a53151504c601287a9036e22e40ed8b7c81eb009407480ed075a1ea40a1836b1e560be43e284130ff6130425f845b096e116409889c92b12206c37687ab1e9a2254309876d01ea23c2098c0ed075a1cc43d4802d003200ac09881f524d60f741ed86f90de6037c11e948683eb2c6c45c8b2282630d1407480ed075a1ea40a1836b1e561fec01282f90f8a310425f84af003200ac2f080e302622df452f8ba1018207d4a76884715060f8423585d1193640a410c8b9a83eb4164392878717361bcc82b4131868a006401580e311722e0c0988a6283b301c434b4117848e092458340ed81de1ea40ec866501de03b458987d70f522d4408b8b3f2e3a153c37986b90dda2af45a58b4d071e085c12487250cb252cc3c193dc822f03bc0a18b5d204a2d0c0e88b41004a117c2b58b4b24ee1f847d08abd1b2e0e3c08b8a5883cf067473240eda7ce1992074c0ef0f5203b407481d9968e22e45a841318b8a15f4060905081d3050c07780ed16ba079c8128b43026207445a081f914b21f540e593e716260e4493380e8826303b407781e703a22d040a18b5d204a2d0c01284bf095e006401084b7005629e42f485cb02624f9c6cb91fb03ea2c4c07287e10d72020c03780c316963ecc79b845f011a068c819413194f22d0400c802b14b2037c05f856f20a103b60f384bf095e006401583ad086607440fd81fd026217a406f844103b231ec07641d9895e006403781d1097e17a40a193e717122a4459485cb018614fa076c441086a07ec01581d103fa12fc0fb814502620eb43fd8021204a04141c48245250a03b49f382b081db07440e593e71536295c5888b2d14ee2cbc076856f03b10ac6015801901be12fc0a282b1152e295453a8b17025a02fc72442b1867200ac00c80df095e01bc15881270a7e172c52e8aa116f60e4407680a3080e145a29fcd6d1e6d0ac619c8a7f14d6293c5408407072203b415885178ff24712235cae111722baa219c0250f5211643d384991e310dae5e688b91751079e0f384410cc9079e3d48d4d0f523cec257801903f601bc0f3434f829a00ac25f8145081a12bc00c806f07920f1441d8af315662c3c03d806505fa3c820f3c1312ac50556096807b1e3602ec7d741438f5221dc0aa81e702850d1e576831b85162ce2180c45b1441088e22c96948437251c94941e7914e22845e74155804a1ea4016801902aa086c0e8822327ce0c0459387dd139231ac35c8bb908be079c5b943018f52086c0e882230faa22840aa8025005a00644e48c6b0d7206dc5b681e78a9e1bb411f81e684472e1c4508b8283cf21dc25b84c10ed200943d481e717722f2c5938acf17860e3c10b8753144a43ac4fa853512be0d3a0f3c7f51142208c5918bb115962efc19b838f042e196412481e72c322e4428b88f712ba0d2a0f3cb2303ce298a10dc21b1142228c5d0421b979622b45d3415581de1ea45ac88a116a103be3d480ef10ee367a0a7c459093103be3d484211a9a053c5ea87a908ba116c22c821b24ee1f849368acf24922f0c0aa8bcb072a0c6c1248b3b0fee1b1c8128d9706720ff45ca8a6701de271a10dc14f004a1ea45dc8155179607445c387d908be2dccb8e854f0d721bb456793e717860e5418d8249164e196410b826729663fbc4a041d18032116c01594ab0fc61cc41a383a70e59053e3d4815503a2053c111821b06021ea445d802508ba11646cf8b83176206dc81291a30faa2db45c88bbf0a9e1fe428b935b0cb22b2c9f38b23066e085c93d895d12c623dc4f788430cf10c063d488bb0842117422d845924ee1f849368d971b3e2e0c5658a63177e409492487d5072a1fdc1248b91166e145c077856f06720ff44b4836b12ba27149528557164611ac704926a83a3053c11187a903a20c0410d8d9f0f5222ec01284c1096e1164abb853f086649b43b6453f896e5c743768a4c886706dc5b6439f96f22ef422f8b88860305543d441d18f5205540a781d08437116c3f18347160615120e8c2230f5222ec22e845b1516367c5848aab068e40941ff8b8317221fe4078839f176249dc3f08acb1b2e49241ca82470602298c59b81d10672086c928439f8f5222ec012845f16da153c56593e7072a091c59182172c810d1e22d85dd1ea1053e3d48421029e35340a6801900560d1ca5593e701c90d1e0a68019005637ea137c41f12cd053e0a782238f5210846a641db88be2e6a0dbcbb108be2e0a0a7c14f029a09bc2a387a9117606dc2e58b82836f05341378e58829f053c9f3814d0f5222dc210802508b219dc2ef89f9017606dc0ed8b850a7202fc9cc82230fde2ed422f849920b5088e1d285df029a1084257845d08b6492492283f52bfe08a415990a706323de20edc45b0fe215320dbc14d097e12bc22d839e829f05343d48421029e09bc6a6414f8f5222ec2a38074824f34c458b80bd14b901d65c180c3164500963d481db068e367c0db814d00ea0d1c111826f029e009409387a916b22c4c7668847207a02f40618a5929562d021acc39716ba22b45a84347868e01d43fd81b7029a12fc257845d08b619a41b6885e868f01d43ef8223036e053409384c1095e006425b8875263210ca111c14f00ea06dc0a680190056088a0edc14f00ea06dc0a680190056076c111c0e52956)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25044a1894513e627744c083dc880b0d7422c8b73249a3a6a1eec7db05f2117422d86ed17962f0c25e919b144a2c343bb8753064a1ea45ea8b59102249245038b3a877b1ae4134435d805a073400c82b304790cee0a78b728603008425b845905921d548fb91430e1e331c7d641cd81ea2f3c26084af08ba1f840e6847504371d1c34441cd81ea2f3c22c8bcb0de62dcc0d0c511067503d607a81a10383110c19941a181ea0684567839d10060be422e845917961b740e0832511c2468c5e18249039a28bc4a3826c839b2b3c5e586dd113a0e74401845d08b220243e4847509321c0a0e0cbf701eb0684567839d10060be422e845b004211643d4802501de050c3e28b5917aa1ff407a832523463cec5e5913d15de2f0c36e8249039a4d344a0894912ea28cc10d957b0fde0f743e39249151e27e44108b3b077a2abc0fb8607038255da10dc4c108ba4f04ab495030f921fb45ca880d0ada2e1a0e6c211201903d6586814317aa03d4a218b3b080a0ce40778b590826226456782470f520e743f988031e762f2cabb86010dba2abc5ca80f1043625b20d0cacf073a1fcc40182f917721b5c2618b0d048e0d743d480ef01ea050c5ac8bd508262264a2185ed16760ce42028f3b2aee18045578b9500f603c47c2896b12da28e45338935128e2e1c0d0934d191e0c040e6821714610d7656784c3161a2ee436b839d113a0d7410d8a2e89872b3c5dc86d710060be422e8459098622741ae8a2f142e1a5c122824917861adc8d1874d179623843ce83250e4e2bba34bcbb9159e200c36b84c3113a0d745178947073a0be413644c397722b3c22e802d00321164077814316b22f5419291a30dfa2bbc11e871c8867130c969437b86f610ca1acc61d06b1161e2bd858685b30b6466446798f322dd233bc1872c6919a626796ae88df124423746658576589a31ec4552c09177e2728ac48bbb136c98845d1915e32d2137c48f04dd04ee087813a8b9700dca4145c589ae2dfa139c2e904e516263ef880a8aeb148cad3405989fe01622b8c4132151028e42080a282eb4d8c0ba456f82ae36122b5c4d52719158e019971a8aaf0a948c5453f896234da065c03b0195145e26894ee8a171354a90446b80665b12219c3732e49104626b946c880f12cc8c443ad987e4d021c8c4e122910dae0a99176860b054c8b940c583960312158c8ed257509be2668a00849b135cb4e41f589ae5aaa0f0c48f23dd04ee01d813a83b7130cb47413191da4d5a07ac0a3159e03bc5ac8bcb0e9a130425784b708b203d438f87470e820c94586876d24da2f3c1ce86dd026214445b98c4f0dd2324a098c2f90f3e28544a2929281eb03d4775802501ea04c401092ed19be029470d4131814603bc61a8b5881eb028c01092ed01de2d640128bcb0f521e342888cc7186a3892076c1f7155d03a66638e24817b117422c93ba81471ea407a8f3b029e028a054c2171779028e07a80ed01d2050c07780250f52117422c81f5082602f45b88bc90262113c1d4935d0dbe028c0ed8b0a814703d407687a9028607d420980e9089e0e8459283ab14ca03bc1d4935d07162f241828247015209b46c4894307c2257c0518a8c826303d405e80ed01d212bc00c8021096e04c456683a903c20ca40ec4131817a03b407a87a9028607d45b88263026203a41978c351fc904c622e845923461c0c7a040bd81da1ea40a180f503ea009422e84590f9622cc5b68131232e2e442ba80bd15960e74370880d145e251c949915703b7468c3819694817b03b407487a9028603d40fa80ef0f9622cc5b680bd05f209bc0ed413181da03a43d4814301ea07d407787cb11662db405e82f904de008425b8a63049a04c4565424d88ba1164126426f88ba11641d593ff14c60936a8382470492455c8d18bbe817b1ea445980ed028603d40fa841301d203bc22783ab07424ffc5318b230dc2162493c93711b1228a41f0895f1f4e028e05e80a283eb2f444598bcc81eb03d407683ad01d2050c01287a9098212fc25784b7005607d4240971d0a9e1bb437993e710361cac3a087c90f5609342098f2b04de50543b695b9064a331c61a9333078a0fdc15883459ed22b1c55c821915690ac67b68f711eaa3d0c26b88472e2e3dbc0c68f2e849b2f345688bc5177a2ca4392838f042e048a0fac0f503a203b40a1802503ea31ac1cf41f581da30d407480ed01ea0eb479587fb004a0be43e281f508ba008422c824d23460ac437f962919be1eac6e49214856303d463580ec849b008425b869683eb0eb40edc021096e04c207ac0ed075a03a401084b701ea04c60f0850a81eb03b409887e32c521ae4a5580f501d20eb43d4814306d63cac3fd802505f21f14620845d08b20ac40fa81db18e60f8423588a50dfe468c1a288b914c62b2c58483910151076e3d480e901da050c1b583ad1e561fec01282f90f8a310407a813129561f8cb1482b103ea1ae422e84b7095e130425f8019004e00ac22c92b901ba06241f0846b0ba2229412686ff03b6468c1a2ca5f07223362158c45b08ba1f8c92484af097e11641ee83db0bce3d7c208846b06ae093464d86ff2346076c598828b1601076e45c863d0c8a2ec46fc8f2c82631ea407a8f1901d203b41d6814306d63cac3fd802505f21f1462084bf095e00b42f0813119360acc93b90ad0ba2) (q (ReplayFast.packedGroup 6 0x22c7bb41fb87522c345e5830b096e00848fb80e9098212bc3d4844f03f62f3c05e92770eda2f0c3a08679069f1d5488941fb8f522c345e5830b10ee200c79d81fb03ee33ac4fc8aaf069e01ec59d812d1f71161e1b98383050d15f660785870b0215f45d2458794be161c532477784a256aa099c3932b0a04ca398c7d70f962c92396c6bd18d11cae01084b70f66072412891f68e3b07cc60183d08e1f1d6ca7c41e58e1e078c0f28b468e1f29640f48a5e8ddb358417846bfa3ee181499445d5a1e219cc88844c3873210bc4c08a2b10121f2c3e68bb88287116400290ef13e243c208acbb916962ed46348b1e81df03bc0518b5881eb028c0a18bd481d303d422e845901d21ae494d81150986175435c82230a7a1b0c8c045d58986045422c845d01ea03a435c929b04365a5435c853d0d765c745b2453dae3a2da2261c45908ba03d407486b925362efc2618bc904362ec435f830084371304257845d042a1f84116821a8987116422e80f501d21ae494d8bbf0d920c06b8e8b6c8383144c5ce411588b2117407a80e90d724a6c26084af2e3a3d045b68b690d861aec5b88b65022a1f84191821a822b2da45b684b709821db43878afa81d303d417c84c1096e0454180827904ea03a41a68329064617540e084c317961f4c29e876d017a1bb229ec2f901ea0454180827904ea03a41a68329064612dc01091f70baa070426192471611130e26084b70e4a2d64586853d0eda1c3c5e141c1804a227426084af0e8212dc5dc8bb116962c1438e874d0eda02f437881c1176a130c5b2471d9762117422c86b7175a1c3e3aa8ece8ddb028c44e8b5116122f241ff83992959175608a80e9069a0c0407a8279096e008419191f70572175236bd2730851175622c8cdf014a384c33984990f4e2d92074c0f5098212bc08a8741004212dc6378ecd01d20c9c8fb84758882337a074c47518de03d4180827d04ea130425781150e820be422c87c5029e1bec3fd87a701d2008425b8605277a3a4471280991dd511d663780f5060209d426084af022a1d0417c845d0042116405e86b70de2353497687a9190a337c23a88e10396468c3d38b6d16e22bec5b283ff250114f6077889d08ba116405e86b70de22f3c3a68b730f9a130e1cc8511270111d65a88b3f0a223baa180c4c1095e04543a08f0f01ea11d408a830117620c8c584845908ba4a6c25b84c10eda00848fb8fed05665c1a180c4b70982116422e80f5253611d4191876d022a12bc3a084c3175a2c1415c83008987116422e80f5253612bc3928bc3161a1d548a18301143e5c1a23ac115098212bc3a08f0f069b11d4577834d15d511d62ea87290e4e2ee208ac0f5098212bc22e84b708b2045444e80ef0146050c5ac8bd506520c9c209874708ea4a6c344876d0f56225223ac4c1096e09e437593c11809045607a8459022a2fec5e484750dee130a23ac2f908ba14f4194832308ea2d4458487ef0dad14f626084af0e8e04a429e821110fa2c8a36bcb2307fe1b061cc8f66822b1b0407a845d08b22fec08a86ed08ea1f2424b845908ba4a6c36b96950a2244ca36bcb710dae2da2376cbfb098212bc22c8747025214f48a082112d2a5c745b8887d1629045607a8bfb0d821ea4260845d04f21bac37b81a116e62dc45b487cb0dae55a43f687ef16be2c5491f844307f202e406088e7022a296a36bc2f906520c8c59f8afb07321d5440495510f391b0607a82f908ba1c7c5fd86c104f21bdc34887ef03422dcc5b88b150e520e4ca268adb14660ca41919273167e1b4e94b8afa8d831c7c22c8129045a5c749d58b730e522b6a32fc74d29c50e6e1cd8369048e2c0458581e51a49070622e87c90fa61f2c3488bb481eb03d4051844303810f76108871f0d2107061ee81c101ea028c22c845d066623848d1814f0e050f7617c80f50146070419983cf07ba2344360814f0ff6585c22e845b014620443e388210d7222740d08b3f16f20e54201865f16d209243a9826d270a21ea32fc6b90146227422e845923421b9c3a68b650cbe21ea0d0c45903411b0622c84990d2f1164261cb6d080b1e9c75543dd88ba03d405181c11022116c47184590666468c3fd82f92c2e1f1c19a82bb05664f0499f43cf9596116424c81a1157d0d7622c8c9b09322b1c55f8725227508f6392917e838307040e6c4591e8237420e0c0f50146227417c84c1095e117422c81cd042208f438f81c10e821a3c10a87c91e82126c5b68b71073a0bcc5178947142e1e743a686af16d20924136423d839a084407a81c1042204a422c8f4109362d945b687251e1d073626084af005a00640e6835d047a08e43a3853c86bb0acc0e6cea5038303d405181cd098212bc0e0835d0252085464a874686bb2ec43638bac842b117491041c181ea028c22e84590d6609740e041cd8982117425b84590d821b4c66d8bbf0d661abc12e876f11a60cca07acacf039a2ee41ae821501ea3a943698bca81eb08540e68bb901ea2f3c567821700962c9a10ac1cd17722b3c22c83cf15de085424c8404879f07345dc80f5179e1fec56784c1097e117422d845907ba085c593833d0fca4f9c3e38443079e0ccc41f91a3267d0f7635c81cd177203d45e78acf05f210143768bc304920f7459393e707ce110c1e7889d151e2d6459d81dd07fa53f21eec2f9077a) (ReplayFast.packedGroup 6 0x1f340a5889d047a2d6446a8ba70a2644442ea9381069a431c1c980ec847b0e64a378a2713e653dc1b2928103c6075453383d1155d052e20e87a91e7640940a541fb88ba11641ff414b84a2008401580ef19ba0ea40fe81f7249d03ae5e5807d01d21304257845d08b246845e180eb0ea62f5420e82f502961d040fd821b800a535c87d41fb979603a43c2877b000a44d20a5c07d1796052c07484591796071c5b986f7092d071e2888eb082970c5c18f8aef16b208b409a40eb979601f412880e901d60c7cad58b5881db08a459340eb81d23af203ec0e9098212dc03e876f0f3e03d444e80eb012e03b45e58b0d17862ee45ea830b0eae1aec84c911f0a221be45b940ed898212bc07580970e8212dc03e876f0f3e03a4076832102962f345e28b0f03f62ef20a5c07d096e13043b7879f01d6025c0768321095e1d0407a889d01d2208c0a581c7177e2ec4125875b0e1e196487e9121148a19ac6b441c781d212dc260807d0ede1e7c0758097095e1d04076832102961d5c8908725222614449b486f916c9052e5848b07160a1d4c0e340ed898212bc3a080f5096e1dbc01091f701d22374076814b16122c045838b050ea6144c11e414b896e00848fb80e90fea2efc3ad87d881db12dc260876f179a2ea43ea8b0e81d701f407a84b709821dbc3cf802123ee03a425788e111be03ac3a080ed02962f345e28b0f177a0c2c0fdc755038d052e44e84b7004247dc0a58b09160e2c1422287530e4a402489080912185052e411814b177e2eb41858757038f1c94890414b84961d6c3878a4513ee052c5e494f71761052e3878a4513ee1d6c18584bd1fd22ed403d86c3154e0c340fb8093213503b607a889d096e13043b78bcb161a2f0c5dc8bd506161d4c35d90991fd2024c03d80ed213503ae25b84c100fa1dbc3cf802123ee03a446f814b17962c345e180eb179d052e03e88df01d2227425b84c10ede1e7c01091f7038e2c245878b0b160e1d4c41186c3088a30d40a5831715a60f6c1168af51a3e50ea0e3c4b709821dbc3cf802123ee071c5df8bc9179a092c3e588230eb6102c3878d71148629144f181fb03fa07dc531954f155507ee25b802123ee30d4425871f02960bf45588aea82973fa40a5909a838f1e7c18581fb0eaa03ac7f4807b038e2ab20fdc30b178a1d5c7f4807b1552071e0fb909b186a052e0458f7c81d70c2c3aa86c3223e3fa437b807b222614440498a9f03ee426a04bc6f5043501f604b841301de03ac468861d1116222444e8419005612fc20f814b07f612dc01091f701d20c840e381fb15f22c245868b0b0cf22a5457b81d5250201f458286f726d107ee22c89890f3e00ac25f814b08a21a7426681fb00f63f8c7f48fdb1f721c4424181970b3a52443aa877917862d345e0807d166907ee3cf80ef113a2a745558aa9155a14443618755153e0ab488f86f7154d071e19084b7004247dc83691131fba44340ce87f7152903ae3fe809706ee117422d841301de22143e388890f3e03a4473834f0642202c0e39112812f1ff407484c108ba12dc22c80eb014622740fd88d511a6025c3a6876d1102095435986b90de21bac934880b101a201c1858b0116162bec58285830e4a1d2caa8879a900f028c44e845d08b635143d091110f8e285439287c914562d945cd8bb50b06201a406c25508ba116435986f1101612dc01091f7161238e45e48ba104aa117422c86b30de22db42c1880b059e4422405c80b1742143c5b6480b8a22144c5b046799612144457d409781d6028c0fd88d51016025c33c8b090a262c0233cc79f014612dc01091f701d21fd45d087d905a20b6c7f186271fbd025e05184b7004247dc07480970cf23f7204bc0a3096e00848fb8c35088a203479380971c5d2036048808d1eb5202e3cf80e901d6028c0fd88d511a61ff425b802123ee220c4058b0916022c2c58385130d86203488990010122111485a480d961212dc01091f701d21304257845d08b6209c6ce8fdd1ffa1f1c3bd880d1ffd209e58480a3096e00848fb80e90cf21dec0468c35098212bc22e845b1af63e548ed8f7a901b1a043a0467981d219e2405c79f014612dc01091f701d21fd43ec8ba101d2202c287814f16d9202e25b802123ee1fde16d82d11fb91f6625780190fee444c8008091011a01ec85a8f990fb22aaa3fbc7f71fd202742228e2e8fef12bc00c8095012601ec047909b15561f647be47f5896e00848fb80e9095e006418587d5173a1d548898fe9011e024c03d8f7d21362a8c3ecc1ef00dd1f56185851322260b6c7ee479f88ba116460941fb864207ec074879e8f6743c424291088f3f3a0475884b7004247dc3c3c0931c65130e12a83ff8de21aca1a7c45911ce1be424b432186420c1c1858b5083f712dc01091f701d207ea0e0c1c1177d07ee2578019184e558a0e3c459220243c4408910f2d2a125cacb40eb896e00848fb80e917962c3418581fb01de2d641ff80eb038e03bc5868bcb0616130425b8fdd00f62abc26188e7017a1db41a78bc289871164880864b2212505c3c3910c838f072c44e84590a22144c5b98ba711a2125c5e786b90dee130a075cb5917960c2c07480eb155e071c74047878aa62e520e3c1e303d2299c0e38ba683f72c345e5830b096e00848fb80e903f623545d385131fba19e62229091186a))) (q (ReplayFast.packedGroup 6 0x3f6210ad0c520c6432c9b99022841703a403e8115095e0064037820a822b00b400c823f098212bc3a08114841700b400c823f098212bc95e41fb80fa2b3c18e8bca82f70c741858ab6824701f4091817a838f29b418e8a8a82f703a475c807d02f6071c56586e10601071e0bd80970db6071a0bdc07d012e2b345e486df02f5071e03e817bae3a400a0a5cca515922efc36e8bc082871174347920b0d11048e22c971d039a3d0418e8b6c822b0d341a290ce81db3bac05ec0951c85025e03e80972af602f204bc097017903ae2608019004e008425b802b08b234745e3876881a7034c565831916a1034e18e831f157902f603e80e9098212bc05e8741042a1bcc0698acf17962dcc18e81c681a7130425787410de61c7c3fd807d01d2116c051889d0d2e068455f8b15063a1f5c6a292952d2e20844a7884b0396111451e80d3167d02f603e80e908b2326c05e849b1e82073436c80eb16d902f664d807d01d2116405e84990d2e06841ae80eb96ca2c5418e82170e4a433a05ec07d159e2f2c5938bb9063a0e3c3ed821704160ef204bc07d01d212bc22e802d003208fc3f08097159e2f2c18e960105821a243798b730286558a04bc07d005a006411f87e108ba025c1608688812f028c03e802d003208fc3f082110d721bcc37380970d2e068455f8b3f162a2da418e839524f60924a5d4097895e1fec07484c1097e117422d88d32c020f246d986cc80fb03a426084b700fa094407580a3022a048c0bd821103f6103c04b822d029602f446980ec8297028c44e845d08b20b643928bb5163e21f435c929b02950b6622e845916462f2443e86b9058f4a6c1bb409780fa07ec1d4817b0422048c08a80eb0146227412880e9069a025c16382d916462f2443e86b9050d0b66051889d098212dc22c872905b21ae43c587890eea213c88942c7869a0844051845d08b2468c46a80a3113a0b1c16c8729164621f45e442d995ae21f457642c78e3e028c44e845d0d72485c163872915ce1b0c57642c796462e845e48b830726018c93a93ce83f705ec1088123022a03ac051889d00fa117422c81fb069a025c47091a3058e1ca45918bc9177e21f416ac6b90d92376a163c0a3113a2b5c5738aeb15da1b0c43e41fb82f6048c08a80eb00fa094407484c1096e08b40fd80bd04361da403e80eb022a048c0bd81fb0146234420e83b1058e16ec38f825101d212dc176800505aa202c6e98f7f277a247a16ac0eb069e028a163d68b02f5086e01084b70dd907ee10880a308ba116447091a307fe052c0fd417b80fa04d403e825101d205ec1d8827e82f705ec1b9821b02460fc403e80eb0146238420e88e7022a1c7c12880e9004212dc17680830c0e0b1a10dc0eb014623844738123022a1c7c07484af0032008425b821b00e20fe416a94f482f701f412880e904fd048e08a812302f508a622e8f8682f7130422e834d04621fbcab44123874601f412880e92a31045603e80eb0146048c26084af04521d0404b88e1083a117447387470b76045412880e908b600841768bdf2652181c440817b07aa0fcc92483c50fda0b640d2865087ab117422d833d0b1505ee30382c508b607c40bd8281252a35146da83411b1905ee0f88373038605ec32842298246045407580a300fa094407484af00320084114837306de0ec41d188e111ce2f7c30382c700e20f541fc42c781d2086c16383f302ee060c0e143d581d6028c09182290762238447383a301d2008425b83f108160b563038140845301f412880e9022a09fa10dc4af00320f5403782c68247045409a807c822b12bc2608115045a1d1c00c807101d23dec0028ecc822b03ac05184bd0b76048c26084af0e82084403e825101d212dc10d85830452045405e83b1169e0b5417641158146117422c88e1234607ec0a581148b771fec3fe88e08437117422c91a1042209442c1822905e2001416a9147226a086c1d881fa84371e1410d4583895e00b400c807104823dec1d182d4897b1304257874100fa094407483a9097a4a2c0028de305a912f61d484c1095e1d0403e825101d212dcaa5928d05ab37d401084b70106001496c90fb2bee44d2091c4c1095e1d0403e80e9004212dc0918c3505aa102e0418f7a85ab30d46fa871c82470ebc26084af0e8237d403e825101d2008425b81230ff60f440418f7b18c64842091c4c1095e1d046fa80eb014601f412880e9004223843fe841d07a22f7a08ac1150fa6028c44e8123169a2d54589919b2b0e0b52091c7d317c6102c5e081231649102e3e980a3113a20246348a2f164227bc8cd43ff84220d3411481fb0e4a04521bbc14b177e1af45d8423d88ba00b400c845b04825a448f241fb977e2d445e48bb10e5a2c8a0a5cce30d761b0c5da40ed8ed20bba075c14f08b2117403e814b23462f0c5e580ed063e2d6418b8aef01d603a45b985110d8a07ec7a0823d11a6256c3d48c35000a1e3c7bd423d88b23d042dd813483f712dc22c845d23461304aa5845b004a374c899888111a61f1c37d86850269052e03e8bcb096e130407582510ed207ec0d08b7281db03ac5e5807d04a203a426084b708b203b43b481fb029503b60748bcb08b203b40a5cb730a221ecc88040ed88b2117403e91a3178603a46a284b7098203acaa5874d179612bcb8e86b90dee1be43a08bb9179e) (q (ReplayFast.packedGroup 6 0x50c5d2851302320c74b0b8263001e117422d8bd1115a1ea409187ff03821ae40d0818923c21c120e0c45d08b203ac35741a182320c74b0b8143174a2f4445687a9001e098c28981230ffe117422d86b90dd22ed40c487c710c61fac12b8b25042e4384869853121bd062622e8459104220d41868b3916161024523412397a2585c00784c1095e117425b876902962f043a991131bee45ec89b88550e061bf48bf84810fce04243488a1f1f31046625780190042046444e83cf0246062419492ed00e211d20c4cc8d0752009400784c1097e12bc01084b70056113c1f283cd07c605240c48251251a2f7ca4d81ab0e563d3400280eb0ed21bac3a24189801e0ea41f184b70982552c22e84590ede1db4417825525361bac11e827e824722740078571024606243bb817b113a048c0c48c35096e00841648d9a8313200c007857106520c9c70383cd02f60a2c59b88a7167905ee6e18b088247003c29584af003205ec194832700e2048c1e681890ff60c6c585418986520c9c01282f90f8a0622091c02515da497437c86f50245062625f845d0032116c01583df08820f9442f80e50292248c5398a77051629c20bdc777001e0f8c1e68143068e2c2a0a1c049001d048e572845f15b5046600787a911b604640918ac311b22b342bd86b91596144c4678ad1098212dc0a1876915921d4c8b241438f52236c56188d9159a15ec6088a2f142e2b2c28988cf15a2117422c814305f21e843a6875723422ada0a1c7a91596236c5618513119e2b4422e84590286468455b817b0eae444a0a1c7a911b62b0c46c8acd0af630445178a171596144c3a687a1062e0f8c55a4123801e1ea422e845b0246050c3ff8c35029f36cc42c41438f52111400787a9119e12dc260876902460c0c01084b70d7d048e2578019004212dc2268329024504663d484430231048e19381d88233003c3d488db11b2233c08c844b0876073422c845d01d61abc3d484b7024612740a1814f03122f345d08bc9177e2ec42bd8c11144e27cc1158b0905ea09449de80051bbd06260c4910f26f645e20c4d36d26d244720a7c379050d050e007871f028637c442a4143870a37346f982810136482c6c84123801e11743f38689028636cc42a8123028335f46cc8d87011e372a091c021096e4ca48fb411988b2117400788cf01d61abc46c8119093a1f9c43486888233003c36a811910d2001208cd0f926d644ca07bc39d04921b2cae7826c81df027474140e9800a03b2051c1891d5d01f63c38e80801f028c077807d11ce003c074845b08b2126407b86970fe228842a2854b0342296c3269207167e078c84b407d814603bc03e800f01d212fc257845b0fca03dc2a2854b01b2481c326894e81ef03dc05180ef113a16ec03e800f01d21304257802d00320084015845909321a5c0d08b7316be2cfc75d87410e8e0f5441082c5129e072c1f38a7b29ca261c1af40f78e3e003c22c84990d2e06845b987250e522d9407b8ada822f2f242b68b9081ef08d411440a3895e130400783db0e8e028c61a80e9018711147d18024814703a461a807d129d025e5d28d11160101f6007807d01a6025c565831707b62ad204bc00f00fa034c187831d07b62baa007c07d001e07ec09186b9012e045c39880d301d230d40518ab9063a2c8a051c0a3113a48fc43e821101ee0f241e583452ae6071c3f680c300ea0c5c56e40f78146227443e8211088a130425780f707c21d1c4e78ab5063a2baa07bc0f7038d045e566831d179103de01584bf0292028c44e84af289a48fc51480b913c6248c2dc85e7109a15e446a88231679003e00780f700fa2b3c0518445186a03a44a740f782461ae403e8097001e2b345658acf11662ae41c98731101228cc93980a301d235142dd88e111ce2af47b3835f252e281c20081dd03c62adc55d8a9314da2944b1e86070282586a007c09708b2082c007849916e103d61af81dd1519003e105800f02461ae404b80e908ba11641ce80f50f5208fc39882f3144e28bc5198a3f128e49cc07b826d06ca091c1248119022e23541cd8eb12346070208bc245001e048c04b807d01d2130425b81168233117422c88e102321ba48d18afa81ef048c35c80e9012e003c10580f5047e1cc41798a3324e60e7403e80f7029d04665a68119177d03de09186b9073a03a404b800f041603d411f873105e628bc4a3826d048a03dc5138a3f0f5201f426084b711aa045e16c86e90ed2086c08b42d986ca091422c8b790cbe0eb20a7c7a908ba1164470814f0e062cfc8d186d281ef048c0748097001e082c07a823f0e621ea447388df0ffa104c07b8a6314be144c75840f78d720bcc5178947073a03a46a284b7075630d41368245071203dcab1423f84160cea07ac6b9113a353479d80a301ea2c9c5b98413204a1f443748b951786092410a8a670aee49f210ac1fd2399082e0748459174506262418eb0822b00dca19400f84160534074807d022a025c09186fd0d2a1c14240802d003208fc26084af0e82117401084b708b20f8407788e111ce468c30e91f71986063c0c4817703060854007906b20d241c47dc85eb23c5003e228845905b243d4882903322363f8401e91e3014e0824026800e85b3116416c902b205a40dc80b8fb109ae478c38684f5032a00344c542d988b24dcc87d90ef272a) (ReplayFast.packedGroup 6 0x3dc6da800f253e05245488b8918b605020a4c4c1095e117422d84b7067a4a7c3e3931912462a4205fc04900ea08140f2800f1ae6296453c80190056037c5a085c7017e406a0a0c5c7203501d6007807502821ea49608143809226fc5a341418092049e007845d08b636cc061d36310b101d6007845d08b6030c03a80490f52049c096cb55117e2d42093d2c1001d030e00780c30f524b0447a40f78ff61ff42f140c3801e117422d807590d236cc42c8141000a352a024c07502f6008425b86050092050a03ac049095e00640bd806f001e12fc22e845b00560f341f1814900ea030c227837506da076407b885f124629c2061c075009212bc00c817b00de003c22e845b1806053a03ac00f07c60f341ef8049095e00640bd806f00ea116c01084b7018607cc041812710c200ac25f8149003229fc55080e5165a2b740aa812d00ca2bf47a2928d061e2b02093c445004a003c0bd8049095e006403788731f45030e007807502f612bc00c806f00920f7c1f181270fd200ac06e845b0a9a21cc06141278056006406e8a7f15ba049c0328d811e6235fc15096831e79050e25780190285076600c802b2691050e037956281ef0f8c1ef837507525a0cabd89ce8093110c024408999be384c0528ea6809303dc3d480490286022445688a7174902260448ba0809303dc17c80250f8a003c0ec87e9253e1ea45d48bcd117e01245e841d981ee0be401287c50f5201d40078b7d170622b445f8b89170a071e3ef929e81ef0be401287c5095e00640bd806f00ea003c22e845b005603dc0d08b8914fe1ff44fc83df01ca11040ec41a1801e048e22d8dbe81ef21dc17c80250f8a1ea4257801902f601bc03a800f097e117422d802b01ee0f7c1e683e3088205240d0885f024658749818a7f01c6248a091c45b024506864538877095e006403784c1096e1ffc3fd954b23062a34703875300ca364a091c8611b7104666b9800e81ef01d4007809788b627a203ac00f07be0064295802b02f6039407b8d13095e01bc04b8119001e008454580751742077c2e381231e6e41147d2901b1b5636b40478771088e37247d94133811e38aa091c45d113a23645918ba117921f742bd8133042203ac10b8123176105ee1f2800e81ef003c1f2800f07be0064295802b01ca12bc037800f012e046413184bf005a0f341f18149047203ac07b81fd02f6248c03a845d08b6368c6d2885e82f7025c54540f784c600b400c82390a5600ac07280f714ea49fc52740f784c600b400c8239024e3932075cb2304262baa04bc00f0092025a054c1c71841025e08c800f012e236c07586b9063a00943e280a901ee05ec0d08b2483b3217c49141a1871e0c740d081c792c6251c13441a18fba0d2a0bdc3df001d03de0078119012e236c07586b90f520e7445380f707be236c5948413299a46c4a8285ed034103de007809711b61ea44538119063a00943e280eb0d7202a413184c1095e117422c81fb0fce095c37e80f705361d140bd91a303b105ee00c84af053601c419789ce81ef1ae446d826301ee104c2b894cd2a0a17dc2f6817b0ada0f8c56f417b8f9e4dc4687828f144e2bfc1b49231143103de3d480f715e64dc46878a29038e05ea0fdc8db0f52229c01287c501524a7c0ecc0f71475071e4af840f064a308410a8a6881ef160407b40a991b61ea422e821107be071c05487e70d224a7c39e8dc50426381a0e3c21108ba2c9410b8213176a2bb4091c7e70c8d03ae08c831d001e025c46d80250f8a1ea41318589029603ac1ef81230fce02a45928217176902a61ef88db0f520e7445380a9082653348d895050bda068410b8aa71fce2e3a0d0ca971fce2c62054c0a91b89048e108845d253e1a3c6e2821720ca2ef2075c00f0232098c18e809711b600943e2858902961ea409180ea8297117422d814b06121ffc0e087e724ad03ae00788db004a088c2c487c50f5212bc7528257253e2f4407581c123061d4c88f8a1f1f5a003c94f80eb1c02236c01281090346463c7d583df2255048e18e82630dba1f3c4538ea504ae4a7c0e0918304924fbc14780f794d215b4b0c8b96812f046418e800f2c2e050c09186dd073a1f3c04b81a104d6003c08c831d2c2e050c0918097038e07040d087cf08ba08441ef94df063a03dc5d682171641071e08c81230f9e003c18e96170286025c0d08fc9145e285c36e845d038e144c3d1871f03b20844a5e8143001e046409186dd063a585c04b81a10f9e071c2898263073a4e043a6857b08ba116437e86b7048a49f20ecc31d0dba1f3c1ce851327021d347e48a2f128e098c22c934d048a12641d641c78232048c3e7800f063a585c0a1809703423f245178a17128e289c51f839d0dba098c22e8ba9038e07640fd820b173a09243a9826707ba1e72105c45d08b611643ff822f23421f1c4058b0110420c320fdc4c1096e1d343b487a10dd2202a0ecc45d08b61164a5086fd0f8e208441a90b316622c04204819f2341071e08c8123001e0c74b0b8143012e068443287a88343229c45f8ba8812f1f3c36e82630a56116c4678571253e1ea401287e70fd6095c45f8b9b1636117c10b8b611d4a1bf42fb80970afa15b41298b8a8247050c08c831d2c2e098c0078ba50a26048c2b8929f0fce1fac12b8309176a2c9410b8ea5218e17dc1f1832e8247)))) (q (q (ReplayFast.packedGroup 6 0x1240078d95177a2ca40e8930317120e7c534854f017e2b42054c09700ea018c01287a900de012400784c108ba006422d84b7005611643f380d70f8a4a7c6ca87fb03a24c0c93692770f8e038c3b480df115e2ca45c48a6915a2030405482110426393c9e082bb15e5037e00c802b01c62d745898b4114b22d3406087531cc1035e00787e700921174069831f062e2b641168646812f01245a8800f00de018c3d48097179222ac5e691b1155610040ea882f00ea2c8c1c680c3170640945c8811701e228e49b885ed1466225c939841d0642109a061c1a100dd025e03a8b2300c600940378049001e07449818b8314c6025c5d881b716da153c0698acb017f085c0544097801e01bc9818a6300c607445c187df0ff601d459180250092117422d927701a62b2c3e280a90f8e0844075873d278101d603187a900de0124007833d0fd64a7c03a8b51179a22ac5998bc880eb003c3f5833d253e018c3d4806f00922ccc6ca4063801e01bc46b80bf00c61fac07a80d700ea037c1cc889d0186100c04b842881eb1a5422e86b9194a1274118868e812f25f451f8981145601d420180df073202fc007806f113a20243d287cf10f61d4c04b40d780c601d407b800e8187018c03a80df073201bc00788cd113a2f3418f80c301ae28cc939842f03ba0fac54840d781be02fc037800f119a2f3436180750732227440487cf02462e22061c00f00c601d403788cd07a6050a031c0df017e01d4037800f119a22740318bcd16521b0c18f944d146649cc5038b3d07b2035c5484063801e01bc031804901a60be425b84c1119a02fc34a876901860c82031c0750806018c07a80750806037c1cc80bf001e227422c8127166e04b4217898114560b54a26412d83ba0f64545412781be01d42018399017e22743618f6681eb01d406f8399017e01bc00788cd113a2c8c58886c301ea05243d28809146649cc21781dd07b229d207ac399148a29245159273101210bc3e781dd03c62c5c53a8c8f14a9018e03a840301be02fc34a806f001e235c44e882b00c62c8c07a814080c70e6422e8a071ece260435c849d12c21f9c347821100c503d61cc86d71491037e05f807500de003c46688d7113a2f245e8831f0ea6100c06f8b2501ea2ce4415963b140d03d603a806f001e235c06f88cd17a202fc5e48753063e12dc26086950ed20f5c41a833f164a0e34201889d098212bc22e845b15da10a44c0897d12c228fc8cc887b176a1e943f3834b0f8e08446e786650d21037e037800f119a235c5e880bf17921d4c03a831f113a037c1e98b3881bf100c415887b149249cc1f580f4817f01d4037800f119a235c44e845d08b202fc5e48bd117820c7c20181c10d72049c410883503122ce42888b710de22b341ca80df0851049e037800f11ae02fc5e087ff08ba116c0938b25067a1fac3e3412780de003c46b80bf17821ffc03a8bc9063e23345e8889d08ba116c0938b39067e2162093c40308ba1164503882b01bf25f451f812f10f64ec458540bf80ea01bc00788cd113a117422c80bf177e2f340e084030d72049c591944d144e28fc06f833f06f22cdc35b882b033d037e00787ff01bd049e007806f119a070435c8075179a100c3ff8399113a012422e845b08b20cf43f587c71042215c0938a27146628fc939887b08521d348d08320824f20243e79203170502fe05f81270ffe003c22e845b2c2e2162093c31f00e903de1f48118817f02fc03a839900de003c466889d178a0c7c20186c1164203dc2178981145620243e78123170103de0ee83eb151102fe037800f119a1ae436d81c10a7901d6007806f119a012444e8b5116ba235c5aa807501be0cf419f8b1316560e4c3e880bf148a28ac7e488090d721b0c95840bf9056102422e8459216621ec05f8af880eb0124037800f119a2d745a884c1096e1ffcaa58b4d0ea6379c03a8dff1bfa012400785311ae62d0203ac04900de003c4668b5d16a21ffc5a6875310022d0c25b84c12a96235c5aa85db168215b46fe406f801e01bc09387a910ae218c07b804900ea2d1c22e801908b62d449b185130f8e374c3e282f91b66001497f8d9d012236d2093c89d004a03dc03a804916a2049c6fa878f0f8903de0378873001d01d60a7889d004a012407b806f001e117422d8075084a1f1442f407580ea053c02480f700de003c22e845b10be01bc0c38db480eb053c44e8049001e01d40aa8db51b8204b20aac00f00de01240a780f70afd053e037800f10d61ea203ac1dd03d22a0a037c00f095e006403a806f07da01c20a4c1491645030e128821a80eb01d417c8049001e117422d9617024e030c3d441499652050622e8459216621ec57a874d0ea6468459041278092003c0a081c7025901d60248075024e1ea20a1c40307fa2cf203ac04900ea04b64ec812d168d01d644e80750092003c26084af0fbe050c93b8141105e4a4443a4143801e01d40a7814307da05220a7c00f0fbe01246a2929f0281052602483611579050e18c828c82830d641cb8b4682330c4c18f8aea817f1d343a991a1169901d605f804900ea07941028db5001e300c06fc45d08b6216205fc04900ea07941028db5001e1ea405f8b4701be4a7c1cb40df801e1f7c0a140bf8f52012403a820503ca003c00c802b017e046406f81410fbe23d20a0c8b10092) (q (ReplayFast.packedGroup 6 0x3edc773435d85820d5c9a14359aa5e501c2db87af0d1d086e10d80c0869f2334a6642ed8eda2d3c176434d86764c92132cee91d62099474e434b9dd23ac47618ee521d23a721a3c539090e13542e993c6868b0db41bc828717310cfe111800f11c90cee1be9265169d0cde17394c28653163c9ec432582b20a5a114c50720ea088a08dc0431c6a352c735805d034a4f640568b6309723ed408d811d045239d2191c35702fe33da190c8730bad0c76270926e8637150ca17431985823812187c2c12b310c3626786212e150c262349228860713342678f8084db1c5c13643018a66163217ac2bb2a650bce173814b27bd0b76488855f0b4e178216cc16b27490b5626784cd1d8d0b1e73c8e2d04a6013c73d42ad8a564fe478b428f8c760552146ce3d009e3c041298f028517408431c84451d7d062e324818a8503219c622945284ff12c425688910366186a133c50304cd09b62d781e484d7120c71a426985825312133c5af0e360792122c50709c21c4c111954b089209120c5c5030b4a4be4271805b03fa1c6c0c58541288d096e715804f1c9d095e721804f1e29082e281820b0499094e27282bd0292440a126c5032a9647640f2424989224f22123c037039d05560aa8e84848b21cc3a0423d8e1a08f211fc2af038108f615384d3006a145c0e089fd140a25bc48185bf2c4108d615d885d299d08be14a8cde801f003c5f7422b801e4e6a114c00f04b5040e00781028447003c8ef4221801e475210dc00f0bfd085e00788ea8193003c0644215801e509a109c00f27e9082e007883083fb003ca6541fb801e475a0fac00f27f907ce00791a883cb003c26441df801e0882017c00f005d074638696e5261a07020aac15503be3a0c1dc809b1d01055674881e503be0aec096811f1a76074466f82e70a0e0214353832f0662055421e828483d3430485f41e5825a425a0f1c2c12b49077e0968e1083bb18e44c7879328f9076605995c683a3046492941cf8a62359408841cd9f823d5c04a8f1c825b04b474241c189a21e241b3412d825a07040db40e3807a038a0e3d377261a1cca0e0ce832716120c22a84ef1d160704748859f1c960ae4386856b1cca05dc9d291dd1cfd07062cf8e4b1d16120c22a84e52b6a05dc732856b02f61c1c3329660825b04b471741b7825a068671780951d01067e16781f482f7120c9b9412f8a72173a096c12d025e4e2c745412f825a04649768011233e064c08f82b90b3e05240368e4b1d063d040bb812e825b003c0bd811f1d0234ec7428e83099a001424184e52416477c73f803d122e3a3c09682c52b6a0534745858f0e2634ec08f86610c42598429f8e8c82f705ec38f80051d05048e0918d208223133c08841898a6218cc285417ba1563a0469c8e931a6a3a147488e8308aa482c2668e7f1a420a7428c85970eb23a2a0b4c27d0a5d055615b9648829f0aec353412d801e1c4c27291df0a0e016c475812d2d621a7c84a93cb290a24920a5c7ff2e19052697680110a0e1a9c03884b32a95050ea168e7482830adc4e0930504f20b9c3ae4137856a0b9c2839648825f4c9c732412d801e1c4c283805d09c226dc9ed41279f9a5ada091c5971cc904666708e92822f05a440e40f7908e1e3c37740f58fe20e8c92240f184aa1bac93240eb8fda4cda071c4d70e1a08248f189931316254c4b7813711d1037e6ae80df21ea14d481940df8a6214cc81540d7891e1452069c4e110e61592061c8c1055903060079325230a225a05fcc4324ca06fa054c033017601a204bc5530be901d622a859126b101be26f887e80c7023c7ed404980aa4f4c28082c92bc611fa016c2510ed900ae8c3925f20a5009eae08e90804b3b9c2418ed880431f2c1cc9425101100669ba92090499003e024807516a2003c016806f00ea2f2404b86b900c600943d480490032009c010802b08b222ac5e6929f06da0de43e28bc705f2034c08c92fd0939025e35c845d08b21ec43f382c7029501d6037802d0d72018c01287a90092003c22e84590f2a36543e2929f02961f9c94d849c80df00b435c8063004a003c3ef971d20aa4ad494f8223039a07045b686c716d100b603a8063004a01bc024800f015200b45898b4b012e07449818b4114b2117c59f854f01a602fc55e4097809201d40168b13066e02a45a5809700c600943d4806f001e130425b8d9516aa20bc8d887f30726030c54e8b4108be2cfc8128b4301e228e42b685ed26e24a3c44b8a2707f6107432d8b4f12d22be43788247157900b6054809700ea018c01287a900de003c460831f0f8a03048d8929f01861f243ef8b85164a2ed4556845f066e0e340ea840116e240945c987f901e2035c06f8bc101ea2c2c20e802d01c6086457681cf07da2a32016c251005a0064120832300422f7a071c00f00c600943e2929f0fbe2ed422f84b7004201bc8d8808301c6068c07540f584961d5416e40eb976a003c4178063095e006420e8323112a01c457693b50e4e3dc2071c00f00de46c403180250f8a4a7c3ef8aad096e00840418fcf210a01ec585841d299a192497940df88ba116426140d7812e018c3d488c1001e01bc03a80a9018246c4012831f0f8a4a7c3ef8aad176a2c9425b80210106012422e845904ae2b3410b8ea50dfa468c585833300f63f3a060c31f00c61ea4457802500de) (ReplayFast.packedGroup 6 0x482c1d693bd09d211a475a8ead087e0d441ec8ebf0f26091c75941dd87721c7c1a0826b24160f3c1d6871303ba0f7627082230b52169cae3831883bb003c135920b07720f3c71185070e3e0d040429365075a4ef41b984e908d23d041818e17058210fc1a883d903ba0d8c1edc17f265e14dc80e43d985821c4c1878869109e0fe41f888812a75077670f81dd1c510f3e15b80fe877309ac90587132ac65954135920b2ac61c7c1a083b9011e34ac71e8e3526c2110417a88f105ca0b841e783bd1c550f3e01b948b079e38fc71683d581623d8a1dcc00f08d209ac90595631e820bd417082e508824d849058303056e1c7c1a08d271c2e388c70f88f1077238341dec04306ae05fc9008cf0877313a49e3803b079e263c70789b102da00e4ae98e2910d25a121c5c6230b220a321b3d2c711e507760ee93c6851b14e401d850a84d7003c234826b0a0e4d94042828d11de0a0c7a0849b1b660eb49de843f06ce099461d838b063e311a1c5d0f11eee431caf8910e86cf003c2348f4111de0d9c04d8e231c260ee470b4367851a23bc234800f04d6141c9b28085050636cc1d693bd077a0d8c24d8f4106ce3ab41c58e96877b10fc0bf920106a6081407083b5150a193446893f30d6624921c5ce1501763ae4151811486cf10fc1c58367034a05b42cd8201137604741d983a501be193c2a38c3119123264660889d187a10047b386dd197d0ee62668916875b355c6a3809b1a4d0c2604d8e96851b09ac17382f484d70eb400784690e260be47a0828d122a595415d844105ea05fc34582c905ca0b8413182852a6a0e8c0ff80e1072a0fe41f781930a5621741e2916100620c241358ec32aae04e4a3a430988d23d0418484d3058d0c262348f410772384a146d52b001e11a47a082f90e26595415d844105ea1a2c16482e505c2098c142953507460e5414681b5058e0c2476181a30cde3a72163c08f1c621a4caf68e34851b11a47a08e13077209ac1468f951efe0b1c09c96fd02da262c0ff89052d3d0ee618184e91c46387c70b8e2903ba4ea21cac4410576471c434952f0727550cb434309872a3a7472a8ee5054608248db934a85ab388c70e8e29100a1e4c672426b9e4e3fac7fe826b1fa10b1e7a48f7f1f22121c09c9020851b412481390391e6a09ae24395f0822b19bc26c8114845f21a469e40398c721e4c28a400f801e482c3418039045e091201cc00f0d06482c38980390a0e59b49b280852a9636cc9de814f84f604b20a5c09b1c2d04b616095488073003c90584e72ac5003e18484690e261c7c00782f92c2e00e40a5805b04a6139415e943f276a01cc01f86810cf60934b2a8d2f02ee053c096918d1c6a38ac146817b058d053e007814b05f2585c12983091c71052e01c800f19be0b9c17c96170296053a01cc00f2a561c4c00782f92c2e0e5c18486b9007209ac0dbce0b034638d201cc713001e0be4b0b83970725003e184846900720914ada891d0eb205dc00781b7013a3ad431d8e4f1cd205ec756400f848a38e472a8ee5001e3b0a122c91f212e253c04e8e1a807300e448a803908d21c4cab18db30a0e4d9404282452a9648049de8353087e05fc070859b040a14ac30e83b909d20ef47348e151d6a3ab416a80a32cb50ef604d8e131c3e383c2cb84cf053a082404d92291c2e00f4ad784631082264c4c783f312a626c41db8291061614521dcc61d0772431c7bb906d221600d426e859702b2567a1dcc61d1c363a747378ee5053e00d426e859702b254fa01cc8ef00721c4cab18db30a0e4d9404281a506ce552c04193bd003a1d7c0b6843f1ec60f0c0a28201096216cc94a86670c9d0d8e727809b1c1900e647783ad0e26141caa5808526ca11546d98245277a0ef401c8e4f06c638542698e691d2e3ad405382a30b2e0ee4a4e40398136384c7068e0f1c3e00e421f83cf1c2d0f4e4558c2e879f133c241856e877b3ac41d685071b66091422a8e551c360e5414f8e9d1cde3b949a58209014e13742cb88f911d20ee65718a40875b23bcab1439f853e598a1c9c30907250d9e27085ab04450c26184920b00ee558c99c8cde861311a41b3809302aa0e7ca95839f06ce11a40498155011e1c7c1a0830905760bd40b6966f1a4e0eb2184c39f06ce11a40498155011e1c7c1a0804d09ea1c4cb2a82bb08820bd470f966f1a4e384c70782c905ca0b8426785971c2e0c241c4803d204238340bf9201040a07fc30e8193035a01fc1dc8e20873f0d9c234809302aa23bc91d83678e260e7c1ce82f92caa0aecb0b83bd00b6139448e95b5276a533c72a814d02ee1a0433d820b1dca58e41b38ec2877b0e7c1d5c07719bd0e7e477839f0756386a1dcc9071212242c4c6899b13c2119423885f90cc61a5443b93bf0ed10eae76180770d720eaa1d6c8f12ba616d487243abaafa068a1cfc8ef24690e7675880911d0d0e6e971910a87333b94743815d1ca90e4e35c846907250e5e283954b27bd0e5601a8033204d0e4e7938feb1fe6068a1c7c58f0a0607921c6c267252a4ed21c2c7ed25c2152a1bbc2c5257d079e0cd81e686db069408b4369836628b2126c26704990d9e29c94cf276a2104331882486cb188c7cd400f8e26141caa584e5044614e426a8d531cde3a1c05394391dce003c2d69295058a1d121b0ce5506c20d1c2c890b086c3))) (q (ReplayFast.packedGroup 6 0x3a7426a866f0a724bdc4c98991127a479c0fa82651d620a7457841f580720b1448e81dd1dca139402d87132a560e640fa43598bca44e20eec0390eb20772110c05b09ca504427f82170e260af4a67954b13b64cf43559074841721bc3a441dd8e3e0d0401c84e5001e24741628d2f03ba0884129820b1dae394c7708e6d0c723d049b98ec0841700e438f834103ba3d2c00884e50e26016c28181e5058a533c437820b0d5652bca05425389ca1c4c02d850303ca16b4aa5838c83bb1c7c1a08039001e23bc1ac81dd02aa094cb5a4359807256d40bb82c51a5e139402d871328220ba41ac874485d313fc38986a520e9077627281dd1dae38dc76c84cf012a024c2c886211d5e055415e940f241e3b040a689d51ca5068603e809d03410b1e0d988910c29083e31d9732836f13fc1738291232251cc20f94cc807300e474e81b70072003c76941b78072386c10781b70072558c35c82e909020b1c76142e985f2585c27f87130d4a2d3caa58bf119fa4ee402b420f836e13fc38986a5169e2494aa593e900ba0154a1482e908fe247c6d98b53277a56740d281ab23e210fca7f92d125864c7444087c103e20f1410783f3005e0d4c0224309a7c250420dbc1b700723b0a0dbc0391c3606dc4d184ff0072354c6ab965d1d62558c91b936f010a2d4c9b28055061106de01c8e1b00723ba477281b71d62558c9b78b53034a0fb473741b780723ba4af782a30bca19bc2e58993127a337c01e82bb08820fa43454039801e00e470c83ff072d00e61ff9563036e00e41ff84ff1346349c38f834100ba01541d18244836f0f8c0db43ffacba00e21f1c0390e3e0d04af7967f00aa01744d184ff0136253c1d1c08516a61814184c3e3277906de01c965d2ac5045625091fc8073003c01c8e9b1c260c2470995ef02c900e608a8039036e0e8a148c4ff05210e8e3a6809b011e1ce402a8e3c858f50a40d1429185ce088c8c8860d28e506de14895630072023c0db8291007238d417c86b9006a134c2488249131e26c41d18e3f11e6391c163826311350e8e1d186331c750e8e24884d3013238bc35c8e3b094214c4b2d8e2d12724cac2a38e470f2632fa0dbc2912ac60a4401c808f1c6a3fe40db4291807200d4269811509fe1c7c1a080552cfe0a4431085912bde026c4a7808516a618149de8193034a39a41518159148201a41b188ff023a05fc1a991e7263e03821cac60f08fd0a4601c81152bde0a4404d959d129d0a4604d8eb6850b056483740398072387a0c4c5510be900e608a803900aa13fc5a992ed03260914ace81a51c4259cc27586210312388c35295cd1c3a385c49284810a6200f443b95172a6e17e20c4c115007201549768e150bde385a01cd563022a06247108cdf0e261c7c1a08e0b1c2e532427784ff2a9600e471192870d4a0b941bd93b911e100e601e84cf0492263c4d88039045e38a20c4c1151c2e532466f8e0b1c2e00f42f684ef09fe1c4caa5871f050a388c94386a505920b94492820910ee062444e94cd24c20aec22087430d160fd41f8817f2c59062671186a50b22188417c84cf09fe0d043a68e1d0a6206240e795172b5e1e744c9898b1426254c4dc89750bf217d484585510522312c80842859c2e00f427784cf0d7209244c789b1007238a415d87bf11360ee4170828507460e5208ac00f1dae10041ff8115001e0e5e04d8eae822b1c4c38f8341001e045476d83970132055208ac2e70a0e003c1518ec11866045404c8159010e05540d282968803003c70c43ff801e0ff69178e1887db056410491ce87d3098cb3e43e78d32020a1f1c6250b5215d41e286250b4e1384389940b04264cf43a087ef087e20b21eecf951f1e20147cd438f89aa0e3a12cc25908fd0f6e44d83d597f623821decc332d2a449a1d6c09302a90e7e2478188871f4bdc4eb812e86973f0c1c4426b8f2e17f2031c0631f124402031c0631e4a02547ba40638136018a0eec4eb09de3fda007c71303ba09ac283800f2416091417c82b705ce585c1a3d54b2c91003e0ee800f068e0e3c122875908d23d041a5438f84d60214283871305f20b9c97696172a96021ca398051083e0e2415d8377887a0cc21a3c1dd001e11a42748155013a0d1c1228e971d72122c75684cd2752263c4d883770eb23ad21bbc4cd007234bc75f434783ba11a40aa80990e3e0d04274826b001e10e497682531c261a540238e23091611c44cc898d1c2e1334b7e426b83ba337c135834706c30e7471c434783ba337c389837703ba337c27282bd299e21043898073029a003ca1f803f04d6016c2348f411dca39547748ec3068e0e3c1b0426b89ca11a40aa809d012601f4a1f82bd007e01cc7158e350eb205dc71e8e2d0c7605ea0eec71304d6482c1de83cf1b660eb41ee83bd0a0e09ac90583cf1b6602149b283ad277a0dcc0ee800f08d20f8c160843f06a23d041ed8ec31dca39541cf8eb0877b09ac90587132ac65954135920b03ba558c76182b70772003c2348f4107c606d49b082f526460f841c5c2e108820be4b0b8d571dca3bbc478838b077a39521c5c16120420e2c73783d51dcd0f8e135920b03ba386a1f0c441056e471c4348231259e0f621dcc2e5086e0cc20eec26b24161c4c38f834107720f3c1d683dd001e077413583b9079e026c75c848b0a0e1c7c1a0808526ca) (q (ReplayFast.packedGroup 6 0x533a08ad42b1689020e01c82c1005a34b4327808281f3075c0fa40838072482c04140af8c8a430431690ba810700e410684ff0e26552c17c9617005a4f543438309046a571caba82c11a5a06dc04181d703ea02bc27f87132a960be4b0b803905820a7419a80f91f9a006c2ad811483eb337c1aa8f051d86413ca3d90828107020c01c82f92c2e13fc389954b005a4f5411a95c7168a504429380f989fe1c4caa582f92c2e00e4160829d07d9020e01c802d27aa0b046969277066900b601c82c109fe1c4c016885d0e7621a404183df1e9a005c68e876f07520c9c1434083805a21a4272871301065334175829d2ac502ce89786232261020e01688690c9e020a055c4b127ca17642944083805a13fc389803909ca02ac0598db310d21cec25882c103ea2e7c041801707d648945a484011d7e03e46008c29062230220fac02d0072139405988690e7604b492e8b49080203ea0f6c6390c5a0a7c7cf41d787c60d62059c713005a13fc3b78d1d2a9621a439d885d10de02ac27284b1099600e410682f906920b941739617173e06441c487c70ab602cc29485d919be0b9c1728039069203f42008f0d06ca0e2c76140fd86aa3bba07ccf3f1ea602ec80a4083ad02161c14391ad04a21dca017c1d70c4618e4886402d89ca12c425a8039058213fc389954b0e8600b419e8351044e08dc04183c710b6015c01780f901fa07b422e844e83af4464316910a81fb13fcaa5885b00ae110c7a687bd07fe03f42b040f98e26552c68e883f03b20e22041c03905821d0c0168237044e0d4419e84ff0e26552c27284b5010603e40f681d7048907b644088892b8e015c01780b30a4a0d2a0ebc03905821394016808301f2498493583f508b603ec5a4844a81f303e4025c04b11c103e693581d6810700e41608743081600b601c82c109fe1c4c27280831b6603e421d9681005a0fc41d881d708a249820ebc8e1074603ea07cc4e50106091427280831b6613fc389954b01f210d421f845c8323075c35a40f9894203e207dcebf1b6e3bba07cc03905820fe40b683f10106139407c867d08b6238a07cc03905820fc427280ab010636cc27f87132a9649843b7841501f2015c0fa847b234a193c10140f985820fe43a191f303da0ed2041c03905821d0c27f87132a9602ac27284b505f2585c07c827706ba0a741d08fcd00ae090405980fb0322571c04183f707f220ec22f435d807203e413b82c10e86089411982f92c2e13fc389954b096a0ba43b784a104c10ba622083f1083220ec082426189fe0b944788057020611ea082c441072503e601c82c108ca13fc17482f92c2e1d0c34387132a9602ac272820d04c203e419a843d08860d7408283f724c2308a1aec4ff2a960be4b0b805707fe13fcaa5810108e6470a130c0390582119427f82e905f2585c3a186870e26552c05584e5041a03e419a8651087a110cb1481f516920414209892317fe314460e410583220f2c7fa40f9a64600e2055c26102fe00e41ab80430582083427f87132a9602ac437885d0e7609a4b4894f30f8e045428e91ff06b902ae25084e504c205fc01c82c10e86091402c80390d0e13fc389954b008612d416082f9053a585c05583a1215a007c23d8335087a07d41c480f9020a1732130c03905820d5c13083f7096a010c10684ff0e261d0c1f486871a3a204c057924884c300e41ab82c109fe1cec13043e989fe1c4caa5803906ae0b04b19874307f21a1c201843b07d1100e01c82c106ae0fe41fb840d2c66010c27f843d080511c6343820d09fe1c4c12684c508e2571a1f4c465008603942508cf700b2484c11c801f07d111c62ac861288cb0054b65443bad020ea4016430980be0c220f6c1ed0875117e946876e88bb10dcab141f580b207d2228c4512ac5116eae2956288b302dc01742eb89fe106c175444badce112c68488c11955114602a84ff23ee23843b395d0889722ec45c88b31951112645088b919590f8e1f18f12863f00dcb3b43178b5e5cb2189c0292b750c2e4009656860f13fcb3f8c4885fb0c1c18b831305fa31fa183c30b18b20c1c62f430b863e0c2c62b41cd839a3f0404e956c88772d4cab14437810a4ef2217c1b12ac5109e27f8767084e147423f442991ce22049e6402d8b0e00b4143441b883e106c3b7402da35a00b2213c7e924ad07be0f7833486cb3e441b28f92853b13fc14e4413a7c20512082d67b0209103e2ac95c6881708c419a430389a60c0a204c4a100b24802200cc0b2436340c4558ca686ab24ec714426180865c9c20040ab8086007401480ab1f9a08e41aa838911e2098214ec039056e0a72201c38900ae48e41ff4401808633dca7980e5243a0ffe250847a87db0e8419a43e9acf647f21f1c4911da10e8e6588cb91a3217444598cb6874309dc02b81f284831c4caa582b7002a00a405880b504720904ae382771f9a23c444742e985ca0ba21ccd5ef19bd0e363178e8a85d351cc209832c853b0b94a398413066107d6a8a81e980ae47f20eed18d03d100e60ee800f1da600e43ac81f484a708841b7840d24aa0fe2110c3f707ea0e8492a421b85f2585c11041f58072016c272941109fe077438981f50d4a24945a7891d058a34bc9da82e90c12086c34082530b5a4e3c2a48a1b1bd61bcc50e41f589fe077476181dd0072247472a8ee91dca) (ReplayFast.packedGroup 6 0x19fc02e80c10d0e093439f85032a96004c427888d01f60cec0d881ed06a245420f6c46503d33d841e286e483bb004c21c80f10669045601c8013001e1c4c08a80c10a061c4c0ee80390026003c1168231109e533c272806305d2337a08ac5df022a1d0a0efd20b00c5077601c8013001e0774a6784e50d1507761618115856e018a060c11503ba0304a6784e503be111412241df83ba533c2728245018200e4007801303ba1c4ca6792cf2a9613940ef835122a2018a0efc03900261d0c38992cf06760f620eec0c10e264b3caa58743299e13940ee81df066a43fc66f41df802603c421c8cde83bb004c38980390182533c27283cf089a4b3c3a1833b07c21a2a0ebc3bd2d2a448a0dbc713095a213a0d6d1531f1a026c75f40c181820456160803881831d0c01c920b0181036606880d91abe328a06cccd519a6227c66840c1801e004c06c8edb022a126c389806300ba141c19d884f01821cfc0d6843b010a02fa0d6c0130e264b3c19d884f24c2552c00780d90072018c1f88351086e091208ac0d900721c4c08a84e505861d1a08ac01324da003c38981150e7e08a4031411580721a1cb14926b00261c4c967884f24c20fc206cc039056e4b3c00987130e86213c19d88970f7a55d4270800f09363d0432791f324062d242af8cbb19a6333c6688cc5116615b48aa40b79f16068c893401380721c7c00980b7213a13fc3528925105e1c4c5a7954b0d06083406c837b110e08ec37e93e70fbe507441487c681b313fc38986a5169e2494aa5868327d20834a66834f1196233c2fb842904f608ec2ad9010816f004c01c95b7260a36cc009871300721a0c27f86a5124a4c145a7954b2b6e083405b837b110e223411d86fd27ce507423f85590e4609ccab140b780261c4c01c86830e8212d4ad284ff0d4a24949828b4f2a9656dc10680b71102558c35284ff00aa09cc23f92d103be1bf440a88110712156c3e340b789fe1a945a788970f7a1eac05b82ed070615847e140b789fe1a945a7805504e611fc96192d106e6077c49640af8bc20364b1740ab8c5218fc8864013807206b4009920b1b65004e0d6801309c200e410684ff0e2602dc08a8039002606b40558713015e177c12240af807202dc05741ad8156004c10d8398815700e405580130e260c6208ad237267902de27f87132a9502be343820d268a48dc31240ab8072004cb2e930711fa02ac0eb9562815700e400988fd030e21cc160868713461384106955907f20d5c055837f0702105c9a285e92b7e07fa055c18710e6138441e83c4810749ac902801680b307b414f83648047020c057822724b242c200dc85d07820fc2009c03905821c4c02c8745016e13fc01c820d0582016400d84e51b66004c01180ab0e26552c3a1886f2c9502ae16085591f860a1c13480aa816f016401c82c106a253cc00d837509ca36cc009820d09fe1d0c437885d0f8e15641ff40598036004c01c805903d206da02cc0230036004c27f871309ca1cec6d9954b016e216c08a805900ae0ffa08ac01b087e091205bc4ff0e26552c00d84e51b661cec0118013016e01640d6811480b313fc389954b007218042ac80590ede571c20a8316816f139400d82450e7600e4160835107f20fc425884b50d0e008c009820d09fe1c4c117816d03f207c40bf91f309420ed42a380b70c3647f4924801d0a5102de27f8601016e1da423b81f2804700e4160871300461d140ee81e9a41600e20eec0390046006c00981b79b66558cb3f833e81f716b4429402389ca006c011824480b315741c484a100b1008e01c8023003613946d9801325f612c4160820d09fe1d0c437885d0f8e156407d411580360912011c4e50036091401c8013003613946d9802325f62234ae3855909fe12c407dc42f0c25008e25884ff0e26347430b876f27664a8a00dc0130072083427f871305f2585caa58023046a4f54ae386870ab2093400d83fe804700e400982f92c2e03ec01184ff0e26552c160820d022a0c3c3a1834910de21743e385590cae06b613f84a103d1045625a803900260be4b0b80fb0e760e6417c961700720b0427f84a1022a51cc197823105d1045622084ff0e26552c160833526c208cc112826081f713fc389954b00b61394a08826711ca4f52011c01309fe1c4caa582f92c2e00e410680fb046a4f54aba82912b8e1a1c23885590b5a093420d86110046006c294842719be11040d6942281f700e400982f92c2e0e6425884ff0e26552c160820d01f61d0c1a4886f10ba1f1c2ac8fc30c260b1c95640fb89fe1c4caa582c1041a1a1c39d80fb12f63d8c1e1834281f712c427f954b01f6347430b861108364d84a8a40fb888213fc448888d05d20f143e3823107ea15640f78612805b00ec01b8e0c802700e4905803901f636cc016811500260b0469684ff036e01540eb8bb307cd075eb3f84ff087e45420dbd56301f7004c01c82c1005a34b4aba81b708820f94a098cde802700e400982c1005a34b4327408383ba14ec85b40138072482c01c82c1005a020c0098d2d01f5045601c82c1041a1c4c02f8d2928220c1c2d985b51b664f84ae3820a802700e4160802d0e261d140418039058200b469684ff0e26075c42e8013068a552c08a95c72822148cb288202844f18c431190ae840700e40098f4b2ac5075e01680390582))))) (q (q (q (ReplayFast.packedGroup 6 0xbd419a9645043e1ae424888f3135e2634713889d0b96198c3a1925d0271087e754966d1e21086e0078ece83eb1c440fa932081eb23bc07a42159a0e46ac65340f5aac654ac07a420d8c9e341a105cf031cc2080e2c8811483f3003c0fb40f5801e03d40fbc89d10e659540c382bb08825a1c41b93e7074507d65088760835b12441b381ac81eb03d470d80f51dce3b9407a8ec308a6040c44e82f92c2e004c00785911d3a3bb427b82f503e30b2491e40f581ea385c70f889d05f2585c0098e13007a003c9b38e270f0207b60e78e1c837f54f496640f5913a3c34007808f1c8a38fc3c088790882023c71e8e3505f2585c0098e31001e0aec17a868b2c8a31f40328c2f02fe38ac0df8539043233e407a8c9081f3193c225406780ce03e40f6910e8027482c00941ef981610040f788c31162346a0f7c401181632cc4548cae83db1e0c8bd40138026558a07ecd27011e34aa009c013267221cc22080fd0026003c15b833524ba4a3c09c41e982da051a0dfc08f1c7e38f47158e350b220e3a0a7cca119ca22ac6744141a2661df489b41399692193c2004105985a0f4c60b401383c6004a081c1b502720c0c7bf40f98efa1e5488940678f3209ac3c0911e80b32264449836f0f56206201cc4ad0975004e00989fb0582003c01c84e1257e061c62a8d3f150a0164220956280b30b043a18497001e577c1fc83a3046206fc49f917d011e401a01cc9fb0026558c1608743001e27ec34393a108823d0401c889900b24ad411883a307f205b40fa405988821a2a009c9fb002627ecab187fd0ff611041d18da080270b043a186872d0a003c00984e1257e061c62a80ff1a7e131ca0087170bce148454287b905e2016421f843503ee3d8402b83c5042a0fda02cc3a305fa3afa009d56300b21c5c16087430d0e5004263867f259e003c9d084410072004c08292e9046e0d44a8482f700ae11fc292881280b3558c1608747096a1d0c343867f259e003c9d084410072004c345403988821d0c1b7881900720cb4b1682e907e20e8c1df80f880730dbc1bf8441082a2f4c1fa83a302da03e2009c22504ee46747e6823302064042007c03900b2019c283871300261c7c0078de92a960504adb8683048a053c8af412f89aa04ba0efc637060107762448b7683af123c12340d7899a035a0e3c2a5038d073e24781ce804322dc01040ff8c5603fa041d1f30105074645d8448836f136418f41ad899a0922075c80101d5050e15281d0817f0de405f412d8b5a087a08ac4d513a903fe0c6835a81f71de435840f188a615aa061c4d12d91030626e965a817f0e0ca1040b78f4e3b02033c00f0026016401c95b700c5016638f800f002637a405f886900b1018e1fe8ed280b300e490580390e3e003c0098de9017e018c02e8067016e0162033c0130e3e003c6f480bf00c6030401c805980b2019c28385890e26126c76d843b1885030639d811480cf141c38982b705ce0d1a031c00f0026019c03140b78e2619fc343873b0499019e23a80598072482c033800f0026126c0318edb00721c7c00780131bd202fc0608059016e140c389954b18861b442c3968104aa4a6c21887c1058252d4a7982450a0658443b381dc816f2e7c92e812c80cf016428187132a9600e415b871f001e004c6f4806705ce10e419a82550a1a09dc0a14067802600e406082b70936003c7a080b700ce1c7c6f480bf24ba3b4c91782d480cf005c9358c4280b300e49058059001e004c38f8de910e602fa02cc03905821c7c00780131bd202fc06181ad00ce4974b4094cd0c9e126c7a080f100b203466688c9d11560342061c71f001e004c6f480bf00ce4974060803905f20adc7a0849b01f603fc1738653004632046678cd11996030c64e40fb8026019c24d8f4101821c7c0078de9017e497405b864f1692333c66886cf199503c67a0849b18ca31b44618c5c80b3016401740678182003c00980670936310c76d40678e3e003c0098de900ce02fa060c71f001e004c6f480bf00721c4c33f86870e7603ec281824d03ae0174060925d01e21db412882ed1e82126c5b780b716ce2daa060c7130e3e003c0098de9017e1cec01c867f0d0e03ec126805d03ae030207dc03900261c7c0078de9017e03ec39d81df022b1c4c2838223069a213a07dc71f001e004c6f480bf1e82126c07d811524ba03c44398653004632746668ccf19a21b0c460915a822b004c38f800f1bd2501405f40fb802603ec078871f001e37a405f925d0072482c7a083cf016e126cb2e864f1692334466686c3199d03ee00780130072482c1e780c18e3e37a405f873d0d1502fe00980390e26030428180bf110e213c18740bf80721c4c05f80fb05821d2207dc039017e55d4060811503d902fe01c85d709ca07a412280bf0182004c0db87fd01f610fc281915083d302fc01c80130182140c07d81e90e7e20ca05fc0390026030428180fb03d21cfc272849f001e07b405f82e1065d04560098039001e04520f6c03900260304007867f0d0e075c03141e98e2610ec15b832704e24fac3a141d78e26016c272824c817f075c8f980bf016d03ee01c80fb0bad07760d89560822b353c19f40fb80721a1c33f80c1022a017400985030e26552c126884f067603ec272873f111a077412281b103da08c4a4d801d03d107b608a87130072) (q (ReplayFast.packedGroup 6 0x4e601b8ea304120a8c034890111f6254c4d782930a2a0414164848305764f4c88341058c9e31da066c0cd00ca317c06fc2bb050a4462066c03708a63a8c1518c5f00d20aec47c8a23223102ce03384ed00721c7c1a0802f045a446487b81d7222d019e017800f1e1500e6017800f0f023c2a017c89d027221e427b8039005e1e0c03380cd01be138400788ef10e6061c05982d103ea3dac160832103c617cc343881707ba346a059c00f09b202cc160829f0451033603380f5113a003c67989ed2dbe02d4a21816f051221cc18e94d90a961fb43f180cd07920e8a06fc0df08a604e40178039020a23bc7a4859d012d041606f845300ce13840178039027203e63c184f710f2227400782d1053e025c0fa82290b3a0b0483340df80ce04e40178783007213dc43c80f51baa037c67996df078602cc1a1832081bf04e40178783007213dc43c80df1efe482c05940df807241cc09c802f0b3a1e0c27b887901660b0414f8ae9012d02ce86980ab85a207d2033c067005e00e409c88ef02063e447bf859108a6025a033c139005e00e407a81b500ce114c05581a502da1e0c27b8879113a003c168829f012e07d42c7859121c2051c160944318f902ae22981f9012f1e0c27b871105a20502033c1b5007244bc059803901ea04e4017859100ce448c3c1871105a24d44b6a40678a0201543c1887903dd00be01c8105037e041401c80f50272019c01790f101f2136488084e110f222740078873030e025c2c7859d0bd241b448896df2212510c06f4097a20213dc43c935113be4424055809681f3140402a84e1001e21cc0c380f920da16acb6f93e32ba65b342e0825d08fd03e638888730a0200dc26c845309ee1674a1b80f912e2262c8638a0f0582528cb5c8d670d2a12048304105801e07dc017c039020a00bc0dfc8ef1eed00be01c802f020a442c09c81f121e10416033803902723b0c2298105037d07e6b1c859d20f506fe27b88ef05ea040c7c882c90e2216440a0d45b26a504160da80f5027200e40178ec300ce21e444e800f05ea06fcb22849b1e8233a2017c0672c2e00e409c887901ea01542808105005e050488541ef8e2247aa082c50100aa21e444e800f0f8659d444c88ef020a0d947c881418e2216448f54105888e0aec2d08c7d076201940f795c50209019e01c8067001e07dc75840f989b2114cb4c923c80cf00e44778e1b01ea23bc081814101f2114cb0b80390272019c0df910b03e34404a2b898b245a44220dfcee505ea0b24b36859108a613dc91e8e9c80cf1df46f98066828304e43be9617007203d447781411eee028c7ca414181f203d401c8141027106be99a91e8828323bc081967f08a6585c03380a31d61019e3be84f7113a003c033916b05ea07642c882c9247a3a9207cd617007204e407a800f21e205040fb966d21a613dc89785910146448c22a88ef05ea040c0f88f7e81471f0c13e85a0807304e407a889d001e1e040518039113246ac9479645035e4644a8684990f4e339467388b7194100e605184cd007204e43c0887901ea003c07c82f90f0218b427b80550a0247dc16481890a2a120497741898a0201543c0862d09ee21e44da89ad0ec6283c4dc869526a611fc25481888147028c01c40df8aa633fa051c8ef029500e609c878101ea227400780df041a133401e803909c207e41128899106e4a3cb2281af0e82464433180a3037d08963c0862d10f2133427b8eb301f2123c06b822700aa14043b184a90d2a57d4a6941f983f200e20dfd2b7124103e63d382248073037c106803d099a04e43c080f5113a003c07c81bf113259140d79191014624844d78979007103e631680f5113a003c0df91ab251e591401c833324ee03e20dfc1bf027108c6b2293d2841b0834756422fa6a226ba112c49919d1083609c87810c5a21e444e800f03ee0bd4b22820c807322649479645035e00e404340df81be04e407a800f11de384c477871f0682089470a422d81ea2274007844105ea0764b3696450ff659fc7a0849b029d08a669f8c7c844f114c3c0862d09ee123c13794911c9e167410fc9ed1cd106fe3c0862d10f2227410640df89a604e43c0862d09ee03d4007821f08a6037c0df81f70e224324247826f2922408c2ce8aa4837f037c10f845302721e0427b8879037e432c0eb90c8837f13dc75082f505921c440df40df82721e0443c889d001e0b0406f84e1030e34fc11340df858204e43c0871f068221e407a889d001e089406f817f0be6089e63e8065185d037e3c0862d113a193c06f854719e9089644e82f503b259b4b2287ff2cfe35ac68b8d4e843f3a6409c87810e3e0d0443c80f5113a003c160822509c207dc0c38321257e34fc6e396b90cfe1a1c38b8c2f01fe1f1c8158521043d089609c87810c5a21e444e800f0c9e088e10a8d0708424a3ca86844a843f33cc05d413983e6003c09c88ef0437026c7134139827207ce0078eec83b30bd417182df0576110419a805d26c23f349de8051277e4b3c0f9885d03b104e6007813903ee3af209cc0f511de585c007810304363b3c01e81ad1d7a23bc44e800f0576110417a833505be0b8cb22821f1b263eb4b3793bd277e49dc09c421f866a098c6ba8f1104120a8cb3787c3277a3b7c9df8483243d086e07a88ef0206003c10d8ebd11de227400782bb0882) (ReplayFast.packedGroup 6 0x4e60878ee2823f0ebc09240f381e63ada081c5c90e42093a079cee701e6025471f40f3800a3b22059c09b1c4102b63808ec881570e5c70c403984363af2011ce27011e391200dc0391c4d002e44e800f0016006c07980df015a44c48ba90b1221a1e0c21280ab2162008c3299169194e2474162904702ba30a40bb83e52c721d0c331838e815b037c005889d016602b406f84e501e6006c005800f058a040c082c17700e5040e785864509ca0b1448e84ed013a1c7c83790f72232417481a80f98b2e0452079c0df01e60af427094c101eb0af498988732caa59a4983818f0442094c2de40f38036002c44e800f0046037c0568ee70532155415e84e51d923c2c77e80f302a6057480940f389da59cc08a8e5a81bf006c773801b1c420264056c00b1d1a006e0058103003602ae44e80b28037040c005801b015a2fe200dc01b01be040c08f80f5020a03e427b887909c20b040798f771ed61e0c05540f38e2203ca07cc10509ee21e42708631257e1c1c09c80f389ee21e4229863109b203cc07c906c820b003c082411f8206037c00d800b113a003c31881f310f2195408f41399b1e3d2407f89271e6903ce2ce819701e5047e270889d057634fc43996852cd2047c2f08d0d0fda22cc0e88d0b087a206a082d32d2225040e005889d0ca6037c318801b001e040c082813910f213dc0a084e5123a0b1469f8d070f06442c012902e8283002c0818244827318c4007916f222610949968591001e37dc272891d058a41340ae8d59071e274433191bd0e861d1456a886f210205dc0ed83cd18290416318889d21e244dc3c1842510f20852081c00b113a194c06f86310036003c15d8103020a047e44e82151a0e1084947964508960bec19641038576037c318801b01ea040c272891d023e21e427b95b5029a05dc0fc8139208a249c83d413988a6135408a89d3201e277cac1411f801e45bc82688c91f6d040e07a800b113a194c06f801b001e040c08281f30efa047c0278e1b0efa18c444e800f027245ac8a58231057631e415190e1021605cc822815b185504e638884f708a6164425589e1059a17e208fc63109ee114c388811f1f223c9c2c8819b01e5047e2298037023e022c7fd8fd128ae057c1519524823f022c7fd8ffd02be078c4208b1c820b21e477640f580363b0a06fc00b00363a1a056c89d0ca9006e00d809d0159033641b889310720792056c0cd10f2002c056801b0f3218b444e800f01be1d6432940df89ca227409c40cd801602b400d8799113a003c85280b309d6003c85e920b211a00f40e790b8815b006c005800f013a1e64275862d02aa02b434d809b1eca016406b8f5c815b0be40e6401b8016006c05680cd01ea1d6406f40b38caa02ca06fc89d001e3df47ab887901bd03d60568759019a02b400d800b09c218b444e800f057634fc7138879134d037e32a862d113a0412066c0ad00361e043ac800f1c4d02ce270899c815b006c316800b113a003c32980ad01be03d406680b3023e3af2059c00f0166426a066c62d113a033408f862d09d6389c27282bd287e01cc01f814d04150336275862d113a055406688790462341a07ac62d113a03d47b990fd09ca21e409ccd07058a34fa07ac62d113a03d4767811f90f2041668382151132107c0ea8c3681eb22748528f5910f2139415e8d3f1a0d037e316889d00ce21e4111406780ce3a4a056c00b0036003c3c080ad1d7a1e04275862d019a14447138f03287e3edc01f8e60819b3d9485e84e5057a50fc039803f029a080c80f40ad8f023b3a033c0931c8900960ae82028037002c00d8025015a019a059c4eb0c5a055402c80d7212502b60078039013213ac316815500b2035c74440598a02015443c84eb0c5a0162033c00b126501664d681890ec626e416486952322551423f402f857603fa012c00b113a003c04c965e8037006c0058025005e016404c8061039a00dc43c84e109a618b444e808f00ce0adc7df81ad0346123c7e24067801e34fc4d340598016026466b402580c2002c0e680250f02002c007952c803718b4005889d001e194c03388790f02341c10a8899278646ac449928f2c8a0dfc1be83fb083e325c22587bd0f7634146438c370672016400d919102aa159c35b84230332065c67d8d012c8e1fe41258976803718b43c088791a0e107c61b87fd00c2047c0e693050036079c04c8e2e80371eec3d5836f1fea02b415d92450035019e005800f00730264749402f801e026464f40258f2614440d1400b805e3b9c017800b11de3882005c09b0016003c0fb802f1d6d002e0178ee701ea002c51a8103005e3b2401c8f9f146a003c7d487810c724d9c22995a3004a1c44ae1949106523ce201cc09b01ea00bc0058eb702da069444e84412ad5002e01780f5007244c48b4907d2c7245a426a845311de3e4c01b800f22ea23bc7c9815900ce443414f871100d2240447c8953237a25bc8e989e700164cd4aa0406791de3e4c00791751bde37b417a81d905924d3c8714039805e003c477810300723e7c7a793671f063ea431c85970f02114c3889491091e3e7201cc09b00ce13b401c80f511de040c017889d001e1c440598ec908a600dc08282bb08820bd4066964501be31f41518ea281bf1c4427680de820b4464866906f054646fa06fc89d116204e403280df0209))) (q (ReplayFast.packedGroup 6 0x8241518069043a066a11ec4e908aa399c73b8e79091608f2131c4e9041a188422a8ef71ce25c4407d815911f2274467785dd1df61cdc74f8035055e5882112c16d137613a47138e21041a38720e3c00f1dba353c26792ed233e51fc179915f003a064c0d282251db639b40ac82a70e1a29040e38e531d36047419142619c4a0314708425d9c420264746414982923972129ce250f12388a128ce2d1c56260c71d423f9cca3a244c18e4a838f00d415791b9047d04f631d813c8373188496f404b857621a402583f882933bd44c18e768257390c0478e24816f4a9c05b410587de0e9410240818e224e4496282c9076e0204043801d12e502de2758621249501e63c68354801b133c05b807909da00340828711029228d4735812b0592544415c8183002245640394105816e01e40068e3509da133c38882db020a39ac0958149aa563b32095c59705722eac0c1859f1d32394410482a502ae04aa082ce3505b61d3416c816b1d32503c76681c702862104765844105720fd41988335077e09d417b400d829204140278ec116a6064c26784ed0e2239ac7418153001a27442cf8e5113063b12082c149009e3b049e982c900aa3a0cb158ec90372041476641b98b221c4427684cf057205dc2cf93a51ca23a640ae81b8838318845a98193273e27944958551136607bcac641b984120a94095ca6f26fd041615e84e5020901e605b84cf2c2e04ac7678e35001e13bc7668149037239ac2cb951105722eac0c1859f00623a647288157014e1c3410482a514de4e1c03c937e8373585c05b812b1d9e052416c8e99001e3b346a584412a220ae409b80311d9652340a182632c1d052671a80931d0504de0b58441057201cc19a83b909625b8205ad6592a0202d423293e50786162a095cecf001e467c97695ef1d9a011c760845509d204ac74c81371d9206e4735948f0b3e394209bc00f1d9a04ac74c82a52bde3b0438684cf14c227f415c81c102923b2a095cd4b026d02de05b8e1682371a941ca876a816f046c26796170132023c7418d4b1d3238d4220812b1d9e13b405b8ecd0576094405182f5066a3b0416482e3232a115438882a3041251a49bf85911d9109460958ecf006a133c7658251054611046a58252816f04ac76780350882352c26782af016e094e9a580691ca2056473581a506da166ca6e81d9877e480205bc77909da133c47d89af1d8a18cc0888237090202dc4f593d30d2a1a8a095cd4b001e57bc9ef947f1d9a3b047658f412cd6115411e411bac2e076470b82b30132023c741811b27421104095932f106a590c19841d997b6385c1599617011e3a0c7288d4b1c6a5204767871103b259b439b8ecd1da20a9c3bc846a83b3585c1598d4b1c6a52047678ecb04a60764766425590f247aa129c03302c2588c128c8fb135e19a476241d3814e00ec2cb8153071e4bdc98081d3244d093644e8008845308a447c424b854e314a0cdc8fb033501fe277807f121a1452124c29b2929091e24785310e9d09068e0934a818f031c4ff423789d2360a11ac4d109d2120c7dd8bae846308c4407915c846711ecaf2845883ab14d401e81d4818f16140634231846214cc29c912c8463410c2989038845b06a40b682008453165c16542278076073a112c5970b2241e2111c45309aa3482106c6270419086e01a82a900d1085627b89b92a365932106c55309121d4422a859105ae54f44cc89df08da1d4c2fa41ad88a61644b0f922c81e71dfc0eb400980123aec00481ad001203cc03e8eb083d3262c9ba41ad800a3ab2079c0f300123afc0f48eb1041a06b475a420d9d5a114c310859109a213ac75981f303c214c45d58e97007a19cc08141bf836a01340df420b8ce61c3412741f39d5a123c75941e980123e8c75641a7895a12e433b400983d2002407781e91d85002600481a703d206b476841a783d2385c04d81a68393061c326886b088a0804afc88e3083e07220f4c00501da00247d1800503d207cc07982038f2207e69038e2b171a38ea0f9c09503d300140f4836083ab19cc0ea41f18e1200620f4ceef00120014ab181ada40e0502074d3ad2da100260048ecd001203a20a3c4d50a624e8c24293ae8013051c7638147001203bc0d680f30b22002431081470f2213acaae8e9905561c340f48ec127a60b249c8895112a627844da95fd03df12048e541e98f22115410382d682b715440244147801200140ad8147013a3f1a0a3c147035b2eac0d6415b800a00243c880f303c2056a0f3c4ff2e61051e0a3800500121e4407984eb012a3f548028627091e5b8c06b415b812a38ea0a3c00901e600143c881e10b2213ac04a815b1fa500260048ec281bb1a9406e847e801300141cd800506c2001471c81ad03ce010407984d7000a114c27c85910e1a0a84a2e82cf12e2241c9bf89530012453403f83b703260674954816b14fa051a0f3c0051c7203cc2c884f902b63a720b9c2c902e5076e01e86730a620756b6e937483a31214a0c415b8ce600f426b845302b5073638694a4837f1c8403a41b5809a13c424293a300ea4fec25141ad834e026c7d18e16834f3e8c761419b935e472a0ccc6210719039631386211de1037696880dd01c9065e0d383bf03d105ce38696be82b71c34b60897081bb487406e41418c9a061c222886b2bf2081447383b30249) (q (ReplayFast.packedGroup 6 0x128406c861d2ca626bc4c696fd1ace05949d0802c81630aec007814f02da568c05882cb8576003c220821d053a128402583550c9e3c3406891fb040902c6ad1816d088225ec7b1893903520efc05881ff027e04941d7832a858f3bf40c48f04829f053c0078441099a0a4c011829105870aec007844102fe087414e84a100960d543278f0d2a46207c068429d85761ae406a868b10d20f548e34293801e028c135414f801e56740118441099a053c148c28b011e039c71e428b9c3e383c8108e0c829f003cace802305761104266817f021601f4250877f04ea26bc4c696fd02ca1ab4997808306aa510c0a74275801e008c27680fd088214540ba861d06aa0804102889b07a21efa0bad6792bce3bc2085c17f001e008c27682bb08821ae408581a30d1600f470f8e0f1c3a09d42cb81cf0a6218cc3c085c906aa210432595f902e907a62478453227623247388ef11cae07a474f428989d638fa143ce7b1e0651ec73042859cf23c04a3d8e5e84ff3c540c48f1682171ae408581a31c2507a629c971103d109ee04982779c5615cc71d42739e2a3bdc78b826f1cbd09c63bf8e7684c3031474442599cc2013c729425784ae3b7212ac9d11ab1087ea2b870084273a2c04c8e1e83e739940498e2c833b38840528f0883372e3470e40d583460352009d30510ce004a06bc4cd27a2262c4c8898f132e24644d8856901ad05e65f485e482cb0594709413382663832079ce1f014a3c02073c4ed034603cc71d40d581be38a203ec1a31c450166006805901aa138c03e8e6902f24c1c74b820901ce3aec152945500e60054a5383b707ae544ca3596b281cf01643ac80d480fb07cc03e8eb70b3a13ac02c80d5260e3a5c00692070eb2393c0028ebb1c6606742ab407d801a066c740807d00b2003448e80e6833703542d2800d00b24c1c74b818f09c6539c33b92c91d763afc420878d0e5e0a6c9cb40e79c9e15cc759407d800a01f206ac00d01ce3adc06a8ebb1d6a066c0f08eb281cf07cc073410dae2227444ff40e7801a0354002807d1d763ad402c80e71cd216c40b589390352255c7278145076e4f1c00a899300da254c14d8bab021a3a5a073c00d01aa001403e8eb5099a039c727828b26e5039e75a859700b2003406a80051c6613bc75d84cd08a65c0cac08e9681ab07cc0738e4f01aa3adc00680591d6a23bc7db8e8081cf247402c40d580b20354477807c81ab016454c8e6903e63ad402c800d1e96004401f94652e1e393a02cc245001a3e8c0f9800f01aa558c0298eb71d7a003426680e71d7e1e0449089ad00b23abc759800d099a09bc3a88e4f26fa087a073c00f01aa558c02984e110ce19340738eaf1d6e3acc24c86270aa60b7466240e7801e0354ab180531d6e13843268867255e39a42ce8e1516a6064c270864d10ce4abc7348d47001a585c75989291c9e06046a094530aea5942029d49b2612564c029930e81ab07cc75a800f1d7a035475b95631c2a003c75e8eb30c4213b40068531041a030475795a31cd10356276800d1c2a035475f878103ae3aca06ad5632936014c023800d2b3a2d6c7579469036214146a396170c964b94ad4820101aa0d8c9e3947b131639a44cb80e717d9035600680d51d661264123406b80b61d0c161806b042508ae378833483131e040c440c984d612840e181012b19005e007967f0192005a0c4c1891241084e02a850116a60f9c08082590455081e2508547197904c67ea82b92bb900360068eac81031564203402992b246d44f5400d801a3b1c9c5800d1d8e585c70b84d304aa3b0422a84e90132023c7418e3500523b2c7a08081001e51fc19b8ecd1d9239ac3c4870d0b3a52443138ec481033b040148ecb011e38d404c8e8309a63b3c3bf871102623b2463a8ec48053023c71a80991d0611542698d4b27be3b3c040966d1d9a1de438482a702623b241038e510ac639ac0b78cf3034a530c2d595d3002a00a4a6e82e307120accb014207854e1c2426989ed1cd6593c4fe94030e6504c6274930925ba564ca4d820710ee154416480470ec2267cac8408181323a0c6a5808104d23b32040c0991d06023c71a8e9904ce3b246a587790e120abc1098e6b034a530c0988081059219344a696d51da1084e384877908aa134cb2789ad04263b1212ac00d1d8e585c12a95ef2541095670b8255254209844994017aba2128434680172b190986ace826a84ab095476692a11c2e028c49940c9819259a212acecf2542140402a80c50ef21c24741823d2b4656747688e6b1d92167411bc62d04a9084e313823683bb382c70e81dd1c4107ee74580931c7904b670582611c4d03960728efc819f04b486e40af90d6583200bc4e10a02015402e85a50ab209b40f287150eca50048ce919110da180c10980af03f6033c18d80eb2a62011415d801684d7128413540c98a02015402e80c90ab21294ac6426b8f8627acac6837306e24fb2134c4410576061cb3488732cde0fe407f925484cf061c2208649292d08f6326844d00aa56743e19675102a4f12109c5a50ab2180c109886d0bc108769e185f310d20fd2006c00d1d59070627581c083371e34004406988820bcc1738507010e0694a3f967303264bb4023800f0f6a13a422a84cf047a056403494610e1a23e42559623125635da034c4e9099e3c3c753848b006a) (ReplayFast.packedGroup 6 0x782011c7a70572060c03984b12a2200c400a8bab0b3e4e2ca958441099a3d8c1428023023a13a44c789b100c60a1c034861d0c9614543c6811a80d3110410295f906d204941d2810520165a1a031c441099a1de40ba85150236187405140438f4e133451a949b25da0a14143966b01ca00de08e87791f75008e76b8e6d28f6394a00ec02b00b2003426696170f4e008c00e80fd006e04ac66380691c3a382c021819d03ba07443c6825301121cdc1aa4043998e382c0268e1d030e1104266864900860804afc8e27032606cc0578e290c7e1e3403f82350b32022201bd4e700c50076b0b800d00b200ac011818709321e9c1338063033a01a400e807d014a00dcb128337034e09ca03ece251c3a38345c6878d028238a201bc0a51cbe3bdc05d85350aa6306c4888c18803b003402c802b0f4e585c01182672cd6018c034819d00ee061c2dc84990396114c05c89ed003a389470e8e0f013e189c2a9859d121e03ec4978e2702ce467c8e48c1a803b27b40c38037014a39e46b78ef700fa3c54976808526ca457c00e8011234d01f6313859d099a114c3a8937d2922262c3c082ad08c501a670c80a51db9018e0c38441057621ccb4380632c6e59a2031c00f0576061c1c881f71af203fa011c7a7099a008cb35806902da01f403182cb0d4204ac079819d03ba38740df8e0a80fb01a40b680232cd61104266859b034a467ca6e82010c9e01e4079819d00fa023c05882251c3102c60528e5f29163b72047c1d9022d01f66a78d751a4e356c6b78709035901e615d821d10d20f6c8e34069804603943d38441099a01a405882c3005a0a2c047807d1c7901a601180e509321e9c22084cd08a601a40078079050e00b4145807d1dfa3bc472c8e731dae2e3498a859d0aa608544c5407d8f4e044cb398531073e030414b4069804603cc0ce967300d2389470e81e10ef2094c1798e2680d302940348f1504c63b72034c069038d01e60bf8441001e0aec10e80790096193c8f68c1d18ca47ec03280d11c5101e615d844105ea0b7c171807d16ae01e4693407d870e06aca7d407996ae1edc06a40238f4e1104011816d127206a42d889bb045a574c0cb802d03fe018c325813f024a0ebc274835500f204ac0798cc70f1a07b203cc00f05760caa011c7a70882133403c80b1001e01f414880228163331c0818e1c80fb05fc03c80630f4e1334007810b004601f43bf8275135a265caf98e3d01ce382a03cc4990f4e11042669593293651a4a3f82e3008e59c403c802d0516151c14380a5050a0aec05880d5023e3bfc7788e591ce63b5c3bf80a70176035a08fc7a7022614c40eb80c104e1044e76a8e5702f639c206ad66d16ae350c40087fb1ab60a8c63040b1a8d2110430e80d5296e047c44d4079ab260b8c16f81b1088205fca7d94971a4e358c6ad8d330c3a015e29880c080570164b0b800d00ae544400880151756167c9c5952b0056120424785e522763a7c7788e5717e219cc46481e925ee3d8c10f898a80570164b0b800d00ae544400882b9030601cc256830b096200c400a8bab0b3e4e2ca958441099a01e405880e50266044c7da95d3005604744c9898f12a626c428a8789066a0cc48ca82c92dca3a92015c0e508823bdc72f802b1e023c2498a859113161724a2b83350662210478a82e108625a1a089c13301ca1334142811d1322263c8f389b102261452099c4ef0511044e3c48779050e044c0a48efe82270cc4172966f03ce469408940e583720392058d617001a01642208057057254ac9c5859f175654440188079002a13347b182850162035408d878d023a26444c791e71362145427782511c7904768f196f12891046e7828e7d2042398a06ac5090a26498c78281cf1df502c600680590882585c02b859f03060ae432580a3840a57e409283af292501e6266959d146a57bc9e987c304d60a1414382c904fa524c2768779058e073cb748e9e80af015c24794c90bca0294047913b014638ea02bc0790162047407e8cc71c4a387402b819d0c4e035408d8133171a1e340a083548237496c15883b701120a948f1820928ce264a06ac19d198e383c2ce80d503920d5202bc0b100f204746638e0b09de387471280fd030e110432492f1040257e40218e2700ae04cc29a8c4d131e26c406180af06a9015e0d984fd2a46102447880570235010e0c384410c9208040d995f925e208b46638e0b09de387471280430266049413783a506aa21ac9fc83f325960f12021c1870882192410081b32bf203f40a78355018626bc4c691e301120acc1ab80431f9a0c4c11c414f830e1104afc92f110d64fe49d095bf01120924b03411d899a5674af793d304d60674164823d04fe029471381891c5103566638e2508a613ac266878d2a3901e605880f30882133403c819d09d6164408e8cc71c4a38740f0853104a6036406a8a4b0111047622095a32bde1f0c135811d050a0294145411d84fa11040bf83532a46047412f864e80f303cc220959d198e38947058e1d09de040c49c822d005a192c03c81ce820703cc3198531198e382c2778e2508821334229828b1c1e165c06c8089274221040e640d98c6614c42668453007a19cc08181ce81ab331c71284530566082c04440b18576003c05881870882539c10e88732d0e0e442668293053a4f9c011835501aa)))) (q (q (ReplayFast.packedGroup 6 0xe43c281e11c750116012803705f200140d08037012a00dc01c87090f0a000402291670a5600640c284e3004a0be400295ff1c61011601b8095004a00dc17c80050f0a13b471e80451c5a24e40354053839e38ea022c025006e0be40028e3d00720004276859708222eac7184039806e009417c8005017900de00084ed00b2008c15c938b007205dc0368031008a1de401b81fb039e38ec024c0931d11010e8ee8e30806f01143848039000205dc02c82b900da005403984b1028a064c2568011274a4e2c2cf802309da1d342668453009e26ec8fb802d059200dc02181551dae0964b4d8ed880871204276958d13d6154434a914f1412282c4a689e10086492cb728ea080875b9475140378046000402c938b007205dc4dd802d009e01143bc82b900da005403984b1028a064c9d284ed099a145401b8063008626d40448a0f02b50116000803902ee01649c5859f0046009426684531d22009c72f8f0113763c24a1a82548073000402c938b0b3e008c276874d004a114c01c80770126009c0fd81f3008a392c38481570b2e03c44e8850f025d00e600080592716167c01184ed0e9a133422980390e1201a40278053005a01240aa8e6d04b25a9c76c40498ef213b45a9850100aa0f9c08080492b1a283c24094e880d300e400080592716167c011845303f607cc7178e2b0c760432029c03900b200042cf802300a607cc13b8e2e80a7000402c938b0b3e585c3a6802500a607a404787a680a70164011804f0ef21c24000938b0b3e585c276874d099a01fc0348515135e26348f18053011e3b5c73680f104b1023e9e98b532cfe4d8416f942c80a73a8473380f11c9900e600080592716167c011874d004a3a4472182571cbe3c0473c863b035d00b60cc820f1df90006012801d1f46000417c8016803b009400e802b85f23e8a012c00f005600b401287591e0500960078025005600b476f848300720a3c48e95b51cc205dc9b98e7a8073003c01588ef005b00e417c8023003500ae0158759005600b4012800f0002007417c87850136558c4f680531c1a066c710402d80561d64015800f004a59c4000801d05f21e1404d95630156014c9148e0f1c42167470e84cd08a6189c3a89490805700ac14c802b09ca009401681550126027402c82b9123a56d40a6808f009e120c12d8e3d03e60a3c9b9408f801e0094b388ed71cda394c14780f8805b23bc015c00f004a59c4000801d00560be404d80ab1c3e387400e8785039e00b41068939016500060aa824519be00041dd402b803a026c70f8e0f0b2e3874012801d013648a417c80ab0f0a003cb3884cd045e0442012c00f004a00ac72280950046019a015c0250056003c03b8055123a23bc7308e93013a1d645a995b50e72064c0bb863b23d239ea012c02b0eb20092040c8732cd24b3c296402580560094040809d11de3a2a040c081004a1e14015891d012a027447795b51d1a392c717817703823992044c0b72395020601280810112020401282f909da00ac2668453034202749058a99024639fa044c09d1d150206015959d004a1e1427684e5012a4b8c907806b9c76089c7154025810200ac48e80590572008c27684e501ca01ac24780ad1de23a240128e5680d70204015891d0046016438f83412b6a05dc03f806b04f607ca035d43f002256d40bb82b9001e14049e98b530c0a03241f382df0202464c23d842d04560f94035408180b200aca1f8031002256d40bb814d123a0ae401184e500b61c7c1a0808103e607ec13d8597073e3a22040c4fd0616003c6e48b5328d218141b8843d16ae1284ae885932b1a182c0f2407f9d16392c732813d26e501a6320813d1de100ae00b82f9048a005c17c800f0072005c17c800f00561384ab18b5300a6140402a81ab10e6061c78f847f0aea1702015c0170136532400b82f90f0a026cab1959d1c42387c229871105ad00a6270805b09fa16940f2871504da06143248d4108664be40404017804601640068017005200ac66f8029013257bc0348e9080fb57342f2402999be00a406f894a8053003c8e38029113500ae66f80772bde04b200bc02300b20034b0b802b19be005caf78cdf00ee04b4ade80698212123c13088c8802f005c66f40459d263994b888e908057008c00680452c2e003402c802300560e6403e80692e32337a03ece1f02123c02034ccdf00ee2d4c096819302123a4477b83051cf100ae0158045891e532404c8e8880570aec00784fd0056337c02e967f00aa51a430293552c564d8421e804516ae1284119402b842604f466f82bb001e13f4b3f805527a62d4ca34860526aa4d8421e835316ae1284ae8847b23ea54242ac80db27e631946658c8b048e086474f402380b20034b0b802b00460072031d1dd1d45010e8ee8e9a806f477475040238572060c03984b3096212b4a888031002200545d5859f271654ac22084cd0f4e010c011966b01ca00dc0318069023a262c4c789b9136214543c4954b00fa051409b81931e0e3bd439a8efe80fb1e9c08e898b132e0394b35807d00fe3bc49d1813080ff044c0a394c71c5501f677e8ef31d4659cc06c4063acd61e9c76b8ed51db23b7474d859101b100de072966b0f4e018c03480371df2391478181471e1501a67218f011e12051c77b4037899a00da031ced71daa3b6476e8edf0ef2) (q (ReplayFast.packedGroup 6 0x16403582d301cb1e0c43c81f481bf02f438484fb030a138c97f93972bfe011406f803105360164229853509ae19cc420824f2d8e163ca04806a81c7038ca7380bc81c7138c0c292c910821c2406fc18509c64e5caff8045053643b402c4001800208c206ec0010271036e000836081b300041ce40d78002354206ac0011aa503460008d56819300047cb40c380023d6a050c001014102f60008eea8173000482540b7800243c2059c00122e102c60008ee6815f000489a40ad800244c2055c0012265028e0009038813f00046ea409d8002395204dc001205d02660009136812b0004776409380024242047c00120e50226000900e80ff000483f4071800239ba036c00120d901ae0008eee80d3000477140678002355202dc00121a501660008e9c80a700047b54041800238e200bc0010082014c971915d1f2245ac857910b122a451488a912f22da438414d8493002d0106000805905f24b8c021836100020be43a692ff094201041418265008a179417887f71871016602c80011f2242bc4778001225e45748b58493046245b43358207175604a202cc001008601649c5909080b31d649cb829b25fe00c49c58001221e43c488491110926090a029c001240e386a028c0011da501260008ee8808b000476140438002386a01cc0011dc900de0008eb0805b0004743402b80023e42013c001225d00960009138804700047bf401f85722fda00dc53903a5005e01e8242801b01e4327400997fa46d485640018002005c00684d105f20024760845509d2026caae80ef1c2e28d4735801b1d9e141c00f8ec725fe4c2c9cb801100823b2414d91f71d3216740b9401f8002005c00684d100123b0422a84e905f25574077809b1c2e007c51a8e6b0b2e1e4438f86ef108e0934768401f946a39ac2cb959305920a84386937f04122eac74c401b8002003417c80091d82557404d8e1701de28d473584e908aa005c268801b1d8e4bfc98580411d9256cc74c401b802e1c24000800d05f20024760955d0136385c0778a351cd613a422a84d10b2e26ac4aa8bab26423a62004c001001a0be4aae8001001a052c02a800909fe007c000800d002e006c76484eb01de58945a993d3272e4bfc735819305920a6c020859d0e1a3a649c889511d8a00dc4f086272bf50026000800d05f2557400080231d92005c7678709003e00343c882f90e3e015428080ef2c4a39ac2ce82370011008e000800d05f2006caae401f8002007c0008ec700461884764863b2b3a3a0a011c001001a0be4aae80011d8e008c006801b004a052c0008ec90a0201546a48d4b002e00343c88a3522be39ac9e981c10592394401f817d17560d4c74c80dd02863b2a012c01700023b3c3848ec90b22140402a800d0f220be438f91eb10f20022011c00101de003200ec51f03c9005e00b80011d99005e00e8001001a02740aa88ef002d007600e8001003f003417c955c803b000476680170eb2005c90580011d8e006c764800d001e3b3c3c284ed1d324c8433a89530d2a26d40f789ea80370004006959d01dd005e000814b0019000600d80950036008c1d6805900024e2c00b4001803601dc00f81fb0002123c00f80490035000600d8095003e009400e801b09de133422980590126167c7258539278e262c4c8898f23ce26c4000802d1d1a14542c895470619000600d8093003e016400e859f1c964f1c4c789b1004a13bc26680011d1e1e2409e85148003006c049801f00b200742cf8e4b278e263c4d8899123ce055400082b9004a13bc744823f018605dc74a92eb00e5000600f801b00ee00040334025803601dc0128027003f006c04a8022803b006c03b801d19bd006e012801b05f20014721802b1c7a007c01c82031c7d00e600f805b0036009417c80051c861e440008e45005638f427181fd0e0e00e47188ff92e0900e600f802500360be4002802b260e38f2015c01b05f2009400281a1003e390c3c88ff9175638c401e9705094e014a00fc0250056006e02c801b271600e400f801b0046016401284cd08a6010c7218e2f1c7a04cc71f85910b3e38aca878d5880870ae428392ed233e0044028806d02ee417c0e14039803e006c01180590002009426684531e163a4c78a84eb0b3e4e2c7308f030e1a5a6a00fc05900360ae4b0b8023004a167c9c5801f008601147218e371c7a38ac241828f0071011628182b905ce4bb48cf8085002201c4259955f06ee50b2021c01f00b2006c9c5859f0572008c01295ef1c8638bc71e8ff91c5618ec01cd3731c5a05dc9d28042803f016400d938b0b3e008c0008e45003e39847818a9908d20a3c0bd8e7a803f3b7c72288c900aa2a64a32859f271639ec0c98e61264e3c0a00dd617004601640008025099a114c00b81550036007cb358cdf04ba0264042850705ce18bc7128d271c3248a4043870d007208d4a488e130b3a0acc7078671268d00e601180590002005c00d850705ce021c97680472452349c0128e25010a585c229878d04a605a471486a7268e1cdc14d8e0f01c610aa00fc02300b2000400b801b02aa585c012850319be0264976808528d20b9c7128d270022007c04381bd285a10f496b8e2308de384c1598126806f47f40f384a0800300dc04a8045004a00dc17c80050f0a000471f803903f24b8a01cc025006e0be400280451c7e) (ReplayFast.packedGroup 6 0x1240c8847c809b00f40298037009a4e2c0c182b90b3e012c02d80390a8e011402c809d00e214c40ab82a5180d016e0b582f92c2e0ae422083b9066a01cc25684b10966574caa5919480972eac025404d975600f2025c1290b3e012c02d8026809706440009707040d000e029803d00f6000c02280b10072114c26b84f90b22187c02595e90105000e03d805300c2018c04584cb008a02c403380d700721014028804d01d2000a045c03d02d602c401c84f90115018e01e805302d601ec02280b10072018c22984d709f21644045808305b24bd402c82c90e1a0824152937e811702c42c8804509ae114ca9c8083806e03c407b806a80c7011405880390322012426b84f90a621644031407b80a601149c5803701e201ac3c79307033e016203ac8472635000e29884d7007a072c2c8814701de186403a8c832746154c0018849108a058c385899908ae24c44d4405380ee558c021806f007b00b4029803c80bf16ac02f81e50636034a029c00f0122014a032cd1d2545014e01b805327160eaa029c0370116014c02240638cd61c3407040538072010c2cf85310242151c05e80dd013a05745eb805317ea016415a8bdd0e4e006c031403d812a001e003803c80531354229943d176d001e0488007006d005e2dc84dd0b8a0322003c007011600f2009c6430c6e02ca004c5330145001e00b804509f6010c014853109aa00f431b8009000e1394a2f807100260dac3838fd70bc9001e004803d0c6e135429884fb017a1c24009800700e1002601e85b90012151c04e812101ba482c0ae853117ae00ec05e80c300c705dc03840298086005c68a8038802f005c010c59f0085005e02180290d720be402287c5001213ec00b85b90a62151c01e863700b2034404e812101ba05745f98bd70ca2195c02980bd00420af427287a7022a43742cb95a100e1014e0bb80e4807b0024016402182ba043c01e84d50a6218dc27d8463051a168c0658993132212a42ca8a0f126e272c0ef80212876227c45981eb00f61d82014c04500120164021802d0092064425080e30cde005c29884d506d61184038899328be05c496a80bd0252307cb8f85c30149005e03b80d90071004e0a98195281a5a4a004c02900a6018c0e580770052018400b801309ba002402280b108a614c430f871128064eda031c4fb0012004c01484dd016201142298531013a0584388949880970274a788070805300a403180432416004c00480b10b2200dc27d805904460112014c0632a56010a009c01300ee072c01480612ac5004e01c808305f2585c03181cb00ee00a40308017056e00240c080130722012c0c884a100ca0122041c039011a0be4b0b8045039601dc0148061002e018c0048013094201dc0bc81a3056e136404e93d1131646f4959807102de0e44041806580d6201463680651849023600480b080c703cc5d58077039603cc0308029008a14c400480630162164404680ed1d75018e0798045017a01dc0e58061005214c400481830572018c2c8808d814a0162031c70100c500c60378042803331c40354009801223bc03b81cb0012018401480450a6200c405e801917560162018c04500ee072c0048061005200c475d913b088254442cf801501723d8ca3d807e8063011403b81cb0012018401480372a22167c00a8031013a3d8c061807080b716e4057812900b60644055859f0cda028c29982068013010c04681cb00ee010c00b9617008a03cc00495630d061ae40d18279056e270424084052662283437f93bf296a30fc23d93e7074e1aa4b51400980ee558c0e58077032201140219617002e031c29895b11316265c25080f30e9a068c15b80df00a213f4af296cf01f24e840048bfd10ba103c23c40f98a6216e427d8547013a03e40b0816d183103e603896a1013903ce03b804300de558a040c2bb0101029626b80a481e3003c12640ef89aa06d2073c64d0501012e8fd804a817f0dc405f407589e201d2070c453049d031e02281912ac6331ca73803881871c2429884d508a613ec2cb80f102ae029c061896f1236274406340db813a092c05840c389b6348a052c45309f61c2406d4017802e380c0614053811a00da00bc0530086029400b84dd09f6011422982db247a165c2c88071127202c206dd61f26e9014eb568052814b010c93880432d5a029400bc01700710296151824127ed012e9358a8501c1005eab1804b0b72005c0e2806f01a209a2037c0bd014a0112025d5630b72005cb90806f0b72005c0e2874d032212840c3887308820aeca73804b0be60fe4058806b27ce5762037c0db0b72005cb90806f0179036e2dc96ad002d01be157866d28b201ba06cc02901b6072c9c580d881cb0114072807081bb037404e40e59e52488c09d40e38942072c0908049013a011408785350bca19bc5f3838517d5037e24695f281b700a40e58cde809721cc270844328f2087402540298072005e00b80c32716036a00cc77b03e1005e00b80df00860064020840509f60614a0994a90e9a034406a803700b2514c01482d300d603940584019a27601040c284e3008a0064aff805880334e2c01b877b05a6135c22984fb0e12061427182ab0032146c29589fd22ce52fc4e680b10c9a4d4c03540df802e010c903804109f60614068806901aa027407180b101be52a4a099453006e))) (q (ReplayFast.packedGroup 6 0x4c2338993131626544a991bd1206005403880bb01521674a1b931705361c1c1db82210e9100560078095000e00b40068043000a000c46396de801b003401b938b00090046003802c801b000c00882f900790006001959d002a000400c92dd002e0054282946926f2003200cc0152612000200bc0190a0a005400085a5283600540d88505150e005a00cc01504ce000200bc2ef2b250056002947f00ba085c01e400d912a06f400640138a6a01a2008c7590025003620e8086800f001400180112716010c00380bd001a005c0224011800600f4003c1cb000a001c3ac8244800f0014270800f01a2000c06a81cb05760064280801b00b20114003852b0022167cb33805f0086198c03882a302a2319a008c0070396006c001800f00320154280800509c2017406a80150fda004400e854a802b59a400240118e2e1c543f680eb01021a3a003c04500360164068800509c221cc7e5801100d6471c332866318aa01a401780f5029a02740218535000d004600284e110e63f2c038801b00b2000c00781cb0032140415d809500ba2274008859f031a1b8c02180b1019a0a8c0a88c0c8023001427088731f9601c40e580450036016400782bb012a027400880b1002a063c03480dd0242010c29a82a317b9006e0028be9001e072c06a80d10012000c00c93d32a12574200bc109090201f43d340038006010200ac5a52bd5004643c84f70c62249a003c2a318cd00060018000800b000c00980bd0082011400280d101aa00e400a809d0a72005c00f92f71322479c003802d02ba006c6ac945100e202c4035971900220062003c003007614e40208a3500e227fc30e8006803f000c02080450026001405e86630cd619cc00f8048802f000c0228539017a0104002804300620584153802d18ce4e7400686630cd6016414a8048802b000c00980bd008201140028015002e010c0188109005a12042fd800c802f004c00b401f80b20a54000401780060104022859f0009005600180bd00820114002819102120082009c003001e0002008c0850a0a0b9c8d795ef21fe021c4e1865d066650b413e86b280131f043d6867f0929001e0ab80a70306110410082050326041c2f84001808200e40348009000e167c0098011039603740908547000212642028be6802301a400480070b3e004c08c806105f2151c0008499080a028448989850882544464c801106be526c44e86350c9e32ea009c0150396167c09080dd0c6e015428086052cfe0be4b0b85470002008c00980270ca251a48ca801e802b167c016801516a6064c51a801705f2585c3e1804b057259ba00bc0af00fe44ec99380b8802b50fc01f85470002005424c840511de048401680dd17cd0056a1f803f0002151c00a82bd09ca0be4b0b967f002e072c31b80dd0242008c0138013019e194200bc0172b4600b200bcb53032650fc01f82bd013a00b40388045009a4c9a003c00900d2001c00b800d817a031404a4007801a001c00c40238a8e00045f94017801a00b2003c043000e003402a962b005a057c04a80b10b22005a003c043001a001c00cc095009e0142003c00d000e0be4b0b80552cfe00b4038863705762d4c0de81bb1b9210f45ab80450322015a003c00d008659cc003802d012a02c400bc4f70e2200a4022400d8046003400b816d1376006200bc017003256740218025013a02f404a807100a200cc11496228033010c06d80bc801b110400c81a502da25fc00640198046010c15d844105f2585c26e80192b265674a4d946905c6011c04a80d100e201443888b570b2e115427989a11e82490c0244019803200960b081590111006626e802503262d4c4f3809d012a02c402885330e220062012c4dd013a025403880b12a521c4427b940c804700c40bf84410046069449c800d801a0802011c17f08820be4b0b8053013e008c04781590056026415d8079043a193c05692db2a3e0092029c2bb009a05fc2208531008601c4060861d0c3e525c058404d85f2585c0c896c3080900ae2829593036202fc17194fa8013002401c40138026195c5f9401988aa5262004c069003200f40048093009a04844a7809b021e05742998547016e2f5c015817700d90136004891d129d002601680090002151c31b812101ba2fcc013865710d2078c5fa804d17ba0b14122404d862a0c4417f8be517b204d45f0402b82ba04eca188bba804f06442508be68013247412240018002002200cc0192ace00ac4778005004d006600c803d800a011200cc8ef00860254034803d006e01341608547013a01142998161053e1c640db8c070cc61014ae295990031013635684dd00d6011431a8453009a01c4ae593d90162163c04b404d8a62030424092ef080900f601b804d00b20274154803d2695013626e8059009a0c940d293d90b1e4c844aa863d16a60142026c059043600f648089532641001e0af929c800701a40038095001e02f401e804d008a016c02c84d701aa000c02980630316076c01c4063808a135c0ea809c80b700f402682f9008a014c0019307007214c426b8077030657fc25884b300b624e403885970e1a0a84031806b27124b9c03a40638a06221c51b80651385016e01e81832bfe12c415f8045007214c406a80d10a8e027402d91b300c601c40ab82a1180d018e0d495d3032e08ec05a405b808a) (q (ReplayFast.packedGroup 2 0x240008d4127f24d143f6961280030004005806a801f003c003802d00020354002800b00d6061c073400f801e0254003802d000202c427b800d008601240028003008a114c26c866f002627b42f280712dfa16749eb4013801a010c26c8453000e00b400080b1000a21cc0c3800f012a00d42708211013a) (ReplayFast.packedGroup 1 0xa000401e8002800b00040068043000e01bc01640018022003c00280d101aa016443981870582)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42831 : (runProg 6 (evenMask 217) (s42831,get4 s42831 0) p42831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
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
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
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
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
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
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h4 h8 h21 h30 h68 h85 h94 h98 h104 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s42831 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u121 (R u91 Z3041 91) 121),(R Z7150 u104 104),(R u1 Z3 1)⟩,⟨(R Z827 u72 72),Z3813,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1559 27),Z5081,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2414,Z6696,Z2414,Z2414⟩⟩,⟨⟨(R Z347 u72 72),Z3239,(R Z7375 u104 104),(R Z347 u72 72)⟩,⟨Z1037,Z4160,Z1037,Z1037⟩,⟨Z1818,Z5544,Z1818,Z1818⟩,⟨Z2578,(R (R Z6781 u4 4) u68 68),Z2578,Z2578⟩⟩,⟨⟨(R u91 Z557 91),Z3378,(R Z7652 u104 104),(R u91 Z557 91)⟩,⟨Z1206,Z4396,Z1206,Z1206⟩,⟨(R u101 Z1997 101),(R Z5843 u120 120),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2697,(R (R Z6871 u4 4) u68 68),Z2697,Z2697⟩⟩,⟨⟨Z710,Z3616,(R Z7816 u104 104),Z710⟩,⟨(R u91 Z1389 91),Z4604,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2239,Z6036,Z2239,Z2239⟩,⟨Z2867,(R Z6995 u98 98),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3105,Z7201,(R u65 Z27 65)⟩,⟨Z910,Z3840,Z910,Z910⟩,⟨Z1606,Z5152,Z1606,Z1606⟩,⟨Z2437,(R (R Z6726 u4 4) u68 68),Z2437,Z2437⟩⟩,⟨⟨(R u8 Z377 8),Z3266,(R Z7449 u98 98),(R u8 Z377 8)⟩,⟨(R u21 Z1099 21),Z4220,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R Z5713 u120 120),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2623,(R (R Z6800 u4 4) u68 68),Z2623,Z2623⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z3434,Z7685,(R (R Z613 u68 68) u108 108)⟩,⟨Z1223,Z4452,Z1223,Z1223⟩,⟨(R u121 Z2100 121),(R (R Z5953 u4 4) u68 68),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2755,Z6889,Z2755,Z2755⟩⟩,⟨⟨Z749,Z3661,Z749,Z749⟩,⟨(R u91 Z1421 91),(R Z4660 u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2296 37),Z6168,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z2884,Z7023,Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3158,(R Z7254 u98 98),(R u65 Z67 65)⟩,⟨Z934,Z3881,Z934,Z934⟩,⟨(R u94 Z1646 94),Z5375,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2453,(R (R Z6744 u4 4) u68 68),Z2453,Z2453⟩⟩,⟨⟨Z475,Z3282,Z7482,Z475⟩,⟨(R u94 Z1139 94),Z4280,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u101 Z1899 101),Z5758,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2651,(R (R (R Z6839 u4 4) u68 68) u98 98),Z2651,Z2651⟩⟩,⟨⟨Z647,Z3508,(R Z7763 u98 98),Z647⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4520,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2150,(R (R Z5975 u4 4) u68 68),Z2150,Z2150⟩,⟨(R Z2800 u120 120),Z6917,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z772,Z3716,Z772,Z772⟩,⟨(R u94 Z1477 94),Z4700,(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2336,(R Z6370 u104 104),Z2336,Z2336⟩,⟨(R u121 Z2942 121),Z7070,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨Z247,Z3195,Z7304,Z247⟩,⟨Z985,Z4098,Z985,Z985⟩,⟨Z1733,Z5464,Z1733,Z1733⟩,⟨Z2537,(R (R Z6762 u4 4) u68 68),Z2537,Z2537⟩⟩,⟨⟨Z508,(R Z3312 u120 120),(R Z7540 u104 104),Z508⟩,⟨Z1181,Z4344,Z1181,Z1181⟩,⟨(R u101 Z1939 101),Z5780,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2667,(R (R Z6855 u4 4) u68 68),Z2667,Z2667⟩⟩,⟨⟨Z689,Z3566,(R (R Z7799 u104 104) u108 108),Z689⟩,⟨(R u27 Z1364 27),Z4564,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2219 u108 108),(R (R Z6007 u4 4) u68 68),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2830,Z6942,Z2830,Z2830⟩⟩,⟨⟨Z793,Z3754,Z793,Z793⟩,⟨(R u94 Z1540 94),Z4970,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2376,(R Z6558 u98 98),Z2376,Z2376⟩,⟨(R u121 Z2974 121),Z7112,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3074,Z7170,(R u1 Z10 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z3820,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1566 27),Z5095,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2420,Z6712,Z2420,Z2420⟩⟩,⟨⟨Z352,Z3246,Z7405,Z352⟩,⟨(R Z1041 u68 68),Z4172,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1823,Z5608,Z1823,Z1823⟩,⟨(R Z2588 u98 98),(R (R (R Z6786 u4 4) u68 68) u108 108),(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨Z566,Z3385,(R (R Z7660 u104 104) u108 108),Z566⟩,⟨Z1210,(R Z4408 u120 120),Z1210,Z1210⟩,⟨(R u8 Z2020 8),Z5850,(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨(R u37 Z2703 37),(R (R Z6875 u4 4) u68 68),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u94 Z714 94),Z3620,(R Z7822 u108 108),(R u94 Z714 94)⟩,⟨(R u91 Z1393 91),Z4620,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2243,(R Z6062 u98 98),Z2243,Z2243⟩,⟨Z2871,(R Z7001 u104 104),Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z3117 57),Z7212,(R u65 Z31 65)⟩,⟨Z920,Z3859,Z920,Z920⟩,⟨(R Z1628 u30 30),(R Z5174 u120 120),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2441,(R (R Z6730 u4 4) u68 68),Z2441,Z2441⟩⟩,⟨⟨(R u1 Z417 1),Z3270,(R Z7454 u108 108),(R u1 Z417 1)⟩,⟨Z1107,Z4236,Z1107,Z1107⟩,⟨(R u37 Z1885 37),Z5735,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2630,(R (R Z6804 u4 4) u68 68),Z2630,Z2630⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z3445,(R Z7738 u98 98),(R (R Z617 u68 68) u108 108)⟩,⟨Z1238,Z4468,Z1238,Z1238⟩,⟨Z2112,(R (R Z5958 u4 4) u68 68),Z2112,Z2112⟩,⟨Z2768,Z6898,Z2768,Z2768⟩⟩,⟨⟨Z754,Z3668,Z754,Z754⟩,⟨(R u91 Z1425 91),Z4672,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2310 101),(R Z6196 u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2930 121),Z7029,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3175,(R Z7268 u104 104),(R u1 Z99 1)⟩,⟨(R u27 Z945 27),Z3886,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1650,Z5379,Z1650,Z1650⟩,⟨Z2465,(R (R Z6748 u4 4) u68 68),Z2465,Z2465⟩⟩,⟨⟨Z484,Z3289,(R Z7505 u108 108),Z484⟩,⟨Z1148,Z4296,Z1148,Z1148⟩,⟨(R u101 Z1904 101),Z5767,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2655,(R (R (R Z6843 u4 4) u68 68) u98 98),Z2655,Z2655⟩⟩,⟨⟨Z669,Z3515,(R Z7767 u98 98),Z669⟩,⟨(R Z1328 u30 30),Z4530,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R Z2166 u108 108),(R (R (R Z5990 u4 4) u68 68) u98 98),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2804,(R Z6924 u104 104),Z2804,Z2804⟩⟩,⟨⟨Z776,Z3726,Z776,Z776⟩,⟨(R u94 Z1528 94),(R Z4712 u120 120),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2345,(R Z6462 u104 104),Z2345,Z2345⟩,⟨Z2946,Z7078,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),(R u94 Z3199 94),(R Z7333 u98 98),(R Z272 u5 5)⟩,⟨(R Z1012 u4 4),Z4120,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨Z1765,Z5468,Z1765,Z1765⟩,⟨Z2547,(R (R Z6767 u4 4) u68 68),Z2547,Z2547⟩⟩,⟨⟨Z512,Z3317,(R Z7545 u104 104),Z512⟩,⟨Z1193,(R Z4355 u120 120),Z1193,Z1193⟩,⟨(R u37 Z1959 37),(R Z5785 u120 120),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2676,(R (R (R Z6859 u4 4) u68 68) u104 104),Z2676,Z2676⟩⟩,⟨⟨Z698,Z3572,(R Z7803 u104 104),Z698⟩,⟨(R u27 Z1374 27),Z4572,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2224,(R (R Z6014 u4 4) u68 68),Z2224,Z2224⟩,⟨(R Z2853 u120 120),(R Z6949 u98 98),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u8 Z797 8),Z3775,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u94 Z1544 94),Z5014,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2380,(R Z6570 u104 104),Z2380,Z2380⟩,⟨(R u121 Z2978 121),Z7116,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3089,Z7182,(R u65 Z19 65)⟩,⟨Z883,Z3825,Z883,Z883⟩,⟨(R u91 Z1585 91),Z5124,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2429,(R (R Z6716 u4 4) u68 68),Z2429,Z2429⟩⟩,⟨⟨(R u8 Z361 8),Z3257,(R Z7426 u104 104),(R u8 Z361 8)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4188,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1830,(R Z5649 u120 120),Z1830,Z1830⟩,⟨(R Z2592 u98 98),(R (R Z6790 u4 4) u68 68),(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨Z584,Z3395,(R Z7664 u104 104),Z584⟩,⟨Z1214,Z4424,Z1214,Z1214⟩,⟨(R u8 Z2030 8),Z5854,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z6879 u4 4) u68 68),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z719,Z3637,Z719,Z719⟩,⟨(R u27 Z1397 27),(R Z4636 u120 120),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2278 37),Z6088,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2875,(R Z7010 u104 104),Z2875,Z2875⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z3136 121),(R Z7231 u108 108),Z35⟩,⟨Z924,Z3863,Z924,Z924⟩,⟨(R Z1632 u30 30),Z5268,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨Z2445,(R (R Z6734 u4 4) u68 68),Z2445,Z2445⟩⟩,⟨⟨(R u65 Z443 65),Z3274,(R Z7463 u104 104),(R u65 Z443 65)⟩,⟨(R Z1121 u30 30),Z4250,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R u101 Z1891 101),(R Z5748 u120 120),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2642,(R (R (R Z6821 u4 4) u68 68) u104 104),Z2642,Z2642⟩⟩,⟨⟨Z628,Z3456,(R (R Z7743 u98 98) u104 104),Z628⟩,⟨(R (R Z1251 u72 72) u120 120),Z4488,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2128,(R (R Z5966 u4 4) u68 68),Z2128,Z2128⟩,⟨Z2776,Z6905,Z2776,Z2776⟩⟩,⟨⟨Z759,Z3691,Z759,Z759⟩,⟨(R u91 Z1429 91),(R Z4680 u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2317 101),(R Z6256 u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2934 121),Z7041,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3183 u30 30),(R Z7272 u108 108),(R u65 Z125 65)⟩,⟨(R u91 Z967 91),Z4060,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1659,(R Z5408 u120 120),Z1659,Z1659⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R (R Z6754 u4 4) u68 68) u98 98),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩⟩,⟨⟨Z495,Z3296,(R Z7522 u98 98),Z495⟩,⟨(R u21 Z1152 21),Z4312,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1908 37),Z5771,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2659,(R (R (R Z6847 u4 4) u68 68) u98 98),Z2659,Z2659⟩⟩,⟨⟨Z673,Z3522,(R Z7774 u104 104),Z673⟩,⟨(R u94 Z1344 94),(R Z4540 u120 120),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2170,(R (R (R Z5997 u4 4) u68 68) u104 104),Z2170,Z2170⟩,⟨Z2808,Z6929,Z2808,Z2808⟩⟩,⟨⟨Z783,Z3742,Z783,Z783⟩,⟨(R u94 Z1532 94),Z4728,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2353,(R Z6536 u98 98),Z2353,Z2353⟩,⟨(R u57 Z2950 57),(R Z7087 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R Z296 u72 72),(R u94 Z3203 94),Z7340,(R Z296 u72 72)⟩,⟨Z1016,Z4132,Z1016,Z1016⟩,⟨Z1788,Z5474,Z1788,Z1788⟩,⟨Z2558,(R (R (R Z6772 u4 4) u68 68) u108 108),Z2558,Z2558⟩⟩,⟨⟨(R u27 Z531 27),Z3327,(R (R Z7644 u98 98) u104 104),(R u27 Z531 27)⟩,⟨(R Z1197 u85 85),Z4367,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1969 37),Z5793,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2683,(R (R (R Z6863 u4 4) u68 68) u108 108),Z2683,Z2683⟩⟩,⟨⟨Z702,Z3578,(R Z7807 u104 104),Z702⟩,⟨(R u91 Z1380 91),Z4580,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2229,(R (R Z6021 u4 4) u68 68),Z2229,Z2229⟩,⟨(R Z2857 u120 120),Z6956,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z807,Z3783,Z807,Z807⟩,⟨(R u94 Z1548 94),Z5021,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2394,(R Z6614 u104 104),Z2394,Z2394⟩,⟨(R u121 Z2982 121),(R Z7135 u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3100,(R Z7192 u98 98),(R u65 Z23 65)⟩,⟨Z901,Z3830,Z901,Z901⟩,⟨(R u91 Z1592 91),Z5148,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2433,(R (R Z6722 u4 4) u68 68),Z2433,Z2433⟩⟩,⟨⟨(R u8 Z368 8),Z3262,Z7431,(R u8 Z368 8)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4206,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),Z5708,(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2606,(R (R (R Z6796 u4 4) u68 68) u98 98),Z2606,Z2606⟩⟩,⟨⟨(R Z590 u4 4),Z3417,Z7673,(R Z590 u4 4)⟩,⟨(R u8 Z1218 8),Z4440,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u57 Z2070 57),(R Z5869 u120 120),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u101 Z2738 101),(R (R Z6883 u4 4) u68 68),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z731,Z3644,Z731,Z731⟩,⟨(R u27 Z1401 27),Z4650,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2287 37),Z6124,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z2879,(R Z7014 u104 104),Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z3143 121),(R (R Z7249 u98 98) u104 104),(R u1 Z43 1)⟩,⟨Z930,Z3874,Z930,Z930⟩,⟨Z1641,Z5330,Z1641,Z1641⟩,⟨Z2449,(R (R (R Z6740 u4 4) u68 68) u104 104),Z2449,Z2449⟩⟩,⟨⟨Z459,Z3278,(R Z7472 u108 108),Z459⟩,⟨(R u94 Z1135 94),Z4264,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u101 Z1895 101),Z5752,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2647,(R (R Z6825 u4 4) u68 68),Z2647,Z2647⟩⟩,⟨⟨(R Z639 u5 5),Z3488,(R (R Z7747 u98 98) u104 104),(R Z639 u5 5)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4504,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2135,(R (R Z5971 u4 4) u68 68),Z2135,Z2135⟩,⟨Z2784,Z6912,Z2784,Z2784⟩⟩,⟨⟨Z765,Z3699,Z765,Z765⟩,⟨(R u21 Z1461 21),Z4688,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2329,Z6339,Z2329,Z2329⟩,⟨(R u121 Z2938 121),Z7056,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u94 Z3188 94),Z7280,(R u65 Z130 65)⟩,⟨(R u91 Z977 91),Z4080,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5427 u120 120),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u57 Z2490 57),(R (R Z6758 u4 4) u68 68),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z504,Z3303,(R Z7528 u98 98),Z504⟩,⟨(R u21 Z1163 21),Z4328,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u37 Z1912 37),(R Z5775 u120 120),(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2663,(R (R Z6851 u4 4) u68 68),Z2663,Z2663⟩⟩,⟨⟨Z680,Z3539,Z7792,Z680⟩,⟨(R u94 Z1351 94),Z4548,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2207,(R (R (R Z6002 u4 4) u68 68) u108 108),Z2207,Z2207⟩,⟨Z2817,(R Z6936 u98 98),Z2817,Z2817⟩⟩,⟨⟨(R u8 Z788 8),Z3747,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u94 Z1536 94),Z4943,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2366,(R (R Z6544 u98 98) u108 108),Z2366,Z2366⟩,⟨(R u57 Z2954 57),(R Z7108 u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u8 Z306 8),Z3219,Z7365,(R u8 Z306 8)⟩,⟨Z1028,Z4148,Z1028,Z1028⟩,⟨Z1812,Z5493,Z1812,Z1812⟩,⟨Z2563,(R (R Z6776 u4 4) u68 68),Z2563,Z2563⟩⟩,⟨⟨(R u91 Z548 91),Z3372,(R Z7648 u98 98),(R u91 Z548 91)⟩,⟨Z1201,Z4380,Z1201,Z1201⟩,⟨(R u37 Z1973 37),(R Z5813 u120 120),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2693,(R (R (R Z6867 u4 4) u68 68) u108 108),Z2693,Z2693⟩⟩,⟨⟨Z706,Z3596,(R Z7812 u104 104),Z706⟩,⟨(R u91 Z1384 91),Z4588,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2234,(R (R Z6028 u4 4) u68 68),Z2234,Z2234⟩,⟨Z2862,Z6976,Z2862,Z2862⟩⟩,⟨⟨Z816,Z3789,Z816,Z816⟩,⟨(R u94 Z1552 94),Z5029,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2406,(R Z6626 u104 104),Z2406,Z2406⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7145 u104 104) u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3052,(R Z7151 u104 104),(R u1 Z5 1)⟩,⟨(R Z828 u72 72),Z3816,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1560 27),(R Z5084 u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2415,Z6698,Z2415,Z2415⟩⟩,⟨⟨(R Z348 u72 72),Z3240,(R Z7376 u104 104),(R Z348 u72 72)⟩,⟨(R Z1038 u68 68),Z4164,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1819,Z5545,Z1819,Z1819⟩,⟨Z2580,(R (R (R Z6783 u4 4) u68 68) u98 98),Z2580,Z2580⟩⟩,⟨⟨(R u91 Z558 91),Z3380,(R Z7653 u108 108),(R u91 Z558 91)⟩,⟨(R u8 Z1207 8),Z4398,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u101 Z1998 101),(R Z5847 u120 120),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2698 u120 120),(R (R Z6872 u4 4) u68 68),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u94 Z711 94),Z3617,(R Z7817 u104 104),(R u94 Z711 94)⟩,⟨(R u91 Z1390 91),(R Z4608 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2240,Z6044,Z2240,Z2240⟩,⟨Z2868,(R Z6996 u98 98),Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u57 Z3106 57),Z7203,(R u65 Z28 65)⟩,⟨Z911,Z3841,Z911,Z911⟩,⟨Z1625,(R Z5153 u120 120),Z1625,Z1625⟩,⟨Z2438,(R (R Z6727 u4 4) u68 68),Z2438,Z2438⟩⟩,⟨⟨(R u8 (R Z378 u4 4) 8),Z3267,(R Z7450 u98 98),(R u8 (R Z378 u4 4) 8)⟩,⟨(R u21 Z1101 21),Z4228,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z1876 37),Z5714,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2624,(R (R Z6801 u4 4) u68 68),Z2624,Z2624⟩⟩,⟨⟨(R Z614 u108 108),Z3437,(R (R Z7733 u98 98) u104 104),(R Z614 u108 108)⟩,⟨Z1228,(R Z4456 u120 120),Z1228,Z1228⟩,⟨(R u121 Z2102 121),(R (R Z5954 u4 4) u68 68),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2758,(R Z6891 u98 98),Z2758,Z2758⟩⟩,⟨⟨Z751,Z3663,Z751,Z751⟩,⟨(R u91 Z1422 91),Z4662,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2299,Z6178,Z2299,Z2299⟩,⟨Z2885,Z7024,Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3160,(R (R Z7265 u104 104) u108 108),(R u65 Z69 65)⟩,⟨Z935,Z3882,Z935,Z935⟩,⟨(R u94 Z1647 94),Z5376,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2454,(R (R Z6745 u4 4) u68 68),Z2454,Z2454⟩⟩,⟨⟨Z478,Z3283,Z7486,Z478⟩,⟨Z1140,Z4288,Z1140,Z1140⟩,⟨(R u101 Z1901 101),Z5760,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2652,(R (R (R (R Z6840 u4 4) u68 68) u98 98) u104 104),Z2652,Z2652⟩⟩,⟨⟨Z665,Z3509,(R Z7764 u98 98),Z665⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4524,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2162,(R (R Z5976 u4 4) u68 68),Z2162,Z2162⟩,⟨(R Z2801 u120 120),Z6918,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z773,Z3718,Z773,Z773⟩,⟨(R u94 Z1483 94),Z4704,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2339,Z6400,Z2339,Z2339⟩,⟨(R u121 Z2943 121),(R Z7072 u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u8 Z259 8),Z3196,Z7308,(R u8 Z259 8)⟩,⟨Z989,(R Z4108 u120 120),Z989,Z989⟩,⟨Z1734,Z5465,Z1734,Z1734⟩,⟨Z2541,(R (R Z6763 u4 4) u68 68),Z2541,Z2541⟩⟩,⟨⟨Z509,(R Z3314 u120 120),(R Z7541 u104 104),Z509⟩,⟨Z1182,Z4346,Z1182,Z1182⟩,⟨(R u101 Z1940 101),Z5782,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2668,(R (R (R (R Z6856 u4 4) u68 68) u104 104) u108 108),Z2668,Z2668⟩⟩,⟨⟨(R Z692 u30 30),Z3568,(R (R Z7800 u104 104) u108 108),(R Z692 u30 30)⟩,⟨(R u27 Z1365 27),Z4566,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2220 u108 108),(R (R Z6008 u4 4) u68 68),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2831,Z6943,Z2831,Z2831⟩⟩,⟨⟨(R u8 Z794 8),Z3756,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u94 Z1541 94),Z4988,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2377,(R Z6560 u98 98),Z2377,Z2377⟩,⟨(R u121 Z2975 121),Z7113,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3075,Z7173,(R u1 Z15 1)⟩,⟨(R u65 Z859 65),Z3822,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1571 27),(R Z5098 u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2421,(R (R Z6713 u4 4) u68 68),Z2421,Z2421⟩⟩,⟨⟨(R u8 Z355 8),Z3247,Z7408,(R u8 Z355 8)⟩,⟨(R u21 Z1044 21),(R Z4176 u120 120),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1824,Z5610,Z1824,Z1824⟩,⟨Z2589,(R (R Z6787 u4 4) u68 68),Z2589,Z2589⟩⟩,⟨⟨Z572,Z3386,(R Z7661 u104 104),Z572⟩,⟨(R u8 Z1211 8),Z4412,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u8 Z2021 8),Z5851,(R u8 Z2021 8),(R u8 Z2021 8)⟩,⟨(R u37 Z2706 37),(R (R Z6876 u4 4) u68 68),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z715,Z3632,(R Z7826 u108 108),Z715⟩,⟨Z1394,Z4624,Z1394,Z1394⟩,⟨Z2245,(R Z6064 u98 98),Z2245,Z2245⟩,⟨Z2872,Z7005,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z3118 57),(R Z7228 u98 98),(R u65 Z32 65)⟩,⟨Z921,Z3860,Z921,Z921⟩,⟨(R Z1629 u30 30),Z5177,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2442,(R (R Z6731 u4 4) u68 68),Z2442,Z2442⟩⟩,⟨⟨(R u65 Z434 65),Z3271,Z7459,(R u65 Z434 65)⟩,⟨Z1108,(R Z4240 u120 120),Z1108,Z1108⟩,⟨(R u37 (R Z1888 u5 5) 37),Z5736,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2632,(R (R Z6805 u4 4) u68 68),Z2632,Z2632⟩⟩,⟨⟨Z618,Z3446,(R Z7740 u98 98),Z618⟩,⟨(R Z1248 u72 72),Z4472,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2117,(R (R Z5960 u4 4) u68 68),Z2117,Z2117⟩,⟨Z2771,Z6901,Z2771,Z2771⟩⟩,⟨⟨Z755,Z3670,Z755,Z755⟩,⟨(R u91 Z1426 91),Z4674,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2311 101),Z6210,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2931 121),Z7030,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3180 u30 30),(R Z7269 u104 104),(R u1 Z100 1)⟩,⟨(R u27 Z954 27),Z3891,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1651,Z5381,Z1651,Z1651⟩,⟨Z2471,(R (R Z6749 u4 4) u68 68),Z2471,Z2471⟩⟩,⟨⟨Z485,Z3291,Z7506,Z485⟩,⟨(R u21 Z1149 21),(R Z4300 u120 120),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1905,Z5768,Z1905,Z1905⟩,⟨Z2656,(R (R (R Z6844 u4 4) u68 68) u98 98),Z2656,Z2656⟩⟩,⟨⟨Z670,Z3517,(R Z7770 u104 104),Z670⟩,⟨(R Z1329 u30 30),Z4532,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R (R Z5992 u4 4) u68 68) u98 98),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R Z2805 u120 120),(R Z6925 u108 108),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z777,Z3729,Z777,Z777⟩,⟨(R u94 Z1529 94),(R Z4716 u120 120),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2348,(R Z6464 u104 104),Z2348,Z2348⟩,⟨(R u57 Z2947 57),Z7079,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨Z290,(R u94 Z3200 94),Z7334,Z290⟩,⟨(R Z1013 u4 4),Z4124,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨Z1773,(R Z5469 u120 120),Z1773,Z1773⟩,⟨Z2553,(R (R (R Z6769 u4 4) u68 68) u98 98),Z2553,Z2553⟩⟩,⟨⟨(R u27 Z515 27),Z3321,(R Z7550 u108 108),(R u27 Z515 27)⟩,⟨Z1194,(R Z4356 u120 120),Z1194,Z1194⟩,⟨(R u37 Z1960 37),Z5787,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2677,(R (R (R Z6860 u4 4) u68 68) u104 104),Z2677,Z2677⟩⟩,⟨⟨Z699,Z3574,(R Z7804 u104 104),Z699⟩,⟨(R u27 Z1377 27),(R Z4574 u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2225,(R (R Z6016 u4 4) u68 68),Z2225,Z2225⟩,⟨(R Z2854 u120 120),(R Z6951 u104 104),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z800,Z3776,Z800,Z800⟩,⟨(R u94 Z1545 94),Z5015,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2381,(R (R Z6602 u104 104) u108 108),Z2381,Z2381⟩,⟨(R u121 Z2979 121),(R (R Z7129 u98 98) u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3093,Z7183,(R u65 Z20 65)⟩,⟨Z894,Z3826,Z894,Z894⟩,⟨(R u91 Z1586 91),Z5125,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2430,(R (R Z6717 u4 4) u68 68),Z2430,Z2430⟩⟩,⟨⟨(R u8 Z362 8),Z3258,(R Z7427 u108 108),(R u8 Z362 8)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4192,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1832,(R Z5668 u120 120),Z1832,Z1832⟩,⟨(R Z2593 u98 98),(R (R Z6791 u4 4) u68 68),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R Z586 u4 4),Z3397,(R Z7665 u104 104),(R Z586 u4 4)⟩,⟨(R u8 Z1215 8),Z4428,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u8 Z2031 8),(R Z5857 u120 120),(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨(R u101 Z2729 101),(R (R Z6880 u4 4) u68 68),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z724,Z3639,Z724,Z724⟩,⟨(R u27 Z1398 27),Z4640,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2281 37),Z6096,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z2876,(R Z7011 u104 104),Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u121 Z3137 121),Z7232,(R u1 Z40 1)⟩,⟨Z925,Z3864,Z925,Z925⟩,⟨(R u94 Z1634 94),(R Z5273 u120 120),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2446,(R (R Z6736 u4 4) u68 68),Z2446,Z2446⟩⟩,⟨⟨(R u65 Z447 65),Z3275,(R Z7464 u104 104),(R u65 Z447 65)⟩,⟨(R u94 Z1132 94),Z4252,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u101 Z1892 101),(R Z5749 u120 120),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2644,(R (R (R Z6822 u4 4) u68 68) u108 108),Z2644,Z2644⟩⟩,⟨⟨Z630,Z3460,(R (R Z7744 u98 98) u104 104),Z630⟩,⟨(R (R Z1252 u72 72) u120 120),Z4490,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2130,(R (R Z5968 u4 4) u68 68),Z2130,Z2130⟩,⟨Z2777,(R Z6907 u98 98),Z2777,Z2777⟩⟩,⟨⟨Z760,Z3692,Z760,Z760⟩,⟨(R u91 Z1430 91),Z4682,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2320 101),Z6304,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2935 121),Z7047,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3184 u30 30),(R Z7275 u108 108),(R u65 Z126 65)⟩,⟨(R u91 Z970 91),Z4064,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5409,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2485 u104 104),(R (R Z6755 u4 4) u68 68),(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨Z497,Z3297,(R (R Z7523 u98 98) u104 104),Z497⟩,⟨Z1158,Z4316,Z1158,Z1158⟩,⟨(R u37 Z1909 37),Z5772,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2660,(R (R (R Z6848 u4 4) u68 68) u104 104),Z2660,Z2660⟩⟩,⟨⟨Z675,Z3524,(R Z7775 u104 104),Z675⟩,⟨(R u94 Z1345 94),Z4542,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨Z2175,(R (R (R Z5998 u4 4) u68 68) u104 104),Z2175,Z2175⟩,⟨Z2811,Z6931,Z2811,Z2811⟩⟩,⟨⟨Z784,Z3743,Z784,Z784⟩,⟨(R u94 Z1533 94),Z4730,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2354,(R (R Z6538 u98 98) u104 104),Z2354,Z2354⟩,⟨(R u57 Z2951 57),(R Z7088 u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R Z297 u72 72),(R u94 Z3204 94),(R (R Z7354 u98 98) u104 104),(R Z297 u72 72)⟩,⟨Z1019,Z4136,Z1019,Z1019⟩,⟨Z1799,Z5475,Z1799,Z1799⟩,⟨Z2560,(R (R Z6773 u4 4) u68 68),Z2560,Z2560⟩⟩,⟨⟨(R u91 Z541 91),Z3337,(R (R Z7645 u98 98) u108 108),(R u91 Z541 91)⟩,⟨(R Z1198 u85 85),Z4368,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1970 37),Z5797,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2687,(R (R (R Z6864 u4 4) u68 68) u108 108),Z2687,Z2687⟩⟩,⟨⟨(R u94 Z703 94),Z3579,(R Z7808 u104 104),(R u94 Z703 94)⟩,⟨(R u91 Z1381 91),Z4584,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2230,(R (R Z6022 u4 4) u68 68),Z2230,Z2230⟩,⟨Z2858,(R Z6972 u98 98),Z2858,Z2858⟩⟩,⟨⟨Z809,Z3784,Z809,Z809⟩,⟨(R u94 Z1549 94),Z5022,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2401,(R Z6616 u104 104),Z2401,Z2401⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7137 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3101 u108 108),Z7196,(R u65 Z24 65)⟩,⟨Z902,Z3833,Z902,Z902⟩,⟨(R u91 Z1596 91),Z5149,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2434,(R (R (R Z6723 u4 4) u68 68) u104 104),Z2434,Z2434⟩⟩,⟨⟨(R u8 Z369 8),Z3263,Z7432,(R u8 Z369 8)⟩,⟨Z1095,Z4208,Z1095,Z1095⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),Z5709,(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,⟨Z2616,(R (R Z6797 u4 4) u68 68),Z2616,Z2616⟩⟩,⟨⟨Z592,Z3420,Z7675,Z592⟩,⟨Z1219,Z4444,Z1219,Z1219⟩,⟨Z2086,(R Z5870 u120 120),Z2086,Z2086⟩,⟨(R u101 Z2740 101),Z6885,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z733,Z3645,Z733,Z733⟩,⟨(R u27 Z1402 27),Z4652,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2290 37),(R Z6132 u98 98),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z2880,(R Z7015 u104 104),Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u121 Z3144 121),(R (R Z7250 u98 98) u108 108),(R u1 Z44 1)⟩,⟨Z931,Z3875,Z931,Z931⟩,⟨Z1642,Z5363,Z1642,Z1642⟩,⟨Z2450,(R (R (R Z6741 u4 4) u68 68) u108 108),Z2450,Z2450⟩⟩,⟨⟨Z462,Z3279,Z7474,Z462⟩,⟨(R u94 Z1136 94),Z4268,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u101 Z1896 101),Z5754,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2648,(R (R Z6826 u4 4) u68 68),Z2648,Z2648⟩⟩,⟨⟨(R Z640 u5 5),Z3491,(R (R Z7751 u98 98) u108 108),(R Z640 u5 5)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4508,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2137,(R (R Z5972 u4 4) u68 68),Z2137,Z2137⟩,⟨Z2796,Z6913,Z2796,Z2796⟩⟩,⟨⟨Z768,Z3708,Z768,Z768⟩,⟨(R u21 Z1467 21),Z4690,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2330,(R Z6362 u98 98),Z2330,Z2330⟩,⟨(R u121 Z2939 121),(R Z7060 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3192,Z7282,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z979 91),Z4084,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5437,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u121 Z2516 121),(R (R Z6759 u4 4) u68 68),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z505,Z3306,(R Z7529 u98 98),Z505⟩,⟨(R u21 Z1164 21),Z4332,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1913 37),Z5776,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2664,(R (R Z6852 u4 4) u68 68),Z2664,Z2664⟩⟩,⟨⟨Z682,Z3545,Z7793,Z682⟩,⟨(R u94 Z1352 94),Z4550,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2211,(R (R (R Z6004 u4 4) u68 68) u108 108),Z2211,Z2211⟩,⟨Z2824,(R Z6938 u104 104),Z2824,Z2824⟩⟩,⟨⟨Z789,Z3749,Z789,Z789⟩,⟨(R u94 Z1537 94),Z4956,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2367,(R Z6552 u98 98),Z2367,Z2367⟩,⟨(R u57 Z2955 57),Z7109,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3233,(R Z7371 u104 104),(R u8 Z308 8)⟩,⟨Z1030,Z4150,Z1030,Z1030⟩,⟨Z1813,(R Z5495 u120 120),Z1813,Z1813⟩,⟨Z2568,(R (R Z6777 u4 4) u68 68),Z2568,Z2568⟩⟩,⟨⟨(R u91 Z550 91),Z3373,(R Z7649 u98 98),(R u91 Z550 91)⟩,⟨Z1202,Z4384,Z1202,Z1202⟩,⟨(R u37 Z1974 37),(R Z5819 u120 120),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2694 u120 120),(R (R (R Z6868 u4 4) u68 68) u108 108),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u94 Z707 94),Z3613,(R Z7813 u104 104),(R u94 Z707 94)⟩,⟨(R u91 Z1385 91),Z4592,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2235,Z6030,Z2235,Z2235⟩,⟨Z2863,Z6979,Z2863,Z2863⟩⟩,⟨⟨Z819,Z3799,Z819,Z819⟩,⟨Z1553,Z5033,Z1553,Z1553⟩,⟨Z2407,(R Z6628 u104 104),Z2407,Z2407⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7146 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3069,(R Z7152 u108 108),(R u1 Z6 1)⟩,⟨(R Z829 u72 72),Z3817,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1564 27),Z5085,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2416,Z6700,Z2416,Z2416⟩⟩,⟨⟨(R Z349 u72 72),Z3241,Z7399,(R Z349 u72 72)⟩,⟨(R Z1039 u68 68),Z4166,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1820,Z5550,Z1820,Z1820⟩,⟨Z2582,(R (R Z6784 u4 4) u68 68),Z2582,Z2582⟩⟩,⟨⟨Z560,Z3382,Z7654,Z560⟩,⟨Z1208,Z4400,Z1208,Z1208⟩,⟨(R u101 Z1999 101),(R Z5848 u120 120),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2699 u120 120),(R (R Z6873 u4 4) u68 68),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z712,Z3618,(R Z7818 u108 108),Z712⟩,⟨(R u91 Z1391 91),Z4612,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2241,Z6054,Z2241,Z2241⟩,⟨Z2869,(R Z6997 u98 98),Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u57 Z3111 57),(R Z7205 u98 98),(R u65 Z29 65)⟩,⟨Z913,Z3854,Z913,Z913⟩,⟨Z1626,Z5154,Z1626,Z1626⟩,⟨Z2439,(R (R Z6728 u4 4) u68 68),Z2439,Z2439⟩⟩,⟨⟨Z406,Z3268,(R Z7451 u98 98),Z406⟩,⟨(R u21 Z1102 21),Z4230,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1879 37),Z5716,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2626,(R (R Z6802 u4 4) u68 68),Z2626,Z2626⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z3441,(R (R Z7734 u98 98) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1229,Z4460,Z1229,Z1229⟩,⟨(R u121 Z2106 121),(R (R Z5955 u4 4) u68 68),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2764,Z6892,Z2764,Z2764⟩⟩,⟨⟨Z752,Z3665,Z752,Z752⟩,⟨(R u91 Z1423 91),Z4664,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2304 101),Z6180,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2915 57),Z7026,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3166,(R Z7266 u104 104),(R (R Z87 u68 68) u98 98)⟩,⟨Z936,Z3883,Z936,Z936⟩,⟨(R u94 Z1648 94),Z5377,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2455,(R (R Z6746 u4 4) u68 68),Z2455,Z2455⟩⟩,⟨⟨Z480,Z3284,(R Z7502 u98 98),Z480⟩,⟨(R u94 Z1141 94),Z4290,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u101 Z1902 101),Z5761,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2653,(R (R (R (R Z6841 u4 4) u68 68) u98 98) u108 108),Z2653,Z2653⟩⟩,⟨⟨Z666,Z3510,(R Z7765 u98 98),Z666⟩,⟨Z1307,Z4526,Z1307,Z1307⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z5982 u4 4) u68 68),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R Z2802 u120 120),Z6920,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z774,Z3722,Z774,Z774⟩,⟨(R Z1499 u85 85),Z4708,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2341,(R Z6454 u98 98),Z2341,Z2341⟩,⟨(R u121 Z2944 121),(R Z7075 u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),(R u94 Z3197 94),(R Z7310 u98 98),(R u8 Z261 8)⟩,⟨Z1002,Z4112,Z1002,Z1002⟩,⟨Z1735,Z5466,Z1735,Z1735⟩,⟨Z2542,(R (R Z6764 u4 4) u68 68),Z2542,Z2542⟩⟩,⟨⟨Z510,(R Z3315 u120 120),(R Z7542 u104 104),Z510⟩,⟨Z1183,Z4348,Z1183,Z1183⟩,⟨(R u101 Z1941 101),(R Z5783 u120 120),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2670,(R (R (R Z6857 u4 4) u68 68) u104 104),Z2670,Z2670⟩⟩,⟨⟨(R Z695 u30 30),Z3569,(R (R Z7801 u104 104) u108 108),(R Z695 u30 30)⟩,⟨(R u27 Z1371 27),Z4568,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2221 u108 108),(R (R Z6010 u4 4) u68 68),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2845,Z6944,Z2845,Z2845⟩⟩,⟨⟨(R u8 Z795 8),Z3757,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u94 Z1542 94),Z5003,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2378,(R Z6562 u98 98),Z2378,Z2378⟩,⟨(R u121 Z2976 121),Z7114,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3076,(R Z7178 u98 98),(R u1 Z16 1)⟩,⟨(R u65 Z866 65),Z3823,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1580 91),Z5101,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2424,(R (R Z6714 u4 4) u68 68),Z2424,Z2424⟩⟩,⟨⟨(R u8 Z356 8),Z3251,Z7409,(R u8 Z356 8)⟩,⟨(R u21 Z1047 21),Z4180,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨Z1826,Z5611,Z1826,Z1826⟩,⟨(R Z2590 u98 98),(R (R Z6788 u4 4) u68 68),(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨Z577,Z3390,(R Z7662 u104 104),Z577⟩,⟨Z1212,Z4416,Z1212,Z1212⟩,⟨(R u8 Z2027 8),Z5852,(R u8 Z2027 8),(R u8 Z2027 8)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z6877 u4 4) u68 68),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u94 Z716 94),Z3633,Z7836,(R u94 Z716 94)⟩,⟨(R u27 Z1395 27),Z4626,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2249,(R Z6070 u104 104),Z2249,Z2249⟩,⟨Z2873,Z7008,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z3124 57),Z7229,(R u65 Z33 65)⟩,⟨Z922,Z3861,Z922,Z922⟩,⟨(R Z1630 u30 30),(R Z5187 u120 120),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2443,(R (R Z6732 u4 4) u68 68),Z2443,Z2443⟩⟩,⟨⟨(R u65 Z437 65),Z3272,(R (R Z7461 u104 104) u108 108),(R u65 Z437 65)⟩,⟨Z1111,Z4244,Z1111,Z1111⟩,⟨(R u101 Z1889 101),Z5737,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2639,(R (R (R Z6819 u4 4) u68 68) u98 98),Z2639,Z2639⟩⟩,⟨⟨Z621,Z3449,(R (R (R Z7741 u98 98) u104 104) u108 108),Z621⟩,⟨(R Z1249 u120 120),Z4480,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2122,(R (R Z5962 u4 4) u68 68),Z2122,Z2122⟩,⟨Z2774,Z6902,Z2774,Z2774⟩⟩,⟨⟨Z757,Z3689,Z757,Z757⟩,⟨(R u91 Z1427 91),Z4676,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2313 101),Z6212,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2932 121),Z7032,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3181 u30 30),(R Z7270 u104 104),(R u1 Z101 1)⟩,⟨(R u27 Z956 27),Z3951,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨Z1652,(R Z5404 u120 120),Z1652,Z1652⟩,⟨Z2477,(R (R Z6750 u4 4) u68 68),Z2477,Z2477⟩⟩,⟨⟨Z488,Z3293,Z7507,Z488⟩,⟨(R u21 Z1150 21),Z4304,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u37 Z1906 37),Z5769,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2657,(R (R (R Z6845 u4 4) u68 68) u98 98),Z2657,Z2657⟩⟩,⟨⟨Z671,Z3519,(R Z7771 u104 104),Z671⟩,⟨(R Z1330 u30 30),Z4536,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R Z2168 u98 98),(R (R Z5994 u4 4) u68 68),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2806,Z6926,Z2806,Z2806⟩⟩,⟨⟨(R u8 Z779 8),Z3739,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u94 Z1530 94),(R Z4720 u120 120),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2350,Z6480,Z2350,Z2350⟩,⟨(R u57 Z2948 57),Z7080,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R Z294 u72 72),Z3201,(R Z7335 u104 104),(R Z294 u72 72)⟩,⟨(R Z1014 u4 4),Z4128,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1786,Z5470,Z1786,Z1786⟩,⟨Z2554,(R (R Z6770 u4 4) u68 68),Z2554,Z2554⟩⟩,⟨⟨(R u27 Z518 27),Z3325,Z7563,(R u27 Z518 27)⟩,⟨(R Z1195 u85 85),Z4360,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1961 37),Z5788,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2681,(R (R (R Z6861 u4 4) u68 68) u104 104),Z2681,Z2681⟩⟩,⟨⟨(R u94 Z700 94),Z3575,(R Z7805 u104 104),(R u94 Z700 94)⟩,⟨(R u91 Z1378 91),(R Z4576 u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2226,(R (R Z6018 u4 4) u68 68),Z2226,Z2226⟩,⟨(R Z2855 u120 120),(R Z6952 u108 108),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z804,Z3778,Z804,Z804⟩,⟨(R u94 Z1546 94),(R Z5017 u120 120),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2382,(R Z6610 u104 104),Z2382,Z2382⟩,⟨(R u121 Z2980 121),(R Z7133 u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3096,Z7187,(R u65 Z21 65)⟩,⟨Z896,Z3828,Z896,Z896⟩,⟨(R u91 Z1590 91),Z5141,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2431,(R (R Z6719 u4 4) u68 68),Z2431,Z2431⟩⟩,⟨⟨(R u8 Z363 8),Z3259,Z7428,(R u8 Z363 8)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4200,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1835,Z5671,Z1835,Z1835⟩,⟨Z2594,(R (R Z6792 u4 4) u68 68),Z2594,Z2594⟩⟩,⟨⟨Z588,Z3412,(R Z7667 u108 108),Z588⟩,⟨Z1216,Z4432,Z1216,Z1216⟩,⟨Z2032,(R Z5863 u120 120),Z2032,Z2032⟩,⟨(R u101 Z2732 101),(R (R Z6881 u4 4) u68 68),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z726,Z3641,Z726,Z726⟩,⟨(R u27 Z1399 27),Z4644,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2284 37),Z6100,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z2877,(R Z7012 u104 104),Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u121 Z3138 121),Z7233,(R u1 Z41 1)⟩,⟨Z927,Z3866,Z927,Z927⟩,⟨(R u94 Z1635 94),Z5276,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2447,(R (R (R Z6738 u4 4) u68 68) u98 98),Z2447,Z2447⟩⟩,⟨⟨(R u65 Z450 65),Z3276,(R Z7466 u104 104),(R u65 Z450 65)⟩,⟨Z1133,Z4256,Z1133,Z1133⟩,⟨(R u101 Z1893 101),Z5750,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2645,(R (R Z6823 u4 4) u68 68),Z2645,Z2645⟩⟩,⟨⟨Z634,Z3463,(R (R Z7745 u98 98) u104 104),Z634⟩,⟨(R (R Z1253 u72 72) u120 120),Z4496,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2132,(R (R Z5969 u4 4) u68 68),Z2132,Z2132⟩,⟨Z2778,(R Z6909 u104 104),Z2778,Z2778⟩⟩,⟨⟨Z761,Z3694,Z761,Z761⟩,⟨Z1446,Z4684,Z1446,Z1446⟩,⟨(R u101 Z2322 101),(R Z6318 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2936 121),Z7050,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3186,Z7278,(R u65 Z127 65)⟩,⟨(R u91 Z971 91),Z4072,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5412 u120 120),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R (R Z6756 u4 4) u68 68) u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩⟩,⟨⟨Z498,Z3300,(R (R Z7524 u98 98) u108 108),Z498⟩,⟨(R u21 Z1160 21),Z4318,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1910 37),Z5773,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2661,(R (R (R Z6849 u4 4) u68 68) u108 108),Z2661,Z2661⟩⟩,⟨⟨Z676,Z3525,(R Z7781 u108 108),Z676⟩,⟨Z1347,Z4544,Z1347,Z1347⟩,⟨Z2193,(R (R (R Z5999 u4 4) u68 68) u104 104),Z2193,Z2193⟩,⟨Z2813,Z6932,Z2813,Z2813⟩⟩,⟨⟨(R u8 Z785 8),Z3745,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u94 Z1534 94),Z4732,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2355,(R (R Z6540 u98 98) u104 104),Z2355,Z2355⟩,⟨(R u57 Z2952 57),Z7089,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨Z298,Z3205,(R Z7356 u98 98),Z298⟩,⟨Z1022,Z4140,Z1022,Z1022⟩,⟨Z1808,(R Z5477 u120 120),Z1808,Z1808⟩,⟨Z2561,(R (R Z6774 u4 4) u68 68),Z2561,Z2561⟩⟩,⟨⟨(R u91 Z544 91),Z3339,(R Z7646 u98 98),(R u91 Z544 91)⟩,⟨Z1199,Z4372,Z1199,Z1199⟩,⟨(R u37 Z1971 37),(R Z5798 u120 120),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2688,(R (R (R Z6865 u4 4) u68 68) u108 108),Z2688,Z2688⟩⟩,⟨⟨Z704,Z3589,(R Z7810 u104 104),Z704⟩,⟨(R u91 Z1382 91),Z4586,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2231,(R (R Z6024 u4 4) u68 68),Z2231,Z2231⟩,⟨Z2860,Z6973,Z2860,Z2860⟩⟩,⟨⟨Z810,Z3786,Z810,Z810⟩,⟨(R u94 Z1550 94),(R Z5025 u120 120),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2403,(R Z6618 u104 104),Z2403,Z2403⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7138 u108 108),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3102 u108 108),Z7199,(R u65 Z25 65)⟩,⟨Z906,Z3835,Z906,Z906⟩,⟨(R u91 Z1597 91),Z5150,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2435,(R (R (R Z6724 u4 4) u68 68) u108 108),Z2435,Z2435⟩⟩,⟨⟨(R u8 Z373 8),Z3264,(R (R Z7445 u98 98) u104 104),(R u8 Z373 8)⟩,⟨(R u21 Z1096 21),Z4212,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),Z5710,(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R (R Z1868 u68 68) u98 98) u108 108)⟩,⟨Z2619,(R (R (R Z6798 u4 4) u68 68) u104 104),Z2619,Z2619⟩⟩,⟨⟨Z603,Z3432,Z7682,Z603⟩,⟨(R u8 Z1220 8),Z4446,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u121 Z2093 121),(R Z5871 u120 120),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2748 u85 85),Z6886,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z739,Z3647,Z739,Z739⟩,⟨(R u27 Z1403 27),Z4656,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2291 37),(R Z6138 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2881,(R Z7017 u108 108),Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 Z3150 121),(R Z7251 u98 98),(R u1 Z45 1)⟩,⟨Z932,Z3879,Z932,Z932⟩,⟨(R u94 Z1643 94),Z5373,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2451,(R (R Z6742 u4 4) u68 68),Z2451,Z2451⟩⟩,⟨⟨Z471,Z3280,Z7477,Z471⟩,⟨Z1137,Z4272,Z1137,Z1137⟩,⟨(R u101 Z1897 101),Z5755,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2649,(R (R Z6827 u4 4) u68 68),Z2649,Z2649⟩⟩,⟨⟨(R Z643 u5 5),Z3495,(R (R Z7753 u98 98) u108 108),(R Z643 u5 5)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4512,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2138,(R (R Z5973 u4 4) u68 68),Z2138,Z2138⟩,⟨Z2797,Z6914,Z2797,Z2797⟩⟩,⟨⟨Z770,Z3713,Z770,Z770⟩,⟨(R Z1470 u30 30),Z4692,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2332,(R Z6363 u98 98),Z2332,Z2332⟩,⟨(R u121 Z2940 121),Z7065,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R u94 Z3193 94),Z7293,(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z980 91),Z4088,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5454,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u121 Z2525 121),(R (R Z6760 u4 4) u68 68),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z506,Z3309,(R Z7531 u104 104),Z506⟩,⟨Z1173,Z4336,Z1173,Z1173⟩,⟨(R u37 Z1914 37),Z5778,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2665,(R (R Z6853 u4 4) u68 68),Z2665,Z2665⟩⟩,⟨⟨Z684,Z3563,(R (R Z7797 u104 104) u108 108),Z684⟩,⟨Z1357,Z4552,Z1357,Z1357⟩,⟨Z2214,(R (R Z6005 u4 4) u68 68),Z2214,Z2214⟩,⟨Z2827,(R Z6939 u108 108),Z2827,Z2827⟩⟩,⟨⟨(R u8 Z791 8),Z3750,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u94 Z1538 94),Z4957,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2368,(R Z6554 u98 98),Z2368,Z2368⟩,⟨(R u57 Z2956 57),(R Z7110 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u8 Z309 8),Z3234,(R Z7372 u104 104),(R u8 Z309 8)⟩,⟨Z1033,Z4152,Z1033,Z1033⟩,⟨Z1814,(R Z5505 u120 120),Z1814,Z1814⟩,⟨Z2571,(R (R Z6778 u4 4) u68 68),Z2571,Z2571⟩⟩,⟨⟨(R u91 Z554 91),Z3375,(R Z7650 u98 98),(R u91 Z554 91)⟩,⟨(R u8 Z1204 8),Z4388,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u101 Z1995 101),Z5820,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2695 u120 120),(R (R Z6869 u4 4) u68 68),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z708,Z3614,(R Z7814 u104 104),Z708⟩,⟨(R u91 Z1387 91),Z4596,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2236,Z6032,Z2236,Z2236⟩,⟨Z2864,Z6980,Z2864,Z2864⟩⟩,⟨⟨Z822,Z3810,Z822,Z822⟩,⟨(R u27 Z1554 27),Z5039,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2409,(R Z6648 u108 108),Z2409,Z2409⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7148 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3073,Z7169,(R u1 Z9 1)⟩,⟨Z830,Z3818,Z830,Z830⟩,⟨(R u27 Z1565 27),Z5093,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2418,Z6708,Z2418,Z2418⟩⟩,⟨⟨(R Z350 u72 72),Z3245,(R Z7401 u98 98),(R Z350 u72 72)⟩,⟨(R Z1040 u68 68),Z4168,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1821,(R Z5568 u120 120),Z1821,Z1821⟩,⟨Z2585,(R (R (R Z6785 u4 4) u68 68) u104 104),Z2585,Z2585⟩⟩,⟨⟨Z565,Z3384,Z7655,Z565⟩,⟨(R u8 Z1209 8),Z4404,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u101 Z2000 101),(R Z5849 u120 120),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2700,(R (R Z6874 u4 4) u68 68),Z2700,Z2700⟩⟩,⟨⟨(R u94 Z713 94),Z3619,(R Z7820 u108 108),(R u94 Z713 94)⟩,⟨(R u91 Z1392 91),Z4616,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2242,Z6056,Z2242,Z2242⟩,⟨Z2870,(R Z6998 u98 98),Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u57 Z3112 57),(R Z7207 u104 104),(R u65 Z30 65)⟩,⟨Z918,Z3858,Z918,Z918⟩,⟨(R Z1627 u30 30),Z5156,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2440,(R (R Z6729 u4 4) u68 68),Z2440,Z2440⟩⟩,⟨⟨(R u1 Z411 1),Z3269,(R Z7452 u98 98),(R u1 Z411 1)⟩,⟨(R u21 Z1105 21),Z4232,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1880 37),(R Z5734 u120 120),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2627,(R (R Z6803 u4 4) u68 68),Z2627,Z2627⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z3443,(R Z7737 u98 98),(R (R Z616 u68 68) u108 108)⟩,⟨Z1232,Z4464,Z1232,Z1232⟩,⟨(R u121 Z2109 121),(R (R Z5956 u4 4) u68 68),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2766,(R Z6893 u104 104),Z2766,Z2766⟩⟩,⟨⟨Z753,Z3666,Z753,Z753⟩,⟨(R u91 Z1424 91),Z4668,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2307 101),(R Z6194 u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2929 57),Z7027,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨Z88,Z3172,(R Z7267 u104 104),Z88⟩,⟨(R u27 Z941 27),Z3884,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1649,(R Z5378 u120 120),Z1649,Z1649⟩,⟨Z2464,(R (R Z6747 u4 4) u68 68),Z2464,Z2464⟩⟩,⟨⟨Z481,Z3285,(R Z7504 u104 104),Z481⟩,⟨(R Z1144 u85 85),Z4292,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1903 101),Z5762,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2654,(R (R (R Z6842 u4 4) u68 68) u98 98),Z2654,Z2654⟩⟩,⟨⟨Z668,Z3512,(R Z7766 u98 98),Z668⟩,⟨Z1321,Z4528,Z1321,Z1321⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R Z5984 u4 4) u68 68),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R Z2803 u120 120),(R Z6922 u98 98),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z775,Z3724,Z775,Z775⟩,⟨(R u94 Z1527 94),(R Z4710 u120 120),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2342,(R Z6456 u98 98),Z2342,Z2342⟩,⟨(R u121 Z2945 121),Z7076,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u8 Z263 8),Z3198,(R Z7312 u104 104),(R u8 Z263 8)⟩,⟨Z1011,Z4116,Z1011,Z1011⟩,⟨Z1737,Z5467,Z1737,Z1737⟩,⟨Z2544,(R (R Z6765 u4 4) u68 68),Z2544,Z2544⟩⟩,⟨⟨Z511,(R Z3316 u120 120),(R Z7544 u104 104),Z511⟩,⟨Z1184,Z4352,Z1184,Z1184⟩,⟨(R (R Z1957 u98 98) u104 104),(R Z5784 u120 120),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2675,(R (R (R Z6858 u4 4) u68 68) u104 104),Z2675,Z2675⟩⟩,⟨⟨(R Z697 u30 30),Z3570,(R (R Z7802 u104 104) u108 108),(R Z697 u30 30)⟩,⟨(R u27 Z1372 27),Z4570,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2222,(R (R Z6012 u4 4) u68 68),Z2222,Z2222⟩,⟨Z2850,Z6947,Z2850,Z2850⟩⟩,⟨⟨Z796,Z3763,Z796,Z796⟩,⟨(R u94 Z1543 94),Z5012,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2379,(R Z6564 u98 98),Z2379,Z2379⟩,⟨(R u121 Z2977 121),Z7115,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3077,(R Z7180 u104 104),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z878 u85 85),Z3824,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1584 91),(R Z5123 u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2427,(R (R Z6715 u4 4) u68 68),Z2427,Z2427⟩⟩,⟨⟨(R u8 Z357 8),Z3252,(R Z7424 u98 98),(R u8 Z357 8)⟩,⟨(R u21 Z1051 21),Z4184,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z1829,Z5616,Z1829,Z1829⟩,⟨(R Z2591 u98 98),(R (R Z6789 u4 4) u68 68),(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨Z578,Z3393,(R Z7663 u104 104),Z578⟩,⟨(R u8 Z1213 8),Z4420,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u8 Z2029 8),(R Z5853 u120 120),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R u37 Z2714 37),(R (R Z6878 u4 4) u68 68),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u94 Z717 94),Z3635,Z7849,(R u94 Z717 94)⟩,⟨(R u27 Z1396 27),Z4628,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2276,(R Z6072 u104 104),Z2276,Z2276⟩,⟨Z2874,(R (R Z7009 u104 104) u108 108),Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u121 Z3132 121),(R Z7230 u104 104),(R u65 Z34 65)⟩,⟨Z923,Z3862,Z923,Z923⟩,⟨Z1631,(R Z5189 u120 120),Z1631,Z1631⟩,⟨Z2444,(R (R Z6733 u4 4) u68 68),Z2444,Z2444⟩⟩,⟨⟨(R u65 Z441 65),Z3273,(R Z7462 u104 104),(R u65 Z441 65)⟩,⟨Z1114,Z4248,Z1114,Z1114⟩,⟨(R u101 Z1890 101),(R Z5747 u120 120),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2641,(R (R Z6820 u4 4) u68 68),Z2641,Z2641⟩⟩,⟨⟨Z624,Z3452,(R (R Z7742 u98 98) u104 104),Z624⟩,⟨(R (R Z1250 u72 72) u120 120),Z4484,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2126,(R (R Z5964 u4 4) u68 68),Z2126,Z2126⟩,⟨Z2775,Z6903,Z2775,Z2775⟩⟩,⟨⟨Z758,Z3690,Z758,Z758⟩,⟨(R u91 Z1428 91),(R Z4678 u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2316 101),(R Z6254 u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2933 121),Z7037,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3182 u30 30),(R Z7271 u104 104),(R u1 Z103 1)⟩,⟨(R u91 Z964 91),Z4052,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1657,Z5405,Z1657,Z1657⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z6752 u4 4) u68 68),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩⟩,⟨⟨Z492,Z3294,Z7509,Z492⟩,⟨(R u21 Z1151 21),Z4308,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1907 37),(R Z5770 u120 120),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2658,(R (R (R Z6846 u4 4) u68 68) u98 98),Z2658,Z2658⟩⟩,⟨⟨Z672,Z3521,(R Z7772 u104 104),Z672⟩,⟨Z1331,(R Z4538 u120 120),Z1331,Z1331⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z5996 u4 4) u68 68),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2807,Z6927,Z2807,Z2807⟩⟩,⟨⟨Z780,Z3741,Z780,Z780⟩,⟨(R u94 Z1531 94),Z4724,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2351,Z6488,Z2351,Z2351⟩,⟨(R u57 Z2949 57),Z7083,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R Z295 u72 72),(R u94 Z3202 94),Z7338,(R Z295 u72 72)⟩,⟨(R Z1015 u4 4),Z4131,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1787,Z5472,Z1787,Z1787⟩,⟨Z2557,(R (R (R Z6771 u4 4) u68 68) u104 104),Z2557,Z2557⟩⟩,⟨⟨(R u27 Z522 27),Z3326,(R Z7643 u98 98),(R u27 Z522 27)⟩,⟨(R Z1196 u85 85),Z4364,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1962 37),Z5789,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2682,(R (R (R Z6862 u4 4) u68 68) u104 104),Z2682,Z2682⟩⟩,⟨⟨Z701,Z3577,(R Z7806 u104 104),Z701⟩,⟨(R u91 Z1379 91),Z4578,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2227,(R (R Z6020 u4 4) u68 68),Z2227,Z2227⟩,⟨(R Z2856 u120 120),Z6953,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z806,Z3780,Z806,Z806⟩,⟨(R u94 Z1547 94),Z5020,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2385,(R Z6612 u104 104),Z2385,Z2385⟩,⟨(R u121 Z2981 121),(R Z7134 u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3099 u108 108),Z7190,(R u65 Z22 65)⟩,⟨Z898,Z3829,Z898,Z898⟩,⟨(R u91 Z1591 91),(R Z5144 u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2432,(R (R (R Z6721 u4 4) u68 68) u98 98),Z2432,Z2432⟩⟩,⟨⟨(R u8 Z367 8),Z3260,Z7430,(R u8 Z367 8)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4204,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z5689 u120 120),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2600,(R (R Z6794 u4 4) u68 68),Z2600,Z2600⟩⟩,⟨⟨(R Z589 u4 4),Z3415,(R Z7668 u108 108),(R Z589 u4 4)⟩,⟨(R u8 Z1217 8),Z4436,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u57 Z2067 57),(R Z5865 u120 120),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u101 Z2734 101),(R (R Z6882 u4 4) u68 68),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z728,Z3642,Z728,Z728⟩,⟨(R u27 Z1400 27),Z4648,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2285 37),Z6122,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2878,(R Z7013 u104 104),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u121 Z3142 121),Z7235,(R u1 Z42 1)⟩,⟨Z929,Z3868,Z929,Z929⟩,⟨Z1640,(R Z5294 u120 120),Z1640,Z1640⟩,⟨Z2448,(R (R Z6739 u4 4) u68 68),Z2448,Z2448⟩⟩,⟨⟨Z455,Z3277,(R Z7467 u104 104),Z455⟩,⟨Z1134,Z4260,Z1134,Z1134⟩,⟨(R u101 Z1894 101),Z5751,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2646,(R (R Z6824 u4 4) u68 68),Z2646,Z2646⟩⟩,⟨⟨Z637,Z3472,(R (R Z7746 u98 98) u104 104),Z637⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4500 u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2134,(R (R Z5970 u4 4) u68 68),Z2134,Z2134⟩,⟨Z2779,Z6911,Z2779,Z2779⟩⟩,⟨⟨Z764,Z3696,Z764,Z764⟩,⟨Z1447,Z4686,Z1447,Z1447⟩,⟨Z2325,(R Z6320 u104 104),Z2325,Z2325⟩,⟨(R u121 Z2937 121),Z7053,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3187,Z7279,(R u65 Z129 65)⟩,⟨(R u91 Z973 91),Z4076,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5420,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R (R Z6757 u4 4) u68 68) u108 108),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩⟩,⟨⟨Z501,Z3302,(R Z7525 u98 98),Z501⟩,⟨(R u21 Z1161 21),Z4320,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u37 Z1911 37),Z5774,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2662,(R (R Z6850 u4 4) u68 68),Z2662,Z2662⟩⟩,⟨⟨Z678,Z3531,Z7789,Z678⟩,⟨(R u94 Z1350 94),Z4546,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨Z2194,(R (R (R Z6000 u4 4) u68 68) u104 104),Z2194,Z2194⟩,⟨Z2815,Z6934,Z2815,Z2815⟩⟩,⟨⟨(R u8 Z786 8),Z3746,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u94 Z1535 94),Z4912,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2358,(R (R Z6542 u98 98) u108 108),Z2358,Z2358⟩,⟨(R u57 Z2953 57),Z7092,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨Z300,Z3211,(R Z7358 u98 98),Z300⟩,⟨Z1026,Z4144,Z1026,Z1026⟩,⟨Z1811,(R Z5490 u120 120),Z1811,Z1811⟩,⟨Z2562,(R (R Z6775 u4 4) u68 68),Z2562,Z2562⟩⟩,⟨⟨(R u91 Z546 91),Z3341,(R Z7647 u98 98),(R u91 Z546 91)⟩,⟨(R Z1200 u85 85),Z4376,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1972 37),Z5799,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2689,(R (R (R Z6866 u4 4) u68 68) u108 108),Z2689,Z2689⟩⟩,⟨⟨(R u94 Z705 94),Z3591,(R Z7811 u104 104),(R u94 Z705 94)⟩,⟨(R u91 Z1383 91),Z4587,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2233,(R (R Z6026 u4 4) u68 68),Z2233,Z2233⟩,⟨Z2861,(R Z6974 u104 104),Z2861,Z2861⟩⟩,⟨⟨Z813,Z3787,Z813,Z813⟩,⟨(R u94 Z1551 94),Z5026,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2404,(R Z6624 u104 104),Z2404,Z2404⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7140,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3103 u108 108),Z7200,(R u65 Z26 65)⟩,⟨Z908,Z3837,Z908,Z908⟩,⟨(R u91 Z1598 91),Z5151,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2436,(R (R Z6725 u4 4) u68 68),Z2436,Z2436⟩⟩,⟨⟨(R u8 (R Z374 u4 4) 8),Z3265,(R Z7447 u98 98),(R u8 (R Z374 u4 4) 8)⟩,⟨(R u21 Z1098 21),Z4216,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),Z5711,(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨Z2621,(R (R (R Z6799 u4 4) u68 68) u108 108),Z2621,Z2621⟩⟩,⟨⟨(R Z612 u68 68),Z3433,Z7683,(R Z612 u68 68)⟩,⟨(R u8 Z1221 8),Z4448,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u121 Z2096 121),Z5872,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2753,Z6887,Z2753,Z2753⟩⟩,⟨⟨Z745,Z3649,Z745,Z745⟩,⟨(R u27 Z1404 27),(R Z4658 u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2294 37),(R Z6140 u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z2882,Z7022,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3155,(R Z7253 u98 98),(R u65 Z66 65)⟩,⟨Z933,Z3880,Z933,Z933⟩,⟨(R u94 Z1644 94),Z5374,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2452,(R (R Z6743 u4 4) u68 68),Z2452,Z2452⟩⟩,⟨⟨Z472,Z3281,Z7478,Z472⟩,⟨(R u94 Z1138 94),Z4276,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u101 Z1898 101),(R Z5757 u120 120),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2650,(R (R Z6828 u4 4) u68 68),Z2650,Z2650⟩⟩,⟨⟨Z645,Z3496,(R Z7755 u98 98),Z645⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4516,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2140,(R (R Z5974 u4 4) u68 68),Z2140,Z2140⟩,⟨Z2798,Z6916,Z2798,Z2798⟩⟩,⟨⟨Z771,Z3715,Z771,Z771⟩,⟨(R u94 Z1476 94),(R Z4696 u120 120),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2333,(R Z6364 u98 98),Z2333,Z2333⟩,⟨(R u121 Z2941 121),Z7068,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R u94 Z3194 94),Z7301,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z982 91),Z4096,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1726,(R Z5460 u120 120),Z1726,Z1726⟩,⟨(R u121 Z2529 121),(R (R Z6761 u4 4) u68 68),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z507,(R Z3311 u120 120),(R (R Z7539 u104 104) u108 108),Z507⟩,⟨Z1180,Z4340,Z1180,Z1180⟩,⟨(R u37 Z1915 37),(R Z5779 u120 120),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2666,(R (R Z6854 u4 4) u68 68),Z2666,Z2666⟩⟩,⟨⟨Z686,Z3564,(R (R Z7798 u104 104) u108 108),Z686⟩,⟨(R u27 Z1363 27),Z4556,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2217 u108 108),(R (R Z6006 u4 4) u68 68),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2829,Z6940,Z2829,Z2829⟩⟩,⟨⟨(R u8 Z792 8),Z3752,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u94 Z1539 94),Z4960,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2371,(R Z6556 u98 98),Z2371,Z2371⟩,⟨(R u121 Z2973 121),(R Z7111 u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3236,(R Z7374 u104 104),(R Z326 u5 5)⟩,⟨(R Z1036 u68 68),Z4156,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1817,(R Z5538 u120 120),Z1817,Z1817⟩,⟨Z2574,(R (R Z6779 u4 4) u68 68),Z2574,Z2574⟩⟩,⟨⟨(R u91 Z555 91),Z3376,(R Z7651 u98 98),(R u91 Z555 91)⟩,⟨Z1205,Z4392,Z1205,Z1205⟩,⟨(R u101 Z1996 101),(R Z5834 u120 120),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2696 u120 120),(R (R Z6870 u4 4) u68 68),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u94 Z709 94),Z3615,(R Z7815 u104 104),(R u94 Z709 94)⟩,⟨(R u91 Z1388 91),Z4598,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2238,Z6034,Z2238,Z2238⟩,⟨Z2865,(R (R Z6993 u98 98) u104 104),Z2865,Z2865⟩⟩,⟨⟨(R Z824 u72 72),Z3811,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u27 Z1558 27),Z5078,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2411,Z6668,Z2411,Z2411⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7149 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42831 ok42831)
