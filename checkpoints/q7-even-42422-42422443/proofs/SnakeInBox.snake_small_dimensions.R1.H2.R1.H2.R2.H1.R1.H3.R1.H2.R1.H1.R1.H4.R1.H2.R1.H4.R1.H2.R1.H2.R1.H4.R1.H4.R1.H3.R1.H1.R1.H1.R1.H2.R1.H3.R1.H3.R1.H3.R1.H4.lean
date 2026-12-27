import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s32930 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195149) (lf 990888681219424304) (lf 57349)) (node (lf 125906229469349) (lf 1144016569262653498) (lf 125906229469349) (lf 125906229469349)) (node (lf 581699) (lf 9150620990736868098106) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 8781650055176219508748) (lf 6912794663) (lf 6912794663))) (node (node (lf 13490266265) (lf 3211591) (lf 9445732885811436437596) (lf 13490266265)) (node (lf 61026184060943) (lf 1035953267949748324) (lf 61026184060943) (lf 61026184060943)) (node (lf 1695823) (lf 1112497969141694478) (lf 1695823) (lf 1695823)) (node (lf 69826438291503) (lf 9445795893325266255886) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5838725143) (lf 878294296514854936) (lf 5838725143) (lf 5838725143)) (node (lf 1564851) (lf 7379562406379015110684) (lf 1564851) (lf 1564851)) (node (lf 14430150857) (lf 107764152664132) (lf 14430150857) (lf 14430150857)) (node (lf 16443416757) (lf 8707601877799440515098) (lf 16443416757) (lf 16443416757))) (node (node (lf 990895282651873420) (lf 878300894658461736) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 95509714830349899919622172) (lf 9298059825442386935848) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9298167940976408625308) (lf 84671790792716) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9445872513899808129212) (lf 1062939679261327396) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1335431) (lf 3162395) (lf 8707854098070271393852) (lf 1335431)) (node (lf 11342766215) (lf 1144019867797536832) (lf 11342766215) (lf 11342766215)) (node (lf 8412670170696942895236) (lf 9371954905720602493000) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8121016393) (lf 7231817309306648477710) (lf 8121016393) (lf 8121016393))) (node (node (lf 1171471) (lf 3490135) (lf 1171471) (lf 1171471)) (node (lf 35737416622121) (lf 1144052853146370172) (lf 35737416622121) (lf 35737416622121)) (node (lf 16040714383) (lf 990890334245060628) (lf 16040714383) (lf 16040714383)) (node (lf 8657952849) (lf 8781388850795878055956) (lf 8657952849) (lf 8657952849))) (node (node (lf 1253525) (lf 1143997877564981272) (lf 1253525) (lf 1253525)) (node (lf 8120705081) (lf 9150593952646429409308) (lf 8120705081) (lf 8120705081)) (node (lf 15101141145) (lf 1112510067527876678) (lf 15101141145) (lf 15101141145)) (node (lf 8523849851) (lf 8781442897289941483546) (lf 8523849851) (lf 8523849851))) (node (node (lf 122608365592719) (lf 1144006673658003496) (lf 122608365592719) (lf 122608365592719)) (node (lf 103915996946589) (lf 9150368781461153497132) (lf 103915996946589) (lf 103915996946589)) (node (lf 9371954918370892693662) (lf 8117306059743079727116) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9445881521099734106334) (lf 122057602613296) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1155205) (lf 3440943) (lf 9445723865418042146884) (lf 1155205)) (node (lf 12416524453) (lf 1144024269602144328) (lf 12416524453) (lf 12416524453)) (node (lf 4899528773) (lf 9372081023002843512934) (lf 4899528773) (lf 4899528773)) (node (lf 13355992209000642732130) (lf 129751902421006) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 10403094675) (lf 3285391) (lf 10403094675) (lf 10403094675)) (node (lf 483379) (lf 7379454319987958022172) (lf 483379) (lf 483379)) (node (lf 64327672045589) (lf 1112485875990003748) (lf 64327672045589) (lf 64327672045589)) (node (lf 2056437) (lf 8781442893991406600212) (lf 2056437) (lf 2056437))) (node (node (lf 1946378253) (lf 963877533110681628) (lf 1946378253) (lf 1946378253)) (node (lf 11585104751533025091634) (lf 9297942726354516951070) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16846135515) (lf 140754065293392) (lf 16846135515) (lf 16846135515)) (node (lf 70926889607261) (lf 9445723842328297963546) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 1297071879068287000) (lf 1026927929101942830) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 8523341883) (lf 9298059827641410191404) (lf 8523341883) (lf 8523341883)) (node (lf 7181475939) (lf 7305703363693911605260) (lf 7181475939) (lf 7181475939)) (node (lf 70926889590881) (lf 130855037943876) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1237127) (lf 3522875) (lf 8781650087062056714310) (lf 1237127)) (node (lf 97318390243469) (lf 1035945575126450262) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794255) (lf 135799081926668) (lf 1794255) (lf 1794255)) (node (lf 130307497500845) (lf 8707745986390446866446) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 83418980840616371656237060) (lf 3391869) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 103916265447573) (lf 9150359765465805717532) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510330671253) (lf 15839158380) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121131093) (lf 1071938082557263892) (lf 8121131093) (lf 8121131093))) (node (node (lf 51129237020685) (lf 900806796221415454) (lf 51129237020685) (lf 51129237020685)) (node (lf 33539064504349) (lf 9371720700947792756776) (lf 33539064504349) (lf 33539064504349)) (node (lf 12839492374438441861148) (lf 8117206980551277395980) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139105067180253) (lf 8781442902787499622436) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 55528894341157) (lf 1035935128759353396) (lf 55528894341157) (lf 55528894341157)) (node (lf 8657575985) (lf 7379535397975390371892) (lf 8657575985) (lf 8657575985)) (node (lf 125909316706469) (lf 9445615748240659480588) (lf 125909316706469) (lf 125909316706469)) (node (lf 141304224555201) (lf 140752253354076) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 286727) (lf 3326221) (lf 8191345257408394657840) (lf 286727)) (node (lf 125906229436549) (lf 954870336271843392) (lf 125906229436549) (lf 125906229436549)) (node (lf 1859779) (lf 9298167925027583557696) (lf 1859779) (lf 1859779)) (node (lf 1108016365720846534) (lf 9445804899425009385484) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 122891) (lf 3260747) (lf 9445804944504986124382) (lf 122891)) (node (lf 131403519221903) (lf 1135032459752079460) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436465167) (lf 1062927584633184270) (lf 5436465167) (lf 5436465167)) (node (lf 1144045712696983726) (lf 6936669407425293664276) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10671546515) (lf 900827138058944536) (lf 10671546515) (lf 10671546515)) (node (lf 1564823) (lf 9371810766343270563868) (lf 1564823) (lf 1564823)) (node (lf 16711950551) (lf 999906881429028932) (lf 16711950551) (lf 16711950551)) (node (lf 974951) (lf 108861986488346) (lf 974951) (lf 974951))) (node (node (lf 2080595983) (lf 900827139132686376) (lf 2080595983) (lf 2080595983)) (node (lf 139101174472891) (lf 9150539916047970631720) (lf 139101174472891) (lf 139101174472891)) (node (lf 69825498701855) (lf 7305604284502109274124) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023726687) (lf 8781641061171104284708) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1597579) (lf 3178785) (lf 8191246189211708604484) (lf 1597579)) (node (lf 11745419399) (lf 1008916277022687304) (lf 11745419399) (lf 11745419399)) (node (lf 98531217821735768226848834) (lf 9150620998433449492552) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 827465) (lf 6493992582353198022670) (lf 827465) (lf 827465))) (node (node (lf 11745353871) (lf 3277149) (lf 11745353871) (lf 11745353871)) (node (lf 4362477609) (lf 9371720692151699734552) (lf 4362477609) (lf 4362477609)) (node (lf 6107619411) (lf 1112518860265586708) (lf 6107619411) (lf 6107619411)) (node (lf 893009) (lf 108861583835156) (lf 893009) (lf 893009))) (node (node (lf 32437673631771) (lf 774704907143184412) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526453) (lf 9150620974244193681436) (lf 12953526453) (lf 12953526453)) (node (lf 1008923978503880856) (lf 1112519963132674118) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 8523833403) (lf 8781496940485470027802) (lf 8523833403) (lf 8523833403))) (node (node (lf 999903581552459918) (lf 878307491996762156) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 7084401006900703232156) (lf 9297969755648862617644) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 70925010329693) (lf 9445471633052583362572) (lf 70925010329693) (lf 70925010329693)) (node (lf 9408965512754617893054) (lf 107764756545596) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10000375941) (lf 3391797) (lf 8781713136357328388164) (lf 10000375941)) (node (lf 33538393350181) (lf 1026937272601968724) (lf 33538393350181) (lf 33538393350181)) (node (lf 13490512069) (lf 806225706555179020) (lf 13490512069) (lf 13490512069)) (node (lf 16040943843) (lf 792711605111881742) (lf 16040943843) (lf 16040943843))) (node (node (lf 14161240211) (lf 3539315) (lf 14161240211) (lf 14161240211)) (node (lf 1532083) (lf 8412471988117571960860) (lf 1532083) (lf 1532083)) (node (lf 12544308438262509764628) (lf 98417297195044) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2056439) (lf 8781496937186935144468) (lf 2056439) (lf 2056439))) (node (node (lf 33537051025429) (lf 1026927927893983260) (lf 33537051025429) (lf 33537051025429)) (node (lf 138001394393243) (lf 8265006123018195828766) (lf 138001394393243) (lf 138001394393243)) (node (lf 14967070875) (lf 1153042462899437660) (lf 14967070875) (lf 14967070875)) (node (lf 70926889361469) (lf 108862657576996) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1335331) (lf 1144021519413788718) (lf 1335331) (lf 1335331)) (node (lf 12953575599) (lf 9298185928430976794668) (lf 12953575599) (lf 12953575599)) (node (lf 15772475619) (lf 8707655913298387664908) (lf 15772475619) (lf 15772475619)) (node (lf 8658034785) (lf 122059079008326) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11208351879) (lf 3375425) (lf 999920069864292432) (lf 11208351879)) (node (lf 130304007577741) (lf 1135024766928781398) (lf 130304007577741) (lf 130304007577741)) (node (lf 1925315) (lf 1112511163147206668) (lf 1925315) (lf 1925315)) (node (lf 1067481769849749676) (lf 9445624756539425865742) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 99516339658901) (lf 3539325) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702859460757) (lf 9150368772665060474908) (lf 134702859460757) (lf 134702859460757)) (node (lf 52232641470535) (lf 1112497971423395888) (lf 52232641470535) (lf 52232641470535)) (node (lf 8389566517) (lf 8781641052375011262484) (lf 8389566517) (lf 8389566517))) (node (node (lf 103914386186389) (lf 1008893187278503966) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570860061) (lf 7084360464600666636328) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890977949) (lf 9445372553860781031436) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224719069) (lf 882795692287361060) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 88255274414891845003001860) (lf 1135014320561684532) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 141300197744817) (lf 9371810779537410097204) (lf 141300197744817) (lf 141300197744817)) (node (lf 134705543946405) (lf 8781541968785162420236) (lf 134705543946405) (lf 134705543946405)) (node (lf 9482770506747171569856) (lf 140753327095916) (lf 9482770506747171569856) (lf 9482770506747171569856))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260687) (lf 8781650074967428808752) (lf 77978150488493595035746308)) (node (lf 8412526037914533249156) (lf 1008913531800387648) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953868501719538221060) (lf 9372081002112122585152) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9076870067985174806694) (lf 6493920524759159963662) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1269899) (lf 3260753) (lf 1269899) (lf 1269899)) (node (lf 1071961176731410598) (lf 1117019160754192486) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7449862223) (lf 1071955127135223822) (lf 7449862223) (lf 7449862223)) (node (lf 9372022478413690945710) (lf 8191048004439824875540) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14429642887) (lf 1008913529116033048) (lf 14429642887) (lf 14429642887)) (node (lf 2023575) (lf 8486403079600620503068) (lf 2023575) (lf 2023575)) (node (lf 16711868569) (lf 1112519962998456388) (lf 16711868569) (lf 16711868569)) (node (lf 2023655) (lf 130852219371546) (lf 2023655) (lf 2023655))) (node (node (lf 6375596047) (lf 1008913530189774888) (lf 6375596047) (lf 6375596047)) (node (lf 139100906021037) (lf 9298167911833444024360) (lf 139100906021037) (lf 139100906021037)) (node (lf 105785658228184424664121374) (lf 8707556834106585333772) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304358985951) (lf 8781713118765142343716) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 7158066364012550996100) (lf 3326241) (lf 990899676335702084) (lf 7158066364012550996100)) (node (lf 1384489) (lf 1035937878545055816) (lf 1384489) (lf 1384489)) (node (lf 127008023044231) (lf 9150621005030519259220) (lf 127008023044231) (lf 127008023044231)) (node (lf 6778593321) (lf 8191093037137563779086) (lf 6778593321) (lf 6778593321))) (node (node (lf 11879440525) (lf 3211615) (lf 11879440525) (lf 11879440525)) (node (lf 11879702697) (lf 9371846792941266337816) (lf 11879702697) (lf 11879702697)) (node (lf 14698602707) (lf 882803943590625306) (lf 14698602707) (lf 14698602707)) (node (lf 7315529777) (lf 129752305074196) (lf 7315529777) (lf 7315529777))) (node (node (lf 120407194820755) (lf 837755301926486044) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953526441) (lf 9372080982320913285148) (lf 12953526441) (lf 12953526441)) (node (lf 1117015867118911640) (lf 135804450734160) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 16980598971) (lf 891797393983979546) (lf 16980598971) (lf 16980598971))) (node (node (lf 6509813789) (lf 1026927928967725100) (lf 6509813789) (lf 6509813789)) (node (lf 9298010295745849426076) (lf 9297996777246626889772) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6510321745) (lf 108861046964236) (lf 6510321745) (lf 6510321745)) (node (lf 70927023841377) (lf 129754989428796) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13221666949) (lf 3359031) (lf 999907975236288582) (lf 13221666949)) (node (lf 59926672416781) (lf 1117009268907638868) (lf 59926672416781) (lf 59926672416781)) (node (lf 876635) (lf 12013633548) (lf 876635) (lf 876635)) (node (lf 68726792478821) (lf 8781442890692871716878) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 46731190542357) (lf 3424633) (lf 46731190542357) (lf 46731190542357)) (node (lf 33538930286613) (lf 9371702679952213475356) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510330785941) (lf 13289021510) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056403) (lf 8781532965983954173972) (lf 2056403) (lf 2056403))) (node (node (lf 51131384569883) (lf 1116978477548462108) (lf 51131384569883) (lf 51131384569883)) (node (lf 1126003273486450842) (lf 9371954882630858309662) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1810525) (lf 1153057309192093790) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419772) (lf 129753378816036) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15235063971) (lf 900818890849321012) (lf 15235063971) (lf 15235063971)) (node (lf 12819325087) (lf 9372080991117006307372) (lf 12819325087) (lf 12819325087)) (node (lf 1876069) (lf 8117414146134136815628) (lf 1876069) (lf 1876069)) (node (lf 141304359002361) (lf 14764703824) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1253511) (lf 3547567) (lf 1062971565098647632) (lf 1253511)) (node (lf 130304812884109) (lf 1035951072684589152) (lf 130304812884109) (lf 130304812884109)) (node (lf 8634058124478226382986) (lf 1153057303689166860) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1957999) (lf 1071934784022380558) (lf 1957999) (lf 1957999))) (node (node (lf 6641530511650192507012) (lf 3441023) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002839869819446395028) (lf 7379508363183486566428) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967038163) (lf 1062946277069520944) (lf 14967038163) (lf 14967038163)) (node (lf 16712114405) (lf 8781713109969049321492) (lf 16712114405) (lf 16712114405))) (node (node (lf 121508719730843) (lf 1116979578335592478) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738221912093) (lf 9150422822457658785832) (lf 35738221912093) (lf 35738221912093)) (node (lf 139103322218701) (lf 6936642381429482881036) (lf 139103322218701) (lf 139103322218701)) (node (lf 141304224522429) (lf 8781532974780047196196) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 99517145063587) (lf 900827140340645946) (lf 99517145063587) (lf 99517145063587)) (node (lf 869299194305118384) (lf 9371846808334429126708) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1099004218327990436) (lf 1062926485121794060) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3162371) (lf 8191237171017337569328) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335429) (lf 3277077) (lf 8117450201319434911804) (lf 1335429)) (node (lf 3154452519) (lf 1116998270033264704) (lf 3154452519) (lf 3154452519)) (node (lf 125908377215173) (lf 9371900862525073948744) (lf 125908377215173) (lf 125908377215173)) (node (lf 6913040425) (lf 6051225688587089690638) (lf 6913040425) (lf 6913040425))) (node (node (lf 1206988891270258698) (lf 3490133) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1071961176664227982) (lf 1135043454868357240) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040714439) (lf 806234503185203220) (lf 16040714439) (lf 16040714439)) (node (lf 7449976881) (lf 738671708118220820) (lf 7449976881) (lf 7449976881))) (node (node (lf 1261038683667218452) (lf 1116976279800709144) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 3825639449) (lf 9150539909450900865052) (lf 3825639449) (lf 3825639449)) (node (lf 16711852233) (lf 108863664291910) (lf 16711852233) (lf 16711852233)) (node (lf 16712114361) (lf 792718202181648410) (lf 16712114361) (lf 16712114361))) (node (node (lf 122606218076311) (lf 1116985075893731368) (lf 122606218076311) (lf 122606218076311)) (node (lf 139101174472885) (lf 9298194933431208296488) (lf 139101174472885) (lf 139101174472885)) (node (lf 9371954918371161194702) (lf 6936714439023520940044) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 140204578824415) (lf 107763951239216) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 4630618117) (lf 3309861) (lf 1153029265336959044) (lf 4630618117)) (node (lf 11342766245) (lf 1135017070347386952) (lf 11342766245) (lf 11342766245)) (node (lf 8486466154191170060422) (lf 9298276029010826690656) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8120770601) (lf 107761669537806) (lf 8120770601) (lf 8120770601))) (node (node (lf 1204243) (lf 3514795) (lf 1204243) (lf 1204243)) (node (lf 12953460909) (lf 9371657643955939688476) (lf 12953460909) (lf 12953460909)) (node (lf 1744981) (lf 990890334647713818) (lf 1744981) (lf 1744981)) (node (lf 1007733) (lf 792714903646765076) (lf 1007733) (lf 1007733))) (node (node (lf 8043618171440365453450) (lf 900805696709787676) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16711622825) (lf 7084324430306089467934) (lf 16711622825) (lf 16711622825)) (node (lf 6241869851) (lf 129750358917200) (lf 6241869851) (lf 6241869851)) (node (lf 16846250171) (lf 1071941381092147226) (lf 16846250171) (lf 16846250171))) (node (node (lf 4362313753) (lf 1144008872681259052) (lf 4362313753) (lf 4362313753)) (node (lf 4362592287) (lf 9150449846254446313516) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490653) (lf 129751768203276) (lf 141302345490653) (lf 141302345490653)) (node (lf 8658083937) (lf 13153992772) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 2617368583) (lf 3522871) (lf 8191345269503022563398) (lf 2617368583)) (node (lf 11068532865974057410596) (lf 1144030866671910996) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1794253) (lf 882803942651101196) (lf 1794253) (lf 1794253)) (node (lf 68726792429613) (lf 8707709957593427836942) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 83418980732527781374738436) (lf 3539321) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93091568025198314593337380) (lf 7379472334386467536924) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832803989) (lf 974928) (lf 14832803989) (lf 14832803989)) (node (lf 1728691) (lf 9445624759837960749076) (lf 1728691) (lf 1728691))) (node (node (lf 4093878285) (lf 1144000076588236828) (lf 4093878285) (lf 4093878285)) (node (lf 35738222026797) (lf 7379472340983537303592) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332555767837) (lf 78074720927756) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792886373586534460) (lf 792723699739787300) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 29140078370853) (lf 1008913530995081268) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325151) (lf 9371954891426951331886) (lf 17114325151) (lf 17114325151)) (node (lf 7852564549) (lf 8117450174931155845132) (lf 7852564549) (lf 7852564549)) (node (lf 141304358969537) (lf 17180917840) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1384581) (lf 3260741) (lf 1153051255569743952) (lf 1384581)) (node (lf 1062952877965025420) (lf 1135030264486920288) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 15906611405) (lf 12013649934) (lf 15906611405) (lf 15906611405)) (node (lf 7449927727) (lf 8781641049076476379150) (lf 7449927727) (lf 7449927727))) (node (node (lf 7822230220957683957892) (lf 125353654517827) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564857) (lf 7379535384781250838556) (lf 1564857) (lf 1564857)) (node (lf 14967038103) (lf 1112510066856788028) (lf 14967038103) (lf 14967038103)) (node (lf 16980549845) (lf 7231862351899992031258) (lf 16980549845) (lf 16980549845))) (node (node (lf 121508719730829) (lf 1144021518340046878) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570810925) (lf 8265042157312772997160) (lf 68723570810925) (lf 68723570810925)) (node (lf 8265136760400524181660) (lf 8191020978444014092300) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 139104127525053) (lf 8707755005684329529380) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 125906229436579) (lf 1035935129162006586) (lf 125906229436579) (lf 125906229436579)) (node (lf 1153027620231119024) (lf 9298059835337991585850) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7449927779) (lf 8707854071681992327180) (lf 7449927779) (lf 7449927779)) (node (lf 3514795) (lf 8117459201921619902512) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155653) (lf 3244301) (lf 999895880608383024) (lf 155653)) (node (lf 125905424130181) (lf 900825487919087680) (lf 125905424130181) (lf 125905424130181)) (node (lf 1614019) (lf 9298276008120105762874) (lf 1614019) (lf 1614019)) (node (lf 131407143526599) (lf 9445732841830971326476) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 900812294652477572) (lf 3227975) (lf 8781713149551467921500) (lf 900812294652477572)) (node (lf 11142328850567662002214) (lf 1035953271707844708) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 5436465223) (lf 990890333842407438) (lf 5436465223) (lf 5436465223)) (node (lf 131407411994799) (lf 9445804900524521013262) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10268893331) (lf 878300893584719896) (lf 10268893331) (lf 10268893331)) (node (lf 1466535) (lf 8265006121918684200988) (lf 1466535) (lf 1466535)) (node (lf 16711868629) (lf 135802840023108) (lf 16711868629) (lf 16711868629)) (node (lf 9298276040562678857908) (lf 9445471640749164757018) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8117414155484147122316) (lf 878304193193394216) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557187765) (lf 9371846801737359360040) (lf 106115557187765) (lf 106115557187765)) (node (lf 1826911) (lf 6493947545257412608012) (lf 1826911) (lf 1826911)) (node (lf 9335178535360133824700) (lf 1153011673150914596) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597575) (lf 3195163) (lf 8781641074365243818044) (lf 1597575)) (node (lf 15503532199) (lf 1144021520621748288) (lf 15503532199) (lf 15503532199)) (node (lf 8412670172895966150788) (lf 8486529204579442917448) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8121016361) (lf 693632413309550606) (lf 8121016361) (lf 8121016361))) (node (node (lf 9961593097067773902854) (lf 3539287) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 3288719401) (lf 1144052856904466556) (lf 3288719401) (lf 3288719401)) (node (lf 6510223433) (lf 1112510064172433428) (lf 6510223433) (lf 6510223433)) (node (lf 8657952817) (lf 9445471637450629873684) (lf 8657952817) (lf 8657952817))) (node (node (lf 12416393365) (lf 1144021517937393688) (lf 12416393365) (lf 12416393365)) (node (lf 3825541145) (lf 9298167905236374257692) (lf 3825541145) (lf 3825541145)) (node (lf 16711950489) (lf 999907980940656710) (lf 16711950489) (lf 16711950489)) (node (lf 8389615723) (lf 7231970438291049119770) (lf 8389615723) (lf 8389615723))) (node (node (lf 855771350710796430) (lf 1144021519011135528) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 139100905971885) (lf 6862999537914772619308) (lf 139100905971885) (lf 139100905971885)) (node (lf 9371950412022486253726) (lf 8191093036038052151308) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9445881521099734106302) (lf 129754184122416) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1220741) (lf 3457327) (lf 8707863109667572662340) (lf 1220741)) (node (lf 12416589993) (lf 963886881576763476) (lf 12416589993) (lf 12416589993)) (node (lf 5436416071) (lf 9372081032898448162936) (lf 5436416071) (lf 5436416071)) (node (lf 16040960235) (lf 130851414065166) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161191059) (lf 3482023) (lf 14161191059) (lf 14161191059)) (node (lf 417827) (lf 7822176177757792567324) (lf 417827) (lf 417827)) (node (lf 12544308438262509879364) (lf 882803944261713956) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2007267) (lf 7305757411287486660628) (lf 2007267) (lf 2007267))) (node (node (lf 4093878299) (lf 1008892087766876188) (lf 4093878299) (lf 4093878299)) (node (lf 94905178124558541550665754) (lf 7084360459103108497438) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832853147) (lf 999920075568562268) (lf 14832853147) (lf 14832853147)) (node (lf 68727732019293) (lf 96768029491236) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1297089471254331416) (lf 1035935128356700206) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 4228243487) (lf 9371846803936382615596) (lf 4228243487) (lf 4228243487)) (node (lf 15504023779) (lf 792710505600253964) (lf 15504023779) (lf 15504023779)) (node (lf 8658067553) (lf 140750642741316) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1368199) (lf 3178813) (lf 9445732873716808532038) (lf 1368199)) (node (lf 130304007577765) (lf 1117010364661170262) (lf 130304007577765) (lf 130304007577765)) (node (lf 1925327) (lf 990890333708189708) (lf 1925327) (lf 1925327)) (node (lf 139104127393965) (lf 8781532962685419290638) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 99516071190675) (lf 3416479) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973625493) (lf 9297933718055750565916) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007206549) (lf 16577822828) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121131061) (lf 1153002877057892372) (lf 8121131061) (lf 8121131061))) (node (node (lf 51131384569877) (lf 900827138461597726) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860085) (lf 7822203205952626606120) (lf 68723570860085) (lf 68723570860085)) (node (lf 12839492372788973043740) (lf 8190993956846249820172) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139105067180221) (lf 8117414159328276348964) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 88253503491431971867082756) (lf 1116991672963498036) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 96718788228421268288241712) (lf 9297996781644673400884) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 134706081079493) (lf 891789697402585100) (lf 134706081079493) (lf 134706081079493)) (node (lf 141303956119745) (lf 129757271130206) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 548871) (lf 3162383) (lf 8707854091473201627184) (lf 548871)) (node (lf 6641602578041397330052) (lf 963875882702389312) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1613893) (lf 9371954901322555981888) (lf 1613893) (lf 1613893)) (node (lf 1108016365720846502) (lf 5682263785514463297550) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 221195) (lf 3178833) (lf 221195) (lf 221195)) (node (lf 131403384938639) (lf 1135032463510175844) (lf 131403384938639) (lf 131403384938639)) (node (lf 6375989319) (lf 1062947927880466446) (lf 6375989319) (lf 6375989319)) (node (lf 1076488969238724782) (lf 7305604288900155785236) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14429642899) (lf 954870333587488792) (lf 14429642899) (lf 14429642899)) (node (lf 2023615) (lf 7822320292945868685340) (lf 2023615) (lf 2023615)) (node (lf 15101255833) (lf 1062957276212330564) (lf 15101255833) (lf 15101255833)) (node (lf 974935) (lf 10335420442) (lf 974935) (lf 974935))) (node (node (lf 6375596059) (lf 954870334661230632) (lf 6375596059) (lf 6375596059)) (node (lf 103916399665325) (lf 9298113868637915480104) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825364418591) (lf 693631313797922828) (lf 69825364418591) (lf 69825364418591)) (node (lf 115457138711704186634747966) (lf 9445723847825856102436) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1335443) (lf 3211553) (lf 8707755023276515573828) (lf 1335443)) (node (lf 15503581351) (lf 1008916280780783688) (lf 15503581351) (lf 15503581351)) (node (lf 98530627489893313900199942) (lf 9371981927318366765128) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 827433) (lf 7231862345302922264590) (lf 827433) (lf 827433))) (node (node (lf 13892837519) (lf 3293533) (lf 13892837519) (lf 13892837519)) (node (lf 11215908654132681343016) (lf 9150395792063801491480) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14430150867) (lf 806234503587856410) (lf 14430150867) (lf 14430150867)) (node (lf 892977) (lf 9932767252) (lf 892977) (lf 892977))) (node (node (lf 85232590831888008332066826) (lf 878297595318222876) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416622761) (lf 9298194926834138529820) (lf 12416622761) (lf 12416622761)) (node (lf 1117015867253227672) (lf 1153030368271532102) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 17114833147) (lf 882790194729222170) (lf 17114833147) (lf 17114833147))) (node (node (lf 999903581552427150) (lf 900827139401121836) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 9298023808194401697964) (lf 7084387488397454164012) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 6510338141) (lf 96766418878476) (lf 6510338141) (lf 6510338141)) (node (lf 2105473) (lf 108864268189756) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11074117765) (lf 3424565) (lf 9445795923012080205892) (lf 11074117765)) (node (lf 26941055082509) (lf 1026937276360065108) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646791) (lf 1112470481216372748) (lf 1646791) (lf 1646791)) (node (lf 16846282987) (lf 8117360104038119899150) (lf 16846282987) (lf 16846282987))) (node (node (lf 7748434236364146507923) (lf 3252619) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466531) (lf 8486258964412544385052) (lf 1466531) (lf 1466531)) (node (lf 14832804051) (lf 999897534573559844) (lf 14832804051) (lf 14832804051)) (node (lf 2023651) (lf 882786896194338836) (lf 2023651) (lf 2023651))) (node (node (lf 51129237069845) (lf 1035935127148740636) (lf 51129237069845) (lf 51129237069845)) (node (lf 855787295844221082) (lf 9371846796239801221150) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14698569883) (lf 1153057309057876060) (lf 14698569883) (lf 14698569883)) (node (lf 68727329366109) (lf 11006509092) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 2617548835) (lf 878304193998700596) (lf 2617548835) (lf 2617548835)) (node (lf 12953575583) (lf 9150620983040286703660) (lf 12953575583) (lf 12953575583)) (node (lf 15504007331) (lf 8781442889593360089100) (lf 15504007331) (lf 15504007331)) (node (lf 8658034753) (lf 129755660517446) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13355835527) (lf 3408193) (lf 1062970465587003472) (lf 13355835527)) (node (lf 103915460010125) (lf 1144031966183538774) (lf 103915460010125) (lf 103915460010125)) (node (lf 1925339) (lf 1112518859728715788) (lf 1925339) (lf 1925339)) (node (lf 1135037413930401964) (lf 990869989521752078) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 99516071190661) (lf 3359103) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322458773) (lf 9297942725255005323292) (lf 134702322458773) (lf 134702322458773)) (node (lf 52232641372183) (lf 135801497845808) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852564565) (lf 9445723839029763080212) (lf 7852564565) (lf 7852564565))) (node (node (lf 121506572230805) (lf 1008913529518686238) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738221977645) (lf 7379508369780556333096) (lf 35738221977645) (lf 35738221977645)) (node (lf 139103053766813) (lf 5682263784414951669772) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719037) (lf 8117450188125295378468) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 88255274414894044026257412) (lf 1144013270727770164) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197728441) (lf 8265042163909842763828) (lf 141300197728441) (lf 141300197728441)) (node (lf 1099008066820260036) (lf 9445624755439914237964) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 1157564759124213952) (lf 7305793455477668479024) (lf 1157564759124213952) (lf 1157564759124213952))))) (node (node (node (node (lf 1106053) (lf 3326223) (lf 8781713125362212110384) (lf 1106053)) (node (lf 8412526040113556504708) (lf 1026926277485690944) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940559313576148996) (lf 8265096218100487585864) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 843877) (lf 666610815545278478) (lf 843877) (lf 843877))) (node (node (lf 1155085) (lf 3342673) (lf 1155085) (lf 1155085)) (node (lf 1071953480082833550) (lf 1117019164512288870) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6375989263) (lf 1153019920428040206) (lf 6375989263) (lf 6375989263)) (node (lf 909421) (lf 6493992585651732906004) (lf 909421) (lf 909421))) (node (node (lf 7895918115861830975622) (lf 1026904287253135384) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361316282518) (lf 9150485866255372320796) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101239497) (lf 1153029268759904324) (lf 15101239497) (lf 15101239497)) (node (lf 2023639) (lf 140747824168986) (lf 2023639) (lf 2023639))) (node (node (lf 6375858207) (lf 1026913083346157608) (lf 6375858207) (lf 6375858207)) (node (lf 139100906021021) (lf 8486529186987256873000) (lf 139100906021021) (lf 139100906021021)) (node (lf 140202833862871) (lf 8781343810401557757964) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304358985919) (lf 9445795905419894161444) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 1089541) (lf 3178789) (lf 999906875724660804) (lf 1089541)) (node (lf 3288670245) (lf 1117002668079775816) (lf 3288670245) (lf 3288670245)) (node (lf 8486466157489772093634) (lf 9298276022413756923988) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 991305) (lf 8707601871202370748430) (lf 991305) (lf 991305))) (node (node (lf 1450127) (lf 3277151) (lf 1450127) (lf 1450127)) (node (lf 12953460911) (lf 7895918118056491204636) (lf 12953460911) (lf 12953460911)) (node (lf 14430134419) (lf 891811142845382682) (lf 14430134419) (lf 14430134419)) (node (lf 1056849) (lf 130851816718356) (lf 1056849) (lf 1056849))) (node (node (lf 6862900449933387776138) (lf 878304192388087836) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953526425) (lf 6346436652957855711262) (lf 12953526425) (lf 12953526425)) (node (lf 1794139) (lf 122057803939920) (lf 1794139) (lf 1794139)) (node (lf 17114816747) (lf 990876586591518746) (lf 17114816747) (lf 17114816747))) (node (node (lf 4362330137) (lf 1116987274916986924) (lf 4362330137) (lf 4362330137)) (node (lf 9298023808193998979228) (lf 9371783753541599313964) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8657838173) (lf 9395896332) (lf 8657838173) (lf 8657838173)) (node (lf 70927023841345) (lf 130854501072956) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 13221798021) (lf 3408183) (lf 1062958370958999622) (lf 13221798021)) (node (lf 33538124849165) (lf 1135023663659057236) (lf 33538124849165) (lf 33538124849165)) (node (lf 12175328519692063621130) (lf 16577036300) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 8389501029) (lf 7231970431693979353102) (lf 8389501029) (lf 8389501029))) (node (node (lf 46732801155093) (lf 3449251) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638464533) (lf 6641602571436743295004) (lf 31339638464533) (lf 31339638464533)) (node (lf 117112149942421) (lf 16577511494) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056371) (lf 9445615752638705991700) (lf 2056371) (lf 2056371))) (node (node (lf 1946329101) (lf 1116999920441557020) (lf 1946329101) (lf 1946329101)) (node (lf 1126004372998078618) (lf 9298194927933650157598) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332555817045) (lf 5460875833932270125068) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658288700) (lf 130852890460196) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1017911383462019235) (lf 900827139937992756) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 17114325179) (lf 9150485876150976970798) (lf 17114325179) (lf 17114325179)) (node (lf 6778806341) (lf 8781496932788888633356) (lf 6778806341) (lf 6778806341)) (node (lf 141304359002337) (lf 14898937936) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1384583) (lf 3178821) (lf 1071978764487606352) (lf 1384583)) (node (lf 846773498580074636) (lf 1117015862219309152) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14832738501) (lf 806225706689396750) (lf 14832738501) (lf 14832738501)) (node (lf 8523735147) (lf 1152999578523009038) (lf 8523735147) (lf 8523735147))) (node (node (lf 7822122132367603810436) (lf 3473791) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002857884217955877012) (lf 8264952078723155656732) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134471) (lf 1112518862144634928) (lf 14430134471) (lf 14430134471)) (node (lf 16712114389) (lf 9445795896623801139220) (lf 16712114389) (lf 16712114389))) (node (node (lf 103914386137229) (lf 1116999920575774750) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723839311917) (lf 9297996775047603634216) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103322218653) (lf 7231790286609372577804) (lf 139103322218653) (lf 139103322218653)) (node (lf 139104664527069) (lf 9445615761434799013924) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 125905424130211) (lf 1008908580441292858) (lf 125905424130211) (lf 125905424130211)) (node (lf 9445602264933595545776) (lf 9298023806540972556346) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9003074083391570215076) (lf 1071933684510752780) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3252619) (lf 8707746005082144538672) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597573) (lf 3375385) (lf 8781532987974186729532) (lf 1597573)) (node (lf 6912598055) (lf 1116999922857476160) (lf 6912598055) (lf 6912598055)) (node (lf 125908377247941) (lf 9371909869724328706120) (lf 125908377247941) (lf 125908377247941)) (node (lf 991335) (lf 84671925010446) (lf 991335) (lf 991335))) (node (node (lf 9887652997285959254020) (lf 3359063) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1450033) (lf 1135043458626453624) (lf 1450033) (lf 1450033)) (node (lf 13893165199) (lf 12013699092) (lf 13893165199) (lf 13893165199)) (node (lf 1056879) (lf 8117306064141126238228) (lf 1056879) (lf 1056879))) (node (node (lf 10268893333) (lf 1116999920173121560) (lf 10268893333) (lf 10268893333)) (node (lf 8120639541) (lf 9298113862040845713436) (lf 8120639541) (lf 8120639541)) (node (lf 14295834777) (lf 108859637760070) (lf 14295834777) (lf 14295834777)) (node (lf 17249018041) (lf 8117360110635189665818) (lf 17249018041) (lf 17249018041))) (node (node (lf 105014032031887) (lf 1116999921246863400) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557073053) (lf 9298275998224501112872) (lf 106115557073053) (lf 106115557073053)) (node (lf 8265145767599913156766) (lf 7231862344203410636812) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 140204578824383) (lf 108863462883376) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 2483200005) (lf 3457321) (lf 8191345268403510935620) (lf 2483200005)) (node (lf 11879653543) (lf 1144024264971190283) (lf 11879653543) (lf 11879653543)) (node (lf 8486466157489704943750) (lf 9372063005305799114848) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 108861181181966) (lf 1925227) (lf 1925227))) (node (node (lf 1812111379) (lf 3391851) (lf 1812111379) (lf 1812111379)) (node (lf 12953460905) (lf 6346436651858344083484) (lf 12953460905) (lf 12953460905)) (node (lf 51132995624981) (lf 999897533902471194) (lf 51132995624981) (lf 51132995624981)) (node (lf 1007699) (lf 8117360107336654782484) (lf 1007699) (lf 1007699))) (node (node (lf 8043618172539877081226) (lf 900827138327379996) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711622809) (lf 8412490003615593103390) (lf 16711622809) (lf 16711622809)) (node (lf 6376087579) (lf 135805524607056) (lf 6376087579) (lf 6376087579)) (node (lf 16846119099) (lf 1153006175592775706) (lf 16846119099) (lf 16846119099))) (node (node (lf 6509797401) (lf 878307492130979886) (lf 6509797401) (lf 6509797401)) (node (lf 8523358271) (lf 9298023798844391161900) (lf 8523358271) (lf 8523358271)) (node (lf 17248821471) (lf 130851279847436) (lf 17248821471) (lf 17248821471)) (node (lf 8658083905) (lf 120959433146436) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 4764852231) (lf 3359035) (lf 8707854103567829532742) (lf 4764852231)) (node (lf 11068532865974057410572) (lf 1008923973604081750) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1925325) (lf 891811141905858572) (lf 1925325) (lf 1925325)) (node (lf 13429788191944845590572) (lf 882783597659455502) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 83418980840616371656237074) (lf 3187075) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 93091568025198314593337364) (lf 7822194192156302082076) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443416773) (lf 2023504) (lf 16443416773) (lf 16443416773)) (node (lf 9224480056518695862450) (lf 990873288056635412) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6241361933) (lf 1144021518205829148) (lf 6241361933) (lf 6241361933)) (node (lf 35738222026781) (lf 7822194198753371848744) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725987057693) (lf 6493893502061884063756) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224768237) (lf 8117360116132747804708) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 24741763391493) (lf 1026919680415924276) (lf 24741763391493) (lf 24741763391493)) (node (lf 1581121) (lf 9298276001523035996206) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 8191237151226128269324) (lf 6778560549) (lf 6778560549)) (node (lf 141304358772929) (lf 122060555403356) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1384601) (lf 3293509) (lf 1153052355081388112) (lf 1384601)) (node (lf 1062952877763625100) (lf 1144037459110920203) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14832738445) (lf 882803942785318926) (lf 14832738445) (lf 14832738445)) (node (lf 8523735087) (lf 9445723835731228196878) (lf 8523735087) (lf 8523735087))) (node (node (lf 7822230220957885309060) (lf 878287699444989976) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515687) (lf 8486340029205837201436) (lf 1515687) (lf 1515687)) (node (lf 14430036119) (lf 891820483057057843) (lf 14430036119) (lf 14430036119)) (node (lf 16980549813) (lf 738675006653104154) (lf 16980549813) (lf 16980549813))) (node (node (lf 846763051944411276) (lf 878296496611885096) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 68723570810909) (lf 8412616109902717845544) (lf 68723570810909) (lf 68723570810909)) (node (lf 9298167940976811344028) (lf 8781316788803793485836) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9445872513900345131228) (lf 8781541981979301953572) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 99517413531813) (lf 1116994971498381370) (lf 99517413531813) (lf 99517413531813)) (node (lf 1153027620096901296) (lf 9371846811632964010042) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6913024071) (lf 8781641047976964751372) (lf 6913024071) (lf 6913024071)) (node (lf 3547567) (lf 8191246178216592326704) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286725) (lf 3260685) (lf 1062946276331094064) (lf 286725)) (node (lf 99517413499013) (lf 900827140743299136) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 9371846814931498893376) (lf 1630403) (lf 1630403)) (node (lf 131407143526567) (lf 8781713105571002810380) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1138699) (lf 3162443) (lf 9445795936206219739228) (lf 1138699)) (node (lf 131403519221927) (lf 1117018061242564708) (lf 131403519221927) (lf 131403519221927)) (node (lf 6376005711) (lf 1112510063769780238) (lf 6376005711) (lf 6376005711)) (node (lf 140203773452463) (lf 6051225691885624573972) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671562903) (lf 864774700667502616) (lf 10671562903) (lf 10671562903)) (node (lf 1466519) (lf 9150449837458353291292) (lf 1466519) (lf 1466519)) (node (lf 14430150809) (lf 990899676335603763) (lf 14430150809) (lf 14430150809)) (node (lf 991351) (lf 96767358402586) (lf 991351) (lf 991351))) (node (node (lf 990895282651824268) (lf 864783496760524840) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 106115557187757) (lf 8265096200508301541416) (lf 106115557187757) (lf 106115557187757)) (node (lf 69825498701911) (lf 6936669403027247153164) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445872510601273245884) (lf 8191345250811324891172) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1204363) (lf 3277083) (lf 891820483728162884) (lf 1204363)) (node (lf 11745419427) (lf 954873085252239432) (lf 11745419427) (lf 11745419427)) (node (lf 1630279) (lf 9150611991234194735176) (lf 1630279) (lf 1630279)) (node (lf 6912811049) (lf 8191048001141289992206) (lf 6912811049) (lf 6912811049))) (node (node (lf 9961593105863866925062) (lf 3178845) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 4362477615) (lf 7084252369413516525592) (lf 4362477615) (lf 4362477615)) (node (lf 1513262256791076936) (lf 999897533499818004) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 7449747505) (lf 96766955749396) (lf 7449747505) (lf 7449747505))) (node (node (lf 1515673) (lf 756690508633669660) (lf 1515673) (lf 1515673)) (node (lf 8120639529) (lf 9371954881531346681884) (lf 8120639529) (lf 8120639529)) (node (lf 16711753881) (lf 1112511167039520838) (lf 16711753881) (lf 16711753881)) (node (lf 8389615675) (lf 8117414153830718210074) (lf 8389615675) (lf 8389615675))) (node (node (lf 999886538786652302) (lf 878300894926897196) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 139100905971869) (lf 7084360466799689891884) (lf 139100905971869) (lf 139100905971869)) (node (lf 1843297) (lf 8707601870102859120652) (lf 1843297) (lf 1843297)) (node (lf 9445881521099733975230) (lf 130853695766576) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1351813) (lf 3309873) (lf 8781650085962545086532) (lf 1351813)) (node (lf 828759099802173604) (lf 1008922874092453972) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5436416069) (lf 806222408020246540) (lf 5436416069) (lf 5436416069)) (node (lf 15906726115) (lf 140747018862606) (lf 15906726115) (lf 15906726115))) (node (node (lf 10403111059) (lf 3359091) (lf 10403111059) (lf 10403111059)) (node (lf 417811) (lf 7895963154052764991516) (lf 417811) (lf 417811)) (node (lf 12544308438262509879316) (lf 891811143516471332) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2007251) (lf 8117414150532183326740) (lf 2007251) (lf 2007251))) (node (node (lf 6241361947) (lf 1008913529384468508) (lf 6241361947) (lf 6241361947)) (node (lf 105016045559963) (lf 7084387480700872769566) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967070931) (lf 1062970470351863900) (lf 14967070931) (lf 14967070931)) (node (lf 70926889492573) (lf 103365099356196) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1297089473536049180) (lf 1116999921649516590) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 8523341871) (lf 9150539918246993887276) (lf 8523341871) (lf 8523341871)) (node (lf 15772459235) (lf 8117360102938608271372) (lf 15772459235) (lf 15772459235)) (node (lf 8658067521) (lf 13288210502) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1630343) (lf 3309885) (lf 9445795924111591833670) (lf 1630343)) (node (lf 103915728511117) (lf 1117010368419266646) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695883) (lf 1112510063635562508) (lf 1695883) (lf 1695883)) (node (lf 1135037413930598604) (lf 9445615749340171108366) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 99516339626131) (lf 3441021) (lf 99516339626131) (lf 99516339626131)) (node (lf 103915996881045) (lf 9371720694350722990108) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002017000365523092) (lf 17180917811) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389566565) (lf 8191345242015231868948) (lf 8389566565) (lf 8389566565))) (node (node (lf 51131384569869) (lf 954849991749959710) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064438813) (lf 9150368779262130241576) (lf 33539064438813) (lf 33539064438813)) (node (lf 12839492374438441811996) (lf 8707502790911056789516) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139105067049149) (lf 8707709969688055742500) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 88255274414894044227608610) (lf 1116999922052169780) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115691421873) (lf 7896071253637961613364) (lf 106115691421873) (lf 106115691421873)) (node (lf 134706081079461) (lf 8117459182130410602508) (lf 134706081079461) (lf 134706081079461)) (node (lf 1157564759124410592) (lf 130856782774366) (lf 1157564759124410592) (lf 1157564759124410592))))) (node (node (node (node (lf 286739) (lf 3211535) (lf 8781641067768174051376) (lf 286739)) (node (lf 8412526040113757855906) (lf 963877535526600768) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 55531042054213) (lf 9298276011418640646208) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108012517094375590) (lf 6051198666989325418510) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1155211) (lf 3211601) (lf 1155211) (lf 1155211)) (node (lf 131404458745999) (lf 1144039659006836836) (lf 131404458745999) (lf 131404458745999)) (node (lf 7449731143) (lf 1062927585371848718) (lf 7449731143) (lf 7449731143)) (node (lf 1144045712696787118) (lf 693635711844433940) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 10671546503) (lf 963853892469833752) (lf 10671546503) (lf 10671546503)) (node (lf 1368215) (lf 8265042150715703230492) (lf 1368215) (lf 1368215)) (node (lf 16711868617) (lf 1071964470836232243) (lf 16711868617) (lf 16711868617)) (node (lf 2040055) (lf 120956614574106) (lf 2040055) (lf 2040055))) (node (node (lf 2080563215) (lf 963877533915988008) (lf 2080563215) (lf 2080563215)) (node (lf 139100906021045) (lf 9371900844932887904296) (lf 139100906021045) (lf 139100906021045)) (node (lf 105785658228184424664186958) (lf 8117261023746805940236) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 115457138711704186634616894) (lf 8707863092075386617892) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1597587) (lf 3277089) (lf 8781541999571487998020) (lf 1597587)) (node (lf 15503515783) (lf 1026930675532202056) (lf 15503515783) (lf 15503515783)) (node (lf 98531217785703672605851654) (lf 9298276015816687157320) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121000009) (lf 738668409583337486) (lf 8121000009) (lf 8121000009))) (node (node (lf 7600842271574514024582) (lf 3342685) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11879702701) (lf 8265006119719660945432) (lf 11879702701) (lf 11879702701)) (node (lf 14698586323) (lf 12013748250) (lf 14698586323) (lf 14698586323)) (node (lf 8657936465) (lf 120956211920916) (lf 8657936465) (lf 8657936465))) (node (node (lf 102815008792731) (lf 810733704162213916) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416622745) (lf 9298275991627431346204) (lf 12416622745) (lf 12416622745)) (node (lf 1117010369560772760) (lf 1153057307581481030) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 16980599019) (lf 8191237158922709663770) (lf 16980599019) (lf 16980599019))) (node (node (lf 2080612377) (lf 1008913530458210348) (lf 2080612377) (lf 2080612377)) (node (lf 9298023808194401697948) (lf 7379535393577343860780) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 6510338129) (lf 103363488743436) (lf 6510338129) (lf 6510338129)) (node (lf 70927023841401) (lf 12617121852) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 13221601413) (lf 3506485) (lf 9445804930211334963268) (lf 13221601413)) (node (lf 59926672416805) (lf 1035944475614822484) (lf 59926672416805) (lf 59926672416805)) (node (lf 1646789) (lf 806229005090111500) (lf 1646789) (lf 1646789)) (node (lf 1941613) (lf 8191147080333092323342) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 3375481) (lf 1220629) (lf 1220629)) (node (lf 1466515) (lf 9150341751067296202780) (lf 1466515) (lf 1466515)) (node (lf 14295916741) (lf 12013928496) (lf 14295916741) (lf 14295916741)) (node (lf 2023635) (lf 8117450179329202356244) (lf 2023635) (lf 2023635))) (node (node (lf 33537051025421) (lf 1116978477548142603) (lf 33537051025421) (lf 33537051025421)) (node (lf 1126004373065261234) (lf 9150539910550412492830) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16846119067) (lf 1062971569863491678) (lf 16846119067) (lf 16846119067)) (node (lf 68726792364093) (lf 120957285662756) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6644080675) (lf 864790093830291508) (lf 6644080675) (lf 6644080675)) (node (lf 17114341567) (lf 9298276000423524368428) (lf 17114341567) (lf 17114341567)) (node (lf 15772442787) (lf 7231970430594467725324) (lf 15772442787) (lf 15772442787)) (node (lf 8657838145) (lf 130855172161606) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13355901063) (lf 3440961) (lf 1071977664975962192) (lf 13355901063)) (node (lf 130304812884133) (lf 1026943869671735392) (lf 130304812884133) (lf 130304812884133)) (node (lf 1794187) (lf 1112519959240359948) (lf 1794187) (lf 1794187)) (node (lf 9298226494919463764140) (lf 999877188910710798) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117110136316053) (lf 3383707) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424759972) (lf 6862999529118679597084) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104422856248672278) (lf 1112510066051481648) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7852433461) (lf 8707863083279293595668) (lf 7852433461) (lf 7852433461))) (node (node (lf 103914386186381) (lf 1026907585788018718) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738221977629) (lf 7379535391378320605224) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103322218709) (lf 81373255860236) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224653533) (lf 8191237164420267802660) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88255274414894044227608580) (lf 1144021519816441908) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 141300197728433) (lf 8486403092794760036404) (lf 141300197728433) (lf 141300197728433)) (node (lf 1099008066820260004) (lf 990868890010124300) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 1157564758855778496) (lf 882802289357127728) (lf 1157564758855778496) (lf 1157564758855778496))))) (node (node (node (node (lf 1138821) (lf 3195157) (lf 9445795912016963928112) (lf 1138821)) (node (lf 8412526040113757855876) (lf 1026927930309902400) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 97926681115941660810297348) (lf 9150539933640156676168) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8121016421) (lf 8117234003248553295886) (lf 8121016421) (lf 8121016421))) (node (node (lf 1206980094170578948) (lf 3375445) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1071961176731410574) (lf 1135033563021803622) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7449731087) (lf 1153057303823384590) (lf 7449731087) (lf 7449731087)) (node (lf 8657952877) (lf 6936714443421567451156) (lf 8657952877) (lf 8657952877))) (node (node (lf 1253401) (lf 1026927927625547800) (lf 1253401) (lf 1253401)) (node (lf 4362543157) (lf 9298059818845317169180) (lf 4362543157) (lf 4362543157)) (node (lf 16711950549) (lf 1153057307447263300) (lf 16711950549) (lf 16711950549)) (node (lf 13872528070710259515448) (lf 7231916395095520575514) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 52228882915343) (lf 1026927928699289640) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557138605) (lf 9150611973642008690728) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202833862815) (lf 9445426597056309575692) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304358887647) (lf 9445804912619148918820) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1409392645) (lf 3195173) (lf 1062957271447371844) (lf 1409392645)) (node (lf 10920724719606218145828) (lf 1117002671837872200) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 7896134315035445444742) (lf 9372062998708729348180) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 991273) (lf 9445471634152094990350) (lf 991273) (lf 991273))) (node (node (lf 1450125) (lf 3318163) (lf 1450125) (lf 1450125)) (node (lf 106114751766697) (lf 8264852999531353325596) (lf 106114751766697) (lf 106114751766697)) (node (lf 14698569875) (lf 98416626106394) (lf 14698569875) (lf 14698569875)) (node (lf 1056817) (lf 140747421515796) (lf 1056817) (lf 1056817))) (node (node (lf 8043492070650799079562) (lf 864776899690758172) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711688377) (lf 7379454321087469649950) (lf 16711688377) (lf 16711688377)) (node (lf 6376104027) (lf 135804584968272) (lf 6376104027) (lf 6376104027)) (node (lf 17114816731) (lf 999883785980477466) (lf 17114816731) (lf 17114816731))) (node (node (lf 6509813785) (lf 1116999921515298860) (lf 6509813785) (lf 6509813785)) (node (lf 4362592315) (lf 7379562415175108132908) (lf 4362592315) (lf 4362592315)) (node (lf 8657838161) (lf 120955675049996) (lf 8657838161) (lf 8657838161)) (node (lf 8658083961) (lf 140750105870396) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 1105927) (lf 3424567) (lf 1071965570347958342) (lf 1105927)) (node (lf 59926403915789) (lf 1135023667417153620) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695949) (lf 1112485874379390988) (lf 1695949) (lf 1695949)) (node (lf 7315693613) (lf 8117414147233648443406) (lf 7315693613) (lf 7315693613))) (node (node (lf 46732801187861) (lf 3473785) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538661720085) (lf 6862963500321660567580) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832804037) (lf 655411) (lf 14832804037) (lf 14832804037)) (node (lf 1859795) (lf 891794095449096212) (lf 1859795) (lf 1859795))) (node (node (lf 4093878293) (lf 1134992877333479452) (lf 4093878293) (lf 4093878293)) (node (lf 1548349) (lf 9372080983420424912926) (lf 1548349) (lf 1548349)) (node (lf 68725718605909) (lf 5682236762817187397644) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672121417788) (lf 140748495257636) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1351717) (lf 954870335466537012) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 9371846805035894243374) (lf 12819226783) (lf 12819226783)) (node (lf 7315693637) (lf 7305793435686459179020) (lf 7315693637) (lf 7315693637)) (node (lf 141304359002305) (lf 15838576720) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1646727) (lf 3195205) (lf 1153043558988234832) (lf 1646727)) (node (lf 1062952877965025444) (lf 1117015865977405536) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 15906480325) (lf 806229005224329230) (lf 15906480325) (lf 15906480325)) (node (lf 7449960495) (lf 8191345238716696985614) (lf 7449960495) (lf 7449960495))) (node (node (lf 7822230220957885309074) (lf 3539327) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93696104730989123072213014) (lf 9297969746852769595420) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14430134423) (lf 882808893070671932) (lf 14430134423) (lf 14430134423)) (node (lf 16712114357) (lf 6493992588950267789338) (lf 16712114357) (lf 16712114357))) (node (node (lf 121506572181645) (lf 1135014319085289502) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723839311901) (lf 7379562412976084877352) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103053717661) (lf 666609716033650700) (lf 139103053717661) (lf 139103053717661)) (node (lf 139104664527037) (lf 891802891542118436) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 99517413499043) (lf 1008913531397734458) (lf 99517413499043) (lf 99517413499043)) (node (lf 1153027620231151800) (lf 8486403096093294919738) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1099008066820014244) (lf 1152998479011381260) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3416479) (lf 8781532981377116962864) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138823) (lf 3408153) (lf 8117459208518689669180) (lf 1138823)) (node (lf 11342766243) (lf 1135012668542779456) (lf 11342766243) (lf 11342766243)) (node (lf 7822338331541218279556) (lf 8486511190180933402696) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 843849) (lf 6493947546356924235790) (lf 843849) (lf 843849))) (node (node (lf 11611119757) (lf 3408215) (lf 11611119757) (lf 11611119757)) (node (lf 35737416622125) (lf 1144050654123114616) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040845519) (lf 98416223453204) (lf 16040845519) (lf 16040845519)) (node (lf 909393) (lf 8191093040436098662420) (lf 909393) (lf 909393))) (node (node (lf 1253527) (lf 1134990678310223896) (lf 1253527) (lf 1253527)) (node (lf 4362543145) (lf 8265105201110486532124) (lf 4362543145) (lf 4362543145)) (node (lf 16711852185) (lf 135802974240838) (lf 16711852185) (lf 16711852185)) (node (lf 1153058410315284664) (lf 8191147086930162090010) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 122606218076303) (lf 1134999474403246120) (lf 122606218076303) (lf 122606218076303)) (node (lf 139101174472877) (lf 9372062974519473537064) (lf 139101174472877) (lf 139101174472877)) (node (lf 9371954918371161194654) (lf 7305649320498383061004) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 140204578693311) (lf 11811815472) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 4630683653) (lf 3457325) (lf 8707854102468317904964) (lf 4630683653)) (node (lf 101716705222821) (lf 1144024265844047944) (lf 101716705222821) (lf 101716705222821)) (node (lf 1646665) (lf 9150621013826612281444) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 9530114062) (lf 7449976939) (lf 7449976939))) (node (node (lf 1812127763) (lf 3539307) (lf 1812127763) (lf 1812127763)) (node (lf 864788446912544936) (lf 6420223628153316507676) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 46734814781461) (lf 1062947928685772826) (lf 46734814781461) (lf 46734814781461)) (node (lf 111830139851395718072385586) (lf 8191147083631627206676) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1286173) (lf 954848892238331932) (lf 1286173) (lf 1286173)) (node (lf 9150449853405299277976) (lf 9150359766565317345310) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14967087323) (lf 135805658841168) (lf 14967087323) (lf 14967087323)) (node (lf 9372081034554964132026) (lf 8191345245313766752282) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6510092317) (lf 900827139535339566) (lf 6510092317) (lf 6510092317)) (node (lf 4228341807) (lf 9371810775139363586092) (lf 4228341807) (lf 4228341807)) (node (lf 17248821469) (lf 140746884644876) (lf 17248821469) (lf 17248821469)) (node (lf 70927023611969) (lf 122058944790596) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 4764917767) (lf 3391803) (lf 8781641079862801956934) (lf 4764917767)) (node (lf 90673421238059478307602444) (lf 1008923977362178134) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1679499) (lf 1112497969007476748) (lf 1679499) (lf 1679499)) (node (lf 139104127590605) (lf 8117450176030667472910) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 83418980840614172431630340) (lf 3219847) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93091568007182266614972436) (lf 7895981168451274506268) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14295802005) (lf 14765416540) (lf 14295802005) (lf 14295802005)) (node (lf 2007157) (lf 999880487445594132) (lf 2007157) (lf 2007157))) (node (node (lf 6241624093) (lf 756691608145297438) (lf 6241624093) (lf 6241624093)) (node (lf 68723839311931) (lf 9150359772062875484200) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718556701) (lf 7231763265011608305676) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224768221) (lf 8191147092427720228900) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 55528357437477) (lf 1026927929504596020) (lf 55528357437477) (lf 55528357437477)) (node (lf 4362575921) (lf 9372080992216517935150) (lf 4362575921) (lf 4362575921)) (node (lf 130307497681093) (lf 8707745985290935238668) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304224751841) (lf 129757136912476) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1646745) (lf 3342661) (lf 8707863122861712195676) (lf 1646745)) (node (lf 1433647) (lf 1144037459983581280) (lf 1433647) (lf 1433647)) (node (lf 15906480269) (lf 1112496869630050318) (lf 15906480269) (lf 15906480269)) (node (lf 7449731119) (lf 8707863079980758712334) (lf 7449731119) (lf 7449731119))) (node (node (lf 2080579607) (lf 711652313336627224) (lf 2080579607) (lf 2080579607)) (node (lf 1515671) (lf 9150422815860589019164) (lf 1515671) (lf 1515671)) (node (lf 9076798001593970114710) (lf 891820490371940420) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443547861) (lf 8117306067439661121562) (lf 16443547861) (lf 16443547861))) (node (node (lf 990878240020267148) (lf 878297596123529256) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 68723570745373) (lf 8486403086197690269736) (lf 68723570745373) (lf 68723570745373)) (node (lf 9298167940976811278492) (lf 9445399575458545303564) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 9445872513900345131196) (lf 990882084149657636) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 95119098552453) (lf 1116999922454822970) (lf 95119098552453) (lf 95119098552453)) (node (lf 1597507) (lf 9150539925943575281722) (lf 1597507) (lf 1597507)) (node (lf 7449927751) (lf 9445723834631716569100) (lf 7449927751) (lf 7449927751)) (node (lf 3383707) (lf 8707755012281399296048) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155655) (lf 3293453) (lf 1071953475720052784) (lf 155655)) (node (lf 125906229502117) (lf 954868683447631936) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728707) (lf 9150593972437638709312) (lf 1728707) (lf 1728707)) (node (lf 131407143297191) (lf 9445795892225754628108) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 106507) (lf 3195211) (lf 8781713150650979549278) (lf 106507)) (node (lf 131404458762415) (lf 1117018065000661092) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449747535) (lf 999897533097164814) (lf 7449747535) (lf 7449747535)) (node (lf 1144045712696983758) (lf 84672327663636) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 14429659287) (lf 878307490654584856) (lf 14429659287) (lf 14429659287)) (node (lf 1564839) (lf 9298023790048298139676) (lf 1564839) (lf 1564839)) (node (lf 15101255881) (lf 990899682174271556) (lf 15101255881) (lf 15101255881)) (node (lf 1040503) (lf 103364428267546) (lf 1040503) (lf 1040503))) (node (node (lf 1302559) (lf 878307491728326696) (lf 1302559) (lf 1302559)) (node (lf 106115557187741) (lf 8486457129393218813992) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332690001951) (lf 7231817308207136849932) (lf 53332690001951) (lf 53332690001951)) (node (lf 2089087) (lf 8707854084876131860516) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335435) (lf 3326235) (lf 8117459212916736180292) (lf 1335435)) (node (lf 15503515811) (lf 963880284506996808) (lf 15503515811) (lf 15503515811)) (node (lf 56630687899719) (lf 9371972920119112007752) (lf 56630687899719) (lf 56630687899719)) (node (lf 991333) (lf 90169483231246) (lf 991333) (lf 991333))) (node (node (lf 9961593105864873598986) (lf 3195229) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3288703017) (lf 8264843990133075312664) (lf 3288703017) (lf 3288703017)) (node (lf 5839167571) (lf 1062947928283119636) (lf 5839167571) (lf 5839167571)) (node (lf 1056877) (lf 107762072190996) (lf 1056877) (lf 1056877))) (node (node (lf 1269787) (lf 878294296783290396) (lf 1269787) (lf 1269787)) (node (lf 8120639513) (lf 9150611967044938924060) (lf 8120639513) (lf 8120639513)) (node (lf 1117015867253227720) (lf 1062958375723958342) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 8523833451) (lf 8707709964190497603610) (lf 8523833451) (lf 8523833451))) (node (node (lf 999903581552459926) (lf 878304193461829676) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139100905906333) (lf 7379508371979579588652) (lf 139100905906333) (lf 139100905906333)) (node (lf 53332690051153) (lf 8781388846397831544844) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445881518900173848766) (lf 140749300564016) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1613957) (lf 3375413) (lf 9445732872617296904260) (lf 1613957)) (node (lf 1417261) (lf 1008922877850550356) (lf 1417261) (lf 1417261)) (node (lf 13490512069) (lf 1112467182681440268) (lf 13490512069) (lf 13490512069)) (node (lf 16846266603) (lf 7231916388498450808846) (lf 16846266603) (lf 16846266603))) (node (node (lf 14161207443) (lf 3391859) (lf 14161207443) (lf 14161207443)) (node (lf 1482931) (lf 8264898035527627112476) (lf 1482931) (lf 1482931)) (node (lf 12544308434414017740820) (lf 1112497970618089508) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007219) (lf 8707709960891962720276) (lf 2007219) (lf 2007219))) (node (node (lf 15944730714125) (lf 1026906486276390940) (lf 15944730714125) (lf 15944730714125)) (node (lf 138001528627387) (lf 9371783745845017919518) (lf 138001528627387) (lf 138001528627387)) (node (lf 16846151899) (lf 1112518865097424988) (lf 16846151899) (lf 16846151899)) (node (lf 70926889492541) (lf 107763145932836) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1297089473536032792) (lf 1135014320159031342) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 12953575611) (lf 9371954890327439704108) (lf 12953575611) (lf 12953575611)) (node (lf 15369789603) (lf 8191147079233580695564) (lf 15369789603) (lf 15369789603)) (node (lf 70926889394241) (lf 120959567364166) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 10134610055) (lf 3350935) (lf 9445804931310846591046) (lf 10134610055)) (node (lf 130304812916909) (lf 1135024763170685014) (lf 130304812916909) (lf 130304812916909)) (node (lf 1794243) (lf 999897532962947084) (lf 1794243) (lf 1794243)) (node (lf 1135037413930598572) (lf 891790796914212878) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 117110136283283) (lf 3473789) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702859460773) (lf 7379481341585722294300) (lf 134702859460773) (lf 134702859460773)) (node (lf 1761367) (lf 17180917879) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 8707854076080038838292) (lf 8389566549) (lf 8389566549))) (node (node (lf 86322065875085) (lf 963877533244899358) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570860077) (lf 9297942731852075089960) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103322218715) (lf 8781289767206029213708) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224719085) (lf 7305793448880598712356) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88255274378863047984037892) (lf 1135006071473012788) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197744829) (lf 9298023803242437673012) (lf 141300197744829) (lf 141300197744829)) (node (lf 130307497435301) (lf 8191246158425383026700) (lf 130307497435301) (lf 130307497435301)) (node (lf 1157564759124410560) (lf 130857722298476) (lf 1157564759124410560) (lf 1157564759124410560))))) (node (node (node (node (lf 548883) (lf 3244303) (lf 8707863098672456384560) (lf 548883)) (node (lf 8412490009117514285188) (lf 1008911878976176192) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953940565910847266882) (lf 9372062987713613070400) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1108016365720617126) (lf 81373390077966) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1171595) (lf 3244369) (lf 1171595) (lf 1171595)) (node (lf 855780697969049742) (lf 1144039662764933220) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5302181903) (lf 1112518859862933518) (lf 5302181903) (lf 5302181903)) (node (lf 1144045712428351662) (lf 8117261028144852451348) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14429708439) (lf 1008889888743620632) (lf 14429708439) (lf 14429708439)) (node (lf 2023591) (lf 8412616103305648078876) (lf 2023591) (lf 2023591)) (node (lf 14430052505) (lf 1071964475467087940) (lf 14430052505) (lf 14430052505)) (node (lf 2089207) (lf 129752707727386) (lf 2089207) (lf 2089207))) (node (node (lf 4228112399) (lf 1008898684836642856) (lf 4228112399) (lf 4228112399)) (node (lf 103916399599773) (lf 9150593959243499175976) (lf 103916399599773) (lf 103916399599773)) (node (lf 105784551419033653416149022) (lf 8191048000041778364428) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304358985967) (lf 9445732855025110859812) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1597603) (lf 3293473) (lf 9445624786226239815748) (lf 1597603)) (node (lf 8486285992611741450374) (lf 1026930679290298440) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821735768159698950) (lf 9372081006510169096264) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8120999977) (lf 8117306060842591354894) (lf 8120999977) (lf 8120999977))) (node (node (lf 1171597) (lf 3162463) (lf 1171597) (lf 1171597)) (node (lf 106114751783081) (lf 9298023787849274884120) (lf 106114751783081) (lf 106114751783081)) (node (lf 14295916691) (lf 846775146571595802) (lf 14295916691) (lf 14295916691)) (node (lf 8657936433) (lf 122055723565076) (lf 8657936433) (lf 8657936433))) (node (node (lf 120407194837147) (lf 878300893853155356) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622837) (lf 9372062967922403770396) (lf 16711622837) (lf 16711622837)) (node (lf 1117015867253129368) (lf 120958292295760) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16980599003) (lf 9445615755937240875034) (lf 16980599003) (lf 16980599003))) (node (node (lf 4362330141) (lf 1026915282369413164) (lf 4362330141) (lf 4362330141)) (node (lf 9298023808194401632412) (lf 9150422824656682041388) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8657838175) (lf 107761535320076) (lf 8657838175) (lf 8657838175)) (node (lf 8658083965) (lf 122058407919676) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 11074183301) (lf 3522869) (lf 990900775847329862) (lf 11074183301)) (node (lf 33538393350157) (lf 1117009265149542484) (lf 33538393350157) (lf 33538393350157)) (node (lf 745551) (lf 1112473779751305228) (lf 745551) (lf 745551)) (node (lf 8389501035) (lf 8707655914397899292686) (lf 8389501035) (lf 8389501035))) (node (node (lf 29139004497941) (lf 3408249) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 9297915703657241051164) (lf 1482805) (lf 1482805)) (node (lf 14295916693) (lf 13154803780) (lf 14295916693) (lf 14295916693)) (node (lf 2056419) (lf 8191237155624174780436) (lf 2056419) (lf 2056419))) (node (node (lf 51129237069837) (lf 1116978478823964700) (lf 51129237069837) (lf 51129237069837)) (node (lf 9224227824150620029082) (lf 9298113863140357341214) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675162) (lf 1112519964743286878) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419804) (lf 122056797306916) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 11208532131) (lf 878307492533633076) (lf 11208532131) (lf 11208532131)) (node (lf 12819325103) (lf 9372062976718496792620) (lf 12819325103) (lf 12819325103)) (node (lf 8634112179769926238370) (lf 7305757406889440149516) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 116061638510497148659564608) (lf 140750776959046) (lf 116061638510497148659564608) (lf 116061638510497148659564608)))) (node (node (node (lf 13356032135) (lf 3522881) (lf 1153042459476590672) (lf 13356032135)) (node (lf 130303739076749) (lf 1026943873429831776) (lf 130303739076749) (lf 130303739076749)) (node (lf 1925259) (lf 1153019920293822476) (lf 1925259) (lf 1925259)) (node (lf 1135037413527748780) (lf 1062927584633421838) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 117110136348821) (lf 3408255) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424759956) (lf 7084360458003596869660) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104419007622332438) (lf 1062946276330856496) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980582645) (lf 8781650059574266019860) (lf 16980582645) (lf 16980582645))) (node (node (lf 121506572230797) (lf 1026927928028200990) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311925) (lf 7822257249148155150376) (lf 68723839311925) (lf 68723839311925)) (node (lf 123709890928797) (lf 6493920523659648335884) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224653501) (lf 8707745998485074772004) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 95119098552483) (lf 878307492936286266) (lf 95119098552483) (lf 95119098552483)) (node (lf 141300197695665) (lf 9298059832039456702516) (lf 141300197695665) (lf 141300197695665)) (node (lf 1062975421309026468) (lf 999876089399083020) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 1157563659344150720) (lf 8117450194722365145136) (lf 1157563659344150720) (lf 1157563659344150720))))) (node (node (node (node (lf 1204357) (lf 3227925) (lf 7305793462074738245692) (lf 1204357)) (node (lf 1368103) (lf 1035935129564659776) (lf 1368103) (lf 1368103)) (node (lf 11953940565910645915652) (lf 9298113886230101524552) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6913040457) (lf 8707529813608332689422) (lf 6913040457) (lf 6913040457))) (node (node (lf 1206988890263601156) (lf 3391829) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 8781505959783715618958) (lf 1144040762276560998) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14966972615) (lf 1112473780288176148) (lf 14966972615) (lf 14966972615)) (node (lf 7449976913) (lf 7231862348601457147924) (lf 7449976913) (lf 7449976913))) (node (node (lf 3825410069) (lf 1035935126880305176) (lf 3825410069) (lf 3825410069)) (node (lf 3825639465) (lf 9371846795140289593372) (lf 3825639465) (lf 3825639465)) (node (lf 15101239449) (lf 108857020432435) (lf 15101239449) (lf 15101239449)) (node (lf 17249018101) (lf 7305703371390492999706) (lf 17249018101) (lf 17249018101))) (node (node (lf 87421577519247) (lf 1035935127954047016) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557138589) (lf 9150620980841263448104) (lf 106115557138589) (lf 106115557138589)) (node (lf 140202699579551) (lf 90169349013516) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304358887615) (lf 103365904662576) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 2483134469) (lf 3227941) (lf 1071964470836330564) (lf 2483134469)) (node (lf 97318121824421) (lf 1135017066589290568) (lf 97318121824421) (lf 97318121824421)) (node (lf 8486430125394151096454) (lf 9372081013107238862932) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 598057) (lf 96766553096206) (lf 598057) (lf 598057))) (node (node (lf 11812323468) (lf 3342687) (lf 11812323468) (lf 11812323468)) (node (lf 11879686313) (lf 8412426952121298173980) (lf 11879686313) (lf 11879686313)) (node (lf 8043744303020015894674) (lf 135800021450778) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 663601) (lf 7305703368091958116372) (lf 663601) (lf 663601))) (node (node (lf 8043618172539944263818) (lf 878307490923020316) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12416524441) (lf 9150341752166807830558) (lf 12416524441) (lf 12416524441)) (node (lf 6241869907) (lf 129749620490291) (lf 6241869907) (lf 6241869907)) (node (lf 17114816699) (lf 1062934181703188506) (lf 17114816699) (lf 17114816699))) (node (node (lf 6510092319) (lf 1135014320024813612) (lf 6510092319) (lf 6510092319)) (node (lf 4362592303) (lf 8265006130714777223212) (lf 4362592303) (lf 4362592303)) (node (lf 15101321437) (lf 122055186694156) (lf 15101321437) (lf 15101321437)) (node (lf 70927023808577) (lf 108864805060676) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1543626759) (lf 3506487) (lf 1153030364848586822) (lf 1543626759)) (node (lf 59927477723149) (lf 1144030862913814612) (lf 59927477723149) (lf 59927477723149)) (node (lf 1679555) (lf 1112492471449255948) (lf 1679555) (lf 1679555)) (node (lf 8389500973) (lf 8191201123528620867598) (lf 8389500973) (lf 8389500973))) (node (node (lf 83417800140907063963435012) (lf 3506553) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 64324987297813) (lf 7084324429206577840156) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443482325) (lf 1466448) (lf 16443482325) (lf 16443482325)) (node (lf 1859763) (lf 8781541973183208931348) (lf 1859763) (lf 1859763))) (node (node (lf 6241361941) (lf 1135014318951071772) (lf 6241361941) (lf 6241361941)) (node (lf 35738222026805) (lf 6862963506918730334248) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725987057749) (lf 6051171644292049518604) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852565098911132447113276) (lf 7231916400593078714404) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 29139809902627) (lf 1008905281906409524) (lf 29139809902627) (lf 29139809902627)) (node (lf 17114325167) (lf 9150539919346505515054) (lf 17114325167) (lf 17114325167)) (node (lf 7315693605) (lf 882782498147827724) (lf 7315693605) (lf 7315693605)) (node (lf 141304358969569) (lf 15972810832) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 11342651527) (lf 3227973) (lf 1071986461069115472) (lf 11342651527)) (node (lf 1062946280693858444) (lf 1135030260728823904) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 13758931085) (lf 806234502782550030) (lf 13758931085) (lf 13758931085)) (node (lf 8523735143) (lf 8707854072781503954958) (lf 8523735143) (lf 8523735143))) (node (node (lf 7822230218758660702340) (lf 3178881) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515699) (lf 7084387479601361141788) (lf 1515699) (lf 1515699)) (node (lf 14967038151) (lf 1112496872717058108) (lf 14967038151) (lf 14967038151)) (node (lf 16980549861) (lf 6936714446720102334490) (lf 16980549861) (lf 16980549861))) (node (node (lf 121508719730837) (lf 1144001176099864606) (lf 121508719730837) (lf 121508719730837)) (node (lf 33538661785629) (lf 9298023796645367906344) (lf 33538661785629) (lf 33538661785629)) (node (lf 9298167940976811344076) (lf 8117234002149041668108) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 139104664395965) (lf 8117459195324550135844) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 125905692565667) (lf 1026922978950807610) (lf 125905692565667) (lf 125905692565667)) (node (lf 1153027620231151792) (lf 9150485882748046737466) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892455) (lf 8191345237617185357836) (lf 1892455) (lf 1892455)) (node (lf 3449251) (lf 891809488611885104) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204359) (lf 3490073) (lf 8781541995173441486908) (lf 1204359)) (node (lf 11745435815) (lf 1135014321366990912) (lf 11745435815) (lf 11745435815)) (node (lf 8412634141899923931268) (lf 9298167929425630068808) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843817) (lf 6936669404126758780942) (lf 843817) (lf 843817))) (node (node (lf 7527046286980775231620) (lf 3424599) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719405) (lf 1144050657881211000) (lf 3288719405) (lf 3288719405)) (node (lf 14966972559) (lf 135799618797588) (lf 14966972559) (lf 14966972559)) (node (lf 909361) (lf 8707601874500905631764) (lf 909361) (lf 909361))) (node (node (lf 12416393365) (lf 1135014318682636312) (lf 12416393365) (lf 12416393365)) (node (lf 4362543129) (lf 9371909845535072895004) (lf 4362543129) (lf 4362543129)) (node (lf 16711950537) (lf 990900781685899334) (lf 16711950537) (lf 16711950537)) (node (lf 2056315) (lf 8707655920994969059354) (lf 2056315) (lf 2056315))) (node (node (lf 122606218043535) (lf 1135014319756378152) (lf 122606218043535) (lf 122606218043535)) (node (lf 139101174472861) (lf 9372080988917983051816) (lf 139101174472861) (lf 139101174472861)) (node (lf 9371954918371161129118) (lf 738667310071709708) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 140203773386943) (lf 120958090969136) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 4630814725) (lf 3408175) (lf 8781641078763290329156) (lf 4630814725)) (node (lf 11879653541) (lf 1144024264971190339) (lf 11879653541) (lf 11879653541)) (node (lf 44535120453701) (lf 9298276032309361573990) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742819) (lf 120955809267726) (lf 7315742819) (lf 7315742819))) (node (node (lf 10134659219) (lf 3309933) (lf 10134659219) (lf 10134659219)) (node (lf 434227) (lf 6862945485923151052828) (lf 434227) (lf 434227)) (node (lf 51132995510293) (lf 12013830180) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023669) (lf 8707655917696434176020) (lf 2023669) (lf 2023669))) (node (node (lf 1946378261) (lf 954870333855924252) (lf 1946378261) (lf 1946378261)) (node (lf 1531963) (lf 9371720695450234617886) (lf 1531963) (lf 1531963)) (node (lf 14832853203) (lf 140749501890640) (lf 14832853203) (lf 14832853203)) (node (lf 2072701) (lf 8707854079378573721626) (lf 2072701) (lf 2072701))) (node (node (lf 6510092313) (lf 1026916381881040942) (lf 6510092313) (lf 6510092313)) (node (lf 4228341791) (lf 9150485875051465343020) (lf 4228341791) (lf 4228341791)) (node (lf 140752589668572) (lf 7231916387398939181068) (lf 140752589668572) (lf 140752589668572)) (node (lf 8658067577) (lf 129755526299716) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1171591) (lf 3473723) (lf 9445723866517553774662) (lf 1171591)) (node (lf 103915728511141) (lf 1026938372113596502) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695939) (lf 98415686582284) (lf 1695939) (lf 1695939)) (node (lf 139104127590573) (lf 8191237152325639897102) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 83418980840616371454885892) (lf 3375485) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103916265447589) (lf 8264916049926136627228) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443416725) (lf 14899634270) (lf 16443416725) (lf 16443416725)) (node (lf 8389599349) (lf 1062930883168305172) (lf 8389599349) (lf 8389599349))) (node (node (lf 33537050976269) (lf 864777999202385950) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064504365) (lf 9297933724652820332584) (lf 33539064504365) (lf 33539064504365)) (node (lf 12839366271999406669852) (lf 639588118269378572) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224768189) (lf 8707655926492527198244) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 55528894308389) (lf 1035926879670681652) (lf 55528894308389) (lf 55528894308389)) (node (lf 8657575997) (lf 7084387492795500675124) (lf 8657575997) (lf 8657575997)) (node (lf 130307497681061) (lf 8781532961585907662860) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304224751809) (lf 130856648556636) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1646761) (lf 3162439) (lf 8781650099156684619868) (lf 1646761)) (node (lf 34637904994319) (lf 1144037463741677664) (lf 34637904994319) (lf 34637904994319)) (node (lf 1062970472097415308) (lf 891811142040076302) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 69826438324271) (lf 8781713106670514438158) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5838675991) (lf 756688309610414104) (lf 5838675991) (lf 5838675991)) (node (lf 2023609) (lf 9297996768450533867548) (lf 2023609) (lf 2023609)) (node (lf 15101255893) (lf 1112497972765573188) (lf 15101255893) (lf 15101255893)) (node (lf 16443547829) (lf 8191093043734633545754) (lf 16443547829) (lf 16443547829))) (node (node (lf 990895282651873428) (lf 810740301231980584) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 95509714830349899919687708) (lf 9150485872852442087464) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 9298154428528259072156) (lf 6051225687487578062860) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 9445872513900345000124) (lf 999889283538616356) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 125905692598437) (lf 1135014320964337722) (lf 125905692598437) (lf 125905692598437)) (node (lf 565315) (lf 9298113878533520130106) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 8707863078881247084556) (lf 7449927719) (lf 7449927719)) (node (lf 3178765) (lf 8781541988576371720240) (lf 3178765) (lf 3178765)))))))
set_option maxRecDepth 524288 in
private def p32930 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a644f980f701f214840c0839f21f927ce048808d02fa253c06a89f313bd28764f18a4f0dda0afc048808d004a005450e817d0302033407b83550a42143c16d8a7314c621342ab84a70ff222642624a1d949e278c0128015129e03e406a855d13bd275e0e189d190022374415491d93320b744b2490d9d12053c762481d85ba02440468a1d129e20740be881d05ba28744a789d114662434048808d02f6275c1d283970a4216dc54c8a1912321ecc54e8a450122023c1ec81a8903b0b7450e894f13a228cc4868a4f1332033407489190646296c2a88177123a141c2b98a631532129c07f86e7098a225c3fac7f5103a046248eca73123a43c60df8a18923b29cc19483f50796247252dc2dd143a253c0748a5b123129de37d877e94b702440468181074a0e5c54c8a190f661f1c54e8a730b7e1654522c1b312e121be3fd886e943b24340128015027a287451bc12101e5287609e82dd13a228cc4868a4f08da11740468a1d0af215fc290891901a228dc0a086b31ae928de048808d1ad606e40ac8a1907323a2250ec2dd13a228cc4868a4f012202344f989df1403054c09f8d8c93bf024404689de93e70244046855914e6148448c80d113cf43dc87c49dfa1ee3a3a4ebc46d08ba0244046817d02f60e942bb49d18c6e26624e6c5c30bd52436486899905ba144c4b2c637146524760da8970921b0b745398701058e1f0c3dc90fd15322a7419483990e560bbc26c877e85bb0b744868999123a1d044eb870d12ca1c7419a87cd1399259637787c313cd24763a084e708ca00a400e851f086a274431289df0f7a18c44ed47bd8e1a1bc488682fb0e391d0638686f5065e1c7216ec01d002a443c01382cf002a1c343de871d0de2084437986ef0dba2664486874105ba1f0c52942dd9332243438687bd0e3a1b7437886ef0de6009c167801504221d044f986c105ba1f0c54442dd88ba11b42bb84e70e1a18c416e8525146e1ec451e83cd14010b760ef8317059e009400a80f705ba1f0c48e42dd857e1c2c07f80d305ba3a6c42385a90ffa25923a0c45d08da15dc014801508460c5c16782bf0e1600945228a6d14ee129c0ef86311452149407b890f01a60b7474d8e97108e1d042e988c493e70c5c15f89f3143a29145368a7703be0dbc16c88490fea20743188a290a4a43c407f80d3023128764f987c7151206fc87885250c6228da503c8e3103927ce22e846d0aee00a400a8423059e00945038a0f142628740ef85571ed61034501852501ee43c40698e9a918b1ff446286bc92cb226c84e4921a1ce206a3dec90d09ce11b452d85190a3e0cec19a82fd05f2266418b870d08ca0244047911312ca43c448787bd12421cac88087a492cb0be418b896501fe0afc3858091094e1bb40698119103620743fe87f51136212444b909d05b613141aa83570b521e0c4f951138e16281c5078905094e1bb406980ff0232206c40e87fd0fea226c44b909d0b521312888c1bf14d944362e1860ca21721ac533c8e31091282e39b87a492cb0bf417c8091011e06cc0d1896490a31ff442882f4921b1c3400e801514161c7419d910d0e1a282c38e833b066a299c286890c94cf1c34505871d14b70cec00e80150105282e00a801d14161434288808294171bbc53391110f86296a486ca0b121a06fc52d4999a2162662888c01d002a443a885c01d002a442c4c7910f8a46443628f8082a2171c343e687c3130a267419a91078dde1c72866c3cd0e56280686687a4937302444ac89771372441c5005109873e0602883c12906ca3c1a882c72b0db5433623684650122023c0148027003a00542cd90cd0345440e37f82f0a203068c2cd50ff8e561dec133877ea1fb28643e68a72a1f7044c18950f982b635aa87bc141028a35da76bc4271dad207e3fc881ea1eb0b2438787370db543ce16382ec85e30b1c17850f1921e24743e38904a1df048404150ed9e863e8c12a8daaa1d70ef4392834185820d02874c08f011a02da873c8ed11350a5639587a285270a4c1838294a1cb073c11750e390f2206646088188f0b150c09a47818f0a1b043c050e185921cc41a84b6986420c6c5b450df8d9e17b23c1c2c9069517d637c87828bdf1c4411385cb0c150fee2f786c30be90fde1fd82f907ed437637e85eaa1b71f6c1e687a4a1b30fbc1f48312a1af13dc21a4877919621da86ac30707e542560269094886f101421b50d3953a29cc3de8a18a1a323cc421c8c31085433e111860ea19b0414081859b08da00c2865c22b0b86182a3f9c09710061fcc43b8412a1930ca41fa50c7900a431646088a8a187089c112868aa183190c238487b90f620e645a8838a17f151436d50bd8a9211c285dc231214b00dc8528096a1731d3432d4097810e025a052c089014942de01f82330bb6079a85ac33307f142ce35e889d2163238c463487f91b621fa857c05b01491f4e1ec872b0fa542b63ff880b91b6202a855c8db104142a641188dd1019429e45f88b5100d42960f390a3900620de4658836a143155c3738752a13f0ed416083590681427625384ec8fa71c3c2ca87d30f49426e24e868ea1331c441118312a12f1284056420383e6080c018509588ee107a849c70f0d0a08ac30850918c2618ac5cb508f8446182a846c09d0309422e18a835707c507f60f781fd00612aae18a831f1555) (ReplayFast.packedGroup 6 0xcdc198850f130a11bc232845d012200a4012801d002a277c48c82c70df60e644d0881f21c20bb407981fb0a42142c334843507ee0fd43be823706160f2c367860d13721ed450e4919930a2354048808f004a005407c89190b6e06944ac87b5133a382c4bb49598122023c0d28a4f13c625c406a8e0a9233009400a898501f2259446ac94f0f6a256240fc6f706620b1c1cc820105d90cde40f850f0352277c50c87b514420cdc37b8627142520ee08084a709dd0cde3e9895f0e561c3c4ef8a1910760be419b87a5120a16dc52d863311ae144c501483b93be286441d8633140520ee2898521120a20ec2db88d714b520ee2898029004a11b428384b70a421cac387846f08ba1e944ae8301060e1b6c2e18a290ae6235240fc50f03521f2c40f870f0e56263c4d985130a42246441d87a507b2291241dc091011a16dc46b883a94531cac3bf8a290ef526ce387898f143a088c4d94a298cd209b487f824493672874519870f08ca00a400e89b312e228a421a850b03662462514d10d0c522a1250eca330c3a2a4241dc96510752576395870f08de11944ae483b82fa253a40fc7bb0f9606a44ef8a9c8a1f06a428789df103d143e0d4833114ae1bdc32c850f073e29f450e883b1451287637b8399073e11bc232808f0052009400e80150e1e1cac1e687a5052a355434582230b86443486b84f7088e28742f580f10ef225926aac21f055e0a3a53ec9430f92253a52bc50f03520e7400a8399004e084c1988a5705760912539c70d220d295e2378465060e0c3c10f82230d160a5441d910714532a743dc8a7293d713dc2cd49e789961b6a287c1a90a1e277e386898f8672441a4aec7a51d1221261eb868a903f43f43e587c9141d143e0d4850f14e61ee440f8a9c8a1f06a441d87cb0f92143c507481f8a1e43f238ec70d06721c7232cc70d0e39143e19883cd05760fca0d4c1a90f92279c4ae88490352263c32c881f143a143c31c8a288cb306a44ae8658933b27ac06a8a569333058c6c647c192861f044aa496594fa277a4aec84903520244046895d024205f42b9899c909f0f4c4cc47fb8ff6213a16dc2bf05b525764248521035225744b2892492bb35544248521035204844ae4e898e1e1cac3d0495d8122023c4ef85b7034a382c4ae863912c1382e048808d1c1635e40a08e909c17024404781910316382a6c4c8e3112d35564248d891aaa24926c4c8490a4206a46aa89649b0f1f2c49a4d55827e02440478a7d0b6e069428b801508ba00a4290841d0a16119400e8435011a054c6c78d551b12362c6c38191087e258253ec091011a29f23fcc7f9023129f60a9813f02ae3632531c5a30b7d26162b9898493430b1c1cc83290df60bba424ca7d10912616048808d2211259631c8938909321240d487b513411ff63fe885b068123fe388910c91af02440468025002a03cc07b83a503012356048808f034a24d448281ad12bd212642481a90e1e279c39588d50b6e15cc4d990db14c61f2c49a81ad120923560d489e7012202343e58a7d11fe26141e6896511aa0fd40c0832911ad259647f8025002a0e7c1cc896494fb18d40d44a5b812202340be8a5a94c71f2c4af4a5b835a24d24fdc29b016d279e0d4899d8f7e18d44ce49b38122023c2ca81a4933302444bfc2c90e6e0d4a4b2c0f111ad247643688d191a62342424c8490351235e492897f019e277a424c7c91091235601280150e561dfc37c86fb01ed226e37b877e909318d44c7483b8f92207e3da8a7c903b06d44af47f9903e235a179c2c705e51fde41d88c311a91fd6163832905dd19663e58a0e85bb299c46741a981220234013801513320b7440e89e3057e0c5c48e855103521fe43fa8a73109213642ba84d502f62a641aa86e90f8e28641cd83871366082c4fd81d90e4a0b6442587f711ca1d5c326865907f62a12424ca73123211b422e8091011a009400a80f70aee05ec1cf90f08feb24644f182bf0122023c0468025002a16dc2b9856f034a2a6452780f712e21ba4069817b01fa0d5416d87f510911fe60d48091011a1fe4090817a8ff324744b282dd103a278c54c86e913320c5c15f846d08ba0d5452d89b303b20b64423884d0ffa1fe444d889914c6279c2bb4a638aa2024404785b70a2e148428581a5149e28cc53189710e16129c08084ef0882130a52dc1a907360b744b28a990f8a28624b2c2dd123a06a4048808f0ae629cc4b2839f1432434c0db8971140304141ec81a292cb0b7448e81a90ae629cc40e89e3012202340bd90e1024627ec4b2835714320fd41e687b91539259616e80910352266440e89e3123a02340bd80cd0aea293c3768551062e0afc16d884d0ff2226426284a714c6143c4b249e78a3625920d4c2dd129e24744cc8091011e06a44f38a73037606c40de891912e2286408289f38796068a4f3c01d002a145c28980828353253c236845d0122023c2bc85b7034a25c40d689190a4225920d2c1a5061206a248ec2dd103a278c048808d123a27cc0be894f13be033c48c851714e6024404685b31401277e048808d13ce277a4f9c2dd133227cc4b24a1d8e1e43324f9c91d13320b7440e89e3012202340138025002a144c28d8a7301e206044f9839b1366082c0ec85b31e9927ce28990fc923b266416e881d13c60c5c048808d004a0054527891d143a)) (q (ReplayFast.packedGroup 6 0x17b2007d0ab0a7204ac007885492d317f4216495d818204d247ec47300a2138421148e3893210d2470c49b00d602b246ec73707a60d3246dc281215d234e0ca88bb1197001c051423b8476090c18948c9810e23f2463c08b1c15230e01a895c8fe70ffc3f948bd8942450a41dc70b107522ee04589688f1b125c86b441187fe104220ac3ff0829105e1ff8416881f0ffc207441387fe104a276c70b09d91c56385909c8e0b1c1438a44ef8e1613ba383c7070f191e2e383878a885f10042174429880210a2216c401085904ae045812a814f022405342d9857e0b62051c089014510ae200842a91730ed48454095810e025204cc0870131026e043809a916b0b248894871a0aa120c5034867893a43f2430c87110c1214e4698852904f219c413481390ce204a42bc8dd10ad20d646e8834914322e445048999172226241ec8c3107922be47188c6910b238c442488991c6238242ec8e310b9219645a88649107232c441485591b62152008c8db0021221e46d88ae8d7b232435e4641917a1902442c8bb0c81114e444845290af221c2294855910a114a17ac85705e9214e42a82f48fe3214c17a40118fe200428b3c091011e0692857c48f011242ba867c047083d28662018a188b4302342d04a0f878a283a14ac71105291e16048878496d30c945b450cb8e22432a84bc711219d04de0488136826702440994139812204e209dc091027510ee202843a886710142195095811e425a056c08f01591e8638787a095570c84555435385920d4a1a8c2c906a11ea638787a88f471c3c3d14135812204d225bc407096d027e046809e883b100c20e47a78e1e1e9a065c2cd01950bbe16382ee8c1b1c4430646118e221842304c7110c11423e388908e8c171c44305460f8e22183a21cc405087110d620284348b9f10242e744238806108a210c4030841107e201841e83a70b2c0e944fd8e2613f250ec403143906a63d581a89183100c84a48b3918222ca4aec087028e02ec4ae809aa2cb126423851558a824552880c473220127ae24b89eaa2c711542308578a2c3011c239840309aa113420e515f809e083a8aec06100c60c4a8adc2f510aa234c4208282a2b31d342b050b18b761fb210ac2f50d7a42c4429420d842a0064106515786520ccc07851558a7e1b6a82ad05509161234839515381ee05fa897c159225d216617a887110b14546355907890472374411514f805603da8a6c33107e1452e2cb8528a29345246c281451ba145260a0815b1e49200646e8800a28f101c23850f1812243c2454c8a9118221e28a2c7350695450e3cb828d0d1945060ac814302ba363289fc5b30ac10d3e164834ea27b13642bb513b859e03da89cc2fb052144de25586da923316dc48c48c7918e1af289ac10507aa068a899c14302ba3cca898c021041d44be0a18d8aa25b050c0aa8e8c8fe700e42ea87f2a257229c446481591ba2052894c7eb0fca0cd41f848179196205a410c82111b621ca44fc8d3113d449e10f8290869b0b241a651259042236c41450ff8f2a43fa891c5bd0af920c64338830a24311c488fc64b0c921b6a87bc08f21ed44761ee81c4a2370ca41f851198806011c226841ea0c308441718312a0ab281c82a849120a1281e243848520c1225e5038896a22f00b423851158f2a1a32889c7310699443e20486daa21b0ccc1f8510b8b521582884c33107e5441e08f83129013219c404510189aa15e2416c8c11059229e46e88a6a1ff16ec2cf50fd8a7a1e542dc859ea1f302440608784a1ef017c05650f18182152409a50db8e261c3c2d150d38e261c3c2cc50818b6a4202866c0f3072e03da705c141141602ec4ae4825918220926aac04701051dae3af876b0db52a760328449086d2a46147869094fb13740794a5b88ae117452bc2cd059600c2522c7170db5211645a88449453224c45684a5089e157a47ec03911f92886012801708fa027a50ec05108e6138420e4a0b810e00d40a98094917f22d445f45a188ee027a2cec5a108c216723d2c70f07a6282a1a5c70f0f490bb6164838b05de0bb41a5804f03ea03040184a19808e11342104a0f8e421c1c3d7867b0f15280e16380e9065a0bba4f9c091131f0b244c749e390ea22324dcc0391367025c4d0c4a5133b20244338892931f0f441a5490f879a0fca3e0c7c1129d2416147822b0d0d08de3d5823690970244047884a903b442c16d450f8122023c1e5810f03450cde2878a0f066e243a287c81d0a1e241240ec1bf10392616236809108ca023c2cf859909f227ca4bbc50b0b4525c60ad8f1a86870b04094834291db0b041a148eb91da23aa4b4c53b032a04aa4b2c30907f1257e42d809690eb237443a495d8256256685587fe91fb23f404a491989b215e247ec41110b72024433887c90970f54147830d0345207e44188cb101d1ff63fe88688efb234c425477b81a60b6a2b6c8ed10b5143e0db88fc866f06cc0df8968852b088c30642378a1e06a4237846508ba023c0148025003a005419b8985046e145437c85170ada144c27f8435052a1dec3bf87810da6207c078877c91ab0f246aa481f8662207c17681fb0cd11df64c288d50ada25923bdc98511aa009400a839901e2259214ac70f0e560f343bf877b1aaa0a541ce86690d16088c886423783520cdc1988237079a0aec1fc42378352) (ReplayFast.packedGroup 6 0x4a2e02780f501e60b1c94553098c6618dc3148b94a60f45740414b7b96f618ac31a8c2496f72dfc3138b7aa60b193c42a5303830e166a980c8cb02554bfe0a7853902554bf60b092e1218f431c2af52fba5ca10fc97cc88d10ea467a97bc4fb21314bd629a848510ad4bce2818434a5e3200c4008877111a104425284b90b4a15ea2c0c05b085915ee2bd84590b014bbe0a0825101314b8e400880b25c60252976c03925514bae02d842aa2f314e48bc52e99152158a973c4111152157a972c43f253d4b8e00080a2a5c300d40b08094a5bf053c96ec039012919461ff8039097e058404a87ff1006201442a8877218a194420b466f8896020c28884348ccf199c22d866ea5b7087c122472f8a9204da112c03114ae0894189472d8e5a1cbc238521f80a2111c90f52d9815206aa96bc3c50f154b5621f84a4a5a7100c2398470a5a31ca447652cf8dce15743a952cd872e0fd2965c7210f151dee373831f06de1dea48ec3a514051ede37087b7123a1c12964c6fb14054b1e9638b7f16fa18545bd52c7a58e18bc3118c22a58f30a430c8c24a58b190c33552c38e560d2a885c53522154b0629e849d08e14afe01b8255012d4af60008094a1371e5484d426184c2027a95dc15b25324a7a94ec5bd25394ae631d873f0cd54ade25b91d8a4bf497c4ae52b588d619a248ec91d07c54ace2dc917aa56301240ba809ea55f132c26b91d8a55b1524955c16712b94aa60ad8094a2f712748bd52a7829e4a9629c855ea547204c44952a18312028a94fc5b109494a763b68576a537220c4475299933a0252895d12b0ac94a5e24f859aa52b479436d5121880a4482949c80b24f54a4600f8082a51f15240d5528d8c861a32878c19d21e149de37f927683fb090411c81fd251702fc1895289a392163a943c731069d4a1608a80f6a50711dc8bf528190ea104a93fc5c30db549f62a3854524b149ee02d848f014549e627d8434923314f40ba8918a4ef081c879527589ba494a939c58f09ce10d2890c499224149c614080a6a3f304e48fc8134a4df0194202844b0f1949b625f919f24d722a48c45269850242bc407888312d1499e3a285b30ac949961868290a4c713dc305843aa4c302ec91843d38e6e0f4c3d1525f87a204e28cfc03d233d48560c885ab242949762a6854b24b1496e324918aa4b317742f186daa4af462490588131159495626a9253888e1072928c2270b96074a47ec04309c223f407980f90dfe047c879524f8b6e15da926c5330abd48ee16781e2a31b011c2018475219e10742ee918d2476462a925c125023a0c4a924c539246216ac8559112a48f17948ec5245896e1b6a921c32d05dd49068ee809aa47f0a2c1468312a47b13448ec419f833e068418951898b56462291dc54d08e148e60b59237818204e291ac1f9006148ce0c5853b118d48c60c5922f8a7604aa916c5bd0aed48ae0338069062547d623a91f4a453014c22c854d0a9641542115227a3b211c2912c4a709da13146c4889ca44711d48bf522180a2487e23a84dd083948762dd87a289a7134c82a51778a7206248bb812aa43700841085219a23e42f28f6c40523d9485e0c881c2a42b482c0e19213905a2042877c04321dd48460228083047e02da907c06f0625482e249920aa41b02ec06c520b8322028a904c0c1146f010c26c8a36a40f0f441a6520589e212da901c153088247ca900c05b091e06240a091ff814642b404a51fd88f21dcc271857ea3f7190c85ec091217947e61e888b4a3ef470c36d51f58bce46d28f9c0390baa47c68ee8094a3df11f4137804b013d47b63219164a3d7216c70551e98496025a461c1951185479e2498195014d07c604880c101e207c401851e581e21c0407951e38072092c8f0c5db23bf025c8eec85b0825476e4068801012d476632386450db5475e23c8668a3ab1c0487951d38416083c2f282ee81bb00ac05c820b059e03728e8c42d04fa17dc34551cfa2aa1b6c3238470a39b18b456651cb8ba2104a8e4c8571161471e201847508e146062469180a38b13cc25b4a7d80a229f28d1c475234546c624991b0a387030c25b51c18056083a8afd15f05dd03ee216881f215d03d607d801701e946fe00490a4a37311e42f285df237146f62a586daa37711e433291478ee61d848aa91470db546e68aa857d0af21d844f351b7879e22d28dac64304c619a28d9c161097e23228d8c195014546be19c8244a35b11048d051ab8ece1b6a8d4c479234f1db433251a588ea11248d1c5e7219d46862ed8412a33f12fc208519d901a200404c519b8f1e462a8ccc7ff0135465e02985e7084546563e8877e92d312344b4519388aa118c334519189ba108a41bc8371006026a8c7c6430cd1114e4128452a31b191c322918b899a136c36d51898a6a157a8c3c87d230b202404a51838ffe02528c0c5db0882104c2fe887310fe10b28bfc04709ba45ba8bec6f90efd20864109178a2f71e542cc51798176052c0955177904a20440515175817604aa8b9c6fd09c9194632885629043208470550bd893a42f28b8c6fd0bd945be226841ca2db00ec0f680df0ba212e4211516b80ca00c28b4c5d103cd450e08a80d8a22722942af50fd84320a0a47ac86111e9435e0b080350135427625c80f2a11711442b050558bc217a436d4e0b897e105a503c6f10b86))) (q (q (ReplayFast.packedGroup 6 0x1eac046808f0f610216546801d14260eec00a87ab011a023c04283370d021eb40eb87b193f60f8a3d6c321063e2a142918912866f0dcc19b89ae8d0329b4042801d142606fc1bac07b12250cde1aa836f2736276a150c015003a1cfc3f48a6d151a284c1dd87ab054229241ba83e3036e0cda1baca8d003a284c1dd8721002a1eac434886b11d622249df90a10b120cde1aa835d12da27cc4fb42a188da1194281851d0b320cda042c99306ea251c00e8a1305420c7454683bb0e7e00543d5808506aa1a021bac01d14260a8418e8a8d077600543d583750d030f8c0ebc86911d6283a042c46d08ba0244046818102f616f489e401d810a00744df408587920acc2378465011e2414149401d951a1cfc237845d08ca09f41e2868d0cca19ec50788f31086007487482b5135e195c7f3401d93260a8c87e401588de005400e8465004a023c04281a9046e2a240eb8a8d0f661eb43d88a13150a29b446a83310e82148c28f85150a1226fc4ed8659122628b452480f714be10d436180d3052a2a0434886811dad075e04281a903ae0cc41e683f9010a06a415d81d7810a08dc54487c5142502f69ca89f6810b3ad44d788f901220234042808f19ca339c6de8e451e264f2c7aa8037279a276c9e2809b0ffe3fa414d82b705720ab44c98a13137e0c5c0eb885304320edc1f1886d00b202f27f4d3cd278a251c4ed93cb1d6a26bc0468fe904ee0d541cd838f074e193450989f715120ed437487250ea24c541a053cd81223c4c0468dbd1d6a26bc9e68fe9074205044a353cd9d6a26bc15b93cca7973ad44d790e904be3ed49e5939b279b264c31a874115094f2e013801513b6084442982b514254f160488f13011a05046de4fe99f4e3ed41fb83dd14253ad6237845d012202340138015048e36f478993cb1eaa084c9e28fa7049e09447da8fe905ca3ad433653c5848e4f2c9e28f54a79702346de824708de117412a86691fd13ad61d28eb5028e251a425c84b12d9214e1ab8852a7931ba416d53bb874e15cc048808d0302251c1ad914890a70dbc4fb93bb151102f642980bd002144d6048808f22694f1e12a8f4a86371b8c18d53c5804e00549e1c23f041d4f0647592caa72b02449ca53bf8f661c8438353bd879e1a329ddc091072243829dcc8eb0f154ede44488cea147428c0f553b58ec24d92287c091011e069423684650a1e1f843ea8598a7671dc42be53b188da1174048808d02f606040778576a75f1ca438353ad86561bfc10082f0a75717448f853a98e521624383539da73a04aa02cc05700b2214a9d3c3cb07e90cde8b38336a74b0cbc17753a3865e1bd487953a1891e47429cfc46f08ba098c3354d879b0e253a9cec44f01454e6e237845d011a0cac0fd827b21e61bfc37d8664a7331c0407787f4a72f1dbc3355395879e1e0a4aac7790cd524f649e85590ab6294a49ec93d0aae2552487c3350fb2243a9c9c00302554e46378871ca6df4dbc2c7538f902622da9c6c39b07ed4e2e0ad8098a713011416f824104154e1e0bc826aa70b05bc04f51e9806e47a29bec76926f91dde3bb86daa70701ac018538189f6181c189426b809609aa9bfc6db223e1024960426b84d6027a9bec75d0db54dee02d8968a6f311a4018537780ae06340514a038dea280a898c01322614dd601085ef086d4dce0328436a6e3170c304536f916e204c051536d82ba44729b5c2e5041543c60b490f0a6d308e40e7820aa6cf02fc08d80f6a6cb17942ef86daa56b116495a5363808e1082160c2c1077e21629b0c4a100d6180c21b5117812215341a49116a5d7123c975535f8bca177c8aa535d8c8611e4960914508e1474602d880b10fe4744052535b841e08340e882e70db54c0e29c8145025545be020847722dd45660ae85ab0a6a4562939c535110e202c2d5920b0322015493952eb90fe202c02d92eb0146139c981535982b646162b0918511591e3620284470f1925664ac8094a6af10143c653558ede199a9a9d0c701314d4629e929d88f24a72907c1010e2913262ab86e709910c6e18d870480db01b4907534f88ee10729a6c1c713a2282a884c2bb22114d2e0a688d2a693013421153478056006407b514f809e453c1095345894e13129a1c3cb0665224644884a49343268404a5165880a45929a0c14125b94cfe035849b08690cce19983f4a22f445c09c521b8026486a99ec2b907ed481e09c920702694cee0158210a673011c2115337891e4baa99ac48909494cce129809aa66305dc07a53138dc21c125d2c47b02f2027a1b8c37106ee0d945ef4ba397460d84569835715ad0d865d1835b06c22e925d8c25717612dfe9898b7f0c362df25ddc26325892eae6c082571e1d2e8e56a8ba306da2eaa5d8c2531ea12ea69988bbb17520d5c5d85331a6622eac1b18ba4a6630d741b78ba2a65f161c912532d93c61292995c039012d4ca63b8857a91a742ac405849311a54c9e4128890a64b08cc16a81eca3e300e48f85323821600c2990c6ab0d6e40d298fc72125961d4c98ec88911dd4c2624480a69c3b478c70e4bf986f60d845fc4b7ba6122dea98dc46b08b2199298cc6e906f60b6c3ac93178ff623a298ac56d11bd4c4e31a861f18514c4630e86330c6e2e5a4afc03912be1042987c7110e1e1a1a986c14d01314c2e02780f0a3cf479c45dd0a91175) (ReplayFast.packedGroup 6 0x4fbe2208de2a7db02bc6d953eba7d21da48aa53e98afa15ec26b9154a7cf05640e252398a8648e29f2c5b327c70f7c0e253e1811e017c0228a56a7bf3ccc46a8edaa7bb054c0a0815b1d1d48d61049234a383005c8e053db858e0b2c10953d9a6d604e406491d8a7af094c7a553d5830a4c940c053d3833a425400f813aa7a31164235866aa79f1c44389806b08754f3604d885b08213ece7a982531f654f2e13387790ccd264e4c9919ea78b16542cb852aa7871c4421d51cf88f2473a9dfc15b23114eee23c866508d615da8a0c45522814ec624f82890c8644529d7d1110ebd4ea600380d6847b08f4993539b8a7214d479a53998ac21594227840d09494e562d885b51fc14e1e2d885ad1fb54dbe16382c907614dae16682c9027104260848105261542062d69080a6d317448dd53678ba2199241bc039049620dc85b534f818205a402782e501f146f62a691bca693127c056532785be0832992c0c102754c4622a84630cd943ce37f90f2a61b1b0436785f0a5f32bf431a8abea5cb1c4c0878312a5b70eac09683b2a5b31dbc96152d1a1b20af2966c44108254b2637b85f0a563104c4f1c9e3122549d6172820ca2ef00ec9924821828a45da1b8c03d104107c602781f0801f022c00743659d120d92042c6ed01090d861b88360a4c7120c972466f80ca19ba461c53b1185460601f9180a49305149244497892e498a00ec6e5003949b612b930c96ff4c445bf526986524b32930c33925b549561ea92d8a35b00fc8d651b387fe46ca705c03d1c15494e0219366a49f01149b44581891e1602907c3c1275d48361e092d0a40b1514902491988f624628f5c05124e946de24f81a107ae02b28cbc47b2561464623d9386a2cf0e5c9cc515f809a4d3a8a4c4772691247637d891ca283118c335513d8ef211e4133866a92ab11e44aa5135a2be08324b4c44112d144464f18412a21f05ac90450fd900e20e485b50f986520fe2870c7791425427e29a858ea11f029c33f85909fd31ffc44385909eab19ec2c84ed78dfe17aa75ac4451caf056c96e8801111a1a22424c8490d0d391602293c299cf170c8474ce5889643ba546c04f26d52a2601c91eb25c12a161ff88c8950316c42af45a1809a1682536c16b21f1297e22490ce94934be494f4a2d8a7a493a509c54302e215fa500c15724d927de2d589f38a6a4bf24edc5db137f11048f849af80b649a24c9c85b21ad2616925808292db1d7c99388d4928f038c01845678ace11c2489c4850b4e12923afc4850ebd241629a856091f3231446f875291e7101c88748d5827e4982448c26f0cd9214e09f920c909701448c847fd8abe121486288908f6f124c93947b388ea465a3d8c04724a51eb623992548ebf16b4252468f8322124c2d5853526dd1a26244929e8d03012404f45f5888625a2287c391236d106e34784630d110e8e23e809e86eb106c2f5847909c90d963d387a5079a0eba150c7250ea50a76048808d03af45048a440ed8b0e483a042c0d50ab24d12040c70101da490a00ec37903c20b6200ac091002a1eac00e8a89010a0d5487089f703ae26bc1ac835f06ca284c4ed89470fbe02049cc92c9150a23c4524891311a20c9c98941d7810a0d5400e8a89002a1eac0eb8a130fbe2a1404088f111a218d44c9939b0636276a040c091003a2a24042835521c202044fb41d7803a2a240428355012243844fb835713b60d6c4a392c912264444048801d151202141aa90e113ee0d6c9dd8946810b007454480150f560a74509808505422a3442787d113ee2a140eb832110da21a4468856d0e0a1ae437189db0746427c4d742a1802a007454480850ebe0a745098091054227dc1c98353128e0f440d7896c85431ca414e8a13077602143fe81d6810b43a414e8a130122007454490e113ee0ed414d808510da21a4468856d05422a3419bc72906810a8600e8a89002a1eac237845d0fa21cac54283210e0a1b7437186e10c6a276c524899306560bbc9cd84d90cd217d214ec01d1512005404787e10faa29b4546829d13ee0f0415080810a1e2614477896d10ba162496881891cad0a8600a808d011e0fb405b429d81220e2487041d7876a075c53682a1003a2a240de8337128e26fc1d3829d135d0a8600e8a89002a1eac1da88b903ae276c53683a5037a251a042c091003a2a2487089f7002a1eac1da83e303ae0c8418f8a85010a244a040c01d151200543d587e10faa143c5368a8d12da0f049d4401d802a1eac00e82a114261f6454286df0d020dd447288d10e0a0c9c19286331226264c0408a2c8d031cfc00e80150542284c3ed884f13ee0d541b1836913b64ec44a34375803a00541508a130fb22a1436f87db14da213c4fb87250f56024404687530ea215442ad8657128e26bc1cd818085430a845368375037e244a1bac2a114da0074048808f036e28044b64337837e06dc489913512d90a8600e884f13ee0ed41ae80150f561f5c3d681d7150a21b436f80bd91a21c12042ca6d0a4a28b42518fac803b00745098085137e0a841aa835d01790a8600e8a1305420c7418f837513250a8619b8a6d010a26fc00e8a1305420a6c0db884a866f02144df8a8d003a284c1dd8721002a1eac04785bb0f5a459c4b681d710d223ac3c593bf0ce2162c1498a5f053613fc2848a490f6e2a120ebc0150f5a)) (q (ReplayFast.packedGroup 6 0x12e48f885d10fe63b1c11e9163191641c40b88770991708fc02293c721561fcc01c8d3b22c6322c838877191aa3cda11ed1f10ba21fcc01c80950ffe21fc400888d1d8e08fc10682cf047a200c40b880b09124cd431586270ee20e5c15e827d014e02940da93a88ee34bc4566877114e53b1e2ed8f791f0139f63f98e7d1dce395c76f4e7d8fe63b7c72cc7f3266a1a743af86b30b4a3bc4776946d1de5323e0a981591d8d32360a994a2991708fc0228543244a391411e91c1039e04e41a483d126b64b94644c4cb096d23e61738e6f1cb2282c400888d1cee32246478c8d19161d7c73e926f240a183436d871f0eca1acc315861311f22e62904c20d238251d27b2c6b31f692ec65d8948f0fe600e47b29021a3e202543ff880110fe22347ea87f30c2616047e5875f28913d960ac840b048e04f4a568f0f0282482479348cb8312232c9814f0f82b2056c8104bb19e1e1fcc7b28bb09ef31d7c30985811ef13c3ea57933110fa20242ed91f10fe63c3c9768fdc9e1f04f40a08f0ea653136499454af8fe6523c01c83ff295e02544648801097222347c08e57266a3e1c2d285b526523e4aa57c7f3027a056c0a08f0f1f0d3d961298fb097631fcc5d88f6483d30b3c0f454ad847e51f2a55c387027552a62e88666a7af4f5c7d654a785aa2bc296ac48325a95296112822906254eae23c866727a24eac2be534d82a64d328b1c53d0b6e49bc829920125d63cdc0b89162a9471fcc75854a1829e234a8fbc47923fa15fc3b091f6a2171d24885549f8b6a26e2640cc7f19021b6aa4ec26726a9526e235857ea9331d242b24f799f1a49bc7bc53ab827a4eaaa4bc1411e7d52560c49302871b0e3407c549382424fea787d2091e1d52461728a8d005604840784e318ef211e43364913922638c2a47c7f31c8152360c8927aa3e708fc672c06519c91fce3f991f304ae1aa47d6548b879a1a32a44c1591f594746247849d23a1520e1429482a8b70b34a2d548782e204e41c88a12a3bb097c01c840b28fa51cc09e91dca8db1e541f6946ca90b05a44ae51f3a3e61fca9e3c2c70596082a8f9d1f300721754209887d1012282c3548eaaa3e74f1c11f82470c9a102c8f9947ca78f1aa49e35483850e0c4aa40cf7d23663a62a15c99d25d9418685786790b01019e027942b0042019c8304e9b82b6054c74d530b858e4c2aa3fc5bb22f551f602782e528e62a3401581d121ba03e2912c25f02e247043c251cb90ee472a02ec05d244951ee1f682bca81b1114a0650d78a9e11c211ec25f0479216e86b885b1c1551e62498854903321e440c80e0a8ef019421c51f3827a47caa3ac38d02710066015801901f151ce12f9274a3bf17448ef54718e1a1c3c3f6538189321fbc3f5871b0f2e01b421a9381086d51be0369356a8db1dc43f5546ba37a04eaa34c54d0db5048e09184df0a61279e26b89e6a27f056c89f54678282062ca01513f8e8a44fa942d45503164a12a32c0390aee15f425c813d2799514e2a181710af94fee17293fa81bb005c06e51dd813617448ee49058b5624129e9c54927a54ca60bb9328a59b00e42ea92cca02b4054a298f9c842b0ed410a5435817e50d21c4c3c7071222d2a31c5bd0fc95186785895982822564a2a54538d56514aa2fc3e1038d517620481d10061516e16380f6a8b30b7c18954578a8604eaa2ac1412461514e7ea9015888a4052982d3050ac1514637b85f2a89f0b7c19e54178242505aa26c12109b214c2a24d26f1fc54c2e1948312a533200c43b9330a02b4c2c80a86b7007249bc354900f28924a643af5015a6161adc3548ffd28924054a25c69d2025512609e814102a6056c78f8ebf2412402a80ac483007202548f887ff100221fc44684a524c61d7c2d285b52016403c80a853d22f6139c3098428a13b048484e544784963d421b8c53906e10bae26f82eb01ed51162738187213d510e29c84bf0296157a48ec2e301e902062308455010224742bb544187920fcaa1fc3c90521123631e848d10a950f61e687a69147133c451541789b2505a9bfc75f20111ce63ae876926fd0d4639c8350a87715dca1cc5030fc950de303843aa86b03040d348a381864812160c2c1114550ce0e885cea86313c48bd542f911a21d4998523782ce48daa0fc4a704294a160e180b925094c2e057941e823f047c985541fa83e36ca932c30924c950b606586d50bd503160628030a8570b1c1658210a853120c2428ffaa83f02bca0f50b18f2a42c2998c03f2341046e021811b017e03ca170c11f05c24cc2a13c24104720c4aa0fd41f1b7150963af8dc6a84705a409c5421820a0c4a985c2e32615507e3588daaa83b062ca0a42dd85ba0c6aa0dc5970fd15066015820aa82f0b94998541582864472a09c28d11c15046a0888e107960f643f4541187ae0f243f453cf89364f3aa07c445088234729f7c44527dd45d609f9174a80f14e4a03540d88823462a05c2e50755502600680dea80f05142af538588f64e12a02c28d03424252a01c3e10b5e0712a00c0c102d203ca889c5350b56055c25f9112a7ff031409d4453831614ec2c7408b811614ec22988d4a7f3055c9fc53fd8182059c07953fb818205a498553f9897e46229fbc543026d4fd627f857ea51314d42d59288a7d316f49f453258a924c929f9c1710af54fc622284411f89) (q (ReplayFast.packedGroup 6 0x20b43ff880b02a60334181830105960b24166817d030a0244133812f0276119c22c85330a92125c14c88c90912028c02a803104ce4f441cf80790579125e1338301258a1cfc3b792d9191616fc0e2856116a21eec6a4412f84ce02440a98a0b100a20b43ff880b06020c140d5812f092e190c24e91c706020c140d58a0b1002223462c8c8318f6498c9378c7e98b3127450587ff10161224053927b04fa1a343ca926f141620044468805218a20b40a98d1f19fa34ac2d88a8927321f140e24497919249ec24b8cd091930b241638c83192216c435081c519260f6c3b783aa8db33334a6a94df18920c0418282c9059a32b404885430276061c0d586d91192333c62c8c910d424d6c6494c5986020c0c17b830518a2122450587ff1016028c02a91809193232436bd26f19a1125e36b83030912028c02a8496919331e421f803d24f62034405880110ea232236cc2cd0592150c09d8187296e04f404884790c86534424e90bd25a60ff462c8c6308f21b6462d8c4523e2176c2e891b518ed316e01e864327421ffc43988c99116282c2089335097216d494e8c6e8db31b5c36986c70db2320462d84891192268425c94d298c7503462ccc7b18b233f463a8a0a98930b246248c9b247232b2624cc4918c6326c222843d18e6488462c4c73a94632c468394dd012253246398cfd18eb4a4c3ff4c7382b610f49c58095048e00dc7c092211985318e63994a318ea31ea624ccdd18f231246318d0724463282631c4890d12056c446888b1002202c04a8099000200cc01b82472416028c0c394dd1996318c64c4ccb85960b1c2f3821298c70b2465593251995312624482c9189a31246318c5901221a248c0888b00aa202c90580a318ce061c9924c758dae1b4c36386d918e631d46418c450086024473e916b19013376181830105ee0c146288c791cae3372a6fc0b51999537616482cd030e06240c88cb1298a3422a6dc2c9059a32e4a628d42a9b3025ca6bc80310ee11149984f81847e3e02a6ac0b319994dbe3bc936ea9a711e42d285b50aee1db469554d188f247b2a67c30306020bdc1828c50a99b1e542dd87eaa9970a2425086430d15268601a89a0a2d70b2c166840522d5532620282cb059a010c8b554c780be460240ec31506ae207445c54c58a9204eaa61cb0706c62bdaa60c0430242516aa5fc6e9054152f6374872510da21a43be856d05b623b4066812702f952ee13883a2a97302ec41054b78a864daaa5ac1411e4552ce3ff92eca96320a40e1542381820d24a1151e182ba4782a05c25f28154fd69fa857c8b93172430554af8dfe1b6aa56c1571bb1425e84b93710bde083aa54c0c10301528e21e9220a92f11842bf548f8bce11d4425481990321042644c0c9191151d62cf84ff0b4551b60ce80ac9e4f3c9c40152978a92067494b542b8e7e15929ddc5bd0eda11e49dd92af0cc91dde23c8776a75317449dd535b89aa4a72999c76d0ccd3de60c588d50a763de2579c2d515e54b2651692050ec9489619f813a8e8f0304a1144bd8e8e12f28f0c74d0ac947761a983aea39747647184827904e23528c0c403008e295a8b1c0372665209e2298827116d428e4d281df136142067d482531e8d3a5e01b80351d2d41de0af82d52146026a654c44508823dd2653cca9194e0c4a82dd0c522b1314e222844120a531466298c5106254086204845708d219ac96486689f0301149e34f79904622c42c84f2790ee105a792c6b31c113bc633586670c8a17c20a3c1471e493bb60ad94969d1f1c4c295456b8ad619b2486c90d029a05947474a3782ee28da745c03910ea52a42094e7da856498a72cc4d92539323e40191cb0cc932362f886ff0dfa4d1a3bbc77928a51d963b28776991716c48404b7d8b6641a256cc15302823a2a4c9c15b1db523e647c8783174523e6569813915ae22d41b78ae28ee32c4430d8b1289a3056c0ac8e54847b134406180f28103523c11e87710fe600e40498097100621dc2098e590102264c787818511f2112c73e4993a0d6264c76f40818ee2523c3f980810072025c401887708261ffc43f8c8a81031fcc3b8823d291e00e404b880310ee104c2e88ad91cb23234022823f191e024c032844b11f248440409077093219bc5bd40818896011401c8097100621dc20985d11002223499a862b0c2616945bd8b7d0cde126404085ef042139f601c880310ee104c3ff887f1cae184c2c0905a9cb300e404b880310ee104c3ff887f0fe6323411f8ce519173f2c309858095b31a747ea499d8282056479348f995b20adc2e9c62b158112f61ef8380847b1dc464584bd047e477412f87f3047a23e42e9815b1dcd23e612f81530479174e3f980391dbe025c4ce8e58897b322c12f83550ee21fcc01c823f23ba385c4c981530136200c43b8413082217442e985d9097212f472291c1041a07440e788f899171dc473e8c8a9d8f4a3c09c4e7d8fe632321d0c3a101ed323601c91e100723e0404b87ff1006200443f8877111a3de42094c8b8ee21fcc01c91e11c652ec602d91808ee32ec43f98039291e3234810423d80720254400888d07fe232425c91f10bb617443f98e7d236608f47c38d471a8a08fc72291c103a241ac99a869d0ebe1acc2d2908320fa42143ca920507da1dac3f5423d87fe232401c8095100222343ff887f2156) (ReplayFast.packedGroup 6 0x160f6800503c9437e36090dea1af171c0e946d58daa1b3c2a74b41968219ec5aa45cd805e074c36a86cf0b9a435a982c595034d4bce30f8b94a5e318d430d862717251a060b98680a44f100c93e9226995f12246578688a5cf49ec95192d4a5c7190c24e91c6a5b31a34343822b0c194b4e23a87b0a57b139c8f3c49302b64452478c14111a61ffc9a0482580b648e2393c271013a4e8c07a467fa5d6022e23593a080b3062424480bb027e16b446a88d301163de48f3882510521c9c1e2867f1022070c96b920b022e01644785299807a4a4e6a68094a51f4a648b15273888a2802938c5ab25f923b614690948d0311f413886808eb31c943a8931511d91d563aa86b90eb1497e34290caa4ab0f2c0d54be583f64e8a5a1cbe917ca162c5a14bdf86f20d9c5ef446388c2118c39e4be386b20dcc1b58be2a4731d7c951920a9d8b011c2248065010511ce0ad81531d890e36239838ca31b0d8ca5f4c9984963262810c4032041048e38c812285d7013c17545cf8bbe173a8c3c0c124bd0cde1e08336995b11f46564c898a7e322274bc0391d2d45ee0829254a2471ccc23849d193a24b7288ad2730d1e1ffc95e50ff90163242854c4431341429e2a4819d18f5422e01c9200a0c3061c09a4f8180b61e5424e80fb8d1a1a1c13e85f701f53c9e249808910162154005920a891b1004246400f829e12540c4800f0ffe4aa400080031041361612388c89a9b1ffc401887f10ee35162c086130825350e2228fac995f2234657888a9a57062455a45cf83a2180c2e74d278daa17b2691c26f0cd1347e424828e8cb70f847da4079a19e011c2e8841d0cb612e403c4d09892a49c2670c251288d0a4e3438292903f207c99b41959e2a3fc40ca8e4699bb1f2c66e4c0d8f6a1eec3d78c0c99bf0f5414b4cdd8f8a310a668c2af066251025dcc7b50f762ee2665c0391e4e026a662c039230e105a341c19522f242a493d45c98d0608ac2e44cc3a77e056c92b88ad000220249544cbf8a9a508a47ec15313ae282a1c6c047018205ac27088fd071a284a65ec76d224532ee02390cf083a1bf42e285ec997312743454cb3a7aa1cba658c271174932be411880b11952206048918c8e73203444090608b7316e429e917b0f2a13c439c943a995b09c4655c76f2589329e853938a994b297c8b887b0994323a43a84c9b82da09aa649c05f2691172e11385cb0c1932460c4927a974702644038805117e4314845865a871b05dc060838d24712bde8a0868c86c32e8c1b08af715da0d645774af786d60d7c57b4c3b9922324c60387bb187532661298f9699271ee43e68c0e99231f2c3e487b51815321e02782e50425052e6e88d71029636122e7c6450b9d320e28c92f299031f443434c7f88f21db49624c7b893a43fa63cc5b328bd31de259810b01950986025826098e716f49d94c6780663402631c6431f81037e25c80de98b701ac24d843698b3136407a4c4d84c617c2624c49d22290b2e16582c7009609bc1054c45811e0b2c166840527052ab6321847925812a96059901493e7169c4f94a49811e531a4f5c0a1016d1ea63d487e492c3017c84a48c9807247c404b813d25e100ce35b8032889f16c401e8a49097e113c97346d989064bea228c451036a06b45814451955a06c4552407988a2158a019cccd29aa01e401946d7888a0202328c08d0db100ce0198c78892f13748af4033892e31240194305a15a4b72097c88d25c6222a019c301060a00cc09381a3092e05040c4848901321ffc400880b2156234c44680a324f6232c003812b0a6604bc25280810b4a194467e89eb1a11194636b91611a3d04be24b80330282026424481890ffe202c051805524f6234c21e86a91a4e4d5c6a64033989a00cc02d8497091204bc3ff880b0ca2028a097c8c9013204f40974651892e00cc6288c4d00b610040c3819129ba311432888c910024584446896098a310fc04049619972110c34446518912022416482cd025e04f404c87ff100a202c86280a32416061c4b0813b0ca2536a626c4971893338412382551f0232fa328c5330b624c12019c4970ca21ffc4648091025e04f404a8099006600dc123916b1f023312464ccbd257e32ac7c0825f048e32bc0ac80988ca3194466888c912c21aa465e496185920b34a2b48c986020c1493781aa8ca3202c24482c9059a2584051920b030e23240c38c4529b6125c244865124de32ea328c065030e022416482cd012204ec8c094c90a661524a6e86511949311616482cd197a53146a64961892e0c0c18082f7060a015400089610d52351465e815b012202548c094c9100a342c65390c527f249bc6a6496180aa32cc6938091230233f4a0687f2919332cca628d228db301048b54497816a533a03cd4d5199a0c0c18082f7060a537c03c8c51092e31e236bc065230211244b044978282062424b824701321ffc40588d324f61b5c66f449782823e0465f80372402025466887ff11a649bc66f429982ee4dba03cd4df199a535462486d900f2125c6568a0b100a43140a98187019a0b24166812f027606142a482671192320c64382991209232629981530322350c2d882990ac1125e0c382c9059a3114626819102761524633407980f2533a14cc73f27a101e66248079195a04be180830505920b34099928f26d501e65058805218a))))) (q (q (q (ReplayFast.packedGroup 6 0x2d7c5ab8adf16c12b6e56d8ae38c6a2f1256fcadd262a483256dcc1f024e2b7c56e8adb0c6a2eba56fcbcd0c722f0256ec6e717652b6e46f856d0c6a48345e74ad595c218d455d4ac59d764d346e24969865a04842dd94c7072a0fb40a890e92206082437f8397070647bc2d0809f015e01c422b845924aa48d409b942c924b36d47cf824b1e99035e09080d68e0f1a042d085f284532e146da4225879208a411242938806102422b92b70be5035e0a894c7072a0e5c1969103275a08240388bcb10e2035c8f785a1013e02bc22a845b0e821bfc38683e72616273414990e481af0cb4a63815122064eb4292851d0a4614440388bcb10e243a41cb83990af60e541c1835501ae1d043d58969158a1c1c492863715852b1656d8adf15c62b7456a8ae50e4242842c294f68e0f35cc5638ad1157e2b3c56283c10e4a195c3aa85850e0d35ce1538fef234618dc8058657162925a660f8d8d1ae521c61e687d907f1154e02d896881af0ffca638151065a440c9d685250a3a148c288807117960e5c1cc857b041207e437f870d0ba20e541c183db022a0b3c16380b7184a4cfc2ef914127a21d041f387d92616166487680a9247e04dc4388c1f156648a404392dd00721ffc4018805102e21dc4168417038e154c9a480b901ae3af435b8edc8aa718ec23780b910aa035c2a98ee4a453379c6fb8def25f635e2876d0e50c122bde3218af69ae753d4a568d729b1b082438682c70806107491492350e82116c06487d90e7a415260fd3dd183e363409f8d769a570114a714c13828a34aa492cc13124935ae22c845507960f342d14c1f82ae05146b5424da1da09346cb4c13982615742ac8c1e9827305c2ad8c12a76f4edc15054f787821c1a5d9d4cf259e1c845d954f582b6054c76654f382a63b9a612caa5016d054603e8151184953c63928343262a533a5e5c3ed0e81054637a870d298e0e54196812105e2011403d815126160f9c3a04ba197424bc45e54b91a02a3fca5c2cf4d04aa3f72561cb91170a156c2ab8ac297232e2c5c88559159d2e165c28ac6a6f3531c17480e301d60e0c1cc82c70e224c2c113846d08de1cf447990e925e511be237937888db11b42338030a9df531c17292f326160f9487654ed8796495405983f8a9d7150c29f80caa9d301045d24ce199c243b2a73c45d08da15faa72d1552691538e11c8150a63b01041d14707a63a1c1aa70c2e503a60882a6fc0b700e202b2a6ecc77019612bc29354db92ee16faa6acded0d6e371279ecdf702823cf2211c4750845534e25784e4877f04dc63b4343877e0d0a05ec0bd11c9533e1b482a0a993252400a8030a62724e449d8030927b24f44a151cd8dc21b9c5964b8f8c5a18c45c74ac99592189c5664b278c562c9a61ec325262530a63068c290c152c3e5648637161d18be8e6862e8c47188c61e54c78242531a8e6d4c90c624732a64cb270c722b22a63c32d05de1bd437f807d1849531614a8c22984b01ec5bd462f8c5e2c3a611cc251845525e22a94969b5b36b4783c14302b236026d6cdad02823c1a0a5c14b1f613cfe79f815d1f613cfe7d881431e7d52fe0e886daa96f3ea40ae8fba970b2e142ae8b90a963115422c859ea9370f2c0d34229879208a49854b95865a038c5ca5437925608644934b2380de1264a1b499d8f7e5102486c7bf164505460e7820e829726740a84149828a387a0a3c149029624340b08146829705240a5547788b6526aa2fd12f1f59515ea3b8435093217baa23c70d0e1e1f92a20cb2d0f6a2cc2592cb230f861ebc5924b23965a1f245914b0b84ae3efa492cb0b162a155c586429d853a24e431b8924a877100c2f5494f929e18d44924acba87618d430d8acaa8772b3430f8b28a56f19ac9e892b696230f2c96346238c46188431c8aca8c472b043118b1095f72be43108afa94c7107450e845508b2298a9a4c4b70e7a1b6a3fbc70f079a4c2a11ac325046a1fdc38252f187921c44115930aa58f3b1c0d14c3d96262b343128b2898531264346846b238a447a612c6130c52189c6144b978ba2189c9784999830a515c0bd4151828636420a4cb97029235ac0a88d76829305244cc4b9782be2432317cac10c5e2c4a5c9cb93258d2e5617786c501952e4e5c986170c6218b45cb4b93972618843128b9497272e4c31c8c3c9847308c30e86331879308e612861b18453b1e7638132a5e7089c9a452f1933618ac5435091a5e242449798c3ca84715742ad8a46a69308b41104cf98e9a4d2262bc66b0bd52e8e12b874d17452c7e58f8c6502ba315a58fc15b02b233e258ec3c706992ace5598b1f163a162c5924b1f8b12161c58f4ab3956a2acc2c28ab8928f251c7fa86971fd9251e3588699206d08860758946843b088410e4cdf843e02a466f540d8312234ca5853b38c9611c29ccc4b922dd3d560c88535091216c440688b11eaa029a9c1c00124714dbe0ab92569ef313fc3f2405989120ffc7bc878900b14dae3b68fb4a22b124c88a50ada15a482a8edc03923b6482a07dc05b091e03ea684c1911a114d6e244887310ee202c43f888f24f64cdc2c384a4a6af120c2218f811ec94d267d48fad26921fcc6d653498886111480b421d843a00c297ec22d24691e8639987a0a25712fc97e4297843e0a5a860c701042507b604784a1218107962d8912b253d) (ReplayFast.packedGroup 6 0xe5c0a8851705ca096403b845d08ae536c3fb825ba5e60d0a12cd477143a25541fd422982a20f042e1825b03b602f403b85170dfe531c1ca839707060e6419682c704b20fe498582292206142c1048341016619f460f85bf1d8e032493785490e5e1b6c19b873d223e4dc233ed47722c225544e64229845a089c0a885c301ae1bfca638395072e0e6407580e305ca11bc383855525e61174a738a99149e19ac2ae82288aab100c22b866b0be509660a883c10b86096c12c81db298e0f2c1e683e50242142c03b851702a21bfca638395072e0e0c1cc832d058e440c0fc8209068201c42aa867d183e04dc06494688cfb525ca6f4555826611bca728c1e878314841a1c0d716fd0d0605a8ba5013e0fe46b585be84bb51dc4aa425b81ae1c442908b7e84b30cb403b812883b7035ca63839711ce531c1cb81db157a09642908ae684b3531c1cb80d70c722ba20edc0bd00ee145c06b94c7072e0e0c1cc832d03b508968e686df1635076e0ed83f9079a0a7c7d3899d28821ebc59741db8a420d5414d81db165a2b3c31c8b1483b7195c1128b1912a2253457e8acd239a1c941de90eb0432217c4308843107a23a4141825904b61d5c33e867503b6155442a9182844b1efc31a8abf21d64c544b440bd81ae531c1ca8397017a2b52094c3c905660fe205ec51701ae531c1ca825d065a531c1aa8383072a035c28b8077025202f43738225066e0d043df863516ae53c459943418dce035ca63839507060d545d78725167a0d0c43088e9299e1a9c3ab43378b2a53b2112c6e701ae531c1ca838306aa08945d78bcf0f5e0f0498f867b0cee2e82112c7bf15ba237c2b688eb0c6a2d845ab872115ca0d0c599412981ae531c1ca839916be18d45e640bd8aba097203bc2a7017a04a403b855d0fb6531c3d5851701ae0e541c1835504ba195c0a28225166a2dba112c3250dbe30d4112920d1862217497888ef141e2f5a192c759078230d431a8b8c84bb2b8c5ad4225878219dc90688f5259501dea6383e70a2e05441cc822514a6295412e8b8b275a03ac071821d26161b2c03b94e084bb531c1aa83990a2e1eac094822507062ffc3ed8c3715be233406b825d18650896a6380d707060e641128c03054e18d45b942a782a204849d642258fb6531c1f383ed01ae0e641928c43044a4c2c388861b1881089606b94c70732310c0a88225275a18d45cf4225861e531c1cc8aa115460e545e8832d01d6038c979821d044a31045cf841b17ba19e41538fa4864b04a405e87db298e0f9c3d5835507821ca419288cd066e1e2c477885d028a483219bc0d7298e0e6433d8677066e30f45ed92f1187d0cdea638399065a0cdc03d8b98866f0b1c978909916cd0c962b688eb1681097619285210e0a1b8436f8639182d04a6163832d298e0e5c1ca80d707ce04a45708635066e2aea094c129058e0cb4a63835507320e0c1cb80d70a2e1eac1f387db04ba25a45968b31068223343b88acf066f4264290833686831ca41e0856d11d60d043c58aeb0cee4bc459549698e4a195c3a891cd0dbe2c62094c2c7065a531c1aa8383072e035c1f3825d11ca237c468856d025208c43b887250c6a0d044738ae88ee3531c3d5851701ae0e5c1cc8b2d187a2c6a094c8df11d60b1c19694c707320e0c1cb80d70f560f9c3ed825d02522b3c598909907821ca43c58677165504a646f856d058e0cb4a63835507060e5c06b83e70fb6097409488df11d60b1c19694c707060e5c06b87ab07ce1f6c12e90990a420cdc5948b2f078219dc96543378c661dc212ecafd0c6a2afc84c852115f502f606b94c7072e0e0c03d80bd25f202f403d89690fb6531c1f6839707320cdc42e88ef158a4bc42de825d15a22b3c5078abc958b02f403d80d7298e0e5c56548e7a5e22b2a19bc0bd00f625a43ed94c707da0e5c1aa85bd025209761538f9e82530cdc56840bd92d2531c1f687ab072a0e5c1aa8129017a2cdc3738b4d0542239c41e825c86830ef41a0425d854e195c12e80eb05ca16f480583a3124909764b494c707da16940a8835507b60cb408a910303aa16f412e809315892d3659b812912d21f6ca6383e707da169406b8151072e0e0c1ed832d022a2d34388930b045a4de488185bd054e2b148f7865720152d3631a861f18012cde09494c701ae0e0c1cc8b370c6a300a59bc1290fb61eac59b856d11d62d0406b94c707321f6c31a8c429683531c1cc835507821ca41a1920d241e1e2c093858329362d04978867716a52cde05e8129298e1eac06b8399119a30f42908637185902f609494c70a2e035c1cc80bd0c6a30ca56fc7290ada23ac1a1920d241e2b7c5a740bd8252145c06b94c7070602f459ac63517f902f609489690fb61eac28b80d7298e0d5439280bd186a195c3aa88df0ada23ac1a1920d241e2b7c5a640bda98e1eac1aa83250dbe02f4150412980f61f6c3d5851701ae531c1c1839906aa04a45c48b8d16de2e2c1e086df263e19dc33d8b8725e22d8a094d4c701ae0e0c1cc835502512b96906920f15bf049c2c1949a82531f6c3d585210b762b7c56d81270252526c59b863316692b7e5b6863316e12b6e56d8b9d0c662e0a56dd20d0e52218447492cf173618cc5c049698fb6531c3d5851701ae05441ca839707060e641aa8121275a14842de896915aa307c0938adb16b6)) (q (ReplayFast.packedGroup 6 0x1fba104cc0d19ba30420edc05b0be905462d5909e826329245528cce81bb00cc66b40d78c422a1a05ec59707b2043c1a586d109f902ae1e180fd10a101de2f1922680e301dc06b8151298e0e5c1c18399017a0fb406e822900e204c487480aa8263080417287ab0dfe0d54016845708ce31cc2188139183e0d0c49f895312ae24cc49391cd187a155c9db40ab80e2531c11482e502a208240fc820101ba01dc06b86ff072e0e6401880ab0e221b2c36680cb0262146c1ba9453044a076c65181530c4508963888c4b18ca055c31141db8e22056c31141318e2601f429340ab82a208a403881f9041200c403e94c7017a0f9c196839907060e5c1ca815101ae01dc1f680dd04520b940fc82010dfe0b1ca6e80c901561b3c23780b7015248fc39787a88157537406483ed016e1b6c2a68137015202ac09383550fca1ccc88b83750f5604c40ed86350af62b0c1928db483b7089431b8b5d17362dc45c481db16c9089660a8bbf17a630b45fb81db8cae1b9c1de8758826304c45668637162504c631a8633158103ae0a08f0c81bb054437f94c7072a0e5c196808d0082027c038845701ba440c075870681bb531c1ca83970082027c22b8071174a168404681510dfe0b9491a94d3298e0b941ca83970082027c1c1807102a2023422b923508b201f405780bd07ce01dc06b83990a4e31dc09b81ab0b2e1f9205ec07701ae054437f94c7072a0e5c1c1832d058e08a4172820900fa01c405e808d013e02d422b845907f248d41e58235026e31dc29340bd866e02cca6383e5070608a4196812900fa08941728151041207e4153807701ae1bfc1cb8399058e02f425c857b0a4e307c14987131d8e032433e81db08de04c42e1873d08b6476420e85ea817b0d0416394c7072e054403b822905ca089405e83bf01ba1acc6be40dd817a0cdc05994c707ca01f41968129044a08a417282a700ee035c0a885d1072a0e5c1c18399022a0b1c09f81570d2a458406e91b90eee313a06ecddd1b2200f420b8ec721c6037234ac1f90dfe0b1c60f829318ca37e476380c927a211bc8ec873c877f31846f88d752372055c6f64341817a36f43568db2817b0cdc05994c707ca0e0c114832d025201f411282e502a207e4153807701ae0e5c1cc82c7017a1c3c0ed85c3052615ec26a91b921b90a4e0fc870f03b6307c76380c90cfa11bc0d5879924de4dc205ec3370166531c1f2838304520cb4094807100fa0894172815103f20a9c03b80d7072e0e6405e81a3162206ac09880c9052611bc1df873d0a0a51dc19240bd83f21a5476380bd06811a5633e8c1f0196132c2bd467d819204dc2a6829308df1bfc163927f03b50cde038832d02520894a63822905ca01dc0a886ff072e0e0c1cc82c707f20c2c1e583cd06820cdc11ac4af046a032a1a0c20903f204cc12c846d183e11742be4225865a531c11482e5044a146c2828151041207e4153807701ae1bfc1cb839900e20d042368431246a0e5c4a74431880e100c22b857d09c90d0e4a2894324690d061c18395025208240fc82e50dfe0e5c1cc82c7095e032c11a83f901660d0409b81ab24de0d0c0ed85c30db60efc3cc909687830f044868b2087831f243e18b2c877f118c2cc43438e22188a1a0c4af0a8615242a6813109ca451482a8ab3164a354211ac30b07964fdc09b84e50a9a4152112c32d298e08a41728151041201dc06b8395072e0e0c112808d013e02d403e807108ae11641fc8527246a0f2c1df4225865a531c11481d5054e01dc06b8151072e0e64094807d0a4e1c4c11283cb07ca0d0411a4259841207e437f82c704b10d062bd893d0f823f8219bc07701ae01f4293815121d208d212cd23508de11b4071423580e202dca6f88e11926117c27e84b3246908961cb83f926160a6c10b822516422b1c31c8b0c844b0e5c1cc8225165a2c4c25187c31fb108961cb83990af608943e4823515863f82114c151065a048488141db858e4c2c8ae822e81c71cf4479407780f601da05ec14102a6325a03bc2290c6a145ca638395072e0e6405e825d065a05440719103017a531c1ca839927a214841cb80770a1608241a081db01ae0e0c60f813716fe0cdca7692f124de2bdc9b840bd81c6076c12c80bd064b056c0a98eac817b0cb4a638397072a01dc071850b02a2440c104834103b6096460f81270a4208a405e851701ae1bfc1c1839906aa0b1c1e0833729da152409c80c906861c442e186db0e7a447c218832516de15745b94325864a2e2c5cf87b515b50c9636f855d0cae1efc19244319bf637f434a8df8878314840a886ff298e0e5c1c182c7026e152c2a683430e2249fa12cc1510dfe458412c85ea84b705040a98e8684b3054429080d70b862dfa071c52101c503ae2e3822081c7531c17280eb00ee145c06b81510dfe0cb4149825b07f20f2c1e683430b86038c2f9850b14c5038e0a8832d00ee531c1cc83950dfe035c28b82e50526096c1fc83c90686170c1e683cb060e038c07582c704b22bdc86b866b256e1844218846e85271c445bf425ba98e0e0c1cb80e305360b1c1cc839502a21bfc28b82e507ca142c1e08b11011e4c2c149825a878303ac05e80770a2e531c1ca83970782100c2d0841d14c61174387834308ea53ba1e0d4c705ca054437f839507320fec7788259a98e0e541cc93d12282) (q (ReplayFast.packedGroup 6 0x30bc07483350e1a0fc415d82b905662e0c5e186571f62199c57b8fad006616b47d7946f26e2187c61540e986aa0cd410b87df185e03a45f8836306f22fec5e183c705720fc2074c2170fbe30bc1aa8335274603b41f883c717f60d9c07440ed8576085c5c182b317aa0d549d183e7058e1f7c617801d0e1a290451e827d0c56187c6138c2b0572170c5e1837d162e459c07292fd185103a65e1820703f6309c3158b8281ab0e5c3fa40858a4630840428bf101d201c458b810503622d2a042c5231842035403d8b83062e02143ef8861185e1ba43d583170a22147460d8c19094e155c262832d06f622541b18b1721ce2fec0768336810b0afc03d8b83062e03542918c21066a14741fa851118320d5460d86ed05b6213444c8085268a2c5c2ab839f185d0afe03d8b83062e148c61083c907960f1c5ea8b4b17f6086428e851115b6306460d80ed0e160b0210bc01d0cf9035628e801d01aa077e3ef867c81ab30bc06a83170ad9035660c80d5162e077c16a821700f62e0c15f81d907362f0a15fcacd1f2d085e15d82b9170607645e141df8a4630843e18c190aae1bb410b82d90ff623a415f918d17f6195c1e3838703be2f0a15fc755262e0b6210bc35506f20d8c5e18bfb078e077e15c910c8157155c3aa401d8dea2fc43798c190dde30bc38b8719003a077c60280ab06aa0d8c5fd83c707e9077e37a8bf1003a2ac418c86f31832034c15f86f1184e1bbc61781b306de1dec423884d0ff6439c44c82170a1230842ab87c7065900762918c2103be2d2c00e81b7180900763798c190dea2fc40ef8b4b0dde30bc38b85231842155c2888c1b0dba2b6c99780d5162e03b444e885d14ce22842c3859d0e160afc3788c2715aa2f541e182d1003a0bd45e1821906ea2e0a168c2d109923eba0efc7170e321bc461386f517e21bcc60c86ef185e1b741e881df180a0f2c9a183f906aa15ec18b8ac48af700744908bc30ea62c5a0efc6f318320f443778c2f0dea2fc43788c27062a18840ef856d80f62e0a1e8c1050a22306c25386ef185e148c61085570e321bc461386f517e21b74363870d108e21343fd856d113223a404284c3162e0f442bd8bd51576188c615861917050f4638b86f517e21bbc61783cb07a230145fd8ad1231915ee38b86f1184e1bd45f886ef185e15ec602836f15a217543aa457ba6860d54264c387159d02ae56a8bd50dea2fc415f86f1184e30bc3738ab101a60c6416d8847109a1fec873889911d202ac10b85091842155c264857b0baa1d5a10bcab10dce12e451d8a3f183614a438584a701fe1c5427793450b4a1704245853523921642055d0e70dea2fc418c82bf0d862afc0da8c2b1842142460d870b107602ac21282170c192b6e07e81011562144460d4ad587920cd433e86f115aa2e0c15783f895ab18ac6134ad18676148c5398c210f8e30ba18dc31b23190e4e2ae837a866f0e4c5a5412d825a0f4419b4acfa1d62fea15ac331056a0fca566c33507e20f241518bd491cb0cc415a83f090c30fb43d583550fc61f7c6108c2f0dd22b345e1865710c22b3c5ea8b17070e2fec392875111ca1df416c81d503b249845c14acd8dd20d541cd8385162e2fec2ad94cf11ca1df49e48921019e2b32430c6e906aa195c5678b17070e2fec875872510c23282567c55b2632033c06a8acd9562147460c43b7876e0f8a563c329072a0fc2562c2bb17052b0e2268d5485bb0b7416d4ac18de619f2481d22b0159034606a80d112052afe384821b0155234610c80aa86372394468831a8a0314045c94abd86520e541f94abb8e2208ac1894ab38d0e08ac3464aa188ea179c3344a9996f2187c60e4a63889a3572529c15702ba35c2527c03704a6025a50ec4750839283e2e5860d081200c2339c535091202242d88f5525ea19d433980a7271e16424e6c5b3293126763b6847904c64eec33593d10bca4764265929c85033e641408fc0849b09346708db8849b3384126498f8c8611e4250930f11e645540f64623843e188a4b4c26d0ccd09763bc825c886f09b48e5425d92aa10dc12e49518a8215fa4a7c44b0c064dca4a6c44112bd10ce3898711086524f617e82f90355248606a82da921b1de412e43a1874203ca47ad27d25c523be1948331042123ae234845704e2239e391866a919b09b464348578882478a428c523010520f63ad876711e51ff628f8a048e471d8c3ba88f28d7b00e43bc89550cca091c8ef45c18dca1c8c2e086bc8fef122405192a30d111f064538857257215822b8c5350ae11ea62a481348f43169c29a87fc81171274439808b0c0d1e2e13e87870d191dc62a180c123f11d4e1cd83f48c0f10fc439887725d6223c2d292d4886f11ac8fe923c80df01bc30384368e0f17448d446e189f2068a366c64322791ae622087f28d5b1d8c36d4571811251e21bdc37b01aa0cb22b3c5710acd1a563e892c28cfb0cd432c462387aa5082310c6e906de0b622fac4a701a6131a2bdc6b90d761312237c3a514ed0f9e37a93a487cb04b41dfc0a903490e4e096898e8223044499140e981d20e5c37a924286eb0ad49c6434381fe04621a0c0ff094e034c277892102310cde1c99286865b1b9c16d884d0ff6226447484c50d761d4a153c7a11d1219aa149c0f301ee0b940c04235989a1992114cc5f0ca23462112c5190a26) (ReplayFast.packedGroup 6 0xe41d08033054611a422b8d4b07223d040a0920123e239ec2e8866915490ff61d08fd9090600cc201802d1a2a138c1c88f2f146e410429c83fd0002000c4108acf1cc90ff62d88087054611a422b840307fa02548c287ff0e7e2154327866b20950e867ec84431fb2100c3038ed31416200444687ff09060a8c234929f0e724104732895501660e8482546079fb20a8c2348457087e39f43038153253247c42e88669154a02041d08e808c0f11a422b8eeb0d7a2a94779808107431ac47d34391803600b40908169197e4794479438b8f32131a151c38b15620e446fe84051bd62284151801b005a181c1d383a11af9181e25c88a107162ac41c88dfd080a37ac6388c6f054637d41d385b11afa498c26f888d11e6229c65f8d95066e4a921d3c6d91be90e46558838b072235a45678df487231014558838b1bd622846fa843f05460e440bb8d7d007a31c46378457081200b402d86072472104470184b925910e461518409080e2ac41c58c7118de1d9423384570afa15fc2028deb11420e446ca851309b237d46be843f027e24ea1c8c2a30812101c558838b18e231bc3b2846708ae15fc234845f11390e2e151846708ae00b4391894d0972521c1518391074e0e2a1c8c2a30e46119c016813907220e2e1518723129a12e41c58a5311421b8c21f8ae320dd1b8e45086e3154a091c995880310ee00e4234845715cd0e2e233801b005a1d1c0b4838b01f1284e22b8409080e1d9450947238e46294c371824711424cac400888d054611a422b8f3b24c610fc7a086bd15492536450824712991c8e39188a1048e12e44a6c94d14a51c8e0a08a5311422b84572872314a61b8c12388a12656200444682a308ce115c57483a70aee169496a8ae1048e228499587ff21560a8c22b8409005a350469f8ee311aa4b2483a4ae988ce115c2bf877915491c8e52986e3048e2284995880310ee00e4151846908ae35246a58aa50e4641bc21f8ae7a6ce104a572cab10aa239f40be893f15c712fc7714ae1803600b415183a182420e8256ed44310a606d48bc489da22e279a371ca53048e2284995880310ee0a8c371889d04da46b471a489d8dc6091c450932b100621dc9668e808dc7091c450932b0ffe202c01c82a3240249ec0c38f1308ce1b8a271c4031562378468a8d1308ae056c0a0815315ba41047978ed311e622742718a1295bb100c5588de108d2115c22f813d0282445c7974ad18812100c56e89970c5618d45418ad115252b7e02d91da95bb1024201861b0c3e184c4cd8ad113292b6e30d861f13352b5631a899695a31bc417a4acd8c26285a4ddc2230c210a8e7da8ab10806101415180331376143c7d38ad11bd640bc734815915aa395c8f887f30ba22b3256ac405080611148174ad1854626ec55882470a1e3e9c7da840315a23784732815901321ffc40084430e73100c234845f0e712b465688ab11b792b4621f803308d21024014845f02b239f46288a3323e239ec64a9368959f02cc4744acd88d21024014845f080a34b483291bb20bd26ee05982a311d31adc7d342a3848e2ac46fa8403207200e47da81590136200c43b82a30a1e3e9c47480810826098c2ed8f8291d3100c81c840511d1143e55889fa8547100c81c840520ae11041238ab11bea100c81c80391f6a056404d880310ee02cc1fb9015159a34fc6a0846908ce115c204802908be104c2e882a3015219948dd850f27a90a8e0598fa707ba281403f8987054626ea566c247156237d4201903900723ed40ac809b0ffe202c99e893707ba3e9c56680b31ce52b362019039156237d401c840520ae119c016920124f6418479d4ab195623f62562c70105e52afe4e7836313dd2aee4ca8635150d2ac635b80b51f4d0d661ac89a906be273a1acc35906ae2692548c71106160c3c3878a90932324040df899094a710147e74a3fa742222a51ec6b722a128ee00681e2946710fc01c9292945b223499a4739a7421ce482648e788d2115c13388e68c0f10146f5846708be4d6c3038e0292cb27c41ab89d291d3110482b48a188063f0a44ec4090806101c6898d150ec9226637b85ea912f00e409e846908ae091c1d38c8f0135170600680092156202c2e04861893e023c2a393b280ef11d403b485d84764b42102c1f5040a00c23fcc0ff064e1fe4382484d85fa2592423c0dd047520eea61835706de2bfa3fdc45b19751f1e0af91628eaf02442a194d08e2b21dc44792d48dc700b409a838f0275188e16692068917122c02d81910146484c88e462180ca186622592108c17136423c88a3276a28b22e0c18927390b3616680c926c915ee17d82ef249d15b63598fa6818b03140ac815d02aa35da264c15b23e1131e55988ff0d0d0df6388837c8027004c00b84f3096e118421a44c58a8a4d92239c54726c90f469b283cb93ce48121cbc70d0a4d0df63868b7e86f7143425b4375860e1834424434391ea11d420f43379bfa05146ca42f58be2098c2f542dd860e1e5c30542d9802a18a43138a3285a30194116860c85830a1c62442bfa15a282a055c7c30155085e1e482b3221903b619380cf0dc60b72074c6f10bd503162398a531ba101860488061018902162538343112e131a00ec01d0cfa1f8c6108085156206ec58b80e9072e2fc418c886081d31f8c6108085156206d45a583cb0fbe)))) (q (q (ReplayFast.packedGroup 6 0x286c50687f9141126a646e8abe934b26a41b789a4957f2b5455f4afd8e1a1c3c3f3493b9276184c30d8a869377102420289ba8ff3034c3fc410f880e101408784fc864f0c9c3824af7a05a110c81b4ae981ae2534518862d15252a8e1c88407080a043c27e85bb28350e461c8801d143d2a3e00e8a8f154526c623484570812100c44e86f103fe315a32ac655136226da32ac6570caa2a2a54bc6c10f4529ae2c38a6a8cf319e454b49c38cee270a56ac36f06ba272a40ec9fd103a2792560c35d13f12ac61da835d07c5261e4c0836f130d2a0e30f8a82913b1024201889c8e4718d43914a598c6a254a034c03b00d1038e1e680e29447169451145c182821702490c6ed124127b61339396912311f444849d980ca515a4eac37317bd26b63dd8cdc934700e4209494f8932253a438c33510e1040e0818b9492f701249fe49238562337a0efc6ef03bd01be24c806e803b1cfc00e490b82824a1247cc35511f1239e1b194bc910351c49c0485f891e3e02428c45927d5210e2208d4c903300f440c406984a641da033c06900cd1ff62268880889f055c22745c78b8e32323a9c46b27b11ce60ae93e487fb09248bb43a7803a0e4450f82b30526007453c83fd08d2117c202868b0f7a2a2c18b862b133d0c5e204840505290076149801d062e10421a0c139183d0c5e14987bf06820a4c547801d062e0f341d383f905f60cc4391c409080a2b6c3068a92874f0a6c149801d0ea61c8c5478317068211a422b82b905762b54335899b0cae0e9c10c83550e7227f41de90eb10be3f5442186a105051d4e1a082b3003a0d041498a8f062e0f341fc84050812424c549833115b51ce61e6873706a60e1c55d43a791ba3ec41b389fc862f1efc54f41e18b2a16fa00ec3a70a3e00720ecc1d9132a26040f0897a803b0e9c28a8341151e1894202873915fa00744ea8a5913da4e443de85090a46268c54b8a6b12460c5c58d473986820e9c19a8871057621421d3c34115820a4c3a983a706820cd45478b2510e21c341e683f501ba239c2338457005e15dc3fe8af704be4e4454687390de2119c2048407005a43d406a813915c2307c57447fd8c4a0a4c3e1890b148d1d4e292851905261d4c3a087c313b11d4e1678341066a0a4c5478b2510e21c341e683f501ba239c2338457003600b42bb80f70f86291c48880d30ffa508c3a289450ea626b439c8af71d3e078453747fd8d4e3b9a1a0c39105260d043e18a1086832c4c1c88b2d139e1ff41c88509141a14545048625081a28549c88ab1130e148c18b8341120d2cb63a08b129657100c20386f309c926b63e189ac964b1f0c53f4a8f85262a3c5924b2986520f1c1c183f481c711a4233830b078e038a592c7b50f5e2a6a547c78705262a3c592851516522bf459589e90633189420285090a3e148c5348a39123e103418c8a8b0f7a2c6c54a4afd8a2a0b1c57e4b2b8f5e0a4a594c7af14a92c963d787b914f12c6e213834095fb1c342348467003600b429186f511e61cf41e3838324d203cc1f34a8f87220a4c3d78a1e87230e4457e8405151e4e443de899f0c3e2a52547cafd151618945478a790a3e28e4206851514a92a3e57e8a8f147214940df891e951f2a2c312843d081a2954379871d0c6127565208a8f081a2962428c01b00462142485c40d14dd03460dc891a819f03444ea80cf1215288e57f87b914452c6637782f785ee185255dc467005a04e455d8134962f03744f34b1387420a4a586c40908063b5a585c409080603a257fc7cd0f7629fa39cc02f00361ce410943378f9a0cda57ec7c505250e461c8829295f702d47cc45f38dfe17ca57bc40908061bc42f94aeb881250ea574c7c312892b9e1cc90c895cb11a422f8ae38792522a4d8c65313612b8622b801b0572027a56ac7bf13692b3e1e4828e957716543d249dd96163ea2318c99f147218c454542e7972e2aea0eec409080600bc00d83fb0bd60b9c10541d9a14607640ee89dc9563287c149840507421ef43e18a171422109c2848a0c94a723744fe4a1388d2115c20484030cd61994136889c85030a0471c49c785f6435231cc6310c722a1a4a6c409080a2a0c14a899492772a4c3138a828c2f2b5454946158e1e1cac47940d78c2a035c51746158c2e1852465c0d3010922862ab8944913b1bc42f846158c2a28d239cd39104151c8e4e287bf138d08d623484570812100c479872b046a19aa17bc2f70d8e1962371ca350c9f18d44c4462585261acc2018fb88c0f4c3c688450f952a18944cf44e3830e47fa208c3fd14ea1efc53c43fd8f861f2454d43a794561f0c51c43a18722287c3df8a1a87231f2c3e28a9a866f1f2c53a42a3832247fa149c4051f9e2ac46de84031f860a4c7da81591fb20a8c2348457087e47c42e88669154a02042878fa685273f642418ab100660a8c23484570806006c01683a11bc231c421f83fd1bfa0e9c2d892631afa223444581210722229c41188751016365419b88cb0a7235a42af8561154a12e439f866d052617446d4803f08250ff67ec840315620e846f0843f18e200cc151846908ae1024203802d146e1d946be83fd101a223496a85a528a625546ca8aa5192235a21fec4031562378401e8c710066115c204802d104621d420884b92592284c70188d51b290e8601683a1146e3f641fe8e7d087e) (ReplayFast.packedGroup 6 0x2c34201802f00360eea0b9c17301562ccc319861d15250a863da8b35153d0a5e19b87ed0525035e20484050c72035c574894d052a18b44cd41bb837629fc5358978837706ec4b5858512cd06ee2c4858b14b906e61c3809e82e702ac0b981b90c6610320dcc1b9037605cc2048405298906ee0b9846908ae0a5c33281bb202a104414987ef079a02ac00d8023005a101462980830caa443408e839b070a2c4431885d515aa29bc0d8896e83770a5c20882930fde115c0b984690cca02ac20282b9054106e614b80ab037606e40b9846908ae0a5c33280ab0036008c202851701060adc15041b98fb602ac0b9829708d2115c332840505b6145c0dc83150ca6314a18ac627153506e650a89150372252216dc0ab02e60a5c23484570cca1014612809d05431954629429786720a5a14fc409080e2cf214bc173081a03745a0417382e6037407641738156119c2048403080e0a5c167817306e20e441d0865706aa0a7c19c8a1b1536294418a86fd21ea27f41d583ad076a027428b856f123616ec47384e503660a943a38973077e271214fc0ab02e60dc414f863314350a7e14b80ab02e60dc432b829f07420edc31983150dda0d54196891b077221b4435877d11120b6c49084bf12a60a843aa89fd071e156a1dcc2a507c627141dc89730b2a45ea196c3150dda0b3c3bd80d314ce0cb440e886b0aba06cc152895312e627142ca83e4876f02ac0b98371055218cc4cd807b0972246c0d98973154614b2152c2a5076d195e055829702e60dc432b8a1f1a860d5c46e89fe8caf0dc416789a91a8515f625f8e0b02ae49aa2adc65713690de6167837913490eee10583fa86e31f6c0ddc01d053d06b63ed801d079a0ae49c690b5109a255c55d891f035a4c144ba417381560a7c05581730c6629d20b9c2970ba202ac251833902e63eb41b18a5282e7128c20882930fde119c22b802d07da05cc1cd83850afa04e44a9855b1e6606ec09f891b02423b6a0b9c46908ae006c33589b5202a309432b8ba5013e05cc0b6906b1e6e39bc76f818906e108662338218867318cc055429781560a5c31989e4852f102420186ff052e081c2f8429f8c662a6a14bc6ff08d2115c204840318ad086637e8430837b08bc92540ed8dee1852074c963021e289a055c0ed140a0ce4515846908be02ac07482a9054a26244de83170d0e248c0db896281d30ce451580ed140a1f3414980ab0fd61fb43778a41077651c4204840701ba20f43b586db0e3e1cc44f8869713a600bc00d8023005a06f40df931314062422055c0ed067228ac50287cd052651c42348457081200bc00d8407004600b410c8a390fde037414b80e90c9a19944d886f1131243d436d831d13e21c7c1ae8ab110d622243a880ab0eaa1ba451285510ab6274c59580ef262503a60768339145628143e6829304321fbc204840301d228bc14f862b13110a7e18b861314610a5e10c80dd01da0ce45158a050f9a0a4c3f7947108ae11a4204840705360aa41528989137a26c41eb8665202a0a5c3c78a44843303740768a05067228ac3e682930fa22c4c30a40ed867203b410c829f079a1f5485a80dd0c2a1be437785308dc72d5c4c443bd88ae006c1cf839d0ede027c612429f81da290419c8a2b0f720a4c3ef86e30f720a4c3ef8b5a843303b419c8a2b05360acc15d80dd137a262410c838913e20ef414f8a410f7219ec327c72925ae4344141429f8faa185414986ef0f9228d2076ca39003a25943ec8a3501da0aec32740ed947200744b280ed137a1f6451a84050812424c30d8a3081db2a1c51c801d12ca1f641e680ed07e20bec19887230812101c20282fd05f613f43ca861081db28e400e89650fb228d436f833908ae0f343d58a2b08d20d545ae8909064e03b4467866b1356222432b829f200a16c43aa4b5d947200744b287d916b92a1e51c801d12ca1f6419c8a8716bb01ec3714a87947200743ec852e81db0d54017801b004600b4563839b13a603b4989496592ca2a1c4c44aff966628c24b2ca39003a0ce43f2831713622bfc518433992ca0ce45adca3516af1024202861b052a28c258cc1ff0cd50ce64b28339163228e43ee8a729633259418b8a310e7e26c457fc613145d25964c4864f146a259451c801d0fae2a1e599861f146125963278a350fba0a4c58c8a410f76077c502412d805e006c011802d0a2e24240dc81b32626258c57f812d12c910365288a35081a2a1a589c409080a1b1c37b8b13166d2cf616386fb0db5269e1b589a691731c3474748698e561bbc8ca469786ae22e47d68fb110d21a5c9dc4aff81de2cf219bc33714221f2450d4a2394462bfc5084b53803600b449f80f3028d2d3e00d802d22ad2d3617f830b07e12d2e233802d0e621d7409c81d68f6b1ee43da8a7496831be430a4b3d8806101c2ba84e4966f1024203861705ce1c4459986f722092cd63da87c914fd2cce20484051636182233cc67b0cf12cc67d98dba861f0c3c181883c8be7081c2f94b2f88d2115c33292770cd52cb601c9240964b0e6c5924a5994b2249a592c46908ae19ac0ee4987930e267a30bcadb0c2d1c8e3918adb132d2c6e234801b0052008c22f802d080a2acc507868696270a5449d4ad5805e006c011802d0ca653222f9c409080617ca483c409080e0b1ca574759876a1d623fcc907139e)) (q (ReplayFast.packedGroup 6 0x741c887ab013a23ac1ad833705523e5a04fc1ad074210f4076801d0722027c2338457245a174420484030036101c0168afd0fde1f9c290850700fe037416d820701ee0cb42f590f5046a09b4137908d02710cb6016801b040e03dc076801d07221eac36e85e50ff22aac18c809d211a097c612431981da00741c887ab066e18d419c42db88d2115c33582da83bb29442ab8a9a835b0e8403f851f0a4a03b400e83910e361c5c575843d013e119c22b922d0ba211a420484030036101c01687eb142619ac87a927705ea09bc07b8185027300b400d80f7003a119c09c8b53028e06b419691f11add027e076801d072208941d0401d87420d0414b809f06320e841b680ed03ba00741a087e5079a10141d382b9073623941f882fb11fe1c8a1d3c46908ae1024201866b21b90db604f83190742146c07684090806006c016836d0dfa08640788b4f074e2cbc86e43a788d210241ca82e50aa90db61d082970683146404f41dd813e03b40ee8a9b0a320e820eec0ed03ba03b418b83a68633027c28983a0837324fc0d6c0cf11f6034c49741738736423204fc1b9013e06b41a0817305760ae4149c2db052d06b61e683350fb20fd20b9c09f03720f3400d8029004600b4202890f07e20bec19883e4813f027c1b6807d0741027e0dc83cd01da119c22b801b005a05cc3ed81ad003a295414989e9165249a409c857f013e307c4ab42938fb60074076831901da0f141d041dd8c6a267a0b9c1b901da0a4c3ec817303ba1f6414b807f16490f1654d863500fe267a0eec0ed03ba09ae1e28a5512ae156453c41dd83720d0414987d902e610f41f680ed08ce115c2bb81dd052e115c20185d107f647c41358df90d5637120eec1b906820a4c3ec817301da119c22b8577080600b420883fb04d6307c09c838500fe0772208c1b905261f6414b43c5a846228449f43a78c362a52149c3cd01da0a4c20888710cfa0e9c54b434181da0d041dec46908ae0ae43354341837203b42348457074201fc1a0866b10e20f3400d8029004600b4202827107e20bec1f24341837221c41e680ed08d2119c22b86650cd606b42bb8ac708ce102400d802d080a185c30682fb07e22c941c280f9068229620dcc0ed151e06e43f183a1077301fc59986168707006c01680f706da446a0dcc3a100fa03b40dc87e5151d07662cf926509f906e60768a8f0e2e10f4076807f0542076419a870d08d2119c18083f1142630940dc873d01ba23ca0dcc457003606e20ecc0ed08d2115c017801b057202d4059866b1616084c32a81d901023692150c70d08d2119c16386f511e61cf41c182a107cd0e76541899486db006c01690cc85430cd4017801b005a516c07b86f5165e4e8c57580e307e20aec15c9134852f1024202893b052a0b9a0a5c40908062262079c1bf122d03b6076858b029603cc511829281e7052c079858b01da0e8421e829728e20a84164836d0eda1d6c41e829f00663eb469783590a32530404e8c9d2366317a1b6c58b01da052c14b83a10dde03cc1b68aeb166601fc00d802f041e02745688c2486db162c076814b052e0b241d0807f054203cc1b693a3073a0d640ec8f44873b027413d42c985921cc42ad42a18296162ca388409080e03743b5414b829606ee03f83a0829703cc1cf858b01da0e84017801b01ba052c1fb8b4d0fbe20f4612809d077a0fc4194820b06da0b9a0a5c58b01da052c14981df0541052e06e80b507de0fa422f80ed0566162c233802f0046052c2cf859925ca2ccc117414b81661f7c23482b30712117c076868d01e60e842338409005a10140a5813b24aa0c341dc414b8fbe0e7c0c0875d0ed215bc47940f38b1603b41d0843d08ce117c01684050c6203cc3d5839d052e03740dd829b15c20aec15983ed23f20e241e28b4b03ae052ca2f87690fe623cc0598c4718ba434c4128c68878b256c4959437126619ec1e2864e877b01fc14b8409080a0ef20ddc58b01da0e7414b83a100fe102420281bb077b0c1c57283b98c22185a0ddc3a100fe0e7452c858b01da0e7414b80f3077a0fc45a782fd0c6240541c48467080e117c016840502724b1c2cf84fd03763ebc0aa81431d210e7606e80f30e1a18c42338409080e00b42ad876b0e621d7409c839d1e7e1aa41db439d81da18b41d040f38b1603b41d0846708ae006c01682930542288c38686ef073a037447985190a4a027c2bc80f30772256c3dc89448c63162c07686310ca60a4c0ef8a228ca71c3431cc0dd107918c62c580ed08d2119c22f829705420a4c3b6876f01ba20f438990d3261e2d3457082b3163e24ac4ad8945128219ec2c28d4e8c5b01fc4938b330c3e252a2c5c3a100fe147c06e8b368adf1c442aec07f0c2d156e38686ef11e50e761ce933c86b30d644f789a713950db6204840328a10d6e1b6892f06b6272a1b6c36d06ae24ca206d4811b3d0bde0198cc881db0e8403f82f701ba03b417343e5941e1c8a17bc6ef0fa20bda1f1c46708be1e442cc43bf943e0aa44cf4379877e287c1bc89ce877f0efc4f4836b136d0efe1b989a4877718a44e043b988d2115c22f8c1f222e03121dbd1331f590e860558393880a4fc21b8c16d297506e61c281b8867327945288a9b0726254a19bc99b133e26044c5892716d20e4a196c927055224da18ad14d0fcd0c0618080e285b7) (q (ReplayFast.packedGroup 6 0x11a422b866b072a2cba0ecc3b9005d03b6067826b1d99038e07180ed052506fe3cb868c81c7038c12381bf027a0274354802f021e10f400e8403080a40ac6ee80990ffe21fc2c08e6101664c847f941bf83b200b400d802f00fa03c400e8403052e06fc0678ea683b317cc14b41bf805e007431284670812100c20390dd0dfa13943b68513086103e6017801b005a03e428d80f0837311a422b86f90dfa1992067c0cf037106ee23384570aee0e0c0b9414b803a11a4201845f0c0d04e600e84031a0504b600e86250ede100c67a8cf71079043e56d80ed80fe00ba074c71711e5038e201801d1f71035614090ae805f03a406a81bb005e03a400e862508d2119c00d8023005a1c3438b871b0a4614243eb87dd11e62ccc58d873d010604e4096821f12460f3c87d40d782b60a8a06ac409080a18cc30e863715260a544cd402f81aa0074312814b0376035c0df871711e600bc3c980e30fd500be204840501aa052c22f81bb01ae007431281bf0e2e23cc10c860901d204e4201801b004603b40968791005e14a4041810f136208d405681d905020eea0ecc01d08060adc32a81bd8d3a40d2017c02f004601ec0de40ed8812101406a814b0376035c00e8625037e1c5c47982190c12100c0ec87eb03ba03b410b41dd8566006c01191270105076606a814b0376007431281bf0e2e23cc10c801b0046076492580830562449a0ecc457037603540a5801d0c4a06fc38b88f30f22102420390f50fb2101406b82190c12100c0748467245a006c011802d043e020c877850f22f604ec0ec83e701db284c2f580ec83b300742018abf03b20eb4135901883b305fc0be809d075506fe22b80e9003a189406a8467029606ec06b922d0c66007420182db14ea077481841bb81d20074201840519fa110c680414b8e260e5a06bc0e9029623cc2ad86f701ad052e203801d0c4a102441e845f01d2035423384030036008c20286c10e5617ac58d8b3301da14a40418139025a248c15881d882730074201840515ed04b633c89c3139103b603d80d081d30c6c00d802301d206ec29181391362020a074c0ab003a189409680ed107a18540a580e8837728ac09680ed015623cc06a8a25003a18942338457080628e49168557037d04e600e86250fae03a60748a2e825b00743128717063503a63098afe81ab007431281bb01aa1c5c37e8a350c4e28ba06ac1bb01aa145418d40d5827206ec05588f3003a100c515812d1682290406a8319206616142c480e886330074193862481ab06ec09c80ab11e604b400e8625107a28ac06a85a706320c9e1f18503063728d431a86e28633007420186a9208504b60dd8a2b027202ac47980d5003a100c10c812d0632169c34e9044863304e40dd80ab11e604b420180d5145600742d59032825b007431283e30f2250e206ac1bb0272007431287ab08061b4c38f80d50a2a16f428b8a35206224240968a390dbe0c9c46788890d521d3a096c01d0c4a102420184070fc21dac502812d2031035600e840301aa06fe818801d0806086434e903e81ab06ec515801d0c4a102420284d90eba086406a851d0a0618244848a2707c628c418c8a410fb206fc5024319803a100c2c28677208903560dd8a3908ce10c400e86250f5610242038a350fde1f9406a90f513a60c6c4f841bb8632101400e8403037633f409c84090036008c28a851701ae020c37e90dd046a23ca18cc405003a100c0dd863319fa04e400d8023204a0b6c379851d11e6020c11a86a920550b6e2518a748377102420281bb0a3a01ec16d82190c122dfa16dc139003a100c0dd8c670a3a0b6c47941bb888606ea11ac01d0c4a11a422b840908061d6c335866503fe17c20ddc01b0046020c22b8139003a18942348409080634040dd84df11e608d486e85f10eb62c6211ac403003a340409c81bb09be23cc00d80230106189411a8b41107a40d458d801d08061a4c81b423588ae007423484030cca40d432a82b7128e086600e82350c4906ee0dd801b0046020c09c8403003a3404196862508d21024203831913621bf410c87ef09ca038c19882bb07e20e6c4aa90dc8633100c00e8d01065a11a422b8665063240d2196c01d0c4a100c20386f909ca1d744794319803a100c32a82b70d563fb20ddc01d0c4a100c20385150b7a06ec27282db8dfa035a0ddc01d08061894633813909be23cc0dd82358f1e2c6a0ddc4ff0a2a008c87789bb037618cc53241bb884e18cc54941ad832219ca09cc01d0806101467f80ed0886340a076c01d08d2100c22f87110e1e4c3c5188a410cee3442055c01d0806319a00ec1bb0039027e24192d5253610b200ec09f072602ac00e851f05cd0076076801d07222bf404f8409080a1fbc3f5871701a2183430483030f1e23ca068c39d0c2618ac4cb409f81da00741c887ab08d2119c22b84090806006c016809f113a17c41fd83a10d7e1b1c36e86fd0dfe1fbc81085210a0e01fc07b922d0ff22aac06881ad13da04e20d6d08d06310346076801d07221f9c46e83a101da00741c887ef0a421eac28387f900fe0e3c19b863501a2296209cc01d01da0e443d583a10fde141c29087f908ce115c916802d003603dc03f9021087a193409c827306aa0eb40be8897024e53540d68dc3089e35ba0d6c0ed003a0e443d583bf05521d644c1413981da) (ReplayFast.packedGroup 6 0x52c200dc01b0409018600d80608727006c43043918036159a1c7c01b2949044600d8110843b006c10e4221803608821c1c01b25e507b600d81ec86f3006c8fd436d80362ab21adc01b24690d6600d93e08683006c8e7433980364d7219bc01b14ad0cb600d872c864f006c96041fd803607f2190c01b24310c7600d90bc83e3006c0f842038036080a18dc01b08e100c600d8030863311348d14317861a01c4927430f8a9252ac3d443038ef20bb2180d4730ba247c409e82f085eb099c11f82f180865242176c48305da091c4af89b9119212e42d293a885db3a2c44692d50b4a4eaa173caa518a10b6e2e8919327410b2622687fa858f4ba420742c5a31645ba161c8bb23610ac69f488510eba279c2bc42a991ba106a10ac26f0bce0852152c4bf0abd0a86090897a853f234c44542978c86217a149c36f000909ae25a936484cb09945d242358b6e4baa117c795098d08b60cf8902844f14f495942199f4e16f40d74215a29212e423e85a10cda04f4a15420785aa0bcc57841dd919a06ec54641d98a6204b4297401185860b1400841bd8e020cac17841bb844623fa0dcc817281106be3b684792756091ca3288c908d61c1a0c7d1611cbd05ce059808120fa4584821414b8e021fd209cc451036e06cc0d78aa6826b02442a69120825b1bf489b410f8a72231a07fc4b926c5038600d80c1009248dc09a9187035624f4082810d23ca0bb407840db81c2000c06d40f980b6123c4108003240103ce195820121e503b687b80b681d3006c113822d0061038e5bf90cb16f5034600d914522460d2a067c6f109b64d8a055cb7b11fe2dfa031c141233a3242017c14112e100b6031822e8053492c5614023891e4ddc93d90af031e456a00ec449267d006e055801d0c4a006c3ef80288037006c36e802f0156008c3268aeb0a32006c0168a8b0dd62952016c01b0dce1b945254023815600743128023005a1f4458d402d8046006c36e80ab0e1a00742348457080600b43328d0b043223ca016c01b0dba02ac00e862508d2115c22f8405113a2bac2638bbb0fae00b2011c01b0dba02ac386802f003a189423484570812100c01190491a1e20f4332866b05ea147c016c0ab005a26c4234845700361b740178aeb0cd6284c076801d0c4a146438d8b2f019d00b6055801d0c4a1f7c0744023805e02ac03e807f00361b7423484570812100c011802d142619ac332889d05ea081c28c851f019f03440718301037500b600e84030379008e201801d18ce02ac3868625107a06f200dc0ab003a1894011801b0fa21f7c0748a1516662b3200dc0ab005e0074312846908ce115c00d802d01da03cc3f187d90a3215dc15080f701a205cc33580ce81e7008c50f80ab0e1a00bc00e862508ce115c2048403080e101428c851f0e2e14342bb8a0914221fac50684a70aae43d438584c3204e341c68289ef112a23cc39288c5043217ec3048a1681db02ac292802e804700bc011831d063e01fc055802f0a4a2402011c02307b600a600e8625015603a43e8802f166600a2074c0ab0dde0b24386801d0c4a2bac3ad812d0cbe0a7c1ac402380460b1c055870d0dea23cc38f83db005e00743128409080e147c28687eb07c6086487a802f0156146428f850d01d21c2c20484050c12119c22b8577003a100c076903f205a343482284e909d616ac53889f50c0217ec10a40ed805e02ac28c851f0a1a03a43858409080a182423384570aee149400e840301da17f42fc85ff19f640a481385ab13ea244452383b501fe507a076c46708ae15dc055801d08062a545388a4d13f21a4c2ab835d207a284c80c40e988121014304846708ae15dc00e840314d2290c52e8a610aae409c2fe903e81c711a422b80e30cd60de457586551f61038e068802d003603dc23384570aee4232068c02d003603dc23384570aee007420180ec80470f6c055802f003a189423484570812101c01180cf142619ac33289b1113a1bc4131851f0a4a1fac87a899107b6187c1548a95157e3e5a067c023015600bc00e86250e2e2bac014c07f01a1008e055870d003a1894204801b0052008c01684051666283c30483030f1e03a2055c02f003a18943d5846908ae101407180cf01f202ac0798711021e148433287e726e2141c3c788f3120e144c36e87f9155604e40a5891b13ca232c528414b81e61c4422b846901c603e4332801d0c4a033c3f38405005e4dc43c78907021e14843d585130a0e02ac47986dd0ff22aac92f83170e0a2364437863512fa261c1524139805e043c28380f3062e263431a8a64821f03e4067801d0fde1892079c0cf021e00bc50b813914e201f40794139821e2a4c0678a17064203e454a86df01c6193400e86250f5611a422b866515fa1f9c38288cf111204e4483871f0e6e2b043a84139821e2a4c0678a170642007431287ab01f22a5436f802f0a42245c2838a610e0a233c6c489e10bea144c52640f981c60074312840318ce20f40a5869d0271033e071801d0c4a1014067830f01f20c5c47f82e681f303e415d861681f3007431280cf01c61dbc5a68638819f00bc2ae81d908ae11a4071801d0c4a19940ee866b079a1f6c38783bd005e119c2048403003600a4011802d080a0c5c3048a0f0f1e0c0c47981b90aee06ec13580f91d9a01f406741bb964a44340dd41dd8652)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb2414040238d52110c008861100460c642ff40a38d6e1852011c443090616c4252888b1016223445384771936052402d80a3030e008c2f387b304de468c10a807f08d6191c8e0820d02761c041a682f905dd008e22184830b621294445887f26f63f9c22184830b621294445887f0b0217dc405805b014a09f49bd948d006611dc0468fe30c3a338c29182c48023110c01180110b31008e05a80230906035494f888d10ea46b408bc6b71f3103560a48483253e223443a8f47233e1adc7494023816a008c35480110bfe02bc0ed804d06e2120c94f888d114e16c40a486b71f2e38440ae82d522de113426d84b905e646244e68beb084e3932011c58900231aa400880d5004602d408b44038aaa40f208bc55901b71adc7f740238d52004401180d5816a120c94f888b1016223443a869d0142052406d8117235a035208bcf710db23a8206dc483253e223443a805b0d3a48e40ed80db235a045c23e82c986f23ef208bc6b71fe5036e241929f111a21d402d923903b60524201847d06f2189c8cf8f6c802302d400880db0d3a1adc80640db83b61aa4008882508ee3f741bc8fda80471adc05a8f5a80231aa402d81db09064a7c91c888b10fe16042fb87090c0202d4324869d009a052406d8eb30d6e404c01193990021036e445880b215e09f423b86b70b160b22011c3711f2d0046445808900b6100401d801102ae202c2d880db022e008a164d00f059232e2324c69d1ea611dc7a883791e9d189e7508e9f06f23a720edc0b50d6e3c1435480b50a4a458435b814903b63afc7f98625007a19020edc0410d6e14940468cb11f2e050c0578627017619240ed8e468c9300f4320896d1c9a0db4319464199222034407887511063512313c6b70a4a05240468e1100b648e434e862683b73244161880f1fe2220c1b681db1fe918e634e8fa48c671a747284631811a02bc1b68e291c9a18b62ed93ae8c4f3b041b68ebc8c4b2e44727456b8c8615ac0f645258c22149405a86b70c4a1aa48054625829202d478d8ebb027e02ec04680af1c9632440c482c3101a203c8048823110645d40ed853325c64032292c5251f76184605a8610858b1924162461d9fce32e47f146118d6e184478246158d52512a308c4830c2a16c494f888d114e184230ac6b70a4a3e62308d399280d058e01d816304920b5451d824905aa45b2292c0b50c2a184429285988c2f190c291849d0cda0c6c1d287750a8a52fc10945258d5205247ee869d23de1adc806817f1e3632b42924615816a052436c86150d6e02bc70846158db205246578e868c2302d430a86110d6e02bc72546158c2202d42ac85848c230524241929f0db2223443a91ad1d0a32bc0578e0c8c13216432042c380b60b0a303c2971f4d052622180b5015e1adc71b80b50d6e016c91c814912323e822ffc0af1c8117f67fa85f986da3fc22fac873233d052622181488a4302cc71c41498292148494185f3815e38e2290c6a90a423f7423e917f0a4205247dd45218a42052494185eb8d523efa2d0c64323ea4e8424e8f2c8a43016c34e847d0292120c05a929f24721fdc657888b030e1adc290864323a245fc7f8459f9e0a162e1bc8fa0829302d40a445558d3a420c7c391ad26b6022c83e41498b1605242aa8fdc8ab346b49ad85588b1705242c58599815e38fa2c5c0b50292016c91c869d0ab216148f781670d6e40248068f1b052e14960c485251f4d161635b8f5a8ab31a7435b91ad2012022c8064149816a1aa42ac8149154a1adc7274559816a120c94f8caf1116202c20586b70ab1052624180b5253e223443a91ad0b0a229c0a44589815e389a0a4c5b10d0202d423e808d0d3a1adc2c491ef04de02bc0b38e510c864b1439f81488b1302d47a1458589064a7c445887f00b61fdc657923903b6061c35b86b30a423e9c14b8f5d1e3a059c8f74579923a4a2a117c49d045d15be14b877f0a47127429145478a8e0c6a2b3c49f28d9159613692748ac34c94a4288dc8abb09f44b0455b8d0a1f9a2acd48d24f6061c7cc8fa11e0a1b642a492ab1d49155e7ed885f1fc115563588f9e8a5f1524a3f45258b6a4b9a291c5470c960c6a290cf21255a404228dd1ef1c1e059c70d450f9d66059c78841a386220c2c0d190da89d716dc2cd44e9811e0db455244c39b2629b46bd44a78c86469a238c155280511a616a881888cf010465843bf877e3e9c1ef8f9688c714f424f831a88bf4abc2bb44578b6a16b484444518b6a16b47c7443182ae35b2213c5bb1f4d104609080c102d229f2204c18515e5101e71580b31ead071e147841a81b7223444988a7102a20c42b280db06de071a201c05b0b623dbc21f86d925ce48e465781870805101673080b31fe5038607085a088073a7c78092ad1f190f9600b9290878b10fc931803f2221027e321809f1ac20f1491c888b1bee4b5414b85b51bf9027ea6585f7013e16d42d68dfd276237da1f1c15d13990f1602d9239274212746fb43bf87ba196a1ded2130e710eee24e930f217e0c6a1dcd2510061035606a8e62829305242b085330a720c6c24e89051c4905260ae8148876b38fc9c3829727290e9e1728a8d09ba04849a34301847e0c021d0c44523410e761a48462871712741c5439b84ce1d8c962439785e6061406294a6872b127451f4345868a04ea102c68d0152) (ReplayFast.packedGroup 6 0x4b8a253d473269e32fc26944698c861a1a201c6a90805109e2dd88b90a561c6c0cf440584da4d52164c0110592004435b8daa88071acc70343c588f2129a1cbd0151b5d0e5600b933a869b191c2a342a98c8a50ca080c0e9141d022e04581010022365a04fce0306da37f2045c08b069a0aa404f8395072e190c02380330202110c008844d076a28742ee86b30d12222c405887f274242bc2c0849d04fa17dc6348e032336106a1e1c0a1002202da1cbc2a900b6110c91c43958d3a04040d8c0111b75027e154808b069a0404221801109060e5c32181b10786027c25283951bb50f0e2d8808a872f1a7408080110786377a154c08b0aa20d3401981010886004424182a9072e102c23a8047078a100c0598c4714c6358c8bf834306f2307c0be89388807011c23a844d143a12e42d884a5111a229c05b81ed080649321e2c047089a287425c87a1078a100e23a917f0aa200cc2508c1f02ae312c3fe43c588ea45fc0ab8d52872f022c0808011072e02cc6ae83c38bb60f121cbc08b020200442d8809f0d6e36fa154c10100220f0c34e82e68363022c2d38405013f1c548d6408b8806016c1a681010886004434e86b70d66022c6e28dfb1bfa027c3218dd908ea11348bf83b513da35dc2f183971ba1022e359869d0806016c1a681010886004424182a9007e46b4320923910e621dc405888f24f612940c381b503621694213808b1b6d109e7048e010986364c9a88777097211a46e942a9869a100c359869d02020044154916100b6040422180111bc20a5c91c8dda880f45846d74405820200446d7440382020044164834d00660404221801107861adc3598dc518aa356c7d3828308f2023c2dc803f0bb64ebc6e343c38202004434e86b71b950ed623a9118869b1aa41a6438b893a168c2358690869b00440808db885cf02cc6b3422790ce089c0c384e7103e49ea164c0b31ab10aa66fd91611bbd0a0e6e291611b7d0a062fb9485055204ea10cd3571f5d081e0ac8f62820308640598207008e113414081010d3a110c24186b3050611d49108a1d09720b9c32182c91c1a3a8c4f682971d2a3a740b287a085cf3a84164c03525750a0e35986a90166113422187fb1f2238cc7c9805b10be48e47c642818202081c8b08f4c84330a0c10c8207020210942268047050211d43218a1d244200cc86786b7097213347498cc124b227cc1c58f5c8507040434e86b71ec10866103810122c21612103c2e71cfa0d3410381010d520a0c10c84430592016c3598f8b052e48e47c2434d8432040417386b71cfa3d6a173c1011e8d0866359810104321aa414182070c8644f422182e705da1db47da80b31c6a28cc0a6815f1e06443c75142e7820208643548283040e0a6c22184071ee6016c14b92391ed90a0e1738f6e84330a0435981010886120c35b82191ead0a0608086a90d6e3d7a103c1010d3a110c2418f710072081c95d8f88840f040434e86a91f22110c176876d0d663e520c7c64318fe44f47da41018906110c01b86a90d3a0404140818f00b648e495d86b31fbe1134141907d210a1fec42f418f8502063c08084430d5200cc01b869d0022120c95d834d016611340238e77190a488450e84751c2a136c26690cf02a649641cd8185040e39521a6c0b31cf10a060808483088600dc354869d0502016c91c92bb0d66100c7ef82838c86155a140c18f02021a740598483088600dc95d86b70d520a0472e8e79235a21dc44783b509490a066288404831f040424184430d6e1aa401b869d031e00cc87492bb19da402c8068475089a011c8bf83431d7640240a985ad1341063e080818f0906110c01b80112576249210dd00d1cfa3fd20c7c48308861adc01b80971366200c43b91ad0b623fba080d1610502110c0808253031e028410d8081058a0bb4359936a84370404129824705021aa434e8fbf08f2318c359866b227a4daa0c7c10104a60a0422184830a4246b443b888f0d6612942d282e7058a06bc7da410185020a6c01b84430d521a7404384830802109404b89b30ffe200c359880b10fe21dc8d6818f215e49ec99b85810436161c1e181010bf60a0c420883f113e13b435d84a9110a21520c7c29b006610142d680b3031e31f47318e65093a1e549dd8643098d0a068b0869d00220d34213824b1f320a0412644278886016c91c80370d52025c35b884321d23fd42fc8ff2869b1aa41a6824b0c4a0a047cc434d806e110c354848313661adc2d690e90c4a0a042fe4303893a19fa164c0b31c5d0b1621f8302850310fc24182ed0ef21db47cb8fa704a6527a10ac43f00224d6c0458e0283b702ec1614149800a429416981cb039a1822093c75b0fcd03fe05f923e81ab190c62440238ba203fa008c0b50886035435b8011015e18ca008c6b701aa00440ed816f029202bc70880231c8e00f4354862523de18c206ac6b70c721adc00881db01aa049c23d88250b3d035635480a58d6e3e8a011d161002302d400885990886004401180a50d3a4032052c9af1fbd008e2218525004611f402d801106f21adc91c900880471aa47ee8011816a110c35480110292120c3088127004602bc94f844f1116202c43f80a50a36385a052c149291a4dec75891ef08fa049c28783791d5d008e30886a90046120c94f888b101617cc24180a1291a016c7df80a508fa)) (q (ReplayFast.packedGroup 6 0x3eb47ec8fd102ba10fa1e1d30d078510fe7e98fd10b52122a216c5ab091510a67e98fd11f72280475544278a9e173425a803088071be48be868109c90f0e36a854f0d8a17c21d9ccab23a50e9e47f8334853b02440c0829c872f0244060803087174e842fa4163902a20d40b143359a3e1a2a0e8c1a32289039e048925d0635039605481010d15019e0e8804f011e019ca2e82110442039407385788607013c07b94a90af10bc645e84a1261e013c047806705e207d4171801b0442039406180bf01ce15e436d923f0c0a4392178c2110592172c64042ed958e0fc419a82c98422172c84842c58b9a00c425a80ca844f02cc1134281802236ca12fc1ed07261312113c0111c79086e04688f50769068e18388ff109105ce23e864323de4b143ad8cad261e19a49b2854b02fd041600893ed1c7902960578d74813f191c4f3408b84be51f202ec3470e79004635480108033056c75640118d3a00cc04f808b00ba02cc0528c51002205cc0828fbf047e138400c81591f6104160598c51047e00cc082815b1e1e3bb46a384a682e7027c02e80b300660294628817322c23efa0b9c09f00660174052801102b653ca082c15b20790046019805d014a00447f3401984be0062008c01122c20412008c44300ba00cc0528fdd02e6041402e8033014a02cc04f801109064aec94f8001111a222c400880b10fe0264216842b048e17dc2738e41247242bc93d80f904fa061c0d18fb117560e2c7f141a380ba022c11f83a682e7110c019805d014a02cc0d1805b013e120c91c8eb1006a282c4d092bb0ffe169418181728347027c2418e771c2e16c4854410580ba027c0598033014a31447df40a581160c64045809f014a04f408281a3043605640a082271a220e5c80d4227813e10fc16282ed0ee23ca210dc1a3014a041404f821b02a63b4210dc09f058a08660ac82268347029408281a3027a027c10d82f50115068e04f818f82b6054c7744105820a022c131809f02b21acc0c74105811604f404f815b02b2054c08281a300b6022c3218281087e48e417a82188347022c04f815b02a6041402d94f5087e48e477286b3052e3baa082c13d04c602cc11f84d105e23852052c0b3014a041416481a3013d0e5e131825d82ee0972164c09f1cc610fc17686b30eda3a0a082c0a5013e04140d1ca331f810416059809f1cc639f473c40a5811602cc04f80a508f246d42e882c9072e110c519805b24723ef4082853d093a068c3054397811602941318c7f08f246d42e882c917761d84221809f1466016c0459239072e0ecc767439780b6027c22192391466120c4d08a0b0d6616943ff8303208d0b26059809f088647c471c40a5813e029451982c90503016c2219239050240ec14b86b320810a0604f80f900b6022c321868924721fdc4458187101621fc2d093a1215e1604060846104fa0a02164c0a5013e28cc02d864305923b342218a0b057e1ffc8e8903a8593190c22185b1013e28cc02d84830d1248e44d0888b23a23b3a052c0b31c7e02cc04f8e7d1c71017602e80a50632022a113c1531d91086e0ad81592045017608b805d0436089c04f86b7146600e490081531e3e443c75f4227813e0b1451986b702b23e5a10dc05d044e086a082c64308f20c740824227887e027c176876d03631adc2b6405d813e01740d88fc080bb01741138fbb013e016c2219239090632bc2d886890fee056c44581871342202c43f90af266e160413e84e70bee3a9c35b8f1509a63fc2113c09f1cfa3f7404f805b087e48e473e86b70d66181c804421ba02a390210ad36d07ba061c2ae82aa80bb017435b862480bb027c02e86b7043506c673e8fde80bb00cc32186b71f321adc221809f0116120c01c8e7d1c9606c475d8121042a02548f88a850ffe20042ec861310fe2234214842d0ebe017210ac159005e4fec7cb41b18d6e1acc7d388bd0942027c73e8ced0886120c50581530ffe26848f88a8510fe16942d6861309724024214879509ce1674559924b084d027e34e809e82d71de44b4409f813e06c2086c47921c1027e086805b0886027c008816b0d5248e46ff416b821a110c04f82c90022089c201410d802204346ac4019951a05dc1728018821b02cc0088d59021a4584164410d80220e5c04fc10d00b60b2423c85510066022c00884430d6605ac8fa8263236a2eec63f85d10ec231c46f09365042a48e4207809f1c0612e401292048767177c321849d06da4c3c01283d082d70f0c086c2c908f200cc0458011021a098c8da8bbb18fe17942ef8761131e1acc6b4410d859211e4019808b00221adc3598d5b18aa3e9c0f6935f078904263bc817704da0b941d883b3078e0d4a082c64308f202442a1816b14da030418d81ed230e06ac086810502124fec00d835b23f24c42261c26d1c610b2616480110d3a36ea164c0111b6a110c164805b002248e46db84430592120c94f888b10fe16042fb880b215e09f4261909b0022100a261c0111b6a0b2402d84430022120c657929f0fee48e44458187101621fc85793370b0209f427385f709da130a1c5d32511ba0e2a276cdb71b02134e1c585490ac1130e164844300b648e4657801109a61adc26144d38886120c94f888b0592016c91c8643011600448fa93a1093a35e42278dda898743a46b78d83089e36fc6e384a98a92) (ReplayFast.packedGroup 6 0x3eb48cb8643011a11f4193813d03b638f4140c1ed26be15aa0edc0110502400c0ed8eb8850300446488189102220b416b8fd28437086c1404105820a001216dc7c9160908f623c82f30e021dcc2bf4105847a086c082423d80223e7423c821b047a0de42a184790022443c1dd804102de0dc465e8fad05b63f4a1ddd10f22c2016c0088d9f1bde375c6ba8441007e176c905880d106a21d41fe84151f5a12e408642e590f60ff216dc011032249ec408882d05af3aac2388fd8847b11e410d80110c8608f4193808d1b6508f60088fd3014200440c8927b102220b411e824718fe0b5c7d694e9016d0b5e1248efb1f06050ca01423d843608f42338280847b004410d819124f6203441a882322c23eb416b8fb90082064493d8811105a00442128f4b05ca4c7416d84d9024208f4393811b09fa14ac2d294151e150b6e0c88011225a0b6a172c13d05b70044785927b101a20d4161800d216d0b5e6cf8d8b1bae517c85b800d24610b1e13889548437086c0028011054745847dc421b812602dc002821b054600441638479012607b41ac854305ae0b6ca2f92dd100a20b4172838b88f207b42a083c505eb177c2f2898e85cb0b9435a8f3a85cb519c7ec42db88f207b42a0853f0c86130c66d936485af001400884e91fa50b1e2128ca9087d0a8e42b821a844f482c81941658a460eea0b1c3e10b660712052c0a51c25058601b9200800b001421440fb88ea212c321849d261e131c3cc88a324b10016002922301f503f60088eaa800b03ec002816102c6086c8fa80dd00b6123c008816527ba03f401b80950ffe202c857827d008e11d43218011084a03e414b8cb7093a03549d0868b1e7610f48678343037606a20b2c0fb000a05840b1821b23ea11d402d848f00220de40b282bf08ea0de40088fd282cb3a644c98edd006e0a8a0b1c16502c503f607e8e9882cb004405a8db281f703ec113816302c200447dc805b0c86004422082c71f5a059496e91f10ffe17442ed93a108aa12748c991b5048e476c7bf42c78882190ca59880b274249ec230849d030e521414bc05b0022482c6488f3481f7089c0b18161002202d46eb8441091e0224321840105a621cc8d68d9f04c60b1c7d6815d05ae20344078811110622cc2c085f701f637bc29a85ab03221f042c884550f0e11a207dc64305a623dc008849d052e03ec6fa87870b660f7c3a4861b0f9d0b5e02d801124f6482c64881871bde362c24e932511ba03ea169c05b0022202c9d0920b093a37ba163c011016a375c220805b091e08fc17a947302d217446c58c91104220340019280844f089c0b181610126016c247801105a652240c282c71d9600d497082bf01f247fc3ff90331e56061c405849d0e5e42bc13e88dd25190b1e049801108820b1c8f882630bb61032169c01104ce3ee4163c643002211040a4899325ba47c416d87fe844f058c1138160853714d416342278c86004405a8dd71aea11048cf838b10f2127486293f91bdd05861138161000a00447248425094d086e0088f9c82c3041400881611f5a05940b1821b016609fe0088e5b13b638b210dc263020a190c0088425016608fc72d844123e217448c986671c8a172c343821590d242420b1c011000a3e720b0c161020a0014113816283bb02cc71e41cd8b9607720b1c0111fda11040b18f590bb613220b1c15b150a47c425c85d102420b920b0c105002200140b08eab002205240598e5a82c3004475c8fed029311048d9400580223f4414d847522fe0a6c0028443042a013423a80111e9608cc0b08fad029220340b18eaa829311d402d801102920de40e5d20b1fa5058602683710293004466d8cd7043610b207ed4b91df5001610a828108860a6c338847500b6123c044864d002210042418cd519b6336466b8f4b008e11341da917f046600dc8f48a1d0ba2177475588070ffe200c25c90a52316058441c880b102e003438f91ff215e036413f80fd000a0b4c16b90a5039a072c0a487f110aa14dc457444386320a6a216c0111d563c2c3418fd2853700447e8829b050210b42218441087d110e0088fb8887f0044221442d842a0a6c1408011085a3eb4127816501323ee401c8842885b085414d82810022134c0088fb923663aac09093fb01f23c2a14dc01109a60a6c10a864300223ee4008805b1e964cc4439880b2742482c24e8fd285370a6c214c0111fa10a6e00884d323de04f410a801105360a5c6568fad085a3f4a14dc26f08fa190c33485e5258a023410a829b0ade10fa14dc26f08fa190c33492c523de0854050829b0022109434083a5249e23fc19a849d08510856262821509c30044269c4411f71129e023844d076a287426684a6842b0854262c011084a011c22683b5143a133471e84a788ea190c25081ed14924c3c263873524fa49742a742158022041410a8fb90887478c7a54215863200447e880111c7a13140828011094e3ee4321805f008a041400891b32656110c40388050ba218ac422882d080a08547d644d1917a128404784d0842b22f4250808f0022109410a83dd0b560aac13e868b189202b408094351db913463458c49015a50d408044c580221ad47ec42e584da0b92253c247049e3eb47dc815b2366110c5428eab0ba212e409082e585ca453a241c24b1e95110e4d1887d10124bb47e8443f8022))) (q (q (ReplayFast.packedGroup 6 0x11e401987ff100a202c855882d0d660ae40c4814111a64a8482380070eda4fa4095817b0a66396215cc75700663c8c7968f2f032216b43b685bd27ce0f6c440419589121d5c21686b705721b347f88f15032a10a2216c4891eda3be40c884298ebe050409742b98eae00cc35b84271002223499a875f0d6616947f89047089631fc3b682b91101109e01b8a4f296a0252203d161019506fe20380cb81aa49bc06581bf084e00e42168e2f085239d2216c03925da200c4008877111a11141d08912884f06fc06584019aae10b46b14207807e18b20f1c03f0801032e06a926f037e38e401982cb019506fe06a926f01aa06fc0f1842f040e1224019849900ca1114225894f26e6238c21984f308823e140c888f10ebe04bc77e813d084e3a6a220c4450072176c9d791f11e7a054c1138ee4840f035493781bf03c610bc2228207111a1d7c7d78f85087f05649474207900221d496e9331040d10be6d08df7085b00fc214c5db088a4eba0f1c1bf01aa3ad40f1439780860e5a0f1c49908961114344888d111621d43db93311b4506fe01980d503c60b2c93781bf1f75109e0218121018232fc94a41bf8932019422588e309ce13ec0df840982b644547de41bf80ca238c2738499086601bc24480330c86376c0c88151116e1acc40986b71bc24c246df827d04ce06fc42e436fa5524aec3ff843d0f6d078e06a926f03c5089e021842883c7122406a806503c6112c47182270196406481d8f6b04a605640c885ad006e26cc8ff86290c6e46fa065c0d508961264219806f006611d48f587fd018a032c01385cc844f37646d08dd11bee11d43d891eb0b5a13fc0628227081235da0f1c03301aa126403285b103c6112c471843309ce0dbc0ad91151eda11d43d891eb0ffa13fc0c281a518263bfa1b7c42d1b35078e24480d50932078c0ad8037012a4aec3ff843d0f6e3ebc12984271f79078e2d8803301aa1264032844b11c6139c2168dcd1bb605740c887b70d1e20a4419888b114a002400081c50ebe24141b9836f0c6e078a216c44b086611d43d891eb0ffa13fc0628185034a304c55a81911b1d10a692883968597035424c844b08660b2c05b442780ca112c47184750f62297c06585050ba2072485d8ec4882b0b4c5274401888a278c1d040cb80ca112c47184f309f61264219803308ea011c3d891eb0ffa13fc0658031089200cc24c8643261e0ff40c089390946250a1fec47501ce297a1ddd383275d0e6e0c8911d1052234c784438d832223f21b8c5b50b5a418a06ac0051f8a001406a86b71f350d3e35b8fea81ab00147e280051c76037405a800501aa1b341a78cc71b3a3ddc1658eb51ecd0d3e366848901ba00141a7803719a63f1c16592bb088a3eda1a7c6cd01ba02d40028c5d1bca16c41658dd527de00fc99683a0859711d41da82970736496206ac0051e920b2c05a80051b623eac7848f07149e06243ff880b11a61acc9848fc901aa3f3a19cc037199607ac25c913a8597001405a8db11f5600dc0ac8a4f1006200443b888d07420b2c7db843d008e0ed49108a1d0ba23aa425c81b885970244344875f067245841654339812241642549026855b0ab46d8433780820dc2193c4270a9e12c459142f3807247a4401887705e50a9670588a905490bce2ed84171fa212fc75540d584fa035216bc2d729b10bbe22289b885af094c7b242d3900621dc1d042cb86da40a2161c8ff08350ab61258f9a852f011c22684cd14390a061e28c7f0ba2091c5964243848603cc8ea842284ff45740638030844f11d417987010bc64ce20dcc2d50f8e01a40dc8802843709b499341058cc60cb453b40fb88f2150c0f64005820a02d40828011084a190c07d82630436089c6af808f05121284946800508f231fc19c81a32369089e008810501f647d410d8dd718c2098c06e84250c8600149f78479227a31fc8da8bbb1f5a37d42ef85e50ec208dc8aa83271bde0f7c16981910b5e20a40e2813d0c46517a10dc1050c86086c008810501f647d40028479236a1744a4489bf1f7103ee082864301f6086e89e800481f703ec00241dba41641a207dc01101f636ca0e5c5af27c503ee07d80910c8611e42a181ed064e00449eb94890396458413f41cb8022076c0e587ff01360e340ee41cb80b6004440581ca83b7016c00882810ffe202c1138adf1fa503ee00280111f5a03ec6c58efb04a600dc0828643225e026c3ff81db0166388a0edc87f1016123c02d829724f642bc24e853d030e09f434585f7085e139c27540fb800a00440ed821b1b66190c23c8327011e00447d680dd084a05349eb80fb00220a043ff90ff04fd0a06995809b006e3da210dc64308f2076c193853d093a00447d681051b6605349eb817b047a24a449682ad05724a3449a884f06ae24c20eec037006a3a620edc0111f5a44bc6d9810500224f5c0ee801103b605847bf41db8586234c0019198820b00443218105043602348f7847d04de012c09e8005270a2e941938c7f1f5a0b2c0ed8cb71e323cd479d82810b5e122c71141db820a086c1658005009609bc5d28c7f07ee00441df91970c86023423e8327270a0b5c0ed42cb809602341658073066d0b5e7d6871306220bfc18586bf0d921c3c69a81a705de0d3c0c58b4316720d7c5a241db820a086c8f78005009609bc5d28c7f0022) (ReplayFast.packedGroup 6 0xa8a052c0cb01aa01940bd840b014e02d402080a51cd63df480085db032a3ccc0c4926f01b6190c046847d22ca069414083c31f5a081c55b4195814a035405380cb0932019419b8fad038205540ca8eda8383032c0528e6b1efa05ec01f80d50bb6029c05a9001046611f41bc83371f5a09240ed906903220f74321808d22ca152c2a68d310ca2010403281c5280607042d2906f022a112c4a7808300de1b6c12287170ece0cc43f741db905620a441a880b03ce00240ed40a581aa49bc05240db827a52ec1db40a5814a035432180a7011a11f48b2817b0816126403283c30896238c258854f065a4c6a052c0a7016a11f406580d509320cdc1bc8fad02ba02947168f591efe06442d582a0814b032c05383371f5a057423e837901aa190c04691650a6602d4049817b093201942ed844b26e6089c06d85ab03d20a9405240db8bb63b7406d900283d305740c885ab0f6e0a94414936d1d71029e0bd80cb01aa029c0f48e6b1bda3ccc4788293a4de41a20f4c0a702f6032c06a829303d23bec71688f1059749bc7bf41e9a4de176c0ad803909322a248f892a9087a201c3ff8803100a20e48558877105a105c25c82cb1c4639b470992310b56010c672800d121608c40f442cba5521ffc855880710721edc79a8edd0312170497f80430242339405c823103d203da149c0cb1b65029e0658fd101aa49bc053424383a60e5a053c17b0196035424c80a71b3e38b47bf803905264aa2053c17b0816032c06a8065007e176c0538d5f1cda056c9548a890a6a16ac4038e13230a20e402180c1072e1cfc09081c90b8e0ce41238666814f05ec2ed803f0196035424c8065048604f40ad81571bde35d40c885350b56010c0608397014e21cc84e8416814f124c321880b110e029c2c8827d0f0e4944348424382f6176c01f80cb01aa1264032824325522a248f888070ffe200c21e883910ee1edc20b8edd09720484672804301820e5c07b8231039207a2121c17b0bb6032c06a849900ca190c6f785350b560a946ba83972186253c0e9417b8196035424c86430486023423e80b50ca205ec8b28fed1ed2396c818853304660b2c7958189028a0b947d68681195a3b2c81c9175224a058a172c2d7028a062424985ab06e65072165c0b51fda11f4321833706f23eb4819815d04920f740c884930b5607144178829108a221c155878b0b21090e06580d50802090c6eb8e5b1ed240c424c82e48487032c1218cd70595090e06a84750f62019422488e3030214140658fad01aa1264224843300ca238c23a8a5f0bba1ec40238ec5016e090c15b82bb01ba4b141b087310259100606580d50932190c0958f690c86035424c812b0196375c8188e5b05cb00dc954829305af49bc819429385ae1ffa095c09100ca11d48c0812b238d081e124809d1675036e1728e0a8197035406580db052602d435b926f088a38a41038e4c86e720ac414882310164c02149c0d505261d5c065808d06da010465880db0c8611f48b28533016a1adc22284891f2e0dcc78e8f5d0312050c9988873101642ac9804373888a1d7c446888b10ea4cc477a814311a50a0623e808d05010a8688e844b0f6e20a2149c0db01aa032c05a829324de1adc150428184e20a02150c445054211146578689285e3bd2193c44b11c50a4e06d80cb016a0354321847d011a4594299833706f21adc14942d788961eda149c4451f2e0a4c150d009040e3d6a149c445089e1a240ae888d114e21d4540933109720a847494195872e4944225937281b7035406580b501b60a4c8b08194852702d4019817b0329036e06580db0d6e458457d40db81aa032c019817b08fa0234020806501b609c419b926f0503190c8b28499078619b4196832681b70354065803302f6190c23e808d22ca14cc05a8065052652dc937828101b60b5c7968caf20750b5e4498831111606442d688d3038a3c8c1ee8f1485270354065803302f6190c23e808d22ca14cc05a806506f20b5c140c43d11c6139c1408191053e22c445b88a7106a20c435b85ad1eae3e5c7f7815d120a0714314863706e60a4a16bc0cb016a0354019817b08fa0de406d888b110e190c04691650a66019422588e309ce0a0414fc489032216b42c740db8d12036a140c6b71fe105ee321847d011a45940208499025605ec0dfc499089210cc1a1417b8c8611f4046916500821264032844911c601bc24b84fb058904ae52f844908664972065c0d501961d5c095817b037e0a7c36684450502387470c429f8eae0a7a15cc4850b5a1d7c229843d09ce238a14fc4450502386421f8e1e850311140a091f10502176c3598e34837f05ec09580d524de10020bdc0d524de04ac065803302f61b3416581958d6e391a0bdc1bf025603540658757080e38ac7108e5f1ca6109c01b84850b5a25641298807001a26cc41c86290c6e079a095c0d524de05ec09580d501961d5c23c8643088a1af42228489032a0a7c0c48141025e0a042289334853f122477b8eff02b20644097875e832b111401c84890bb60b5c63f876d1b0905ee06a926f01aa032c3ab812b02f611140ca8da31afe36643af8143053d0656222803f0bb64ebc6db412b81aa49bc065812b02f71b3405b412b81aa126406581bf0eae101c0ca843d26e6180c09584271df2050484080988257126421984890eae)) (q (ReplayFast.packedGroup 6 0x1f143e187bf180d0a0658a8af906c62bc2125c83b15da2bd41ae8aee846700e49e6422789be03d210ac19b11d9081e38993c2824f049c8d587e6809f01940df86430932013c0f48206809f003402784990c864c3c0328ce50472090403f88e309f60c4c8b594c10a060b6200dc6650cce117400d420995660a3c346420791da02da0f4c3d907aa1a320edd1f1081e37b49358dee8397030c26780f683932b2431a8b26837f00340e585e5037e126405981c90c864c3c13180dd0af6492c31041cb837e02cc00682630cce08fc898820d0df6490c30c41c9801a098c11f8142832b06545d489d517ce0d7c5f941c1981a08244d687bf181d06fe8f9800c82870a1c0a141bda68e494c883419587b62f8c5d44143a51a0f3415e412b87620ebc194910282472d645ba836b16d5045e0c88e3c81f73fec75b896d1e2d036e32188bd22510356334889b27a1012602481670745032e8de91ec814f1d2439c83df030e48941c040a5832205640e5402f89120dba00ec21508d1003605280af005e029405984a1011e029c9e7801d01f60db406a81170072003417b8efb1efe256405d80cb1d310036052808f003a0db40178fd301aa036c08b80a5003a029c01791e90ffe42ac40388390496023ca68853f06da03ec9e7805f0942478c35a90b7087a0034471806f26c2515465a8f3b068213ec0a140db814a00bc06d411781aa0074052808f22c20db407d802f01663cac8198fed1ed205040c58037049608cc04d88070ffe20e485586b5245e40e400691690789032ea68853f0896253c672812100de0d04122832b024615a462c401d814e00bc05280b3003a0354065811702563df477d92ed0ffe201485590c524de06547bf412b81aa029401780a7003a032c0958039049647a44038839037a3ccc85b800d12b20a4a0dec02f014e06f49378fd2837b007406a80a5005e029c06581bd025506560ca80b928a906f60ad8039106e0034a30411781aa029401780a7003a032c0958039183e4b743ff8803100a42ac40b90c5022e3df477d81bd1d31045e96e87ff2156045c7998edb11aa0a4a0dec4bf15b904ae01c805f016612840478f5920023c642ed8a891d72010c937844b20064dcc4ac80b90771032e06a801d014e00bc05280b3019604ac06081bd1efa4bb440290c5032a0b2a0dec05f072e072412590fd23d1065602193bf0972112c672812101ee01bc0bdc32b048904ae06a80cb003a029c01780a500be0bcc7be8e99081a4bb421e880511c6431427b93f91efd032e00e80d5014e00bc05280b31eb240042ed8a8901963ae206ac02f1b650076053802f014a023c0bd812b003a0bdc7be8efb1ed214e406a92d3243e3dfc25c92711d3100760bd81950256029c017801d243e40c416b85830086092c01b815b25524e6c2d588070ffe20149a98839215620b425c92d31e5648c44858233001a48ea00ec17b032a092c01b812b014e00bc60f809b0ffe201485590c5037a49bc35a801c837b06f49ef401d814a029c9e7802f00be128404786431a6640cc83a847514be471c00e92d30bba04b464184ff065a1cd43f241bda77e12e49698f2b11aa3b2a0cac12b014e00bc05280b3011e33348008f191fda11d43d8844901aa12e48019221249202ec75c412b814e00bc0528643094204ac7dc417b814a029c9e7802f00be02cc250808f0c86317c6f68dd708ea1ec452f844907fa471c00e80d50a0a320c26684ff24b201bc6aa8d8b1bde4884196873b0e6a09140de8331028a16ac0be83ad0fd20efc58141178496176c42d8eaa81b702cc7ce40a7800a3f14017c02f014a1adc05340cb80be0e5c225894f00de074a03bc0770769029e0598f42805f029405780a50166023c05380db006e032c08b802e8287135c32188bd0b7a069c0a1402f806e176c22291f1275e00bc0a0836d1e39032e35b80cb014a029c02f844b11c613ec03784a126e6253c93793cf006602cc0478643036222f418981a70e362584342817b08f2451ca31417b80be02cc250808f0c863e6423a8047238e4884162414380be2584476923f24961c6429840db819649bc06d80a50196029c22293310d6e21dc4478873110e017c0598d830572371a06dc0cb24de029405380cb01b602cc35b828281b71adc2a8805f0166128404786431b7e11d43d891c7003a12b42a7832d0e6a06c46418f7881ab011c0df40cb81aa032c01f80db022f0b4c8f440db814a02cc06a80cb014e001478b94d726810356052800501661adc6e040cb814a029c0658005016636c404780370d6e0db40198feb19d23fe40178047068623d42d892a9087a108c40484b91451032e00280a5014e1adc6d8803701663fac7fd94291e2e16b429d818b118e0ab44d994a31d6d029e0528005014e032c93780b3055a00fc1d0887d1012025c6d840cb814e029407d803f074221f443b8809111e1adc22280b326fe4aa422280b32849029e05280b30942190c053812b022d029e00286b7006602cc2508feb19d21ff2052c0cb1e96032c06d8041014a32c47d680d50eae3c2c0a180cb1c7a029c2ed80d5019602943ab80db011a0db478581a529a20104658849900ca0624225937311c605ec63b925108d905ee0ba812119ca2adc0798c5881b7035493780cb1c7a035406580a5014e1d5c6d98f0b11e23f4a053c0a50196) (q (ReplayFast.packedGroup 6 0xc4c07687d907e20bec19488ff052609643458b1d01520d049ea811e81db0c4c00680710cce4b1422e864322824c3c02781a306561e3c9b2827f08fa17949e88c7f01da089418b87ef0a0e470c2bd88ff06810c5e13f832f0a1a0a4c25b4259a49e0962189c00d00e2199c962845d0c864504987804f03460cac3c7936504fe01140ca847d06761f643ed83eb062e02dc089802b05b212bc2954113a61e068c022915d06b60404927868b062602a427a8112862f0c5c925427f808a09040f9827f284d0cee00680710c8645049878667009e4b14195878f26ca068c23e93d118fe03b411282ef0a0e14343f742efa38612dc166817d23b903b60068045032a01c43219141261e199c02792c506561e3c9b281a308fa4f4405b805f01060bbc3f785170a16049407642ef816e00349b2833b0a3a1444076c4b7023a0b3491f81a701d9065600680710c8645049878667009e4b14195878f26ca068c22e8045047e0bbc0ca83ef0566457434581010b960bd606191d2832b003402780710cce4b1419582ef11ba190c8a0930f047e1e3c9b281a308fa11742e88aa118fe001415e868505e60654197834101860b8c17a4341818a0614565432f87ce0cbc06182f5a2ba0d6a177c00d00e2190c8a0930f047e0114333804f258a0cac3c79365034611f422e93d118fe0fb4a3d828501a20b34177823f28f60a141f6924b289e4574a41835b09ea4b6c08942ef83b614641bd4283887a076e925871b260d03461a983af281605f2038c005009e01c41b88fc480e30014027807101a200340ed826f232e01149c286431122179c07d919123de04f40578fab1c760e6c7e440fb9fee3fac22280fa83b7034423c8643001a0d04332847903da150417a40d1801a034423e826f2589034632180d103b611d433241db80e2076c06a8005009e091c18786b51fee37047f5942905dd076e0688666837f00c416c94d30a59034600685df00e2013c3218347037e198405b808f09420dd406841bf868e1e9400685e50bce177c2e8804500e2013c0028643037e0d04250805f0b7e0354187837505060d2c1fc83f7216a21343688241065213f404183b1087a04f429584b903b61acc812425991fe096216fc70f0e6a1b6c25884ad0a5909663218455066906fe3a086590cfa096416f8337037d0d1e0068071009e0014321834706ae09b418784c7038212844e388ff159e106a1abc04f06564b120edccc503b6379c3d08de4868f00342f28071009e190c3de865905f60be41a1c4c708361284147434180e202da19cd05f1bd640bc5448ed8866f350c80b42d989660b62195c64308aa131a187c8e920ad0bde7d686b71f2d0b7e16f83aa839b317467f8d1d1a42050c69241bf875606540df4071809e0034002864323ea098c5dd91410cce11f423c85d10bca068c263834b0f4a1b44022823f0b7e035417b830f05661a2c2ef85cb0c1a082c18682fb00e213f41fa852b039a45ca187c28320ae417c6f5902f20c600e422292b085ef1d0433e825907560bce7d68dcf203a3ebc80b80391a864ac216cc11109f909663a0867d032906fe7d68dcf203a3ebc80b814380724ac2027c0dd009d032e13780b6809f032c8748643001a12642e7804f08f20194103914722ca150429f93650cc9032e0278479001a126432191b5261e00342f284790b9e12643218bbb01ba1d848a3915526ca279c01291c480bb09b49ed847d0c2e47ba027c499009e017403281bf001a09b4022849927b6173c27982d880bb003402e804f04da32ac24c86430196050c11f824115c60fe20a1c6430932032c571814281ab03542da85af16f908061008e5f03123cb2100c191031638820a1c00d009e09b402293c7024f12640328207089601bc4c240cb801a013c136805d019608fc10081f302860964874812684b31d8c1a383aa8287003411f81430472090424c82e4828719441ac80b681970034027805d0b9e179402280cb001a09b402293c709320194103844b19ca01bc471808309e631dc925936502861d8c3cd834721d209641d542e580ca081c225806c85b70674187405d801a013c16d804500ca296c32e84590932081c321844b00de01b447184f326ca1e6c02e42db801a0b2e17c82fb008a019452d845d0932081c22582ca85b3190c98786670eea1ab216bc54508e50b4e198821a83f307e43e682da83f32c843e58b028397139c88a417382fa0e1ca35406d80da49e418940d599163f62027c04f001a19448f7847d011a47b413784990c86072c0b9817f0a9a03520e5c00d0ca211f4046826f05a64b1424c8065040e47b4196812726ca07e40e584b100fa238a169c26f08fa463a135cbb5174e0d5c5d641bf889610d2093c49900ca081c022916b006209ac8f640c981920b343c78126809f12640328207001a013c0df8643016e023c1ac82a3089601bc165d24b0932019410380450106238c0f98111284d072e02281ca858b0d847d640cb89320194103809122d6032a149c0172831032e04880ca809f0a4c027806500fa238c288807b030a03143174293852606fc05b806500fe238c24c9373001a0904321835905464bda15cc03923090ab663b803085030a045fc8be106d22fba149c00d008a019414942a3893207a60f49412854323749de87828527112c0414283850630e43e58c088507) (ReplayFast.packedGroup 6 0x14027806100361d04539839524360be407641438c860034068811f01f602da08fc47d1a45044e0228643232619a48e0913108ba34ac080833481f70344002804f00c2006c006864304c646d415e9193238244c422e828701db4b0c343804502010346002804f00c2006c00686430bbe179432e80d1093a059404780ed03761a2c10f823f066903b63218005009e018400d865d001a177c2f280d102ca023c08f80b7001a001402780610036011432f86430cba177c2f280d102ca009c1058741093a131c3cc930f26ca00941bc811f0bce174407683cb0efd03b601386cd151a0e9460f8d870671036e67f940f03990346027800500c2006c32e80e501a20034022865f0bca179c32180db01da044c05b9197270a03ec35a830e82271dfc2df872b18760c3a076c65d0bce0c3c05b8c9b0d021ad407d40e58c8612840f681d1098d036e53987bd05f60be4961834281a30014027806100360034022865f0bce177c2e88643016a02cc11f82bd050e0a1496188ff098e118423280d1087a01d403e80e5116a036c07687610246279c9b281130a0e15cc8fb8c8915962b646d8412399fe34746928c5d00724eba089c5df13ce4d948dc852b09ea12cc0d5835b01ee2662076c5bf1876415c831902f1bd6050c82f40db8bce011432f85e50ba20184386874114e6036c49e876127aa0d8417940e5800a013c030801b0cbe003411f82bd050e0a1432192c3098e118406880750bce10f423280b5008a17942e886cd0ec616fc0e680db187640bc6f583010671036e3a085190a1a0a4c0fb40d18cbe08fc05980b5008a01841be924b2422008410587410155032e13581230c3e2fd41af8bec80c300cc68c401b809e0034321801b093a0184065879515c6131c20280d1041216ec06d40cb801a190c07680e51776032c03040ed801a03945dd8061003603b402f825f280a0bfc1fc40ed801a0394030801b093a013c5dd86430cd609b44e383a681cb018400d800d01ca0344076810380be501407fc3f705a60fe2076c00d01ca034423e80b681cb11e423e845d001a0114030801b093a013c32185df0bca0cac330870f0f3e1e649b2827f01ca43e412c829300be04041fb868b05b60d4c1d880a9114605ca072c00d08ba006c027832b0e1e1e649b280610bbe174423c847508fa011424e80050c860acc34582d10202030c19c86b31f8903461318666819719b413683f680c3006ca66800d0c8603444488045003612740278005261e1994333845d08ea11e413680ed00be501407281ef03f6509c0fe8061030a031403f82a104960cdc06540e5800a013c00d800d0c860344448866508f2199c13180ed061e09b422c845d01fe03940e088dd21221a1464993d30b2a06040eb83c081cb017c022849d0e82143428f839501ca166a07fc01b00be5014006866704da190c332845d093a4c3c02280832496073c559828b042200c446e93d3020503b6006864301a222443338263016d034600d804f001a03fc068805f280a023c2f285df093a190c98784c702ca1e64330936504fe060c047805f280a1274321930f098e1e649b2827f09e2228c2ef85e502ca198416b811f06da01f4076835b095e4f141778c930d0a0d02076c08f05260cf408940d180361274027800d0c864c3c26381a30f324d940a3801b001a177c2f2804f000a190c06882630cc203b40b240d1801a006c24e8643261e013c263879926ca177c2f2811f01fe060c05b92c508f2117424e8643261e131c3cc936509e2228c16b85df0bca047c0d18045057a1a1403e834101a20bbca2782cd0a260e3c0cc859a83071d0428c8293240903fe00d80ff00be5014047836d001a17942ef8045093a013c321930f098e047c0b282d70f3219849b2827f0106492c17d81cf249e0a2c016838323a600c427884af05dd03fe00685e50bbe006c24e804f0c864c3c26381a30f324d9408f80ff028f07fc13f845d2589047e321808d08fa059207fc0b7001a006c24e8643261e013c263879926ca068c022826317764e7c15e8479050a1a14451924b24224c1c010938906820cbc10540ed83520c3a065c1830196051c57c8b1506ba2c02065cdcf203a405c8d98ec28037013c006864301da098c1368045023e199422a801b15c623941764071a4360e541088101039e0cd200dc1bd00fe01c4321811f0cca013c0de8225001a0f1407680cb00be1154987845d26360114136826304de07d43f387ef0f1e141c110801b03920b8c07f41c9a11a03140e44221872a1c0c0fb41f58c86199422a930f08ba4c6c28687170e36147c06d878f03ee0e541f380ff81fe13420dec00d00e2047c1e280ed0196190c45e805f04de098c136866505ee1154987845d008a06f40f781fb284e07f4030908d018a1e0c12541bd8196047c5bd805f001a01140418643023e199422e80ed04da06f40fa822107cd06f602f800d008a020c28e80710c86047c3328455261e0f1407688bd009e098c13682f708ba0e541088101039e06f42348283211a237414041f7a8ba491208fc00d008a03b4038804f0c86177c2f281f70cc2032c04784a100be0e2c0f68031261e047c2634195860e0f341e482c28197003407682630195047e39a91bd096a153a076c071009e00343218c7f0cce4b149e8914108ba11f4195930f03461e3c9b2819504fe))))) (q (q (q (ReplayFast.packedGroup 6 0x3d41cb818080fb00340338239008a001402780610036009c3b3876d0c861c343ee87d10632012c04784a1117a017c3439427249604042e580c7022202fc272807f0a51019e0108067009600340138643000a013c030801b0ede047c3ad87670eda011484885cb041e0bc40e44073823e02da033c021000a013c030801b004e1dbc00686430e1a1f44022804b094222f455986870b961834108806707cd012e321800d0042047c0254071961e18a42e94021803a001402780610036009c3ad876f0eda0034038808d23de008403e80d100e6080c2ef93650192030c0bf407d809e00840068027000a018400d870d0155008603880af001a01c48f7808d009e009c00280610036011432f85df003a1d6c3b3876f0eda0084072807d00ea03449b280db02fe032c2a580c90f2e1fb4283851303ed036e06184cf06b603da065c00d000a013c030801b004e1d6c39f876d003a190c117807123de04f406893650ede1d9c32f8045011a0084072807500ba01f42f3843d0bbe17442bd817f0196152c0648481116a0a3c1ad813b08360cf43e992e50a5612e406d904f0d6e3fe206dc1e520a20a6c81240d199d21adc68e405d8bbe1c44306810126ca030c2bd4021801a001402780610036009c3ad870d26ca01740278643004e0014030801b0fa2131c230800d0eb61c349b287dd23de023411780450cbe1dbc3b680db01a20c1c47f841b07aa0f3c01083e701de43bc8e18a9900aa139c074904f0b5a4162074c5b120a21a3c73340db809e190c013800500c2006c3e884c708c200343ad870d26ca47bc046822f008a197c2f3801d0ede1db4068830711fe106c1ea83cf00420f9c07790ef2386015427380db20a2399c3478fd081b711141a7402184160a4c010813b21de05fa068c70d03b60cbc92740cb8c860cd2055c75b26ca07cc321822f008a1f743e884c708ca01ec039807f04060b64257852880e3190c0278027000a018400d865d0cbe00342ef801d0eb61d9c3b7876d0096023c25088bd03da017c98788b5237a4d9417b8181096a0d6c1b0405d8cba011432f86430fa21464286871b098e118425b91c300560eca025c0b7003b02d40068263000a013c030801b004e1d9c3b78643003a1f541f7804b23261a1c94685cb055e44d2025c027003a0014027806100361f540ef800d04c647d43ad876f0c861744022822f098e017423280e5087a048c0138005009e018400d87d50c86131c232805d0cba003402283ef07d2098c3ad93650566457420d81010b96030c1d9401d804e0034131804b23260014027806100361dbc3b6823f1c8a172c00e404b804e013c321822f001a00140278061003601142e8826323ea009c3ad876f0eda190c11f82bd050e0a1445a88ff01b60bcc9b2804b00fa01d403883410186133c18188d706b501c63e88519098e11842328316809723fc14e80ab065e0a0c0654027800a013c030801b001a012c01391ef073e02d41fb4027800a013c030801b00960034013877901a201c41fb40d1800a013c030801b004e1de423c804b001a0344074836d004a1274002804f00c2006c3b0800d0c86177c98783d081d346d41fb40e586fa02ac5bf936505f6073c17a80e8804f012c002804f00c2006c0068027011e01c40728105020503960068005009e018400d804b004e01c407284a10c862b8c07f40e58cba0392038c4a1011e190c131828915c62b9c34682bb2586041410640278096001402780610036003406880fb008a050c013823901d9009e0a1849d008a190c5718113157a01c4013821082871274321865f032a131c0828799004e226c9c483f8820b190c2ef85e50cba059207dc0d1093a012c002804f00c2006c006864304c62b8c022823f05662b9c34585cb041503b619880ed04da334415a83cd0332106a076c6430286464c1cc8ae307e5034605b804b000a013c030801b001a190c131823f01a2464c1068ae315cd0346006823f008a098c0258005009e018400d819525862b9c10585cb0566106a02ec1bb055e106a025c005009e018400d800d01a203b424e8105011a11f48f7826f06da0d34237820d01f6041405780ed020a11f4321849d011a0c6c2a28005009e018400d834d06da100c006804b01a209bc8f7846f042600ac1068379236a2a4402e807b22a5041607680d1000a013c030801b001a041423c836d236a08dc187410581da0344002804f00c2006c006804502e6023c0c181050472090402f94050306023c022849d0c864c3ca13819f045a01fc61185cb052a1a1408886c30d9e168c3bf826d2569041624e90910592172c107826d0209066614a86c30d9e1dfa0b9c173016d01c61368643020a01c20c1c74114e6277c377821b041a1dfc331839282e70344027800d04c608fc722820d0b961d0484840fb80fe468a076c00d01da190c068811e81db00140278061003603b44ef8643030603ec04784a1072205cc7e741838b7e03ec0768005009e018400d8fcf13be05ce0b98c3a828f01cc03f81be81f703ec05b4143a326190c10985cb066903ee076823f001903b607d80d1000a013c030801b001a190c0a1808f094203b40a3830f02e62acc343860d0d861b3c3bf8391187505ce96183d907ae25820a3c11f04da130c3b18565256a083418785bf08de482460f81f881db12840478643001a) (ReplayFast.packedGroup 6 0x4fd20a7c0051f99051e0028e42825f06442d689b90ebe091c446812f1d1605643bc8f9681f7127c03584f701f623820a1c44f1d8104e624384852021027e3b693330b7a19ac9e894470aee171404f4137900221d496e841302b217449e58fb481cf3f740028fde8147039c051412b8e2604aa009c44708ea52744f683ed0ede17743238afd231649640098a1c825b1a7479241298d42003208bc189021d039e21984750bc64764073410380223f32078c5351e4d03a61e9813a81c300147df40db8a9232ca06cc03501d1032e29c814f218e4b7a05dc5d1198902ae05d9179036a0362051c43526ea0ab202ec46b00ba447a036c2e9044d014e0088de8809b41fc7778445233d00be63a8098801b04a408180cb1f4e40140178053009a032c0818fa7025200bc029900501ba18940088ffd1fe616b42428cef19e204b475f806d1e3e00344138133202501b60088ffd08f605bc08b80a280a740140088ffd201601b423b844723d6014c8af8ebf1c9e12e405540bf811a0382055c5350b5a055c9b7855f001622940d687b70932404a036d0050c4a3fcc0088ffd24e63afc0368f1f088a32ba036c06500820234672812102ce030410e80f103e205ea026c04d00221eb47fe402f820604a40179161184a3fca017c103025240146e480111ffa0194065900b01ba3e9c6128ff3005e3c7c0c5810f1d7e13746728121143202dc03680aa805f37240088ffd08960194805815b0a6a16b42428cf31f4e036c75f8a0b006a27cc3ff918509721304443873f0f62115422c802f086a393c27380bf02a2163405481930f0e1c8409b83550ea2237c34e93c0826f2a7411580db030a04dc1e782e524961c6c18a8ec481b7019426e8ce50242104450c80ab81e602aa029c477088e014c06d413389ce0402096c44b0b7a05d4058812119ca465ca268be518b10406032832680db112c99f84fb18b64f3c8bf84dd08223394036845b1432088c0728ce7020222f412281a707d6156c470412b8e2210e2094c1030d523e72091d427024d047e08a85ad0719046e4ae9187023606aa08bc0650b7a253c24c82070561044e0088fca82071adc0814111802236c205fd33f288a2382029c08f088e014c20f841d0bd202fa070c167237a0382082c065095e12ac4ec803080db112462d806521de01b426e8ce71431040e3558fd4817f4f3c62280be82034cfc9b084f30ed503fe3628d26817f126c035933f18b6320c27f85050b8602fc0ec40fb8b9210ea07ac53502b616ac9a940ef80b60afa076c3a9058903a60af81b881cb011c3d8842108aa281c54e404b8056012a065c0cb1f41036e460915f18b6170c8b840d180ca141463b82031d89032e0658fe2819f1cfca08406d80ca113447184fb09e61264219806d09b6141488f8ec50546509a036c44d093210cc03787b11432116c16582a300d9032e3588fd2819345cc86084e4817f0cb427f87e50e660b7c18d40b18b7a4ca203ac29724b20ed2039c4790ef2099c89e93d108bd013e02786b3000a1a6c839404f809e001403a404f80e616bc35987ab000a013c7d683df01923f5c3c480b108f2001413482a7232e3eb405f854302de0984510823d0f0a24f49d38b09177a0ddc5f440bf9f5a00148968117034a032c05f40c981661acc03980c9009e3eb46d9807d1c79032e23c82a7167e2ae42b9866b16aa0d441b38b46817f045c0d280bf287a2d2205fc117034a2d42027c0dd0ef2099c89e93cb0c8e013c34080bf232209940bc8311061604ac058801703561e141a9404f8d3644f4322864704ce03740028d3d1be6013c77089e7021a48cc79c40738b5e1acc3d580050b7e032c7d683df00e60fdc067874918123a2460587891fad033e83686a3200101ce06486b301961eac2df80cf1fa209a43d5800508fa0a9c1ff8fad07be16bc29a815d221622940398789092229ec60588550cea0acc5ec40cf81921acc0658fad0d3616bc002906d1be614d40ae87490571032e35980cf000a03443d585bf01961a8c7ce40cb8b5e001483690070a6a0f8406d8df302b6032c89592ed0e7e3b84402882d28ce058c63c8f39030e04540b480c1290a04e4099838527a1036e29a80051a7a11f434082711dc2055c9fc82a5114a174485586670cd223543ba8f3902da1d4c1c48b0281a33fb43519036819f02d406486b30d36001406785af20da37cc29a815b01a202cc73840d1892606447f492dc819f16bc3c487af20da37cc29a80cb80724d62064c6b31f71031e09483c92271030e85984ee817f0b1c0bc8271255e2432052c267009d01f6052815913a101d63d5806080e700147eb406783c637ea030c1b10d361ad4803405d8b7650c202cc3551661013e14c825c8097005c16c40278e2604b2010c4791979007622680ce8037177c154400d8b5a0162002c04b004e00140278061003600843ea801d0ede003432184a1117a131c34385cb008a23bc1f8404b8096003400e864300e5012e0138005009e018400d8021003a1dbc0ca914d000a003402780610036009c3b7875b003a00840ef86430faa131c2328195008a197c3b380e500ea0fc402e82fb038d008601083b5004e01f485880270c86012c250930f001a019c11c8005009e018445e924b284e006c010807d008a1d9c3b6807f00be023c61185cb020202fc0a340aba68e)) (q (ReplayFast.packedGroup 6 0x5b2044c23f0111008e5d1802323c108ee0a2815b03f503b60c480ec847348040c74237832200ba116c1f7240205fa102c6930395058e0c3833f01b5031e250820480970acc06340278ca2009a00bc01702c50096012804a814f0574053422984a207d2113c257013503b60c881748023004407641dd80220772112c0112735088e008848284430044114421d802234e210dc011196d08660088d3a84270044698421180223eb2107c0111be5082e0088df08413004468d41ff802234da0fec0111a2d07ee0088d8a83f300446a041f78022414a0fac0111fa907ce008907083e3004483c41ef80223b7a0f6c0112009079e008900683cb004480041e3802233aa0efc0111bd9076e008906a83b3004483741d7802241a20e8c0111bdd073600890748397004481a41c9802240920e3c011206107060089032837f004476541bd8022340a0ddc0111d5506e60088edc8363004477041af80223b6a0d6c0111ae906ae0088ee28353004464f419f80223ae20ccc01120f5065600890028327004466d418f80223caa0c5c0111d19060e0088f0a83030044711417f80223cda0bdc0111e7105e60088efa82eb004479a417380223cca0b7c0111e7505b60088f30829f004478c414780223e720a1c0111fa104e60088fc4826f00447dc413580223f4a097c0111fb104b60088e3c825300447eb411f80224142088c0111da904160088f7481cf00446f1409f8022413a045c0111fed01ce0088d1c80d7004482b406780223da202cc0111efd014e0088f4a809b00447be40498022367a019c0111b85004e6d980118d3a00cc00980b3020a00e422280490d6e00440738005201a3ffc95d926f0271012634e80e7000a004c01980b3020a111401c805f011e014c24d926f08964dd40248045006202e435b80e7000a40443af8959111a3c84400910f14163b02024c0390d6e111407380051ec218b480840338d3a039c0028013015e36ea009c69d0026051c07340138142012404989fb0092024c34e80590142039c002806b00ca49bc2259211022a04840098033023e063c96e8803100a21dc4169217009900ce035801324de012434e848901ce00140199011088a04ba019c0e708f201ac009805901420194024809308964844090926f0d3a00cc0028263013e115c22280671459004e024869d00b2039c00280131fea08fc045406b8092004434e805901ce00cc0028013205a3ffc2228e5704c6417423c809f0d66419a033c0490d3a039c00288011d164b743bc821880931adc024405381ce004434e814e80931a7402c804501ce00140098053016a47bc1378ff5027a11140088fff24de40443af888b11a63c849c2804902864032029c69d00b2039c00280131b96377c11f8263088a014c937844b19ca38046bd83bb089e17446fd933301ce098c11f80051c8a08342f787411725016635b80e700ce041402c869d000a3d84088901080cf016434e801124de039c002806a80b301640338eb50209019e34e80e7000a041403980671f1241fc088c4450221019e00980e700e6013c08280590d3a1224094844500cd04a607380050b4a128c0d7845680e7016408280390d3a00440738033000a49bc7bd905d1a5216dc0398415203d041634e80e7000a004c7e040678072039c4d984a5048e2234745876d026d016607380b50d3a00140098ddf1b4e0164700806701ce02d434e8005002601640278e091c02377c636803327761744082411f81ce00142d885ad20fd034605080d0822711e404f410381263092073c6b70d523e8c0738aa50dae040a088c5db0775041622283ba820702d43548db881cf004c2f540bfa1b20b743f6408b80ca0284049801324de112c67290452422047c768408982ee022a02cd26f00b1004e05f808900260014359800c817f49bc05f40a3815e36d2013c499153a180c03284490256238c023808d08ee23048af85e9020a009c09a80a281a3024c05b40a3892e0342044c013000a022405986a91c81022605f80650892004c47184e709320224051815b222a02fc00986a9000a512205fc013000a1aa408940a38d52004c00291611fb9022606e80b3002600140239161016a1aa46fc8c6b1aca02242448059093249bc0808dff09ce13ec29a829f032222dc347881300164c24359928904fa381c31d868d0f2e08ec093401d803a1c72009d161002501ae35b8ffe80271a74009810280b302d4088403b80ea1ff43b1839c802700ec35480e70d4a004c7cf803b8066011c02c806b089211d486785e30bba174496984b9234a004c937803300ca04ac02380b7011a00ec08286db0d3a02fc0a280a2817f1adc7b090111ca246243d09257036218dc45580010eb620e48a08009048e079a051c13d02ae0574a5d8f29017e3b2202cc6a91fce49bc0098128807711248af88c100ca2a7421a8ce70145004e00986a90d3a039a009d26f0d52004c34e80b300764b4c25c8e4319863f9201dc15b00ca112473f9087198612e43d88455039610d2009c0b50d521a74702921f089202d4354869d1c0a11d486785d1234a369c96984b905ce49bc70080331af6055c01d936f23121e84004812d0c6e22ac00988391ba601640f341678f5600320b2c6af0019028e2828d5480d7111c99f84f3243e11d4035849b011e028c20f4163a32e4e1463b415f8eca) (q (ReplayFast.packedGroup 6 0x1d1489f9185114a000c8559494802f094c00a806d01f2060a00ac0090016014410882530086056c2a88093000a0374937801703ee01cc12b804d2716116c4038805002a2194416806b097a058c39c401780121134023800b00a20844129804302b61544049800501ba008c10c821d03fe013422d80150f0207c41ef8749002e009c0c3818d019a1374060812101b6286407b833f059e03cc594837f16ee2abc43183231016046485788d11035008e0ad85510126095c3a6938b005e201c402818710ca431406d833f070206dc011405184a6010c005800503ea49bc09c80090822056c2a4849d091e016c02881a921b600d4271405180120374026845b002a1a9c097404384a60024005805104220564049800501ba49bc8b0809f03b6084c12b804d013200bc22d8807030e005443280db03b20cfc0214051801600240a185490b6e05c48804015802a14ba026c44d008e024418e841d0a46496a013c551030a08443c0801707be061c58380db0f520f1c884833307c9002e09a800b004e024c004916100a20154026823b01d501560049161000a05fc0ed80f900ae07da026c00922c20644066840b009a16ac661805700aa1ffc41488a52552070c0e2890500020c7c3a5808080ab202ca50823c809b06440b9853b11a600943ff809f25de4afc67281e5047e0132028c009001645fc22c84dd14321134090802700a2001405080c10822046c07b8211027a03cc877805524162034400809904ae07d2005c06d004e00248b08325026a001402b800b03de03bc0fb400b80de002a02bc009008e113466184b9083a115495e81008017330c2d585350322124c088820903fa00d497082bf098212ec8c287ff0016015c3a188870ae2054431f80c280df016c15f81ba80db00248b08142804f002401384dd22de009c03681d103be01bc11d81fb019a16ac29a81910926002420588d306e6503404688a5038a208ca038905063e4c0c373800701030214347406f800a082c004841104224564453808c80d301a40d7402780de0014004894f002611dc0138ca480df01b4037801280e305140c5406f801245bc25c81430376055c09a925700b604e2036d1610011009693d880d104648040a09392802f0ef493d400980da038403680250202139c0048ce508960194090926f0932005c050806f040206943268093016e48440338247056e0fec12a8b3a80df112c937910f0812071a036c009004a005c036810109ce112c9378499000a07cc8f388f103b6443c0bf406d802e024c05080b70c9a0094225806f129e01940048ce524de005c11f82b707f6175412180a1034a03b459d825500c704d447881788087056425e4025800a037401280d1002d00960368009004a228c00b8093008604840e581bd0392018c23f81c701f2063c06080bf0642277467c84df05d603dc1fd827b048e1bec5e44063802e072c004910f00c609544ee808900cd01b6050801727e2020200ac4f900290096012801700da08440ac8071039607240e08257046d01c60ac80a100720204629825701361ae4402811f20b6027a036c0090242010c012801700e207240e081c701f2330c0c784b92801009600b8009004a024c887821101da36b403681cb0392095c017406d81da028401c808118a6089c3ff880b24f6047c478816c804b005c00480b102ee136405081210112443c51b82e100da009432c852d087a02040e4806702c2063a05fc8a302d201b41904017800a005a04ed47f0dc231ea046c19109262034458927b02a204cc0734009800a002200ac795093a1a34559948321b21c6c8584009826e002400a80fd0221005600b8009002a07d4901825f013d005600b8009007202340fb8c5300b6282c11682bf0ffe150c00a81f2811b480c09c40718272028404086b918a5005e129801680d3075c46a81728083016c24781432972060a00bc1f50d56051a00ac49d0469002600a80bf002e49bc0e081bf0396019c12a810109ce175c225849907f6230c0c78153057e479c00481c700d24294108823102e201c200bc1f5002a040c05f8015020213ec27984e7129e49bc225849900ca081c06e80410372479c0d780170d4e06aa020c0dd020213ec279894f0896126403282070082005c2ea8a890285010674b926f0baa282c0a988070ffe331441c880b00a6095409a825d2416034c00481ea802f01bc2de90d926fa220200ac0bf026e12640328207084a0884225926f129e040403784f309f6094c00a820b03de07cc046804104b2005c0ed401584a6040427d84f30896253c93784250442004c03780650082126410380150932092c0a1401587f6175400a801788f6074c018801729d602740af8274817f02fc0b2424b849607bc0f982598f6e444a125c13504b206ea0b2c1f524de05940a340bf84a602fc125425f8baa2a2205fc55101ba024c24c80a1008a019411f8207089649bc337894f0202049c03793732422139c27d850b017e035420481bb01022e3c544424b84a649bc24c8065040e08fc02280dd01260284225866f129e0404093806f26e6484427984fb0a16045428280bf026a050c06e825d037e06ac478807d0316092c108425d825e054c50581910b5e275a12cc5d50af9094e05a801284971d949f942478baa175c033424184a64d2c8cc4063831e018c0e4423da4f6) (ReplayFast.packedGroup 6 0x7600c801d005100b60a48138805304a4011c69f001f003c00c401d800a2a9409b4011a84e34aca2c820c801b113401680190046128400887b3003a458452480470166017c20e842108b617a42f0930f25b2068c0149427212a2b0c092800d0cb202f40f08526801b1eac117800c8053292402f828d0516509c014402d8046004400e87b108b600649e784a11492011c0f48122804704a400887b30081004600c804700460044226841d143a115422d802701521a32013c0190166009c0f3869303d9009e0fa86990251009619284308023008c0238a19089a2874008807b01fe00942ca914a804b011c2268a1d003a458401385290a62039427e40118032008c38780b3089a2924023841d015245bc50e827708b228641ec801d22c2017c56190ef249604948818011034e0094013852702ce0f643d381270179009e00c80b302ce16fa012c0190166093413b83d9140e1a54438802d25b600ac1088185018a23e2008c3d9003202cc0ce85950b2e25fc0be852710e20042011c019008e017c011916f089a107450e845508b202b40128027043e2b0c017859b0a22038a017c0190046011c226841d004a017c22a80ad22de286450e8027043e2b0c01783070b76437c3d1402f88b211544bb94b0804f0064059845500be02b4126827708b250fc14883d72962168c28485bb0a1604bc0138bbd155206cc59f4027849a09dc5dc40258032017c02380b322c2008c226841d08aa02b48b78a1d049a09dc0138307001a1eac02587a70049009e00c805f008e02cc8b08023089a107422a80ad22de28741268277287e0a441eb8025803202cc00687ab0b7e03545e387bb176d008e50c844d0032017c02380231492020c00c805f212a0a2c476800524961afc36585ec8047006402f909505160014059807b00fe46bc012800d0f56008a012c52d008e107422d84210032128402f85310f1a164c263401d803a0c3417e80190166017c08e82451585007600c8a4900be02cc04787b3089a047456180250a5214b400e87ab0b760032012c10702160c4418482fd008e108410193068047018400286b50d4e07b200fc25b03f604fc0d64019800204b200bc039007e012200ac6a3025d003e059814680074aa4001803702f248c402c400ba5c2032c3ff88032156205c0554009802a05cc09f81ae800f076c12880a28003009400080b50d3e051a000c013001204a401d80070002014c0a18137006e4bb401387ff026a21fc9378042800f00bc226922103ea18f401d814309ba28642e88007001e08442088182800300ec0a180010015001e12b8ca7003d0006068823f0076001c04980a100ca112c9378ce5242206e400c8115004e000490a400b8272001c0dd805b001612540498121030603049fd8211009a201c3ff880510ca202c43f8023105a49ec09a81870a924c9446e8017014e04bc2dd859d2962139c8bf84e10855005e00b83190aa604da026c15b01264b749c581372446005a005c0d1047e00ec00381bb0286339429c800b027100ee017910f01a2018c01d8039047e33940c19201027100eea0b821101a208fc672910f22c207240c78c91101a200401d804c80c70344017916100d20194225926f0256339415b806300ce081401b806a80c701a4937802f221e018c017910f01a201a4672926f00720adc225806502561a4c03581f311e205fa035c0d1221e458406e8093014a013c08982111b5a05bc12081cc80d34584017910f00d200dc0358239039101ae5d8813880d3019c082908b02f1015e127814680a308a40a3404da4da053496e81ca80771364a47803b0422053496e8136807711e40bb81090ef22542017c0070375009e95487ff0047221c40584950075007e31e82572171001e0128007003e054c0138137004604e2013c025000e282c3ff926f1016342409a4007801204a4020802714162014862804d005e49bc02b800702864fe409a40078422282c40188170ffe202c0a980dd006a150c0a38051026a0b5403e920b025e001c06f929c80af04d44788182805f01349378027009a282c3ff90ab00820374066802f00ae051c0348267022604d4478869b02dd015e5058805218a045c9fc8054805f282c402882d0082054c06e8009005e051c09a814304ce06443bb81130ef205c408685a5025e0d9428a89ad038900be0268027084a12fc0174055a4de05d2028ca0b100a4314032844b24de04ac09a93f90126028402981432422267408a825c809b009c50587ff10fe010e2a9813880831a4c0fa4027826e007e013831922c2007a01dc5ab0a6a064484780f0803f007c02d8027089a011c50e84b9028600be661813924de04d200fc05322c211340128153092a009c01a819301ba050c1da804725c2045c06b85d1143a1a7c8ff8803030604d425c8187102e007c06c8210803f0ed492e8047143a12e403a8147069200ec09d93ff0f3a007c05c884722862b0a013c1f50d260096004812880470c1446d4017842207d412b8012802b055c038400b83120092004c009012600544f54009800a0054005926f0012022c35581f68013005c004844d00da004c00484970aa201040dd40178026002c0048477032603740264015800a07d40058253002a01b400480a124de005c0b68189021e04448bf845908b6008c03582c10139008e29c815b0b66)))) (q (q (ReplayFast.packedGroup 5 0x4c00684b90032002c1089417000e096c014802da79e503c542402980160844a0b800704b6003426b84cb063204dc00c8359097202ec21b4007801a132c136831900320d642a181710eee00842db804f02d625540fc9246800b006400280af002500160068019000a2a9409b84dd22c212e40598325000e067c0f681e5006a4b844018805102e43149df9267032a3e9c8538029029d007608781b510a5001e0038019000a2a9409b800d09ba1aac0f74007803200145528137001a13748b08325097200d40038803100a205c862801d0d56076c0bf802990a64a9c0da810e803b003400c8005154a04dc26e9161064a001c4038845003a006400684b9000a2a9409b916109ba0c940038805218a050c9df8134803b006402f8215000a2a9409b8131016612842a4819d0ace429c02890db04fa0a2c9258ac304620aac1f08a3c800f006401c92e1000d002e00c800d001600740028028803b2a9426a81368017002c00684dd0039002e00c80b3015e002c02b8012801700640578013003202bc01b800b00a60d6400684b9016600b40f181e5033e4e2c07a8807100a065493788bf218a022c1f18fa70b76052409b8319089a136c0f686930e9a079c03c879500ba031a016c00d097200b40a1802f81ea04d2016c019015e00dc01c8807108a0f741aa81850016014c0168045001a12e400c805f01662b5c0a58033005e083421e8419046604da01cc09b271600d40d7402d8032002c029835524de00e409b8143005a06ea01cc0af01660c6413c402f893e017c05980330106085c017910c8067127c1188331055600e41f84023811e118a005c02300161364006400b81ba0064057800b02b205540d6400b8032008c8b08137154a003426b84cb0016064c8ec400b801a002c2ba8355003202cc8b08137154a11e40ea84b904e619b42e88cc50025002e00c835503aa02cc13980190166002c8b08137154a0d540ea800d158a135c26584b915a60b540d481ad23b2332c2e891d68047050c0118019001a137409b80af007600640598033154a001434f820e80770064059800d09ba04dc057800b02ba12e42ed8cca807309f40174023803202bc1aa8185003202cc005815d03aa09cc1aa81d5001a2b140118ad2806f05640ae81de80470b540dd400b86aa32641248032801300640578137037612fc004801313ee04d2004c0010376024424f85490636154409b802500124b740094009833a03ec09b880310ee4fc48cf4001826e008c00c81bb097e00042a88009154a0014057800b041d00060bd8001000a2a92005c03d001500c601884af019100be0d080ac800300040c0400d801a) (ReplayFast.packedGroup 4 0x3c1118097100a431409a93bf0286150c0b88021002a013c0cc40098026000400c80b322c2050c0a38007801a12e4111802e80070034001814309b2007c003801322c204dc00684d925ba1ffc8558135030623540dd40078006050c00c9161026e2a9423c800d011e127c2db80230a7a0d3432290d3162d000e009823b0002003425c8007044a000c004855e8007229445690ab1012000a004c5ab0269001e11d8007026e003425c8a8524de4fc2003c019093e08ec0008005011e003452484dd099a077404a87ff1006201440b90c5000e086c0bd80770d2605fa003c00d099a137400c8a4924de127c04380050972023c29c9407003a06a40d88111091a01dc0f74001800a009c00980450032001400684b9011e017c0058211063209b409b80070286056c014800129260024018845508b200ac0e78cc50ba200440cd834480230d6402f80b300220a440cb80ac8003004c18c80070286056c014813700160844136801906b2003425c805f150a331496e843d0ba2201486293bf0002126c9378c83267e015411284fb09fe032c2b18011019e0352000c3190026001c0a1815b00520004005821104da0c6409b80050286056c00684b9198a1744695860f003600641ac84cf09be1b6c3b18666805304dc00684b9005a0062003c319026e)) (q (ReplayFast.packedGroup 2 0xf9407440118a92067424f86d109564a5c90e85a2801f15240ce849f00be46dca3a40098166127c02f8ac328ea46dc89340078a2e141494b40018026000400684b9003202cc0048aa5049a04dc8b084dd028600940ee80070136065440290c5277d002600980030002001400684b9001608440048137002e) (q (ReplayFast.packedGroup 1 0x17c059800d001608440018001093e43c40ce85490ace001c0048137154a003c148912704560044a3a80130eee4a5c8b985030a01004e2a485130b76) (ReplayFast.packedGroup 0 0x6405780050032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32930 : (runProg 6 (evenMask 217) (s32930,get4 s32930 0) p32930).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6447 := (m.poolC false [20, 63] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h38 h52 h56 h68 h72 h80 h85 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32930 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3373,(R Z7661 u104 104),(R u1 Z3 1)⟩,⟨Z924,Z4510,Z924,Z924⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5699,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2604 52),Z7029,(R u52 Z2604 52),(R u52 Z2604 52)⟩⟩,⟨⟨(R u68 Z187 68),Z3644,Z7836,(R u68 Z187 68)⟩,⟨Z1158,Z4674,Z1158,Z1158⟩,⟨Z1958,Z6136,Z1958,Z1958⟩,⟨Z2824,Z7171,Z2824,Z2824⟩⟩,⟨⟨(R u27 Z531 27),Z4060,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1383 91),Z5138,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2251 108),(R Z6538 u104 104),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2982 121),Z7317,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z721 u80 80),Z4264,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1524,Z5380,Z1524,Z1524⟩,⟨Z2381,(R (R Z6919 u21 21) u85 85),Z2381,Z2381⟩,⟨Z3208,(R Z7543 u104 104),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3441,Z7720,(R u65 Z26 65)⟩,⟨(R u91 Z970 91),Z4550,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1762,Z5773,Z1762,Z1762⟩,⟨(R u52 Z2655 52),Z7058,(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨Z300,Z3722,Z300,Z300⟩,⟨Z1206,Z4730,Z1206,Z1206⟩,⟨(R u101 Z2000 101),Z6210,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u56 Z2867 56),Z7213,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z4118,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨(R u27 Z1401 27),Z5175,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2267 108),Z6580,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 Z3106 57),Z7341,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z770,Z4310,Z770,Z770⟩,⟨Z1543,Z5428,Z1543,Z1543⟩,⟨Z2433,Z6953,Z2433,Z2433⟩,⟨Z3258,(R (R Z7573 u21 21) u85 85),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3539,Z7758,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1029 68),Z4588,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u52 Z1821 52),Z5868,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R Z2722 u21 21),(R (R Z7104 u21 21) u85 85),(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R u65 Z437 65),Z3823,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5078,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2136,Z6356,Z2136,Z2136⟩,⟨(R u121 Z2931 121),Z7236,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u16 Z673 16),Z4160,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R Z1469 u21 21),Z5233,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u101 Z2310 101),(R Z6628 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3161,Z7387,Z3161,Z3161⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4400,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u27 Z1566 27),Z5471,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 Z2493 57),Z6973,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3276,(R (R Z7595 u21 21) u85 85),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3596,Z7789,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1133,Z4632,Z1133,Z1133⟩,⟨(R u101 Z1895 101),(R Z6072 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2798,Z7134,Z2798,Z2798⟩⟩,⟨⟨Z485,Z3874,Z485,Z485⟩,⟨Z1345,Z5099,Z1345,Z1345⟩,⟨Z2161,(R (R Z6438 u21 21) u85 85),Z2161,Z2161⟩,⟨(R u57 Z2949 57),(R Z7270 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z689,Z4214,Z689,Z689⟩,⟨Z1506,Z5326,Z1506,Z1506⟩,⟨(R Z2353 u38 38),Z6895,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3192,Z7510,Z3192,Z3192⟩⟩,⟨⟨Z901,Z4452,Z901,Z901⟩,⟨(R u16 Z1626 16),Z5588,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2577,Z7000,Z2577,Z2577⟩,⟨Z3306,(R (R Z7622 u21 21) u85 85),Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3380,Z7673,(R u1 Z10 1)⟩,⟨Z929,Z4520,Z929,Z929⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5736,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2641 u116 116),Z7036,(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3666,Z7848,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1184,Z4686,Z1184,Z1184⟩,⟨(R u37 Z1962 37),Z6157,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2854 u120 120),Z7177,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u91 Z550 91),Z4084,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1388 91),Z5147,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2255 108),Z6550,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7323 u21 21) u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u16 Z726 16),Z4276,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1530,Z5387,Z1530,Z1530⟩,⟨Z2392,Z6923,Z2392,Z2392⟩,⟨Z3219,Z7555,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3469,Z7736,(R u65 Z30 65)⟩,⟨(R u91 Z979 91),Z4562,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1786,Z5780,Z1786,Z1786⟩,⟨(R u56 (R u52 Z2659 52) 56),Z7083,(R u56 (R u52 Z2659 52) 56),(R u56 (R u52 Z2659 52) 56)⟩⟩,⟨⟨(R u72 Z334 72),Z3746,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u56 Z1219 56),Z4965,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u57 Z2076 57),Z6224,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u56 (R u52 Z2871 52) 56),(R (R Z7218 u21 21) u85 85),(R u56 (R u52 Z2871 52) 56),(R u56 (R u52 Z2871 52) 56)⟩⟩,⟨⟨Z621,Z4130,Z621,Z621⟩,⟨(R u91 Z1421 91),Z5184,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2271 108),Z6596,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 Z3118 57),Z7351,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z774 u80 80),Z4328,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1547,Z5441,Z1547,Z1547⟩,⟨Z2438,Z6958,Z2438,Z2438⟩,⟨Z3263,(R (R Z7578 u21 21) u85 85),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3564,Z7766,(R u65 Z66 65)⟩,⟨Z1106,Z4598,Z1106,Z1106⟩,⟨(R u68 Z1848 68),Z6034,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u101 Z2738 101),(R Z7110 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u65 Z450 65),Z3841,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5082,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2143 u44 44),(R Z6370 u104 104),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z2935 121),Z7246,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z677,Z4168,Z677,Z677⟩,⟨Z1483,Z5261,Z1483,Z1483⟩,⟨(R u101 Z2317 101),Z6670,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3174,(R (R Z7492 u21 21) u85 85),Z3174,Z3174⟩⟩,⟨⟨Z830,Z4420,Z830,Z830⟩,⟨(R u91 Z1584 91),Z5497,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2525 121),Z6979,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u56 Z3281 56),(R (R Z7600 u21 21) u85 85),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3614,(R Z7803 u104 104),(R u65 Z126 65)⟩,⟨Z1137,Z4644,Z1137,Z1137⟩,⟨(R u101 Z1899 101),Z6084,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2802 u120 120),Z7144,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z497,Z3879,Z497,Z497⟩,⟨Z1352,Z5112,Z1352,Z1352⟩,⟨Z2181,Z6460,Z2181,Z2181⟩,⟨(R u57 Z2953 57),Z7281,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z703,Z4226,Z703,Z703⟩,⟨Z1510,Z5341,Z1510,Z1510⟩,⟨Z2359,Z6900,Z2359,Z2359⟩,⟨Z3196,(R Z7523 u104 104),Z3196,Z3196⟩⟩,⟨⟨Z907,Z4464,Z907,Z907⟩,⟨Z1641,Z5607,Z1641,Z1641⟩,⟨Z2587,Z7007,Z2587,Z2587⟩,⟨Z3313,(R (R Z7631 u21 21) u85 85),Z3313,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3386,Z7680,(R u1 Z18 1)⟩,⟨Z933,Z4528,Z933,Z933⟩,⟨(R Z1734 u38 38),Z5752,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2646,Z7041,Z2646,Z2646⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3692,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1196 u85 85),Z4698,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1972 37),Z6162,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2858,Z7183,Z2858,Z2858⟩⟩,⟨⟨(R u91 Z558 91),Z4096,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1392 91),Z5152,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2259 108),Z6564,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7330 u21 21) u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u16 Z733 16),Z4288,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1535,Z5401,Z1535,Z1535⟩,⟨Z2406,Z6929,Z2406,Z2406⟩,⟨Z3240,Z7564,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3475,(R Z7742 u104 104),(R u65 Z34 65)⟩,⟨Z989,Z4572,Z989,Z989⟩,⟨Z1811,Z5808,Z1811,Z1811⟩,⟨(R u52 Z2663 52),Z7090,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R u72 Z382 72),Z3752,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u72 Z1233 72),Z5020,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u121 Z2102 121),Z6254,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u56 Z2875 56),(R (R Z7224 u21 21) u85 85),(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z657,Z4142,Z657,Z657⟩,⟨(R u91 Z1425 91),Z5192,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2275 108),(R Z6608 u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z3138 121),(R Z7362 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u16 Z781 16),Z4348,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1551,Z5452,Z1551,Z1551⟩,⟨(R u16 Z2450 16),(R (R Z6962 u21 21) u85 85),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3267,(R (R Z7585 u21 21) u85 85),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3572,(R Z7771 u104 104),(R u65 Z70 65)⟩,⟨Z1111,Z4612,Z1111,Z1111⟩,⟨(R u37 Z1885 37),(R (R Z6050 u21 21) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2758,Z7116,Z2758,Z2758⟩⟩,⟨⟨Z472,Z3860,Z472,Z472⟩,⟨Z1319,Z5087,Z1319,Z1319⟩,⟨Z2150,(R (R Z6414 u21 21) u85 85),Z2150,Z2150⟩,⟨(R u121 Z2940 121),Z7255,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z681,Z4179,Z681,Z681⟩,⟨(R Z1498 u85 85),Z5297,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2329,Z6688,Z2329,Z2329⟩,⟨Z3180,(R (R Z7498 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨(R u65 Z866 65),Z4430,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1591 91),Z5508,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2541,Z6986,Z2541,Z2541⟩,⟨Z3291,(R (R (R Z7606 u21 21) u85 85) u104 104),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),Z3620,(R Z7809 u104 104),(R u72 (R u68 Z172 68) 72)⟩,⟨Z1141,Z4656,Z1141,Z1141⟩,⟨(R u101 Z1904 101),Z6100,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2806,(R Z7150 u104 104),Z2806,Z2806⟩⟩,⟨⟨Z506,Z3883,Z506,Z506⟩,⟨Z1357,Z5117,Z1357,Z1357⟩,⟨(R u108 Z2197 108),Z6483,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2974 121),Z7290,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z707,Z4242,Z707,Z707⟩,⟨Z1514,Z5360,Z1514,Z1514⟩,⟨Z2369,Z6906,Z2369,Z2369⟩,⟨Z3200,Z7529,Z3200,Z3200⟩⟩,⟨⟨Z911,Z4476,Z911,Z911⟩,⟨(R Z1653 u80 80),Z5616,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2591 u116 116),(R Z7013 u104 104),(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3317,Z7647,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3417,Z7691,(R u65 Z22 65)⟩,⟨(R u27 Z941 27),Z4542,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1752,Z5760,Z1752,Z1752⟩,⟨(R u52 Z2651 52),Z7054,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3713,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1200 u85 85),Z4722,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1996 101),Z6178,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u56 Z2863 56),(R Z7207 u104 104),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4110,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u27 Z1397 27),Z5162,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2263 108),(R Z6570 u104 104),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u108 Z3094 108),(R Z7335 u104 104),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z763,Z4302,Z763,Z763⟩,⟨Z1539,Z5410,Z1539,Z1539⟩,⟨Z2429,Z6948,Z2429,Z2429⟩,⟨Z3251,(R (R Z7568 u21 21) u85 85),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3495,(R Z7747 u104 104),(R u1 Z42 1)⟩,⟨(R u68 Z1018 68),Z4584,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1815,Z5850,Z1815,Z1815⟩,⟨(R u52 Z2667 52),(R (R Z7097 u21 21) u85 85),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z406,Z3763,Z406,Z406⟩,⟨(R u72 Z1241 72),Z5072,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2117,Z6270,Z2117,Z2117⟩,⟨(R u57 Z2915 57),(R Z7230 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z669,Z4150,Z669,Z669⟩,⟨(R u91 Z1429 91),Z5211,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2285 37),(R Z6619 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3149 121),(R Z7375 u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u16 Z789 16),Z4366,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u27 Z1559 27),Z5461,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2464,(R (R Z6968 u21 21) u85 85),Z2464,Z2464⟩,⟨(R u56 Z3272 56),(R (R (R Z7589 u21 21) u85 85) u104 104),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3579,Z7782,(R u1 Z100 1)⟩,⟨(R Z1117 u21 21),Z4620,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u101 Z1891 101),Z6062,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2771,Z7125,Z2771,Z2771⟩⟩,⟨⟨Z481,Z3864,Z481,Z481⟩,⟨Z1329,Z5092,Z1329,Z1329⟩,⟨(R u108 Z2156 108),(R (R (R Z6419 u21 21) u85 85) u104 104),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2944 121),Z7264,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u16 Z685 16),Z4186,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1502,Z5317,Z1502,Z1502⟩,⟨Z2342,(R (R Z6888 u21 21) u85 85),Z2342,Z2342⟩,⟨Z3184,(R Z7504 u104 104),Z3184,Z3184⟩⟩,⟨⟨Z894,Z4444,Z894,Z894⟩,⟨(R u91 Z1598 91),Z5571,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2555 52),Z6995,(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3297,(R (R (R Z7611 u21 21) u85 85) u104 104),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z179 68) 72),Z3637,(R Z7816 u104 104),(R u72 (R u68 Z179 68) 72)⟩,⟨(R Z1145 u85 85),Z4668,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1939 101),(R (R Z6118 u21 21) u85 85),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u56 Z2813 56),Z7161,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z510,Z3951,Z510,Z510⟩,⟨(R u91 Z1379 91),Z5128,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2203 108),Z6512,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2978 121),Z7310,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z717,Z4252,Z717,Z717⟩,⟨Z1518,Z5375,Z1518,Z1518⟩,⟨Z2377,Z6912,Z2377,Z2377⟩,⟨Z3204,Z7536,Z3204,Z3204⟩⟩,⟨⟨Z918,Z4496,Z918,Z918⟩,⟨(R Z1657 u80 80),Z5670,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u52 Z2595 52),Z7024,(R u52 Z2595 52),(R u52 Z2595 52)⟩,⟨Z3337,Z7654,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3375,(R Z7662 u104 104),(R u1 Z5 1)⟩,⟨Z925,Z4514,Z925,Z925⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5705,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2632,Z7030,Z2632,Z2632⟩⟩,⟨⟨(R u68 Z191 68),Z3645,Z7840,(R u68 Z191 68)⟩,⟨(R Z1170 u21 21),Z4676,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1959 37),Z6146,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2845,Z7172,Z2845,Z2845⟩⟩,⟨⟨(R u91 Z541 91),Z4072,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1384 91),Z5141,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2252 108),(R Z6540 u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z2998,Z7319,Z2998,Z2998⟩⟩,⟨⟨Z722,Z4268,Z722,Z722⟩,⟨Z1527,Z5381,Z1527,Z1527⟩,⟨Z2382,Z6920,Z2382,Z2382⟩,⟨Z3209,(R Z7545 u104 104),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3443,Z7721,(R u65 Z27 65)⟩,⟨(R u91 Z971 91),Z4552,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1763,Z5774,Z1763,Z1763⟩,⟨(R u52 Z2656 52),(R Z7060 u104 104),(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R Z322 u8 8),Z3724,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u56 Z1208 56),Z4732,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u56 Z2028 56),Z6212,(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨(R u56 Z2868 56),Z7214,(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R u108 Z607 108),Z4120,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u27 Z1402 27),Z5176,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2268 108),Z6582,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z3110 57),Z7343,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R Z771 u80 80),Z4312,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1544,Z5431,Z1544,Z1544⟩,⟨Z2434,Z6954,Z2434,Z2434⟩,⟨Z3259,(R (R Z7575 u21 21) u85 85),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3540,Z7760,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1032 68),Z4592,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u52 Z1824 52),Z5872,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u101 Z2729 101),(R (R Z7105 u21 21) u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u65 Z441 65),Z3830,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5079,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2138 u44 44),Z6362,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2932 121),Z7239,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u16 Z674 16),Z4162,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1470,Z5236,Z1470,Z1470⟩,⟨(R u101 Z2311 101),Z6654,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3166,(R (R Z7489 u21 21) u85 85),Z3166,Z3166⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4404,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u27 Z1570 27),Z5472,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2516 121),(R Z6974 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u56 Z3278 56),(R (R Z7596 u21 21) u85 85),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3598,Z7790,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1134,Z4638,Z1134,Z1134⟩,⟨(R u101 Z1896 101),Z6078,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2799,Z7135,Z2799,Z2799⟩⟩,⟨⟨Z488,Z3875,Z488,Z488⟩,⟨Z1347,Z5100,Z1347,Z1347⟩,⟨Z2162,(R (R Z6440 u21 21) u85 85),Z2162,Z2162⟩,⟨(R u57 Z2950 57),(R Z7271 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z690,Z4216,Z690,Z690⟩,⟨Z1507,Z5331,Z1507,Z1507⟩,⟨(R Z2354 u38 38),Z6896,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3193,Z7516,Z3193,Z3193⟩⟩,⟨⟨Z904,Z4458,Z904,Z904⟩,⟨Z1628,Z5596,Z1628,Z1628⟩,⟨Z2584,(R Z7001 u104 104),Z2584,Z2584⟩,⟨Z3309,(R (R Z7624 u21 21) u85 85),Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3382,Z7675,(R u1 Z11 1)⟩,⟨Z930,Z4522,Z930,Z930⟩,⟨Z1712,Z5737,Z1712,Z1712⟩,⟨(R Z2642 u116 116),Z7037,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3689,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1193,Z4688,Z1193,Z1193⟩,⟨(R u37 Z1969 37),Z6158,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2855 u120 120),Z7179,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u91 Z554 91),Z4088,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1389 91),Z5148,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2256 108),Z6558,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z7324 u21 21) u85 85) u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u16 Z728 16),Z4280,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1531,Z5388,Z1531,Z1531⟩,⟨Z2401,(R Z6924 u104 104),Z2401,Z2401⟩,⟨Z3233,Z7556,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3470,Z7738,(R u65 Z31 65)⟩,⟨(R u91 Z980 91),Z4564,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1787,Z5782,Z1787,Z1787⟩,⟨(R u56 (R u52 Z2660 52) 56),Z7085,(R u56 (R u52 Z2660 52) 56),(R u56 (R u52 Z2660 52) 56)⟩⟩,⟨⟨(R u72 Z335 72),Z3747,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R Z1222 u8 8),Z4988,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u121 Z2093 121),Z6238,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 (R u52 Z2872 52) 56),(R (R (R Z7219 u21 21) u85 85) u104 104),(R u56 (R u52 Z2872 52) 56),(R u56 (R u52 Z2872 52) 56)⟩⟩,⟨⟨Z640,Z4136,Z640,Z640⟩,⟨(R u91 Z1422 91),Z5185,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2272 108),Z6598,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z3132 121),(R Z7354 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z775 u80 80),Z4332,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1548,Z5443,Z1548,Z1548⟩,⟨(R u16 Z2439 16),(R (R Z6959 u21 21) u85 85),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3264,(R (R Z7579 u21 21) u85 85),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3566,Z7767,(R u65 Z67 65)⟩,⟨Z1107,Z4600,Z1107,Z1107⟩,⟨(R u108 (R u68 Z1853 68) 108),Z6036,(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨(R u101 Z2740 101),Z7112,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z455,Z3854,Z455,Z455⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5083,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2144 108),Z6382,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2936 121),(R Z7249 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z678,Z4172,Z678,Z678⟩,⟨(R Z1494 u85 85),Z5276,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u101 Z2320 101),Z6672,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3175,(R (R (R Z7493 u21 21) u85 85) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z833 1),Z4424,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u91 Z1585 91),Z5500,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2529 121),Z6980,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u56 Z3282 56),(R (R Z7602 u21 21) u85 85),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3615,(R Z7805 u104 104),(R u65 Z127 65)⟩,⟨Z1138,Z4648,Z1138,Z1138⟩,⟨(R u101 Z1901 101),Z6092,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2803 u120 120),(R Z7146 u104 104),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z499,Z3880,Z499,Z499⟩,⟨Z1353,Z5113,Z1353,Z1353⟩,⟨Z2188,(R Z6464 u104 104),Z2188,Z2188⟩,⟨(R u57 Z2954 57),Z7282,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z704,Z4228,Z704,Z704⟩,⟨Z1511,Z5342,Z1511,Z1511⟩,⟨Z2365,Z6901,Z2365,Z2365⟩,⟨Z3197,Z7525,Z3197,Z3197⟩⟩,⟨⟨Z908,Z4466,Z908,Z908⟩,⟨Z1645,Z5610,Z1645,Z1645⟩,⟨(R Z2588 u116 116),Z7008,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨(R Z3314 u120 120),Z7643,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3390,Z7685,(R u65 Z19 65)⟩,⟨Z934,Z4530,Z934,Z934⟩,⟨(R Z1735 u38 38),Z5754,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u56 (R u52 Z2648 52) 56),(R Z7045 u104 104),(R u56 (R u52 Z2648 52) 56),(R u56 (R u52 Z2648 52) 56)⟩⟩,⟨⟨Z247,Z3696,Z247,Z247⟩,⟨(R Z1197 u85 85),Z4700,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1973 37),Z6166,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 (R u52 Z2860 52) 56),Z7203,(R u56 (R u52 Z2860 52) 56),(R u56 (R u52 Z2860 52) 56)⟩⟩,⟨⟨Z560,Z4098,Z560,Z560⟩,⟨(R u91 Z1393 91),Z5154,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2260 108),Z6566,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7331 u21 21) u85 85),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u16 Z734 16),Z4290,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨Z1536,Z5403,Z1536,Z1536⟩,⟨Z2414,Z6930,Z2414,Z2414⟩,⟨Z3241,Z7565,Z3241,Z3241⟩⟩⟩,⟨⟨⟨Z35,Z3488,(R Z7743 u104 104),Z35⟩,⟨(R u52 Z1002 52),Z4578,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1812,Z5814,Z1812,Z1812⟩,⟨(R u56 (R u52 Z2664 52) 56),Z7092,(R u56 (R u52 Z2664 52) 56),(R u56 (R u52 Z2664 52) 56)⟩⟩,⟨⟨(R u72 (R u68 Z385 68) 72),Z3754,(R u72 (R u68 Z385 68) 72),(R u72 (R u68 Z385 68) 72)⟩,⟨(R u72 Z1235 72),Z5065,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u121 Z2106 121),Z6258,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u56 (R u52 Z2876 52) 56),(R (R Z7225 u21 21) u85 85),(R u56 (R u52 Z2876 52) 56),(R u56 (R u52 Z2876 52) 56)⟩⟩,⟨⟨Z665,Z4144,Z665,Z665⟩,⟨(R u91 Z1426 91),Z5193,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2276,(R Z6610 u104 104),Z2276,Z2276⟩,⟨(R u121 Z3142 121),(R Z7371 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u16 Z783 16),Z4358,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1552,Z5453,Z1552,Z1552⟩,⟨(R u16 Z2451 16),(R (R (R Z6963 u21 21) u85 85) u104 104),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3268,(R (R Z7586 u21 21) u85 85),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3574,(R Z7773 u104 104),(R u65 Z71 65)⟩,⟨Z1112,Z4614,Z1112,Z1112⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6052 u21 21) u85 85),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u56 Z2764 56),Z7118,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨Z475,Z3861,Z475,Z475⟩,⟨Z1321,Z5089,Z1321,Z1321⟩,⟨Z2152,(R (R Z6416 u21 21) u85 85),Z2152,Z2152⟩,⟨(R u121 Z2941 121),Z7256,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u16 Z682 16),Z4180,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1499 u85 85),Z5305,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2330,Z6884,Z2330,Z2330⟩,⟨Z3181,(R (R Z7499 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨(R Z878 u85 85),Z4432,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1592 91),Z5548,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2544 52),Z6990,(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3293,(R (R (R Z7607 u21 21) u85 85) u104 104),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z173 68) 72),Z3632,(R Z7810 u104 104),(R u72 (R u68 Z173 68) 72)⟩,⟨(R Z1142 u85 85),Z4662,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1936 101),Z6102,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u56 Z2808 56),(R Z7151 u104 104),(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨Z507,Z3884,Z507,Z507⟩,⟨Z1358,Z5120,Z1358,Z1358⟩,⟨(R u108 Z2198 108),Z6484,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2975 121),Z7291,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z714,Z4244,Z714,Z714⟩,⟨Z1515,Z5361,Z1515,Z1515⟩,⟨Z2371,Z6907,Z2371,Z2371⟩,⟨Z3201,Z7530,Z3201,Z3201⟩⟩,⟨⟨Z913,Z4486,Z913,Z913⟩,⟨Z1654,Z5661,Z1654,Z1654⟩,⟨Z2592,(R Z7014 u104 104),Z2592,Z2592⟩,⟨Z3322,Z7649,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3432,Z7695,(R u65 Z23 65)⟩,⟨(R u27 Z954 27),Z4544,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1755,Z5767,Z1755,Z1755⟩,⟨(R u56 (R u52 Z2652 52) 56),(R (R Z7055 u21 21) u85 85),(R u56 (R u52 Z2652 52) 56),(R u56 (R u52 Z2652 52) 56)⟩⟩,⟨⟨(R Z272 u38 38),Z3716,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1201,Z4724,Z1201,Z1201⟩,⟨(R u101 Z1997 101),(R (R Z6182 u21 21) u85 85),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u56 (R u52 Z2864 52) 56),Z7209,(R u56 (R u52 Z2864 52) 56),(R u56 (R u52 Z2864 52) 56)⟩⟩,⟨⟨(R u68 Z593 68),Z4112,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u27 Z1398 27),Z5163,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2264 108),(R Z6571 u104 104),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u108 Z3097 108),Z7337,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z764,Z4304,Z764,Z764⟩,⟨Z1540,Z5415,Z1540,Z1540⟩,⟨Z2430,Z6949,Z2430,Z2430⟩,⟨Z3252,(R (R Z7569 u21 21) u85 85),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3512,Z7754,(R u1 Z43 1)⟩,⟨(R u68 Z1021 68),Z4585,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1817,Z5851,Z1817,Z1817⟩,⟨Z2700,(R (R Z7098 u21 21) u85 85),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z411 1),Z3803,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u72 Z1244 72),Z5073,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2124,Z6274,Z2124,Z2124⟩,⟨(R u57 Z2924 57),Z7232,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z670,Z4152,Z670,Z670⟩,⟨(R u91 Z1430 91),Z5216,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u37 Z2291 37),(R Z6620 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3150 121),(R Z7376 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u16 Z790 16),Z4380,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u27 Z1560 27),Z5462,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u108 Z2467 108),(R (R Z6969 u21 21) u85 85),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨(R u56 Z3273 56),(R (R Z7591 u21 21) u85 85),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3589,Z7784,(R u1 Z101 1)⟩,⟨(R Z1119 u21 21),Z4622,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u101 Z1892 101),Z6066,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2778 u38 38),(R Z7129 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z482,Z3866,Z482,Z482⟩,⟨Z1330,Z5093,Z1330,Z1330⟩,⟨(R u108 Z2157 108),(R (R (R Z6420 u21 21) u85 85) u104 104),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2945 121),(R Z7266 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u16 Z686 16),Z4188,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1503,Z5318,Z1503,Z1503⟩,⟨Z2345,Z6889,Z2345,Z2345⟩,⟨Z3186,Z7506,Z3186,Z3186⟩⟩,⟨⟨Z895,Z4446,Z895,Z895⟩,⟨Z1606,Z5584,Z1606,Z1606⟩,⟨(R u52 Z2557 52),Z6996,(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3300,(R (R Z7618 u21 21) u85 85),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z184 68) 72),Z3639,(R Z7817 u104 104),(R u72 (R u68 Z184 68) 72)⟩,⟨(R Z1146 u85 85),Z4669,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1940 101),Z6130,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u56 Z2815 56),Z7162,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z511,Z4052,Z511,Z511⟩,⟨(R u91 Z1380 91),Z5133,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2205 108),Z6533,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2979 121),(R Z7312 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z718 u80 80),Z4256,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1519,Z5376,Z1519,Z1519⟩,⟨Z2378,Z6915,Z2378,Z2378⟩,⟨Z3205,Z7537,Z3205,Z3205⟩⟩,⟨⟨Z920,Z4502,Z920,Z920⟩,⟨(R Z1658 u80 80),Z5671,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u52 Z2597 52),Z7025,(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3339,Z7655,Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3376,(R Z7664 u104 104),(R u1 Z6 1)⟩,⟨Z926,Z4516,Z926,Z926⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5716,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2633,Z7034,Z2633,Z2633⟩⟩,⟨⟨Z194,Z3661,Z7841,Z194⟩,⟨Z1181,Z4682,Z1181,Z1181⟩,⟨(R u37 Z1960 37),Z6148,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2850,Z7174,Z2850,Z2850⟩⟩,⟨⟨(R u91 Z544 91),Z4078,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1385 91),Z5145,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2253 108),Z6545,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7320 u21 21) u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z723 u80 80),Z4270,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1528,Z5383,Z1528,Z1528⟩,⟨Z2388,Z6921,Z2388,Z2388⟩,⟨Z3210,Z7552,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3446,(R Z7733 u104 104),(R u65 Z28 65)⟩,⟨(R u91 Z973 91),Z4556,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1765,Z5776,Z1765,Z1765⟩,⟨(R u52 Z2657 52),Z7063,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R Z323 u8 8),Z3742,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u56 Z1210 56),Z4910,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6214,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u56 Z2869 56),(R (R Z7215 u21 21) u85 85),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z4126,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨(R u27 Z1403 27),Z5177,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2269 108),Z6584,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z3112 57),Z7347,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z772 u80 80),Z4320,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1545,Z5432,Z1545,Z1545⟩,⟨Z2435,Z6956,Z2435,Z2435⟩,⟨Z3260,(R (R Z7576 u21 21) u85 85),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3550,Z7761,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1037 u116 116),Z4594,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u52 Z1830 52),Z6030,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u101 Z2732 101),(R (R Z7106 u21 21) u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u65 Z443 65),Z3833,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5080,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2140 u44 44),Z6366,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2933 121),Z7242,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u16 Z675 16),Z4164,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1476,Z5247,Z1476,Z1476⟩,⟨(R u101 Z2313 101),Z6662,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3172,(R (R Z7490 u21 21) u85 85),Z3172,Z3172⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4412,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u27 Z1571 27),Z5478,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2519 121),Z6976,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u56 Z3279 56),(R (R (R Z7597 u21 21) u85 85) u104 104),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3603,Z7795,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1135,Z4640,Z1135,Z1135⟩,⟨(R u101 Z1897 101),Z6080,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2800 u120 120),Z7136,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z491,Z3876,Z491,Z491⟩,⟨Z1350,Z5101,Z1350,Z1350⟩,⟨Z2168,(R (R Z6445 u21 21) u85 85),Z2168,Z2168⟩,⟨(R u57 Z2951 57),Z7278,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z691,Z4218,Z691,Z691⟩,⟨Z1508,Z5337,Z1508,Z1508⟩,⟨(R Z2355 u38 38),Z6898,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3194,Z7519,Z3194,Z3194⟩⟩,⟨⟨Z905,Z4460,Z905,Z905⟩,⟨Z1634,Z5600,Z1634,Z1634⟩,⟨Z2585,Z7003,Z2585,Z2585⟩,⟨(R Z3311 u120 120),(R (R Z7625 u21 21) u85 85),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3384,Z7676,(R u1 Z15 1)⟩,⟨Z931,Z4524,Z931,Z931⟩,⟨Z1726,Z5750,Z1726,Z1726⟩,⟨(R Z2644 u116 116),Z7039,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3690,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1194,Z4690,Z1194,Z1194⟩,⟨(R u37 Z1970 37),Z6159,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2856 u120 120),(R Z7180 u104 104),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u91 Z555 91),Z4090,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1390 91),Z5150,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2257 108),Z6561,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7326 u21 21) u85 85),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u16 Z729 16),Z4284,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1533,Z5389,Z1533,Z1533⟩,⟨Z2403,Z6926,Z2403,Z2403⟩,⟨Z3234,Z7558,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3472,Z7739,(R u65 Z32 65)⟩,⟨(R u91 Z982 91),Z4566,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1788,Z5786,Z1788,Z1788⟩,⟨(R u52 Z2661 52),(R Z7087 u104 104),(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨Z352,Z3749,Z352,Z352⟩,⟨(R u72 Z1230 72),Z5005,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u121 Z2096 121),(R (R Z6242 u21 21) u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u56 Z2873 56),(R (R Z7221 u21 21) u85 85),(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨Z647,Z4138,Z647,Z647⟩,⟨(R u91 Z1423 91),Z5190,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2273 108),Z6600,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z3136 121),Z7357,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u16 Z778 16),Z4344,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1549,Z5444,Z1549,Z1549⟩,⟨(R u16 Z2444 16),(R (R Z6960 u21 21) u85 85),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3265,(R (R (R Z7580 u21 21) u85 85) u104 104),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3569,Z7768,(R u65 Z68 65)⟩,⟨Z1108,Z4604,Z1108,Z1108⟩,⟨(R u108 (R u68 Z1859 68) 108),Z6038,(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨Z2753,Z7113,Z2753,Z2753⟩⟩,⟨⟨Z459,Z3858,Z459,Z459⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5085,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2145 108),(R (R Z6402 u21 21) u85 85),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2937 121),Z7251,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z679,Z4177,Z679,Z679⟩,⟨(R Z1495 u85 85),Z5282,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u101 Z2322 101),Z6678,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3178,(R (R Z7495 u21 21) u85 85),Z3178,Z3178⟩⟩,⟨⟨(R u1 Z840 1),Z4426,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u91 Z1586 91),Z5506,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2532 121),Z6982,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨(R u56 Z3284 56),(R (R Z7603 u21 21) u85 85),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3616,(R Z7806 u104 104),(R u65 Z129 65)⟩,⟨Z1139,Z4650,Z1139,Z1139⟩,⟨(R u101 Z1902 101),Z6096,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2804,(R Z7147 u104 104),Z2804,Z2804⟩⟩,⟨⟨Z501,Z3881,Z501,Z501⟩,⟨Z1355,Z5115,Z1355,Z1355⟩,⟨(R Z2193 u44 44),Z6472,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2956 57),Z7284,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z705,Z4230,Z705,Z705⟩,⟨Z1512,Z5353,Z1512,Z1512⟩,⟨Z2367,(R (R Z6904 u21 21) u85 85),Z2367,Z2367⟩,⟨Z3198,Z7526,Z3198,Z3198⟩⟩,⟨⟨Z909,Z4468,Z909,Z909⟩,⟨Z1647,Z5612,Z1647,Z1647⟩,⟨(R Z2589 u116 116),(R Z7010 u104 104),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨(R Z3315 u120 120),(R Z7644 u104 104),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3413,Z7686,(R u65 Z20 65)⟩,⟨Z935,Z4532,Z935,Z935⟩,⟨Z1736,Z5758,Z1736,Z1736⟩,⟨(R u52 Z2649 52),Z7047,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3707,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1198 u85 85),Z4704,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1974 37),Z6168,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u56 Z2861 56),Z7204,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z565,Z4100,Z565,Z565⟩,⟨(R u27 Z1395 27),Z5155,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2261 108),Z6568,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R Z3075 u44 44),Z7333,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z739,Z4292,Z739,Z739⟩,⟨Z1537,Z5405,Z1537,Z1537⟩,⟨Z2418,Z6931,Z2418,Z2418⟩,⟨Z3245,Z7566,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3489,(R Z7745 u104 104),(R u1 Z40 1)⟩,⟨(R Z1010 u4 4),Z4580,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1813,Z5815,Z1813,Z1813⟩,⟨(R u56 (R u52 Z2665 52) 56),Z7094,(R u56 (R u52 Z2665 52) 56),(R u56 (R u52 Z2665 52) 56)⟩⟩,⟨⟨(R u72 (R u68 Z391 68) 72),Z3756,(R u72 (R u68 Z391 68) 72),(R u72 (R u68 Z391 68) 72)⟩,⟨Z1238,Z5066,Z1238,Z1238⟩,⟨(R u121 Z2109 121),(R Z6262 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u56 (R u52 Z2877 52) 56),(R (R Z7226 u21 21) u85 85),(R u56 (R u52 Z2877 52) 56),(R u56 (R u52 Z2877 52) 56)⟩⟩,⟨⟨Z666,Z4146,Z666,Z666⟩,⟨(R u91 Z1427 91),Z5198,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 Z2278 37),(R Z6612 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3143 121),(R Z7372 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u16 Z784 16),Z4360,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u27 Z1554 27),Z5454,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u16 Z2455 16),(R (R Z6965 u21 21) u85 85),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R u56 Z3269 56),(R (R Z7587 u21 21) u85 85),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨Z88,Z3575,(R Z7774 u104 104),Z88⟩,⟨Z1114,Z4616,Z1114,Z1114⟩,⟨(R u101 Z1889 101),Z6056,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u56 Z2766 56),Z7122,(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨Z478,Z3862,Z478,Z478⟩,⟨Z1324,Z5090,Z1324,Z1324⟩,⟨(R u108 Z2154 108),(R (R (R Z6417 u21 21) u85 85) u104 104),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2942 121),(R Z7257 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u16 Z683 16),Z4182,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1500,Z5312,Z1500,Z1500⟩,⟨Z2335,Z6885,Z2335,Z2335⟩,⟨Z3182,(R (R Z7500 u21 21) u85 85),Z3182,Z3182⟩⟩,⟨⟨Z883,Z4436,Z883,Z883⟩,⟨(R u91 Z1596 91),Z5550,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2553 52),Z6992,(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3294,(R (R (R Z7609 u21 21) u85 85) u104 104),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z174 68) 72),Z3633,(R Z7811 u104 104),(R u72 (R u68 Z174 68) 72)⟩,⟨(R Z1143 u85 85),Z4664,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1937 101),Z6106,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u56 Z2810 56),Z7158,(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨Z508,Z3886,Z508,Z508⟩,⟨(R u27 Z1377 27),Z5125,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2200 108),Z6494,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 Z2976 121),Z7308,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z715,Z4248,Z715,Z715⟩,⟨Z1516,Z5363,Z1516,Z1516⟩,⟨Z2374,(R Z6909 u104 104),Z2374,Z2374⟩,⟨Z3202,(R Z7531 u104 104),Z3202,Z3202⟩⟩,⟨⟨Z914,Z4488,Z914,Z914⟩,⟨(R Z1655 u80 80),Z5667,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2593 u116 116),(R Z7015 u104 104),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3331,Z7650,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3433,Z7699,(R u65 Z24 65)⟩,⟨(R u91 Z964 91),Z4546,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1760,Z5769,Z1760,Z1760⟩,⟨(R u56 (R u52 Z2653 52) 56),Z7056,(R u56 (R u52 Z2653 52) 56),(R u56 (R u52 Z2653 52) 56)⟩⟩,⟨⟨(R u72 Z287 72),Z3718,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1203,Z4726,Z1203,Z1203⟩,⟨(R u101 Z1998 101),(R Z6202 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u56 (R u52 Z2865 52) 56),Z7210,(R u56 (R u52 Z2865 52) 56),(R u56 (R u52 Z2865 52) 56)⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z4114,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨(R u27 Z1399 27),Z5165,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2265 108),(R Z6572 u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R Z3100 u116 116),Z7338,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z765,Z4306,Z765,Z765⟩,⟨Z1541,Z5416,Z1541,Z1541⟩,⟨Z2431,Z6950,Z2431,Z2431⟩,⟨Z3253,(R (R (R Z7570 u21 21) u85 85) u104 104),Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3531,Z7756,(R u1 Z44 1)⟩,⟨Z1026,Z4586,Z1026,Z1026⟩,⟨Z1818,Z5854,Z1818,Z1818⟩,⟨(R u37 Z2703 37),(R (R (R Z7099 u21 21) u85 85) u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u1 Z417 1),Z3809,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1249 u120 120),Z5074,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2126,Z6282,Z2126,Z2126⟩,⟨(R u57 Z2929 57),Z7233,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z671,Z4154,Z671,Z671⟩,⟨Z1446,Z5219,Z1446,Z1446⟩,⟨(R u101 Z2304 101),(R Z6624 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3155,Z7383,Z3155,Z3155⟩⟩,⟨⟨(R u16 Z793 16),Z4384,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u27 Z1564 27),Z5463,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u108 Z2473 108),(R (R Z6970 u21 21) u85 85),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3274,(R (R Z7592 u21 21) u85 85),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3591,Z7785,(R u1 Z103 1)⟩,⟨Z1121,Z4624,Z1121,Z1121⟩,⟨(R u101 Z1893 101),Z6068,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2796,Z7131,Z2796,Z2796⟩⟩,⟨⟨Z483,Z3868,Z483,Z483⟩,⟨Z1331,Z5094,Z1331,Z1331⟩,⟨(R u108 Z2158 108),(R (R Z6426 u21 21) u85 85),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z2946,(R Z7267 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z687 16),Z4190,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1504,Z5324,Z1504,Z1504⟩,⟨Z2348,Z6891,Z2348,Z2348⟩,⟨Z3187,Z7507,Z3187,Z3187⟩⟩,⟨⟨Z896,Z4448,Z896,Z896⟩,⟨(R u16 Z1620 16),Z5586,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2573,Z6998,Z2573,Z2573⟩,⟨Z3302,(R (R Z7620 u21 21) u85 85),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z185 68) 72),Z3641,Z7834,(R u72 (R u68 Z185 68) 72)⟩,⟨Z1148,Z4670,Z1148,Z1148⟩,⟨(R u101 Z1941 101),Z6132,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u56 Z2816 56),Z7164,(R u56 Z2816 56),(R u56 Z2816 56)⟩⟩,⟨⟨(R u27 Z518 27),Z4054,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1381 91),Z5135,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2222,Z6534,Z2222,Z2222⟩,⟨(R u121 Z2980 121),Z7314,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z719 u80 80),Z4260,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1520,Z5377,Z1520,Z1520⟩,⟨Z2379,Z6916,Z2379,Z2379⟩,⟨Z3206,(R Z7540 u104 104),Z3206,Z3206⟩⟩,⟨⟨Z921,Z4504,Z921,Z921⟩,⟨Z1659,Z5677,Z1659,Z1659⟩,⟨(R u52 Z2600 52),Z7026,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3341,Z7657,Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3378,(R Z7665 u104 104),(R u1 Z9 1)⟩,⟨Z927,Z4518,Z927,Z927⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5735,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2639,Z7035,Z2639,Z2639⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3663,Z7846,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1183,Z4684,Z1183,Z1183⟩,⟨(R u37 Z1961 37),Z6150,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2853 u120 120),(R (R Z7175 u21 21) u85 85),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u91 Z548 91),Z4080,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1387 91),Z5146,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2254 108),Z6546,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7321 u21 21) u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z724,Z4272,Z724,Z724⟩,⟨Z1529,Z5385,Z1529,Z1529⟩,⟨Z2389,Z6922,Z2389,Z2389⟩,⟨Z3211,Z7554,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3449,Z7735,(R u65 Z29 65)⟩,⟨(R u91 Z977 91),Z4560,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1773,Z5778,Z1773,Z1773⟩,⟨(R u56 (R u52 Z2658 52) 56),(R (R Z7082 u21 21) u85 85),(R u56 (R u52 Z2658 52) 56),(R u56 (R u52 Z2658 52) 56)⟩⟩,⟨⟨(R Z324 u8 8),Z3743,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u56 Z1214 56),Z4914,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u57 Z2067 57),Z6222,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u56 (R u52 Z2870 52) 56),(R (R Z7217 u21 21) u85 85),(R u56 (R u52 Z2870 52) 56),(R u56 (R u52 Z2870 52) 56)⟩⟩,⟨⟨Z618,Z4128,Z618,Z618⟩,⟨(R u27 Z1404 27),Z5180,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2270 108),Z6590,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 Z3116 57),Z7350,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R Z773 u80 80),Z4324,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1546,Z5433,Z1546,Z1546⟩,⟨Z2437,Z6957,Z2437,Z2437⟩,⟨Z3262,(R (R Z7577 u21 21) u85 85),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3563,Z7762,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1095,Z4596,Z1095,Z1095⟩,⟨(R u108 Z1846 108),Z6032,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u101 Z2734 101),Z7108,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u65 Z447 65),Z3835,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5081,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2141 u44 44),Z6368,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2934 121),Z7245,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z676,Z4166,Z676,Z676⟩,⟨Z1477,Z5257,Z1477,Z1477⟩,⟨(R u101 Z2316 101),Z6664,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3173,(R (R Z7491 u21 21) u85 85),Z3173,Z3173⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4416,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u91 Z1580 91),Z5493,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2523 121),Z6977,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3280,(R (R Z7599 u21 21) u85 85),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3613,Z7796,(R u65 Z125 65)⟩,⟨Z1136,Z4642,Z1136,Z1136⟩,⟨(R u101 Z1898 101),Z6082,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2801 u120 120),(R Z7137 u104 104),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z495,Z3877,Z495,Z495⟩,⟨Z1351,Z5105,Z1351,Z1351⟩,⟨Z2170,(R (R Z6447 u21 21) u85 85),Z2170,Z2170⟩,⟨(R u57 Z2952 57),Z7280,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z702,Z4224,Z702,Z702⟩,⟨Z1509,Z5338,Z1509,Z1509⟩,⟨Z2358,Z6899,Z2358,Z2358⟩,⟨Z3195,Z7522,Z3195,Z3195⟩⟩,⟨⟨Z906,Z4462,Z906,Z906⟩,⟨Z1636,Z5606,Z1636,Z1636⟩,⟨Z2586,Z7004,Z2586,Z2586⟩,⟨(R Z3312 u120 120),(R (R Z7630 u21 21) u85 85),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3385,Z7679,(R u1 Z16 1)⟩,⟨Z932,Z4526,Z932,Z932⟩,⟨(R Z1733 u38 38),Z5751,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2645 u116 116),(R (R Z7040 u21 21) u85 85),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3691,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1195 u85 85),Z4692,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1971 37),Z6160,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2857 u120 120),Z7182,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u91 Z557 91),Z4094,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1391 91),Z5151,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2258 108),Z6562,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7329 u21 21) u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u16 Z732 16),Z4286,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1534,Z5400,Z1534,Z1534⟩,⟨Z2404,Z6927,Z2404,Z2404⟩,⟨Z3239,Z7560,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3473,Z7740,(R u65 Z33 65)⟩,⟨Z985,Z4568,Z985,Z985⟩,⟨Z1791,Z5788,Z1791,Z1791⟩,⟨(R u52 Z2662 52),Z7089,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R u72 (R u68 Z380 68) 72),Z3750,(R u72 (R u68 Z380 68) 72),(R u72 (R u68 Z380 68) 72)⟩,⟨Z1232,Z5010,Z1232,Z1232⟩,⟨(R u121 Z2100 121),Z6250,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u56 Z2874 56),(R (R Z7222 u21 21) u85 85),(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨Z648,Z4140,Z648,Z648⟩,⟨(R u91 Z1424 91),Z5191,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2274 108),(R Z6606 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z3137 121),Z7361,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u16 Z780 16),Z4346,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1550,Z5451,Z1550,Z1550⟩,⟨(R u16 Z2445 16),(R (R Z6961 u21 21) u85 85),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨(R u56 Z3266 56),(R (R Z7583 u21 21) u85 85),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3570,(R Z7770 u104 104),(R u65 Z69 65)⟩,⟨Z1109,Z4610,Z1109,Z1109⟩,⟨(R u37 Z1879 37),Z6040,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u56 Z2755 56),Z7115,(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨Z471,Z3859,Z471,Z471⟩,⟨Z1307,Z5086,Z1307,Z1307⟩,⟨(R u108 Z2147 108),(R (R Z6410 u21 21) u85 85),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2939 121),Z7252,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z680,Z4178,Z680,Z680⟩,⟨Z1496,Z5283,Z1496,Z1496⟩,⟨Z2325,Z6684,Z2325,Z2325⟩,⟨Z3179,(R (R Z7496 u21 21) u85 85),Z3179,Z3179⟩⟩,⟨⟨(R u65 Z859 65),Z4428,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1590 91),Z5507,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2537,Z6983,Z2537,Z2537⟩,⟨Z3287,(R (R Z7604 u21 21) u85 85),Z3287,Z3287⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3619,(R Z7807 u104 104),(R u65 Z130 65)⟩,⟨Z1140,Z4652,Z1140,Z1140⟩,⟨(R u101 Z1903 101),Z6098,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2805 u120 120),(R Z7149 u104 104),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z504,Z3882,Z504,Z504⟩,⟨Z1356,Z5116,Z1356,Z1356⟩,⟨(R Z2194 u44 44),Z6481,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2973 121),Z7285,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z706,Z4232,Z706,Z706⟩,⟨Z1513,Z5354,Z1513,Z1513⟩,⟨Z2368,Z6905,Z2368,Z2368⟩,⟨Z3199,Z7528,Z3199,Z3199⟩⟩,⟨⟨Z910,Z4472,Z910,Z910⟩,⟨Z1650,Z5615,Z1650,Z1650⟩,⟨(R Z2590 u116 116),(R Z7011 u104 104),(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨(R Z3316 u120 120),Z7646,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3415,Z7688,(R u65 Z21 65)⟩,⟨Z936,Z4536,Z936,Z936⟩,⟨(R Z1737 u38 38),Z5759,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u52 Z2650 52),Z7050,(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3708,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1199,Z4708,Z1199,Z1199⟩,⟨(R u101 Z1995 101),Z6172,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u56 Z2862 56),Z7205,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u16 Z577 16),Z4104,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u27 Z1396 27),Z5156,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2262 108),(R Z6569 u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u108 Z3090 108),Z7334,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z761,Z4296,Z761,Z761⟩,⟨Z1538,Z5409,Z1538,Z1538⟩,⟨Z2427,(R (R Z6946 u21 21) u85 85),Z2427,Z2427⟩,⟨Z3246,(R (R Z7567 u21 21) u85 85),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3491,(R Z7746 u104 104),(R u1 Z41 1)⟩,⟨Z1016,Z4582,Z1016,Z1016⟩,⟨Z1814,Z5816,Z1814,Z1814⟩,⟨(R u56 (R u52 Z2666 52) 56),(R (R Z7095 u21 21) u85 85),(R u56 (R u52 Z2666 52) 56),(R u56 (R u52 Z2666 52) 56)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),Z3757,(R (R (R u72 Z403 72) u80 80) u104 104),(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨(R u72 Z1239 72),Z5067,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z2112,(R Z6264 u104 104),Z2112,Z2112⟩,⟨(R u56 (R u52 Z2878 52) 56),Z7229,(R u56 (R u52 Z2878 52) 56),(R u56 (R u52 Z2878 52) 56)⟩⟩,⟨⟨Z668,Z4148,Z668,Z668⟩,⟨(R u91 Z1428 91),Z5205,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2281 37),(R Z6617 u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z3144 121),(R Z7374 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u16 Z787 16),Z4364,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u27 Z1558 27),Z5457,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u108 Z2462 108),(R (R Z6966 u21 21) u85 85),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3271,(R (R Z7588 u21 21) u85 85),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3578,(R Z7775 u104 104),(R u1 Z99 1)⟩,⟨Z1115,Z4618,Z1115,Z1115⟩,⟨(R u101 Z1890 101),Z6060,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u56 Z2768 56),Z7123,(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨Z480,Z3863,Z480,Z480⟩,⟨Z1327,Z5091,Z1327,Z1327⟩,⟨(R u108 Z2155 108),(R (R (R Z6418 u21 21) u85 85) u104 104),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2943 121),Z7263,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u16 Z684 16),Z4184,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1501,Z5315,Z1501,Z1501⟩,⟨Z2341,Z6887,Z2341,Z2341⟩,⟨Z3183,Z7502,Z3183,Z3183⟩⟩,⟨⟨Z885,Z4442,Z885,Z885⟩,⟨(R u91 Z1597 91),Z5556,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2554 52),(R Z6993 u104 104),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3296,(R (R (R Z7610 u21 21) u85 85) u104 104),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3635,(R Z7815 u104 104),(R u68 Z175 68)⟩,⟨(R Z1144 u85 85),Z4666,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1938 101),Z6114,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u56 Z2811 56),Z7160,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z509,Z3887,Z509,Z509⟩,⟨(R u91 Z1378 91),Z5127,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2201 108),Z6496,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2977 121),Z7309,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z716,Z4250,Z716,Z716⟩,⟨Z1517,Z5371,Z1517,Z1517⟩,⟨Z2376,Z6911,Z2376,Z2376⟩,⟨Z3203,Z7533,Z3203,Z3203⟩⟩,⟨⟨Z916,Z4490,Z916,Z916⟩,⟨(R Z1656 u80 80),Z5669,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2594,Z7022,Z2594,Z2594⟩,⟨Z3333,(R Z7652 u104 104),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3437,Z7703,(R u65 Z25 65)⟩,⟨(R u91 Z967 91),Z4548,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1761,Z5772,Z1761,Z1761⟩,⟨(R u56 (R u52 Z2654 52) 56),Z7057,(R u56 (R u52 Z2654 52) 56),(R u56 (R u52 Z2654 52) 56)⟩⟩,⟨⟨Z298,Z3719,Z298,Z298⟩,⟨(R u56 Z1205 56),Z4728,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u101 Z1999 101),(R Z6204 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u56 (R u52 Z2866 52) 56),Z7212,(R u56 (R u52 Z2866 52) 56),(R u56 (R u52 Z2866 52) 56)⟩⟩,⟨⟨(R u68 Z605 68),Z4116,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u27 Z1400 27),Z5171,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2266 108),Z6578,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3105,Z7340,Z3105,Z3105⟩⟩,⟨⟨Z768,Z4308,Z768,Z768⟩,⟨Z1542,Z5417,Z1542,Z1542⟩,⟨Z2432,(R Z6951 u104 104),Z2432,Z2432⟩,⟨Z3257,(R (R Z7572 u21 21) u85 85),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3538,Z7757,(R u1 Z45 1)⟩,⟨(R u68 Z1027 68),Z4587,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1819,Z5866,Z1819,Z1819⟩,⟨(R u37 Z2706 37),(R (R Z7101 u21 21) u85 85),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u65 Z434 65),Z3816,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5076,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2135,(R (R Z6350 u21 21) u85 85),Z2135,Z2135⟩,⟨(R u121 Z2930 121),Z7235,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u16 Z672 16),Z4156,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1447,Z5221,Z1447,Z1447⟩,⟨(R u101 Z2307 101),(R Z6626 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3158,Z7385,Z3158,Z3158⟩⟩,⟨⟨(R u16 Z796 16),Z4398,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u27 Z1565 27),Z5470,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6972,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨(R u56 Z3275 56),(R (R Z7594 u21 21) u85 85),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3594,Z7786,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1132,Z4626,Z1132,Z1132⟩,⟨(R u101 Z1894 101),(R Z6070 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2797,Z7132,Z2797,Z2797⟩⟩,⟨⟨Z484,Z3873,Z484,Z484⟩,⟨Z1344,Z5095,Z1344,Z1344⟩,⟨(R u108 Z2159 108),(R (R Z6430 u21 21) u85 85),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z2947 57),(R Z7269 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z688,Z4210,Z688,Z688⟩,⟨Z1505,Z5325,Z1505,Z1505⟩,⟨(R Z2351 u38 38),(R Z6893 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3188,Z7509,Z3188,Z3188⟩⟩,⟨⟨Z898,Z4450,Z898,Z898⟩,⟨(R u16 Z1622 16),Z5587,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2574,Z6999,Z2574,Z2574⟩,⟨Z3303,(R (R Z7621 u21 21) u85 85),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z186 68) 72),Z3642,Z7835,(R u72 (R u68 Z186 68) 72)⟩,⟨Z1156,Z4672,Z1156,Z1156⟩,⟨(R Z1957 u104 104),Z6134,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2821,Z7170,Z2821,Z2821⟩⟩,⟨⟨(R u27 Z522 27),Z4058,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1382 91),Z5136,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2250 108),Z6536,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2981 121),Z7315,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z720 u80 80),Z4262,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1523,Z5379,Z1523,Z1523⟩,⟨Z2380,Z6918,Z2380,Z2380⟩,⟨Z3207,(R Z7541 u104 104),Z3207,Z3207⟩⟩,⟨⟨Z922,Z4508,Z922,Z922⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5678,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2601 52),Z7028,(R u52 Z2601 52),(R u52 Z2601 52)⟩,⟨Z3372,Z7658,Z3372,Z3372⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32930 ok32930)
